/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track E0 — Part (d): Discharging Dynamic-Track `Need.*` Predicates for `canonPF`

This file discharges all currently dischargeable `Need.*` predicates across the audited dynamic
tracks (`DynVI_2`, `DynVIIA3`, `DynVIIB1`, plus matching statements for `DynVI_3` and `DynVIIA4`)
using ONLY audited modules (`DynPF1–4`, `Canon1–3`, `ActualK2`, `FLResAnnulus`, `DynVI_2`,
`DynVIIA3`, `DynVIIB1`):

1. **Section 1 (`DynVI_2` / `DynVI_3`)**:
   * `canonPF'_centralpinv4_theorem` (unconditional on `canonPF'`, for ALL `M : ℝ`)
   * `canonPF_centralpinv4_theorem` (literally `ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem`)
   * `canonPF_centralpinv4_theorem_all` (exact match for `DynVI_3.Need.centralpinv4_theorem_all`)
   * Concrete instantiations `canonPF_filteredprepv6_columns` (#14) and
     `canonPF_filteredprepv6_compatibility` (#18).

2. **Section 2 (`DynVIIB1` / `DynVIIA3` / `DynVIIA4` spectral asymptotics)**:
   * `canonPF_frozenallv4_five` (literally `ThermoBlowup.Dyn.VIIB.Need.frozenallv4_five`)
   * `canonPF_frozenallv4_eig_loc` (literally `ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc`)
   * `canonPF_prelowv4_lambda2_asymp` (exact match for `DynVIIA4.Need.prelowv4_lambda2_asymp`).

3. **Section 3 (`DynVIIB1` artificial field kernel `L¹` bound)**:
   * `canonPF_frozenallv4_kernel` (literally `ThermoBlowup.Dyn.VIIB.Need.frozenallv4_kernel`,
     proved via `DynVIIB1.uc8_laplace_of`, `DynPF2.canonPF'_frozenall_kernel`, and
     `KernelIdent.fourier_eq_ae`).

4. **Section 4 (Boxcar split-mollification & `y0Norm` lower semicontinuity)**:
   * `prepared_approx_of_isPrepFinite`: approximates ANY `(g, gu, gv)` satisfying
     `IsPrepFinite P J Kout gu gv` in `H2Space a` by continuous `R10.PreparedLow` sources of norm
     `≤ (2 + 2^J) * prepFnNorm a P H J Kout gu gv`.
   * `y0Norm_le_of_tendsto`: lower semicontinuity of `R10.y0Norm` under `H2Space a` convergence
     via `DynVIIB1.intervalAvgCLM`.

5. **Section 5 (`DynVIIB1` full artificial filtered kernel & concrete `DynVIIB1` instantiations)**:
   * `canonPF_artificialv4_fullkernel` (literally `ThermoBlowup.Dyn.VIIB.Need.artificialv4_fullkernel`,
     bridging `ActualK2.artificialv4_fullkernel_actual` to `S.splitKernel` and `S.fieldKernelA` via
     `Actual.isInvFourierCont_unique`, `DynVIIB1.intervalAvgCLM`, and Section 4).
   * Concrete instantiations of ALL FOUR delivered theorems of `DynVIIB1.lean` with ZERO remaining
     `Need.*` hypotheses on `canonPF`:
     `canonPF_uc8_trick` (#54), `canonPF_uc8_laplace` (#42), `canonPF_uc8_rawobs` (#43), and
     `canonPF_uc8_Sj` (#44).

6. **Section 6 (Repaired `prelowv4_circle_bounds` with `IsPrepFinite`)**:
   * `canonPF_prelowv4_circle_bounds_of_isPrepFinite`: discharges `DynVIIA3.Need.prelowv4_circle_bounds`
     with the missing `IsPrepFinite P C.Jsp C.Kout gu gv` hypothesis added (without `IsPrepFinite`,
     Lean's `Real.sSup` sends unbounded `[0, 3]` suprema to `0`, making the unguarded statement false).
-/
import ThermoBlowup.DynPF4
import ThermoBlowup.DynVI_2
import ThermoBlowup.DynVIIA3
import ThermoBlowup.DynVIIB1
import ThermoBlowup.ActualK2
import ThermoBlowup.FLResAnnulus

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Dyn.PF

open ThermoBlowup ThermoBlowup.Dyn

/-! ### Section 1: `DynVI_2.Need.centralpinv4_theorem` (and `DynVI_3` match) -/

section CentralPinNeed

/-- Monotonicity of `stripSupFn` in the strip width `M ≤ M'` for functions continuous on `[0, ∞)`
when `1 ≤ P`. -/
lemma stripSupFn_mono_M {P M M' : ℝ} (hP : 1 ≤ P) (hMM' : M ≤ M') {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0)) :
    stripSupFn P M u v ≤ stripSupFn P M' u v := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hlog : 0 ≤ Real.log P := Real.log_nonneg hP
  have hsub : stripSet P M ⊆ stripSet P M' := fun x hx =>
    ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hMM' hlog)⟩
  have hcomp : IsCompact (stripSet P M') := by
    change IsCompact (R10.obsStrip P M')
    rw [R10.obsStrip_eq_Icc hP0]
    exact isCompact_Icc
  have hcont : ContinuousOn (fun x => max |u x| |v x|) (stripSet P M') :=
    ContinuousOn.sup
      (hu.abs.mono fun x (hx : x ∈ stripSet P M') => hx.1)
      (hv.abs.mono fun x (hx : x ∈ stripSet P M') => hx.1)
  have hbdd : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M') :=
    (hcomp.image_of_continuousOn hcont).bddAbove
  rcases Set.eq_empty_or_nonempty (stripSet P M) with hemp | hne
  · unfold stripSupFn
    rw [hemp, Set.image_empty, Real.sSup_empty]
    exact stripSupFn_nonneg P M' u v
  · exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

/-- Monotonicity of `y0FnNorm` in the strip width `M ≤ M'` for functions continuous on `[0, ∞)`
when `1 ≤ P`. -/
lemma y0FnNorm_mono_M {a P M M' : ℝ} (hP : 1 ≤ P) (hMM' : M ≤ M') {E u v : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0)) :
    y0FnNorm a P M E u v ≤ y0FnNorm a P M' E u v := by
  unfold y0FnNorm
  exact add_le_add (stripSupFn_mono_M hP hMM' hu hv) le_rfl

set_option maxHeartbeats 600000 in
/-- Unconditional `centralpinv4:theorem` on `canonPF'` for **every** `M : ℝ` (including `M ≤ 0`). -/
theorem canonPF'_centralpinv4_theorem {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (M : ℝ) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (N : PosPoly) (βstar : ℝ), canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let E := profEvalE ν β
        let S := PF.five β hβ
        ∀ i ∈ centralModes,
          |S.pinCoeff i| ≤ N.eval a / P ∧
          y0FnNorm a P M E (S.chiU i) (S.chiV i) ≤ N.eval a / P := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  let M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right M 1)
  let C : CutsData :=
    mkCutsData 6 4 8 1 M₁ 1 1 2 (by norm_num) (by norm_num) (by norm_num)
      one_pos hM₁_pos one_pos one_pos (by norm_num)
  have hM_le_CM : M ≤ C.M := by
    have h1 : M ≤ M₁ := le_max_left M 1
    have h2 : M₁ + 2 < C.M := C.hM_gt_Kc
    linarith only [h1, h2]
  obtain ⟨N, βm, hβm_ge, hmain⟩ := canonPF'_profileMainsecBounds' hL1 hL2 hwPin C
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  let βstar : ℝ := max (max βm βB) βS
  refine ⟨N, βstar, hβm_ge.trans (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβm : βm ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβB : βB ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβS : βS ≤ β := le_trans (le_max_right _ _) hβs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hB β hβB ν ⟨hν1, hν2.le⟩
  have hP1 : 1 ≤ refP ν β := by linarith only [hP8]
  obtain ⟨_, _, _, _, _, hP2, hcen, _⟩ := hmain β hβ hβm
  have hP0 : 0 < refP ν β := by linarith only [hP2]
  let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  let S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hSt := hS β hβS ν ⟨hν1, hν2.le⟩
  dsimp only
  intro i hi
  have hci : |S.pinCoeff i| ≤ N.eval (refA ν β) / refP ν β :=
    (le_div_iff₀ hP0).mpr (by rw [mul_comm]; exact (hcen i hi).2)
  have hyCM : y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β) (S.chiU i) (S.chiV i) ≤
      N.eval (refA ν β) / refP ν β :=
    (le_div_iff₀ hP0).mpr (by rw [mul_comm]; exact (hcen i hi).1)
  -- Continuity of `S.chiU i` and `S.chiV i` on `[0, ∞)` from `ouRep` of `S.phi i` and `SteadyProfile`
  have hphi_dom : R10.pairFormDomain D.ha (S.phi i : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain (S.phi i).2
  have hF'_cont : ContinuousOn (profF' ν β) (Ici 0) :=
    ContinuousOn.congr
      (f := asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (fun x hx => (hSt.ode x hx).2.1.continuousAt.continuousWithinAt)
      (fun x hx => by unfold profF'; simp [show (0 : ℝ) ≤ x from hx])
  have hW'_cont : ContinuousOn (profW' ν β) (Ici 0) :=
    ContinuousOn.congr
      (f := asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
      (fun x hx => (hSt.ode x hx).2.2.2.continuousAt.continuousWithinAt)
      (fun x hx => by unfold profW'; simp [show (0 : ℝ) ≤ x from hx])
  have hFaU_cont : ContinuousOn (refFaU ν β) (Ici 0) :=
    (continuousOn_id.mul hF'_cont).neg
  have hFaV_cont : ContinuousOn (refFaV ν β) (Ici 0) :=
    ((continuousOn_id.mul hW'_cont).neg).sub continuousOn_const
  have hphiU_cont : ContinuousOn (S.phiU i) (Ici 0) :=
    ContinuousOn.congr (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hphi_dom.1).1)
      (fun x hx => by unfold FiveModeData'.phiU; rw [abs_of_nonneg (show (0 : ℝ) ≤ x from hx)]; rfl)
  have hphiV_cont : ContinuousOn (S.phiV i) (Ici 0) :=
    ContinuousOn.congr (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hphi_dom.2).1)
      (fun x hx => by unfold FiveModeData'.phiV; rw [abs_of_nonneg (show (0 : ℝ) ≤ x from hx)]; rfl)
  have hcont_u : ContinuousOn (S.chiU i) (Ici 0) :=
    hphiU_cont.sub (continuousOn_const.mul hFaU_cont)
  have hcont_v : ContinuousOn (S.chiV i) (Ici 0) :=
    hphiV_cont.sub (continuousOn_const.mul hFaV_cont)
  exact ⟨hci, (y0FnNorm_mono_M hP1 hM_le_CM hcont_u hcont_v).trans hyCM⟩

lemma abs_toDynScale_central_le_two {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData' ν β a wPin D)
    {i : ModeIdx} (hi : i ∈ centralModes) :
    |S.toDynScale i| ≤ 2 := by
  simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have hpos := S.norm_phi_pos .weak
    have hunit : Canon.hilbNormSq (S.phi .weak : H2Space a) = 1 :=
      S.hnorm_unit .weak (by decide)
    have hge : 1 / 2 ≤ ‖(S.phi .weak : H2Space a)‖ := by
      have hsq : 1 ≤ 2 * ‖(S.phi .weak : H2Space a)‖ ^ 2 := by
        unfold Canon.hilbNormSq at hunit
        have h1 : ‖(S.phi .weak : H2Space a).1‖ ≤ ‖(S.phi .weak : H2Space a)‖ := norm_fst_le _
        have h2 : ‖(S.phi .weak : H2Space a).2‖ ≤ ‖(S.phi .weak : H2Space a)‖ := norm_snd_le _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
      nlinarith [norm_nonneg (S.phi .weak : H2Space a)]
    change |‖(S.phi .weak : H2Space a)‖⁻¹| ≤ 2
    rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos two_pos]
    linarith
  · simp [FiveModeData'.toDynScale]

/-- **Literal discharge of `DynVI_2.Need.centralpinv4_theorem`** for `canonPF_of_framePin_ne_zero`
and EVERY `M : ℝ`. -/
theorem canonPF_centralpinv4_theorem {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (M : ℝ) :
    ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) M := by
  obtain ⟨N, β₀, _, hbd⟩ := canonPF'_centralpinv4_theorem hL1 hL2 hwPin M
  refine ⟨N.smulPos 2 two_pos, max β₁ β₀, le_max_left _ _, fun β hβ hβs => ?_⟩
  dsimp only
  intro i hi
  let S := (canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)
  have hc1 : S.pinCoeff .frame1 ≠ 0 := (hpin β hβ).1
  have hc2 : S.pinCoeff .frame2 ≠ 0 := (hpin β hβ).2
  have ha0 : 0 < refA ν β := ((canonPF' hL1 hL2 hwPin).coupled β (hβ₁.trans hβ)).ha
  have hP0 : 0 < refP ν β := S.hP_pos
  have hN_nn : 0 ≤ N.eval (refA ν β) / refP ν β := div_nonneg (N.eval_nonneg ha0.le) hP0.le
  have hsc2 : |S.toDynScale i| ≤ 2 := abs_toDynScale_central_le_two S hi
  obtain ⟨hpin_i, hy0_i⟩ := hbd β (hβ₁.trans hβ) (le_trans (le_max_right _ _) hβs) i hi
  have hchiU : (S.toFiveModeData hc1 hc2).chiU i = fun x => S.toDynScale i * S.chiU i x := by
    funext x
    unfold FiveModeData.chiU FiveModeData'.chiU
    rw [S.toFiveModeData_phiU hc1 hc2 i, S.toFiveModeData_pinCoeff hc1 hc2 i]; ring
  have hchiV : (S.toFiveModeData hc1 hc2).chiV i = fun x => S.toDynScale i * S.chiV i x := by
    funext x
    unfold FiveModeData.chiV FiveModeData'.chiV
    rw [S.toFiveModeData_phiV hc1 hc2 i, S.toFiveModeData_pinCoeff hc1 hc2 i]; ring
  change |(S.toFiveModeData hc1 hc2).pinCoeff i| ≤ (N.smulPos 2 two_pos).eval (refA ν β) / refP ν β ∧
    y0FnNorm (refA ν β) (refP ν β) M (profEvalE ν β)
      ((S.toFiveModeData hc1 hc2).chiU i) ((S.toFiveModeData hc1 hc2).chiV i) ≤
      (N.smulPos 2 two_pos).eval (refA ν β) / refP ν β
  rw [PosPoly.eval_smulPos, S.toFiveModeData_pinCoeff hc1 hc2 i, abs_mul,
    hchiU, hchiV, y0FnNorm_const_mul, mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hpin_i (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsc2 hN_nn),
    (mul_le_mul_of_nonneg_left hy0_i (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsc2 hN_nn)⟩

/-- **Exact match for `DynVI_3.Need.centralpinv4_theorem_all`**: `centralpinv4_theorem PF M`
uniformly for all `1 ≤ M`. -/
theorem canonPF_centralpinv4_theorem_all {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ∀ M : ℝ, 1 ≤ M →
      ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem
        (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) M :=
  fun M _ => canonPF_centralpinv4_theorem hL1 hL2 hwPin hβ₁ hpin M

/-- Concrete instantiation of **#14 Lemma `filteredprepv6:columns`** (`DynVI_2`) on `canonPF`
with ZERO remaining `Need.*` hypotheses. -/
theorem canonPF_filteredprepv6_columns {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (C : CutsData) :
    filteredprepv6_columns_statement' (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) C :=
  ThermoBlowup.Dyn.VI.filteredprepv6_columns_of _ C
    (canonPF_centralpinv4_theorem hL1 hL2 hwPin hβ₁ hpin C.M)

/-- Concrete instantiation of **#18 Proposition `filteredprepv6:compatibility`** (`DynVI_2`) on
`canonPF` with ZERO remaining `Need.*` hypotheses. -/
theorem canonPF_filteredprepv6_compatibility {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    ThermoBlowup.Dyn.VI.filteredprepv6_compatibility_statement''
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) ρ C χ :=
  ThermoBlowup.Dyn.VI.filteredprepv6_compatibility_of _ ρ C χ
    (canonPF_centralpinv4_theorem hL1 hL2 hwPin hβ₁ hpin C.M)

end CentralPinNeed

/-! ### Section 2: `DynVIIB1.Need.frozenallv4_five`, `DynVIIA3.Need.frozenallv4_eig_loc`,
and `DynVIIA4.Need.prelowv4_lambda2_asymp` -/

section FrozenAllFiveNeed

/-- **Literal discharge of `DynVIIB1.Need.frozenallv4_five`** for `canonPF_of_framePin_ne_zero`. -/
theorem canonPF_frozenallv4_five {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ThermoBlowup.Dyn.VIIB.Need.frozenallv4_five
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  obtain ⟨C_f, CN_f, KN, DN, βf, hΩ₁, hCf, hCNf, hKN, hβf_ge, htS, htA, ht1, ht2, hfive⟩ :=
    canonPF'_frozenall_five hL1 hL2 hwPin
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  -- Extract eventual thresholds from the four limits `htS`, `htA`, `ht1`, `ht2`
  obtain ⟨βS, hβS⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htS) (1 / 4) (by norm_num))
  obtain ⟨βA, hβA⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htA) (ν⁻¹ / 2) (by positivity))
  obtain ⟨β1, hβ1⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ht1) (1 / 10) (by norm_num))
  obtain ⟨β2, hβ2⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ht2) (2 / 10) (by norm_num))
  set Ω₁ : ℝ := Canon.innerOmega1 ν
  set C_N : ℝ := max (8 * CN_f + 6 * Ω₁ * (10 : ℝ) ^ 30 + 1) KN
  have hCN_pos : 0 < C_N := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set N : PosPoly := PosPoly.oneAddPow C_N hCN_pos (max 44 DN)
  set βstar : ℝ := max (max (max β₁ βf) βB) (max (max βS βA) (max β1 β2))
  refine ⟨Ω₁, C_f, N, βstar, hΩ₁, hCf,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβf : βf ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβs)
  have hβB' : βB ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβs)
  have hβS' : βS ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβs))
  have hβA' : βA ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβs))
  have hβ1' : β1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβs))
  have hβ2' : β2 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβs))
  have hβc : canonBetaMin ν ≤ β := hβ₁.trans hβ
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set Ps := Canon.Ps canonK canonK' ν β
  let PF' := canonPF' hL1 hL2 hwPin
  set D := PF'.coupled β hβc
  set S' := PF'.five β hβc
  obtain ⟨_, _, _, ξm, hξm, hmax, hPs0, hP_half, hP_two, hPrat, hP80,
    ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ := hB β hβB' ν ⟨hν1, hν2.le⟩
  have hPs_eq : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm = Ps :=
    (Canon.Ps_eq_of_maximizer hξm hmax).symm
  rw [hPs_eq] at hPs0 hP_half hP_two hPrat hP80
  have ha0 : 0 < a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  obtain ⟨_, hS_neg, hA_pos, _, _, _, hlamF_bd, hR4, hRf⟩ := hfive β hβc hβf
  have heig := canonPF'_eig_eq_canon hL1 hL2 hwPin β hβc
  have hS_eq : S'.eig .weak = Canon.lamS canonK canonK' ν β := heig.1
  have hA_eq : S'.eig .amp = Canon.lamA canonK canonK' ν β := heig.2.1
  have h1_eq : S'.eig .frame1 = Canon.lam1 canonK canonK' ν β := heig.2.2.1
  have h2_eq : S'.eig .frame2 = Canon.lam2 canonK canonK' ν β := heig.2.2.2.1
  -- (1) Weak mode bounds
  have hS_lim : |S'.eig .weak * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 4 := by
    have h := hβS β hβS'
    rw [Real.dist_eq, sub_neg_eq_add, ← hS_eq] at h
    exact h.le
  have hS_hi_Ps : S'.eig .weak * ((1 - ν) * Ps / a ^ 4) ≤ -(3 / 4 : ℝ) := by
    linarith only [(abs_le.mp hS_lim).2]
  have hS_lo_Ps : -(5 / 4 : ℝ) ≤ S'.eig .weak * ((1 - ν) * Ps / a ^ 4) := by
    linarith only [(abs_le.mp hS_lim).1]
  have hPsP_lo : 4 / 5 ≤ Ps / P := by
    have h1 := (abs_le.mp hP80).1; linarith only [h1]
  have hPsP_hi : Ps / P ≤ 6 / 5 := by
    have h1 := (abs_le.mp hP80).2; linarith only [h1]
  have hPPs_lo : 5 / 6 ≤ P / Ps := by
    rw [le_div_iff₀ hPs0]
    have := (div_le_iff₀ hP0).mp hPsP_hi
    linarith only [this]
  have hPPs_hi : P / Ps ≤ 5 / 4 := by
    rw [div_le_iff₀ hPs0]
    have := (le_div_iff₀ hP0).mp hPsP_lo
    linarith only [this]
  have hprod_eq : S'.eig .weak * ((1 - ν) * P / a ^ 4) =
      (S'.eig .weak * ((1 - ν) * Ps / a ^ 4)) * (P / Ps) := by
    field_simp [hPs0.ne', ha0.ne']
  have hS_le : S'.eig .weak ≤ -(a ^ 4 / (2 * (1 - ν) * P)) := by
    have h1 : S'.eig .weak * ((1 - ν) * P / a ^ 4) ≤ -(1 / 2 : ℝ) := by
      rw [hprod_eq]
      have hneg : S'.eig .weak * ((1 - ν) * Ps / a ^ 4) ≤ -(3 / 4 : ℝ) := hS_hi_Ps
      nlinarith only [hneg, hPPs_lo]
    have hden : 0 < (1 - ν) * P / a ^ 4 := by positivity
    have h2 : S'.eig .weak * ((1 - ν) * P / a ^ 4) ≤
        (-(a ^ 4 / (2 * (1 - ν) * P))) * ((1 - ν) * P / a ^ 4) := by
      have he : (-(a ^ 4 / (2 * (1 - ν) * P))) * ((1 - ν) * P / a ^ 4) = -(1 / 2 : ℝ) := by
        field_simp [h1mν.ne', hP0.ne', ha0.ne']
      linarith only [h1, he]
    exact le_of_mul_le_mul_right h2 hden
  have hS_ge : -(2 * a ^ 4 / ((1 - ν) * P)) ≤ S'.eig .weak := by
    have h1 : -(2 : ℝ) ≤ S'.eig .weak * ((1 - ν) * P / a ^ 4) := by
      rw [hprod_eq]
      nlinarith only [hS_lo_Ps, hPPs_hi, hS_hi_Ps, hPPs_lo]
    have hden : 0 < (1 - ν) * P / a ^ 4 := by positivity
    have h2 : (-(2 * a ^ 4 / ((1 - ν) * P))) * ((1 - ν) * P / a ^ 4) ≤
        S'.eig .weak * ((1 - ν) * P / a ^ 4) := by
      have he : (-(2 * a ^ 4 / ((1 - ν) * P))) * ((1 - ν) * P / a ^ 4) = -(2 : ℝ) := by
        field_simp [h1mν.ne', hP0.ne', ha0.ne']
      linarith only [h1, he]
    exact le_of_mul_le_mul_right h2 hden
  have hS_32 : -(a / 32) < S'.eig .weak := by
    have hc := S'.hcentral_in .weak (by simp [centralModes])
    change |S'.eig .weak| < (1 / 32 : ℝ) * a at hc
    linarith only [(abs_lt.mp hc).1]
  -- (2) Amplitude mode bounds
  have hA_lim : |S'.eig .amp / μ - ν⁻¹| < ν⁻¹ / 2 := by
    have h := hβA β hβA'
    rw [Real.dist_eq, ← hA_eq] at h
    exact h
  have hA_div_pos : 0 < S'.eig .amp / μ := by
    have h1 := (abs_lt.mp hA_lim).1
    have hνinv : 0 < ν⁻¹ := inv_pos.mpr hν0
    linarith only [h1, hνinv]
  have hμ_pos : 0 < μ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rw [h0, div_zero] at hA_div_pos; exact lt_irrefl 0 hA_div_pos
    · have : S'.eig .amp / μ < 0 := div_neg_of_pos_of_neg hA_pos hneg
      linarith only [hA_div_pos, this]
  have hA_le : S'.eig .amp ≤ 2 * ν⁻¹ * μ := by
    have h1 : S'.eig .amp / μ ≤ 2 * ν⁻¹ := by
      have h2 := (abs_lt.mp hA_lim).2
      have hνinv : 0 < ν⁻¹ := inv_pos.mpr hν0
      linarith only [h2, hνinv]
    exact (div_le_iff₀ hμ_pos).mp h1
  have hA_32 : -(a / 32) < S'.eig .amp := by linarith only [hA_pos, ha0]
  -- (3) Frame-1 and Frame-2 bounds
  have h1_lim : |S'.eig .frame1 / a - 1| ≤ 1 / 10 := by
    have h := hβ1 β hβ1'; rw [Real.dist_eq, ← h1_eq] at h; exact h.le
  have h1_lo : 9 / 10 * a ≤ S'.eig .frame1 := by
    have h := (abs_le.mp h1_lim).1
    have := (le_div_iff₀ ha0).mp (by linarith only [h] : (9 / 10 : ℝ) ≤ S'.eig .frame1 / a)
    linarith only [this]
  have h1_hi : S'.eig .frame1 ≤ 11 / 10 * a := by
    have h := (abs_le.mp h1_lim).2
    have := (div_le_iff₀ ha0).mp (by linarith only [h] : S'.eig .frame1 / a ≤ 11 / 10)
    linarith only [this]
  have h2_lim : |S'.eig .frame2 / a - 2| ≤ 2 / 10 := by
    have h := hβ2 β hβ2'; rw [Real.dist_eq, ← h2_eq] at h; exact h.le
  have h2_lo : 18 / 10 * a ≤ S'.eig .frame2 := by
    have h := (abs_le.mp h2_lim).1
    have := (le_div_iff₀ ha0).mp (by linarith only [h] : (18 / 10 : ℝ) ≤ S'.eig .frame2 / a)
    linarith only [this]
  have h2_hi : S'.eig .frame2 ≤ 22 / 10 * a := by
    have h := (abs_le.mp h2_lim).2
    have := (div_le_iff₀ ha0).mp (by linarith only [h] : S'.eig .frame2 / a ≤ 22 / 10)
    linarith only [this]
  -- (4) Fast mode bound `|λ_f / P² - Ω₁| ≤ N(a) / P`
  have hN_eval : N.eval a = C_N * (1 + a) ^ max 44 DN := PosPoly.eval_oneAddPow C_N hCN_pos _ a
  have h1a : 1 ≤ 1 + a := by linarith only [ha0]
  have hfast_bd : |S'.eig .fast / P ^ 2 - Ω₁| ≤ N.eval a / P := by
    have hdecomp : S'.eig .fast / P ^ 2 - Ω₁ =
        (S'.eig .fast / Ps ^ 2 - Ω₁) * (Ps / P) ^ 2 + Ω₁ * ((Ps / P - 1) * (Ps / P + 1)) := by
      field_simp [hP0.ne', hPs0.ne']; ring
    rw [hdecomp]
    have hterm1 : |(S'.eig .fast / Ps ^ 2 - Ω₁) * (Ps / P) ^ 2| ≤ 8 * CN_f * a ^ 44 / P := by
      rw [abs_mul, abs_pow, abs_of_pos (div_pos hPs0 hP0)]
      have hsq : (Ps / P) ^ 2 ≤ 4 := by
        have h2 : Ps / P ≤ 2 := (div_le_iff₀ hP0).mpr hP_two
        nlinarith only [h2, div_pos hPs0 hP0]
      have h1 : |S'.eig .fast / Ps ^ 2 - Ω₁| ≤ 2 * CN_f * a ^ 44 / P := by
        refine hlamF_bd.trans ?_
        rw [div_le_div_iff₀ hPs0 hP0]
        have hpos : 0 ≤ CN_f * a ^ 44 := by positivity
        nlinarith only [hP_half, hpos]
      calc |S'.eig .fast / Ps ^ 2 - Ω₁| * (Ps / P) ^ 2
          ≤ (2 * CN_f * a ^ 44 / P) * 4 := mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
        _ = 8 * CN_f * a ^ 44 / P := by ring
    have hterm2 : |Ω₁ * ((Ps / P - 1) * (Ps / P + 1))| ≤ 6 * Ω₁ * (10 : ℝ) ^ 30 * a ^ 3 / P := by
      rw [abs_mul, abs_mul, abs_of_pos hΩ₁]
      have hsum : |Ps / P + 1| ≤ 3 := by
        rw [abs_of_pos (by positivity)]
        have h2 : Ps / P ≤ 2 := (div_le_iff₀ hP0).mpr hP_two
        linarith only [h2]
      calc Ω₁ * (|Ps / P - 1| * |Ps / P + 1|)
          ≤ Ω₁ * ((2 * 10 ^ 30 * a ^ 3 / P) * 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hPrat hsum (abs_nonneg _) (by positivity)) hΩ₁.le
        _ = 6 * Ω₁ * 10 ^ 30 * a ^ 3 / P := by ring
    have hsum_le : |(S'.eig .fast / Ps ^ 2 - Ω₁) * (Ps / P) ^ 2 +
          Ω₁ * ((Ps / P - 1) * (Ps / P + 1))| ≤
        (8 * CN_f * a ^ 44 + 6 * Ω₁ * 10 ^ 30 * a ^ 3) / P := by
      calc _ ≤ |(S'.eig .fast / Ps ^ 2 - Ω₁) * (Ps / P) ^ 2| +
            |Ω₁ * ((Ps / P - 1) * (Ps / P + 1))| := abs_add_le _ _
        _ ≤ 8 * CN_f * a ^ 44 / P + 6 * Ω₁ * 10 ^ 30 * a ^ 3 / P := add_le_add hterm1 hterm2
        _ = _ := by ring
    refine hsum_le.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    rw [hN_eval]
    have ha44 : a ^ 44 ≤ (1 + a) ^ max 44 DN :=
      (pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 44).trans
        (pow_le_pow_right₀ h1a (le_max_left 44 DN))
    have ha3 : a ^ 3 ≤ (1 + a) ^ max 44 DN :=
      (pow_le_pow_left₀ ha0.le (by linarith only [ha0]) 3).trans
        (pow_le_pow_right₀ h1a (le_trans (by norm_num : 3 ≤ 44) (le_max_left 44 DN)))
    have hC1 : 8 * CN_f + 6 * Ω₁ * 10 ^ 30 ≤ C_N :=
      le_trans (by linarith only [hCNf, hΩ₁]) (le_max_left _ _)
    calc 8 * CN_f * a ^ 44 + 6 * Ω₁ * 10 ^ 30 * a ^ 3
        ≤ 8 * CN_f * (1 + a) ^ max 44 DN + 6 * Ω₁ * 10 ^ 30 * (1 + a) ^ max 44 DN :=
          add_le_add (mul_le_mul_of_nonneg_left ha44 (by positivity))
            (mul_le_mul_of_nonneg_left ha3 (by positivity))
      _ = (8 * CN_f + 6 * Ω₁ * 10 ^ 30) * (1 + a) ^ max 44 DN := by ring
      _ ≤ C_N * (1 + a) ^ max 44 DN := mul_le_mul_of_nonneg_right hC1 (by positivity)
  -- (5) Riesz projection bounds
  have hR4' : ‖rieszP D.res (S'.eig .weak : ℂ) (S'.rad .weak)‖ +
        ‖rieszP D.res (S'.eig .amp : ℂ) (S'.rad .amp)‖ +
        ‖rieszP D.res (S'.eig .frame1 : ℂ) (S'.rad .frame1)‖ +
        ‖rieszP D.res (S'.eig .frame2 : ℂ) (S'.rad .frame2)‖ ≤ N.eval a := by
    refine hR4.trans ?_
    rw [hN_eval, add_comm a 1]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ h1a (le_max_right 44 DN))
      (by positivity) hCN_pos.le
  exact ⟨hS_le, hS_ge, hS_32, hA_pos, hA_le, hA_32, h1_lo, h1_hi, h2_lo, h2_hi,
    hfast_bd, hR4', hRf⟩

/-- **Literal discharge of `DynVIIA3.Need.frozenallv4_eig_loc`** for `canonPF_of_framePin_ne_zero`. -/
theorem canonPF_frozenallv4_eig_loc {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  obtain ⟨Ωstar, _, N, β5, hΩstar, _, hβ5_ge, hfive⟩ :=
    canonPF_frozenallv4_five hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨β_amu, hβ_amu⟩ := family_a_mu_large canonColdFamily 0 (μ₀ := 1) one_pos
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  -- Choose `A_big` so `N.eval a / P ≤ Ωstar / 3` and `2 * a^4 / ((1 - ν) * P) ≤ a / 64`
  set C_Nsum : ℝ := (∑ k ∈ Finset.range (N.deg + 1), N.coeff k) + 1
  have hCNsum : 0 < C_Nsum := by
    have : 0 ≤ ∑ k ∈ Finset.range (N.deg + 1), N.coeff k :=
      Finset.sum_nonneg fun k _ => N.nonneg k
    linarith only [this]
  obtain ⟨A₁, hA₁⟩ := eventually_pow_le_exp_half (max N.deg 3)
    (c := max (6 * C_Nsum / Ωstar) (128 / (1 - ν))) (by positivity)
  obtain ⟨βA, hβA⟩ := refA_eventually_ge hν1 hν2.le (max A₁ 100)
  set β₀ : ℝ := max (max β5 β_amu) (max βB βA)
  refine ⟨(2 / 3 : ℝ) * Ωstar, β₀, by positivity,
    hβ5_ge.trans (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβ hβs => ?_⟩
  have hβ5' : β5 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβs)
  have hβ_amu' : β_amu ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs)
  have hβB' : βB ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs)
  have hβA' : βA ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs)
  set a := refA ν β
  set P := refP ν β
  set S := (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin).five β hβ
  obtain ⟨_, hS_ge, _, hA_pos, hA_le_mu, _, h1_lo, h1_hi, h2_lo, h2_hi, hfast_bd, _, _⟩ :=
    hfive β hβ hβ5'
  have hμ_le1 : refMu ν β ≤ 1 := (hβ_amu β hβ_amu' ν ⟨hν1, hν2.le⟩).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hB β hβB' ν ⟨hν1, hν2.le⟩
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have ha_ge : max A₁ 100 ≤ a := hβA β hβA'
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have h1 := (Pstar_bounds ha1).1
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have h2 : Real.exp (a / 2) ≤ Real.sqrt a * Real.exp (a / 2) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hsq
    exact h2.trans h1
  have hdom : max (6 * C_Nsum / Ωstar) (128 / (1 - ν)) * a ^ max N.deg 3 ≤ P :=
    (hA₁ a (le_trans (le_max_left _ _) ha_ge)).trans hexp_le_P
  -- (1) `-(a / 64) ≤ S.eig .weak`
  have hS_64 : -(a / 64) ≤ S.eig .weak := by
    have h1 : (128 / (1 - ν)) * a ^ 3 ≤ P := by
      have ha3 : a ^ 3 ≤ a ^ max N.deg 3 := pow_le_pow_right₀ ha1 (le_max_right N.deg 3)
      calc (128 / (1 - ν)) * a ^ 3
          ≤ max (6 * C_Nsum / Ωstar) (128 / (1 - ν)) * a ^ max N.deg 3 :=
            mul_le_mul (le_max_right _ _) ha3 (by positivity) (by positivity)
        _ ≤ P := hdom
    have h2 : 2 * a ^ 4 / ((1 - ν) * P) ≤ a / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
      have h1' : 128 * a ^ 3 ≤ (1 - ν) * P := by
        have := (div_mul_eq_mul_div 128 (1 - ν) (a ^ 3)).symm ▸ h1
        have h2' := (div_le_iff₀ h1mν).mp this
        linarith only [h2']
      nlinarith only [h1', ha1]
    linarith only [hS_ge, h2]
  -- (2) `|S.eig .amp| ≤ a / 64`
  have hA_64 : |S.eig .amp| ≤ a / 64 := by
    rw [abs_of_pos hA_pos]
    have hνinv_le : ν⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hν1] : 0 < ν) (by norm_num)]
      linarith only [hν1]
    have hA4 : S.eig .amp ≤ 4 := by
      have h1 : 2 * ν⁻¹ * refMu ν β ≤ 2 * 2 * 1 := by
        have hμ0 : 0 ≤ refMu ν β := (hβ_amu β hβ_amu' ν ⟨hν1, hν2.le⟩).2.1.le
        nlinarith only [hνinv_le, hμ_le1, hμ0]
      linarith only [hA_le_mu, h1]
    linarith only [hA4, ha50]
  -- (3) `(2/3) Ωstar * P² ≤ S.eig .fast ≤ 2 * ((2/3) Ωstar) * P²`
  have hN_le : N.eval a / P ≤ Ωstar / 3 := by
    have hNe : N.eval a ≤ C_Nsum * a ^ N.deg := by
      unfold PosPoly.eval
      calc ∑ k ∈ Finset.range (N.deg + 1), N.coeff k * a ^ k
          ≤ ∑ k ∈ Finset.range (N.deg + 1), N.coeff k * a ^ N.deg := by
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ ha1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (N.nonneg k)
        _ = (∑ k ∈ Finset.range (N.deg + 1), N.coeff k) * a ^ N.deg := (Finset.sum_mul ..).symm
        _ ≤ C_Nsum * a ^ N.deg := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h1 : (6 * C_Nsum / Ωstar) * a ^ N.deg ≤ P := by
      have haN : a ^ N.deg ≤ a ^ max N.deg 3 := pow_le_pow_right₀ ha1 (le_max_left N.deg 3)
      calc (6 * C_Nsum / Ωstar) * a ^ N.deg
          ≤ max (6 * C_Nsum / Ωstar) (128 / (1 - ν)) * a ^ max N.deg 3 :=
            mul_le_mul (le_max_left _ _) haN (by positivity) (by positivity)
        _ ≤ P := hdom
    rw [div_le_div_iff₀ hP0 (by norm_num : (0 : ℝ) < 3)]
    have h1' : 6 * C_Nsum * a ^ N.deg ≤ Ωstar * P := by
      have := (div_mul_eq_mul_div (6 * C_Nsum) Ωstar (a ^ N.deg)).symm ▸ h1
      have h2' := (div_le_iff₀ hΩstar).mp this
      linarith only [h2']
    nlinarith only [hNe, h1', hΩstar, hP0]
  have hfast_lo : (2 / 3 : ℝ) * Ωstar * P ^ 2 ≤ S.eig .fast := by
    have h1 : (2 / 3 : ℝ) * Ωstar ≤ S.eig .fast / P ^ 2 := by
      linarith only [(abs_le.mp hfast_bd).1, hN_le]
    exact (le_div_iff₀ (sq_pos_of_pos hP0)).mp h1
  have hfast_hi : S.eig .fast ≤ 2 * ((2 / 3 : ℝ) * Ωstar) * P ^ 2 := by
    have h1 : S.eig .fast / P ^ 2 ≤ (4 / 3 : ℝ) * Ωstar := by
      linarith only [(abs_le.mp hfast_bd).2, hN_le]
    have h2 := (div_le_iff₀ (sq_pos_of_pos hP0)).mp h1
    linarith only [h2]
  exact ⟨hS_64, hA_64, h1_lo, h1_hi, h2_lo, h2_hi, hfast_lo, hfast_hi⟩

/-- **Exact match for `DynVIIA4.Need.prelowv4_lambda2_asymp`**:
`λ_2(β) / (2 a(β)) → 1` as `β → ∞`. -/
theorem canonPF_prelowv4_lambda2_asymp {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ∀ ε > 0, ∃ β₂ : ℝ, β₁ ≤ β₂ ∧
      ∀ β (hβ : β₁ ≤ β), β₂ ≤ β →
        |((canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin).five β hβ).eig .frame2 /
          (2 * refA ν β) - 1| ≤ ε := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht2, _⟩ := canonPF'_frozenall_five hL1 hL2 hwPin
  intro ε hε
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht2) (2 * ε) (by positivity))
  refine ⟨max β₁ β₀, le_max_left _ _, fun β hβ hβs => ?_⟩
  have h := hβ₀ β (le_trans (le_max_right _ _) hβs)
  rw [Real.dist_eq] at h
  have h2_eq : ((canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin).five β hβ).eig .frame2 =
      Canon.lam2 canonK canonK' ν β :=
    (canonPF'_eig_eq_canon hL1 hL2 hwPin β (hβ₁.trans hβ)).2.2.2.1
  rw [h2_eq]
  have hre : Canon.lam2 canonK canonK' ν β / (2 * refA ν β) - 1 =
      (Canon.lam2 canonK canonK' ν β / refA ν β - 2) / 2 := by ring
  rw [hre, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

end FrozenAllFiveNeed

/-! ### Section 3: `DynVIIB1.Need.frozenallv4_kernel` -/

section FrozenAllKernelNeed

set_option maxHeartbeats 600000 in
/-- Exact anticausal exponential Fourier integral on `Iio 0`:
for `lam > 0`, `∫ t in Iio 0, e^{-i ξ t} • (e^{lam t} • v) = -((i ξ - lam)⁻¹ • v)`. -/
lemma integral_exp_neg_mul_Iio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) (v : E) :
    IntegrableOn (fun t : ℝ =>
      Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • ((Real.exp (lam * t) : ℝ) : ℂ) • v) (Iio (0 : ℝ)) ∧
    (∫ t in Iio (0 : ℝ),
      Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • ((Real.exp (lam * t) : ℝ) : ℂ) • v) =
      -(((ξ : ℂ) * I - (lam : ℂ))⁻¹ • v) := by
  have hint_pos : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * ‖v‖) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (show -lam < 0 by linarith) 0).mul_const ‖v‖
  have hrew : ∀ t : ℝ,
      Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • ((Real.exp (lam * t) : ℝ) : ℂ) • v =
      Complex.exp (((lam : ℂ) - (ξ : ℂ) * I) * (t : ℂ)) • v := fun t => by
    rw [smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint : IntegrableOn (fun t : ℝ =>
      Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • ((Real.exp (lam * t) : ℝ) : ℂ) • v) (Iio (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (lam * t) * ‖v‖) (Iio (0 : ℝ)) := by
      have hind : Integrable ((Ioi (0 : ℝ)).indicator (fun s : ℝ => Real.exp (-lam * s) * ‖v‖)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hint_pos
      have hneg := hind.comp_neg.integrableOn (s := Iio (0 : ℝ))
      refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iio
      have hnt : -t ∈ Ioi (0 : ℝ) := by simp [mem_Iio.mp ht]
      simp only [Set.indicator_of_mem hnt, neg_mul, mul_neg, neg_neg]
    have hcont_f : Continuous (fun t : ℝ =>
        Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • ((Real.exp (lam * t) : ℝ) : ℂ) • v) :=
      (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)).smul
        ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul continuous_const)
    refine h1.mono' hcont_f.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Iio fun t _ => ?_)
    rw [norm_smul, norm_smul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hre : (-((ξ : ℂ) * (t : ℂ) * I)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  refine ⟨hint, ?_⟩
  simp_rw [hrew]
  rw [integral_smul_const]
  -- Substitute `t = -s` to turn `Iio 0` into `Ioi 0`
  have hsub : (∫ t in Iio (0 : ℝ), Complex.exp (((lam : ℂ) - (ξ : ℂ) * I) * (t : ℂ))) =
      ∫ s in Ioi (0 : ℝ), Complex.exp ((-((lam : ℂ) - (ξ : ℂ) * I)) * (s : ℂ)) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : 0 < s
    · have hns : -s ∈ Iio (0 : ℝ) := by simp [hs]
      simp only [Set.indicator_of_mem hns, Set.indicator_of_mem (mem_Ioi.mpr hs)]
      congr 1; push_cast; ring
    · have hns : -s ∉ Iio (0 : ℝ) := by simp [hs]
      simp only [Set.indicator_of_notMem hns, Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
  rw [hsub]
  have hre : (-((lam : ℂ) - (ξ : ℂ) * I)).re < 0 := by simp [hlam]
  have hval := integral_exp_mul_complex_Ioi hre 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div] at hval
  rw [hval, ← neg_smul]
  congr 2
  have : -((lam : ℂ) - (ξ : ℂ) * I) = (ξ : ℂ) * I - (lam : ℂ) := by ring
  rw [this]

/-- Full-line Fourier transform of `S.splitKernel t (g, 0)` and `S.fieldKernelA t g` from
`uc8_laplace_statement'`: both are Bochner integrable on `ℝ`, continuous on `{0}ᶜ`, vanish at `0`,
and satisfy `∫ e^{-i ξ t} S.splitKernel t (g, 0) = S.resB (i ξ) (g, 0)` and
`∫ e^{-i ξ t} S.fieldKernelA t g = D.res (i ξ) (S.projComp g) + (i ξ + a)⁻¹ S.projCentral g`. -/
lemma splitKernel_and_fieldKernelA_fourier {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hLap :
      (∀ δ > 0, ∃ C > 0, ∀ t ≥ 0, ‖S.augSemigroup t * S.projStable‖ ≤ C * Real.exp (-(a / 32 - δ) * t)) ∧
      (∀ t : ℝ, t < 0 → ∀ g : H2Space a,
        S.fieldKernelA t g =
          -(∑ j ∈ unstableModes,
            (Real.exp (S.eig j * t) : ℂ) • rieszP D.res (S.eig j : ℂ) (S.rad j) g)) ∧
      (∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig S.augLinOp → ∀ x : AugSpace a,
        IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x))
          (Ioi (0 : ℝ)) ∧
        S.resB z x =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x)) +
            ∑ j ∈ unstableModes, ((z - (S.eig j : ℂ))⁻¹ * S.PsiAug j x) • S.PhiAug j) ∧
      (∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig D.linOp → z ≠ -(a : ℂ) → ∀ g : H2Space a,
        IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) (Ioi (0 : ℝ)) ∧
        S.artResCLM z g =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) +
            ∑ j ∈ unstableModes,
              ((z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j) g)))
    (himagB : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp)
    (himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp)
    (g : H2Space a) :
    Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (g, 0))
      (fun t : ℝ => S.splitKernel t (g, 0)) ∧
    Actual.IsInvFourierCont
      (fun ξ : ℝ => D.res ((ξ : ℂ) * I) (S.projComp g) +
        ((ξ : ℂ) * I + (a : ℂ))⁻¹ • S.projCentral g)
      (fun t : ℝ => S.fieldKernelA t g) := by
  have ha0 : 0 < a := D.ha
  -- (A) `IsInvFourierCont` for `F t := S.splitKernel t (g, 0)`
  have hF_pos : IntegrableOn (fun t : ℝ => S.splitKernel t (g, 0)) (Ioi (0 : ℝ)) := by
    have h0 := (hLap.2.2.1 0 (by simp) (by simpa using himagB 0) (g, 0)).1
    refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [zero_mul, neg_zero, Complex.exp_zero, one_smul, FiveModeData.splitKernel,
      mem_Ioi.mp ht, ↓reduceIte]
  have hF_neg : IntegrableOn (fun t : ℝ => S.splitKernel t (g, 0)) (Iio (0 : ℝ)) := by
    have hsum : IntegrableOn (fun t : ℝ => -(∑ j ∈ unstableModes,
        (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j (g, 0) • S.PhiAug j))) (Iio (0 : ℝ)) := by
      refine IntegrableOn.neg (MeasureTheory.integrable_finsetSum unstableModes fun j hj => ?_)
      have h := (integral_exp_neg_mul_Iio (S.heig_pos j hj) 0 (S.PsiAug j (g, 0) • S.PhiAug j)).1
      refine h.congr_fun (fun t _ => ?_) measurableSet_Iio
      simp
    refine hsum.congr_fun (fun t ht => ?_) measurableSet_Iio
    have hnt : ¬ (0 < t) := not_lt.mpr (mem_Iio.mp ht).le
    simp only [FiveModeData.splitKernel, hnt, mem_Iio.mp ht, ↓reduceIte]
  have hF_int : Integrable (fun t : ℝ => S.splitKernel t (g, 0)) volume := by
    have h1 : IntegrableOn (fun t : ℝ => S.splitKernel t (g, 0)) (Iio 0 ∪ Ioi 0) :=
      hF_neg.union hF_pos
    have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = {0} := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff]
        constructor
        · intro h; push Not at h; linarith
        · rintro rfl; simp
      rw [ae_eq_univ, hcompl, measure_singleton]
    exact (integrableOn_univ.mp (h1.congr_set_ae hae.symm))
  have hF_cont : ContinuousOn (fun t : ℝ => S.splitKernel t (g, 0)) ({0}ᶜ : Set ℝ) := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hcont_neg : Continuous (fun s : ℝ => -(∑ j ∈ unstableModes,
          (Real.exp (S.eig j * s) : ℂ) • (S.PsiAug j (g, 0) • S.PhiAug j))) := by fun_prop
      have hev : (fun s : ℝ => S.splitKernel s (g, 0)) =ᶠ[𝓝 t]
          (fun s : ℝ => -(∑ j ∈ unstableModes,
            (Real.exp (S.eig j * s) : ℂ) • (S.PsiAug j (g, 0) • S.PhiAug j))) := by
        filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds hneg] with s hs
        have hs' : s < 0 := hs
        simp [FiveModeData.splitKernel, not_lt.mpr hs'.le, hs']
      exact (hcont_neg.continuousAt.congr hev.symm).continuousWithinAt
    · have hcont_pos : ContinuousAt (fun s : ℝ => S.augSemigroup s (S.projStable (g, 0))) t :=
        (ContinuousLinearMap.apply ℂ (AugSpace a) _).continuous.continuousAt.comp
          (Sectorial.semigroup_hasDerivAt S.hresB hpos).continuousAt
      have hev : (fun s : ℝ => S.splitKernel s (g, 0)) =ᶠ[𝓝 t]
          (fun s : ℝ => S.augSemigroup s (S.projStable (g, 0))) := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hpos] with s hs
        simp [FiveModeData.splitKernel, show 0 < s from hs]
      exact (hcont_pos.congr hev.symm).continuousWithinAt
  have hF_zero : S.splitKernel 0 (g, 0) = 0 := by simp [FiveModeData.splitKernel]
  have hF_ft : ∀ ξ : ℝ,
      (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) =
        S.resB ((ξ : ℂ) * I) (g, 0) := by
    intro ξ
    have hre : 0 ≤ ((ξ : ℂ) * I).re := by simp
    obtain ⟨hint_p, hEqB⟩ := hLap.2.2.1 ((ξ : ℂ) * I) hre (himagB ξ) (g, 0)
    have hmul_eq : ∀ t : ℝ, -((ξ : ℂ) * (t : ℂ) * I) = -(((ξ : ℂ) * I) * (t : ℂ)) := fun t => by ring
    have hint_all : Integrable (fun t : ℝ =>
        Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) volume := by
      refine hF_int.norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          hF_int.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]; simp
    have hsplit : (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) =
        (∫ t in Iio (0 : ℝ), Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) +
        (∫ t in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) := by
      have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
        have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = {0} := by
          ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
            Set.mem_singleton_iff]
          constructor
          · intro h; push Not at h; linarith
          · rintro rfl; simp
        rw [ae_eq_univ, hcompl, measure_singleton]
      have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (mem_Iio.mp hx1).le (mem_Ioi.mp hx2)
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn]
    rw [hsplit]
    have hIoi : (∫ t in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(((ξ : ℂ) * I) * (t : ℂ))) •
          S.augSemigroup t (S.projStable (g, 0)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hmul_eq]; simp [FiveModeData.splitKernel, mem_Ioi.mp ht]
    have hIio : (∫ t in Iio (0 : ℝ), Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0)) =
        ∑ j ∈ unstableModes,
          (((ξ : ℂ) * I - (S.eig j : ℂ))⁻¹ * S.PsiAug j (g, 0)) • S.PhiAug j := by
      have hcongr : EqOn (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • S.splitKernel t (g, 0))
          (fun t : ℝ => -(∑ j ∈ unstableModes,
            Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) •
              ((Real.exp (S.eig j * t) : ℝ) : ℂ) • (S.PsiAug j (g, 0) • S.PhiAug j))) (Iio 0) := by
        intro t ht
        have hnt : ¬ (0 < t) := not_lt.mpr (mem_Iio.mp ht).le
        simp only [FiveModeData.splitKernel, hnt, mem_Iio.mp ht, ↓reduceIte, smul_neg, Finset.smul_sum]
      rw [setIntegral_congr_fun measurableSet_Iio hcongr, integral_neg,
        MeasureTheory.integral_finsetSum unstableModes fun j hj =>
          (integral_exp_neg_mul_Iio (S.heig_pos j hj) ξ (S.PsiAug j (g, 0) • S.PhiAug j)).1]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hval := (integral_exp_neg_mul_Iio (S.heig_pos j hj) ξ (S.PsiAug j (g, 0) • S.PhiAug j)).2
      exact (congrArg Neg.neg hval).trans (by rw [neg_neg, smul_smul])
    rw [hIoi, hIio, add_comm, ← hEqB]
  -- (B) `IsInvFourierCont` for `S.fieldKernelA t g = πR (S.splitKernel t (g, 0))`
  let πR : AugSpace a →L[ℂ] H2Space a :=
    ContinuousLinearMap.fst ℂ (H2Space a) ℂ +
      (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).smulRight (refColAt ν β a)
  have hπR_F : (fun t : ℝ => πR (S.splitKernel t (g, 0))) = fun t : ℝ => S.fieldKernelA t g := rfl
  have hA_ifc : Actual.IsInvFourierCont (fun ξ : ℝ => πR (S.resB ((ξ : ℂ) * I) (g, 0)))
      (fun t : ℝ => S.fieldKernelA t g) := by
    rw [← hπR_F]
    exact Actual.isInvFourierCont_comp_clm πR ⟨hF_int, hF_cont, hF_zero, hF_ft⟩
  have hπR_eq : ∀ ξ : ℝ, πR (S.resB ((ξ : ℂ) * I) (g, 0)) =
      D.res ((ξ : ℂ) * I) (S.projComp g) + ((ξ : ℂ) * I + (a : ℂ))⁻¹ • S.projCentral g := by
    intro ξ
    have hza : (ξ : ℂ) * I ≠ -(a : ℂ) := by
      intro h0
      have := congrArg Complex.re h0
      simp at this; linarith only [this, ha0]
    exact (ThermoBlowup.Dyn.VIIB.projR_resB_eq_artResCLM S (himagL ξ) (himagB ξ) hza g)
  refine ⟨⟨hF_int, hF_cont, hF_zero, hF_ft⟩, ?_⟩
  simpa only [hπR_eq] using hA_ifc

set_option maxHeartbeats 1200000 in
/-- **Literal discharge of `DynVIIB1.Need.frozenallv4_kernel`** for `canonPF_of_framePin_ne_zero`
(on the window `1 < ν⁻¹ < 1 + ε_kern` from `SpecChain10.frozenallv4_kernel_family`). -/
theorem canonPF_frozenallv4_kernel :
    ∃ (ε_kern : ℝ) (_ : 0 < ε_kern) (hε_le : ε_kern ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_kern)
        {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        ThermoBlowup.Dyn.VIIB.Need.frozenallv4_kernel
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) := by
  obtain ⟨ε_kern, hε_pos, hε_le, hkern_all⟩ := canonPF'_frozenall_kernel
  refine ⟨ε_kern, hε_pos, hε_le, fun {ν} hL1 hL2 {wPin} hwPin {β₁} hβ₁ hpin => ?_⟩
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  let PF := canonPF_of_framePin_ne_zero hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨K_pt, D_pt, K_q, βk, _, hKq, _, hkern⟩ :=
    hkern_all hL1 hL2 (c := 1 / 256) (by norm_num) (by norm_num) hwPin
  obtain ⟨_, _, N5, β5, _, _, _, hfive⟩ := canonPF_frozenallv4_five hL1 hL2c hwPin hβ₁ hpin
  have hspec := ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved PF
  obtain ⟨βlap, _, hlap⟩ := ThermoBlowup.Dyn.VIIB.uc8_laplace_of PF hspec
  obtain ⟨βaug, _, haug⟩ := ThermoBlowup.Dyn.VIIA.fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2c
  obtain ⟨βA1, hβA1⟩ := refA_eventually_ge hν1 hν2.le 1
  set N : PosPoly := (PosPoly.oneAddPow (K_q 0) (hKq 0) D_pt).add N5
  set βstar : ℝ := max (max (max β₁ βk) (max β5 βlap)) (max βaug βA1)
  refine ⟨N, βstar,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs g => ?_⟩
  have hβk' : βk ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβs)
  have hβ5' : β5 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβlap' : βlap ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβaug' : βaug ≤ β := le_trans (le_max_left _ _) ((le_max_right _ _).trans hβs)
  have hβA1' : βA1 ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβs)
  have hβc : canonBetaMin ν ≤ β := hβ₁.trans hβ
  let a := refA ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha1 : 1 ≤ a := hβA1 β hβA1'
  have ha0 : 0 < a := D.ha
  obtain ⟨K_Q, hKQ_int, hKQ_ft, _, hKQ_mom⟩ := hkern β hβc hβk'
  obtain ⟨_, _, _, hA_pos, _, _, _, _, _, _, _, hR4, _⟩ := hfive β hβ hβ5'
  obtain ⟨_, _, _, _, _, himagB, _, _, _⟩ := haug β hβ hβaug'
  have hLap_β := hlap β hβ hβlap'
  -- Imaginary axis is in `nonEig D.linOp` since all 5 eigenvalues in `Re z ≥ -a/32` are nonzero
  have himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp := by
    intro ξ u hu
    by_contra hu0
    have hre : -(a / 32) ≤ ((ξ : ℂ) * I).re := by simp; linarith only [ha0]
    obtain ⟨i, hi⟩ := S.hspec_only u ((ξ : ℂ) * I) hu0 hu hre
    have h0 : S.eig i = 0 := by
      have := congrArg Complex.re hi; simpa using this.symm
    cases i with
    | weak => linarith only [S.heig_weak_neg, h0]
    | amp => linarith only [hA_pos, h0]
    | frame1 => linarith only [S.heig_pos .frame1 (by simp [unstableModes]), h0]
    | frame2 => linarith only [S.heig_pos .frame2 (by simp [unstableModes]), h0]
    | fast => linarith only [S.heig_pos .fast (by simp [unstableModes]), h0]
  have hA_ifc := (splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL g).2
  -- Compare with `K_art(t) := K_Q(t) g + 1_{t > 0} e^{-a t} S.projCentral g`
  let K_art : ℝ → H2Space a := fun t =>
    K_Q t g + if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • S.projCentral g else 0
  have hKQ_g_int : Integrable (fun t : ℝ => K_Q t g) volume :=
    (ContinuousLinearMap.apply ℂ (H2Space a) g).integrable_comp hKQ_int
  have hcen_ifc := Actual.isInvFourierCont_causalExp ha0 (S.projCentral g)
  have hKart_int : Integrable K_art volume := hKQ_g_int.add hcen_ifc.1
  have hKart_ft : ∀ ξ : ℝ,
      (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_art t) =
        D.res ((ξ : ℂ) * I) (S.projComp g) + ((ξ : ℂ) * I + (a : ℂ))⁻¹ • S.projCentral g := by
    intro ξ
    have h1 : Integrable (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_Q t g) volume :=
      hKQ_g_int.norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          hKQ_g_int.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp]; simp)
    have h2 : Integrable (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) •
        (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • S.projCentral g else 0)) volume :=
      hcen_ifc.1.norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          hcen_ifc.1.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp]; simp)
    have hadd : (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_art t) =
        fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_Q t g +
          Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) •
            (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • S.projCentral g else 0) :=
      funext fun t => smul_add _ _ _
    have hcen_ft : (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) •
        (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • S.projCentral g else 0)) =
        ((ξ : ℂ) * I + (a : ℂ))⁻¹ • S.projCentral g := hcen_ifc.2.2.2 ξ
    rw [hadd, integral_add h1 h2, hcen_ft]
    congr 1
    have hcomm : (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_Q t g) =
        (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_Q t) g := by
      have hKQ_w : Integrable (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * I)) • K_Q t) volume :=
        hKQ_int.norm.mono'
          (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
            hKQ_int.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp]; simp)
      exact (ContinuousLinearMap.apply ℂ (H2Space a) g).integral_comp_comm hKQ_w
    rw [hcomm, hKQ_ft ξ]
    have hRQ_eq : SpecChain.reducedRes D.res S.centralRad ((ξ : ℂ) * I) =
        D.res ((ξ : ℂ) * I) * S.projComp :=
      SpecChain.reducedRes_eq_mul_Q D.hres S.hcentralRad_pos S.hcentralCirc
        (D.hres_diff.continuousOn.mono S.hcentralCirc) (himagL ξ)
    change (SpecChain.reducedRes D.res S.centralRad ((ξ : ℂ) * I)) g = _
    rw [hRQ_eq]; rfl
  have hae : (fun t : ℝ => S.fieldKernelA t g) =ᵐ[volume] K_art :=
    KernelIdent.fourier_eq_ae hA_ifc.1 hKart_int fun ξ => (hA_ifc.2.2.2 ξ).trans (hKart_ft ξ).symm
  -- Bound `∫_{Ioi 0} ‖S.fieldKernelA t g‖` via `K_art`
  refine ⟨hA_ifc.1.norm.integrableOn, ?_⟩
  have hnorm_ae : (fun t : ℝ => ‖S.fieldKernelA t g‖) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => ‖K_art t‖) :=
    (ae_restrict_of_ae hae).mono fun _ ht => congrArg norm ht
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hnorm_ae)]
  have hmom0 := hKQ_mom 0
  have hKQ_norm_int : Integrable (fun t : ℝ => ‖K_Q t‖) volume := hKQ_int.norm
  have hKQ_norm_le : ∫ t : ℝ, ‖K_Q t‖ ≤ K_q 0 * (a + 1) ^ D_pt := by
    have h1 : (∫ t : ℝ, ‖K_Q t‖) ≤
        ∫ t : ℝ, |t| ^ (0 : ℕ) * Real.exp ((1 / 256 : ℝ) * a * |t|) * ‖K_Q t‖ := by
      refine integral_mono hKQ_norm_int hmom0.1 fun t => ?_
      simp only [pow_zero, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (by positivity))
    refine h1.trans (hmom0.2.trans_eq ?_)
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    rfl
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi (0 : ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (show -a < 0 by linarith only [ha0]) 0
    refine h.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
  have hexp_val : (∫ t in Ioi (0 : ℝ), Real.exp (-(a * t))) = a⁻¹ := by
    have h := integral_exp_mul_Ioi (show -a < 0 by linarith only [ha0]) 0
    simp only [mul_zero, Real.exp_zero, neg_div, one_div] at h
    rw [show (fun t : ℝ => Real.exp (-(a * t))) = fun t : ℝ => Real.exp ((-a) * t) by
      funext t; ring_nf, h, neg_inv, neg_neg]
  have hPc_le : ‖S.projCentral‖ ≤ N5.eval a := by
    have h1 : ‖S.projCentral‖ ≤ ‖rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)‖ +
        ‖rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)‖ := by
      unfold FiveModeData.projCentral
      rw [S.hcentral_split]; exact norm_add_le _ _
    linarith only [h1, hR4, norm_nonneg (rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)),
      norm_nonneg (rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖K_art t‖ ≤ ‖K_Q t‖ * ‖g‖ + Real.exp (-(a * t)) * (‖S.projCentral‖ * ‖g‖) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    simp only [K_art, ht0, ↓reduceIte]
    calc ‖K_Q t g + ((Real.exp (-(a * t)) : ℝ) : ℂ) • S.projCentral g‖
        ≤ ‖K_Q t g‖ + ‖((Real.exp (-(a * t)) : ℝ) : ℂ) • S.projCentral g‖ := norm_add_le _ _
      _ ≤ ‖K_Q t‖ * ‖g‖ + Real.exp (-(a * t)) * (‖S.projCentral‖ * ‖g‖) := by
          refine add_le_add ((K_Q t).le_opNorm g) ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (S.projCentral.le_opNorm g) (Real.exp_pos _).le
  have hle1 : (∫ t in Ioi (0 : ℝ), ‖K_art t‖) ≤
      (∫ t in Ioi (0 : ℝ), (‖K_Q t‖ * ‖g‖ + Real.exp (-(a * t)) * (‖S.projCentral‖ * ‖g‖))) :=
    setIntegral_mono_on hKart_int.norm.integrableOn
      ((hKQ_norm_int.mul_const ‖g‖).integrableOn.add (hexp_int.mul_const _))
      measurableSet_Ioi hpt
  rw [integral_add (hKQ_norm_int.mul_const ‖g‖).integrableOn (hexp_int.mul_const _),
    integral_mul_const, integral_mul_const, hexp_val] at hle1
  have hIoi_le : (∫ t in Ioi (0 : ℝ), ‖K_Q t‖) ≤ ∫ t : ℝ, ‖K_Q t‖ :=
    setIntegral_le_integral hKQ_norm_int (Eventually.of_forall fun _ => norm_nonneg _)
  have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hN_eval : N.eval a = K_q 0 * (1 + a) ^ D_pt + N5.eval a := by
    simp only [N, PosPoly.eval_add, PosPoly.eval_oneAddPow]
  rw [hN_eval, add_comm 1 a]
  calc (∫ t in Ioi (0 : ℝ), ‖K_art t‖)
      ≤ (∫ t in Ioi (0 : ℝ), ‖K_Q t‖) * ‖g‖ + a⁻¹ * (‖S.projCentral‖ * ‖g‖) := hle1
    _ ≤ (K_q 0 * (a + 1) ^ D_pt) * ‖g‖ + 1 * (N5.eval a * ‖g‖) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (hIoi_le.trans hKQ_norm_le) (norm_nonneg g)) ?_
        exact mul_le_mul ha_inv (mul_le_mul_of_nonneg_right hPc_le (norm_nonneg g))
          (by positivity) zero_le_one
    _ = (K_q 0 * (a + 1) ^ D_pt + N5.eval a) * ‖g‖ := by ring

end FrozenAllKernelNeed

/-! ### Section 4: Boxcar Split-Mollification & `y0Norm` Lower Semicontinuity -/

section BoxcarAndLSC

/-- Right-shifted boxcar average `δ⁻¹ ∫_x^{x+δ} f(t) dt`. -/
noncomputable def boxAvgRight (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  δ⁻¹ * ∫ t in x..(x + δ), f t

/-- Left-shifted boxcar average `δ⁻¹ ∫_{x-δ}^x f(t) dt`. -/
noncomputable def boxAvgLeft (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  δ⁻¹ * ∫ t in (x - δ)..x, f t

lemma continuous_boxAvgRight {δ : ℝ} {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (boxAvgRight δ f) := by
  have hprim : Continuous (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0
  have heq : boxAvgRight δ f = fun x =>
      δ⁻¹ * ((∫ t in (0 : ℝ)..(x + δ), f t) - ∫ t in (0 : ℝ)..x, f t) := by
    funext x; unfold boxAvgRight; congr 1
    rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  rw [heq]
  exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub hprim)

lemma continuous_boxAvgLeft {δ : ℝ} {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (boxAvgLeft δ f) := by
  have hprim : Continuous (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0
  have heq : boxAvgLeft δ f = fun x =>
      δ⁻¹ * ((∫ t in (0 : ℝ)..x, f t) - ∫ t in (0 : ℝ)..(x - δ), f t) := by
    funext x; unfold boxAvgLeft; congr 1
    rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  rw [heq]
  exact continuous_const.mul (hprim.sub (hprim.comp (continuous_id.sub continuous_const)))

lemma abs_boxAvgRight_le {δ B : ℝ} {f : ℝ → ℝ} {x : ℝ} (hδ : 0 < δ)
    (hB : ∀ t ∈ Icc x (x + δ), |f t| ≤ B) :
    |boxAvgRight δ f x| ≤ B := by
  unfold boxAvgRight
  rw [abs_mul, abs_inv, abs_of_pos hδ]
  have hle : ‖∫ t in x..(x + δ), f t‖ ≤ B * |(x + δ) - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le (by linarith only [hδ])] at ht
      exact hB t ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, show (x + δ) - x = δ by ring, abs_of_pos hδ] at hle
  calc δ⁻¹ * |∫ t in x..(x + δ), f t| ≤ δ⁻¹ * (B * δ) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
    _ = B := by field_simp [hδ.ne']

lemma abs_boxAvgLeft_le {δ B : ℝ} {f : ℝ → ℝ} {x : ℝ} (hδ : 0 < δ)
    (hB : ∀ t ∈ Icc (x - δ) x, |f t| ≤ B) :
    |boxAvgLeft δ f x| ≤ B := by
  unfold boxAvgLeft
  rw [abs_mul, abs_inv, abs_of_pos hδ]
  have hle : ‖∫ t in (x - δ)..x, f t‖ ≤ B * |x - (x - δ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le (by linarith only [hδ])] at ht
      exact hB t ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, show x - (x - δ) = δ by ring, abs_of_pos hδ] at hle
  calc δ⁻¹ * |∫ t in (x - δ)..x, f t| ≤ δ⁻¹ * (B * δ) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
    _ = B := by field_simp [hδ.ne']

lemma boxAvgRight_eq_zero_of {δ : ℝ} {f : ℝ → ℝ} {x : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ∈ Icc x (x + δ), f t = 0) :
    boxAvgRight δ f x = 0 := by
  have h := abs_boxAvgRight_le (f := f) hδ (B := 0) (fun t ht => by rw [h0 t ht, abs_zero])
  exact abs_nonpos_iff.mp h

lemma boxAvgLeft_eq_zero_of {δ : ℝ} {f : ℝ → ℝ} {x : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ∈ Icc (x - δ) x, f t = 0) :
    boxAvgLeft δ f x = 0 := by
  have h := abs_boxAvgLeft_le (f := f) hδ (B := 0) (fun t ht => by rw [h0 t ht, abs_zero])
  exact abs_nonpos_iff.mp h

/-- Elementary Jensen inequality for an interval average:
`(δ⁻¹ ∫_0^δ g(u) du)² ≤ δ⁻¹ ∫_0^δ g(u)² du`. -/
private lemma sq_box_avg_le {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg1 : IntegrableOn g (Icc 0 δ) volume)
    (hg2 : IntegrableOn (fun u => g u ^ 2) (Icc 0 δ) volume) :
    (δ⁻¹ * ∫ u in Icc 0 δ, g u) ^ 2 ≤ δ⁻¹ * ∫ u in Icc 0 δ, g u ^ 2 := by
  set c : ℝ := δ⁻¹ * ∫ u in Icc 0 δ, g u
  have hμ : (volume (Icc (0 : ℝ) δ)).toReal = δ := by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hδ.le]
  have hfin : volume (Icc (0 : ℝ) δ) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have h0 : 0 ≤ ∫ u in Icc (0 : ℝ) δ, (g u - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hexp : (fun u => (g u - c) ^ 2) = fun u => (g u ^ 2 - 2 * c * g u) + c ^ 2 :=
    funext fun u => by ring
  have hmul : IntegrableOn (fun u => 2 * c * g u) (Icc 0 δ) volume := hg1.const_mul (2 * c)
  have hsub : IntegrableOn (fun u => g u ^ 2 - 2 * c * g u) (Icc 0 δ) volume := hg2.sub hmul
  rw [hexp, integral_add hsub (integrableOn_const hfin),
    integral_sub hg2 hmul, integral_const_mul,
    setIntegral_const, Measure.real_def, hμ, smul_eq_mul] at h0
  have hc_int : ∫ u in Icc (0 : ℝ) δ, g u = δ * c := by
    dsimp only [c]; field_simp [hδ.ne']
  rw [hc_int] at h0
  have h1 : δ * c ^ 2 ≤ ∫ u in Icc (0 : ℝ) δ, g u ^ 2 := by linarith only [h0]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
  have h3 : δ⁻¹ * (δ * c ^ 2) = c ^ 2 := by field_simp [hδ.ne']
  linarith only [h2, h3]

private lemma memLp_integrableOn_Icc {A B : ℝ} {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    IntegrableOn f (Icc A B) volume := by
  have : IsFiniteMeasure (volume.restrict (Icc A B)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact (hf2.mono_measure Measure.restrict_le_self).integrable one_le_two

/-- `L²(ℝ)` contraction of `boxAvgRight` for any compactly supported `f ∈ L²(ℝ)`:
`∫ (boxAvgRight δ f x)² dx ≤ ∫ f(x)² dx`. -/
private lemma boxAvgRight_L2_contraction {δ A B : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf2 : MemLp f 2 volume) (hsupp : ∀ x, x ∉ Icc A B → f x = 0) :
    Integrable (fun x : ℝ => (boxAvgRight δ f x) ^ 2) volume ∧
    (∫ x : ℝ, (boxAvgRight δ f x) ^ 2) ≤ ∫ x : ℝ, f x ^ 2 := by
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn f (Icc A B) volume := memLp_integrableOn_Icc hf2
    have hind : (Icc A B).indicator f = f := by
      funext x; by_cases hx : x ∈ Icc A B <;> simp [hx, hsupp]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]
    exact h1
  have hf_sq_int : Integrable (fun x => f x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hf2.integrable_sq
  -- Product integrability of `(x, u) ↦ f (x + u)^2` on `ℝ × Icc 0 δ`
  have hprod : Integrable (fun p : ℝ × ℝ => f (p.1 + p.2) ^ 2)
      (volume.prod (volume.restrict (Icc 0 δ))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.1 + p.2) ^ 2)
        (volume.prod (volume.restrict (Icc 0 δ))) := by
      have hfst : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1)
          (volume.prod (volume.restrict (Icc 0 δ))) :=
        hf2.aestronglyMeasurable.comp_fst
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.1 + p.2))
          (volume.prod (volume.restrict (Icc 0 δ))) :=
        hfst.comp_measurePreserving
          (MeasureTheory.measurePreserving_add_prod volume (volume.restrict (Icc (0 : ℝ) δ)))
      exact h1.pow 2
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun u => hf_sq_int.comp_add_right u, ?_⟩
    have hconst : (fun u : ℝ => ∫ x : ℝ, ‖f (x + u) ^ 2‖) = fun _ => ∫ x : ℝ, f x ^ 2 := by
      funext u
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact MeasureTheory.integral_add_right_eq_self (fun x => f x ^ 2) u
    rw [hconst]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hFub_int : Integrable (fun x : ℝ => δ⁻¹ * ∫ u in Icc 0 δ, f (x + u) ^ 2) volume :=
    hprod.integral_prod_left.const_mul δ⁻¹
  have hpt_le : ∀ x : ℝ, (boxAvgRight δ f x) ^ 2 ≤ δ⁻¹ * ∫ u in Icc 0 δ, f (x + u) ^ 2 := by
    intro x
    have hshift : boxAvgRight δ f x = δ⁻¹ * ∫ u in Icc 0 δ, f (x + u) := by
      unfold boxAvgRight; congr 1
      rw [intervalIntegral.integral_of_le (by linarith only [hδ]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      rw [← MeasureTheory.integral_add_left_eq_self (fun u => (Icc x (x + δ)).indicator f u) x]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Icc (0 : ℝ) δ
      · have hxu : x + u ∈ Icc x (x + δ) := ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hxu]
      · have hxu : x + u ∉ Icc x (x + δ) := fun h => hu ⟨by linarith only [h.1], by linarith only [h.2]⟩
        simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hxu]
    rw [hshift]
    exact sq_box_avg_le hδ (hf_int.comp_add_left x).integrableOn
      (hf_sq_int.comp_add_left x).integrableOn
  have hsq_int : Integrable (fun x : ℝ => (boxAvgRight δ f x) ^ 2) volume :=
    hFub_int.mono' ((continuous_boxAvgRight hf_int).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le x)
  refine ⟨hsq_int, ?_⟩
  calc (∫ x : ℝ, (boxAvgRight δ f x) ^ 2)
      ≤ ∫ x : ℝ, δ⁻¹ * ∫ u in Icc 0 δ, f (x + u) ^ 2 := integral_mono hsq_int hFub_int hpt_le
    _ = δ⁻¹ * ∫ x : ℝ, ∫ u in Icc 0 δ, f (x + u) ^ 2 := integral_const_mul _ _
    _ = δ⁻¹ * ∫ u in Icc 0 δ, ∫ x : ℝ, f (x + u) ^ 2 := by
        rw [MeasureTheory.integral_integral_swap hprod]
    _ = δ⁻¹ * ∫ _ in Icc 0 δ, (∫ x : ℝ, f x ^ 2) := by
        congr 1; refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        exact MeasureTheory.integral_add_right_eq_self (fun x => f x ^ 2) u
    _ = ∫ x : ℝ, f x ^ 2 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
        field_simp [hδ.ne']

set_option maxHeartbeats 2000000 in
/-- `L²(ℝ)` approximation by `boxAvgRight` for any compactly supported `f ∈ L²(ℝ)`:
for every `ε > 0`, there is `δ₀ ∈ (0, 1/2]` such that `∫ (boxAvgRight δ f x - f x)² ≤ ε²` for all
`0 < δ ≤ δ₀`. -/
private lemma boxAvgRight_L2_approx {A B ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf2 : MemLp f 2 volume) (hsupp : ∀ x, x ∉ Icc A B → f x = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Integrable (fun x : ℝ => (boxAvgRight δ f x - f x) ^ 2) volume ∧
      (∫ x : ℝ, (boxAvgRight δ f x - f x) ^ 2) ≤ ε ^ 2 := by
  -- Approximate `f` in `L²(ℝ)` by a continuous compactly supported function `h`
  obtain ⟨h, hh_cs, hh_dist, hh_cont, hh2⟩ :=
    hf2.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ε := ENNReal.ofReal (ε / 6)) (by simp [show (0 : ℝ) < ε / 6 by positivity])
  obtain ⟨Rh, hRh_pos, hRh_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport h ⊆ Icc (-R) R := by
    obtain ⟨R, hR⟩ := hh_cs.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right R 1), fun x hx => ?_⟩
    have h1 := mem_closedBall_zero_iff.mp (hR hx)
    rw [Real.norm_eq_abs, abs_le] at h1
    exact ⟨by linarith only [h1.1, le_max_left R 1], by linarith only [h1.2, le_max_left R 1]⟩
  set Msupp : ℝ := max (max |A| |B|) Rh + 1
  have hMsupp_pos : 0 < Msupp := by
    have : 0 ≤ max (max |A| |B|) Rh := le_trans hRh_pos.le (le_max_right _ _)
    linarith only [this]
  have hfg_supp : ∀ x, x ∉ Icc (-Msupp) Msupp → (f - h) x = 0 := by
    intro x hx
    have hf0 : f x = 0 := hsupp x fun hAB => hx ⟨by
      have h1 : -|A| ≤ A := neg_abs_le A
      have h2 : |A| ≤ max (max |A| |B|) Rh := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith only [hAB.1, h1, h2], by
      have h1 : B ≤ |B| := le_abs_self B
      have h2 : |B| ≤ max (max |A| |B|) Rh := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [hAB.2, h1, h2]⟩
    have hh0 : h x = 0 := by
      by_contra hne
      have hmem := hRh_sub (subset_tsupport h hne)
      have h2 : Rh ≤ max (max |A| |B|) Rh := le_max_right _ _
      exact hx ⟨by linarith only [hmem.1, h2], by linarith only [hmem.2, h2]⟩
    simp [hf0, hh0]
  have hfh_int_sq : (∫ x : ℝ, (f - h) x ^ 2) ≤ (ε / 6) ^ 2 := by
    have h1 : (∫ x : ℝ, ‖(f - h) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ε / 6 := by
      have hlp := (hf2.sub hh2).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      rw [hlp] at hh_dist
      have hfin : ∫ x : ℝ, ‖(f - h) x‖ ^ (2 : ℝ) ≥ 0 := integral_nonneg fun _ => by positivity
      have heq : ENNReal.ofReal ((∫ x : ℝ, ‖(f - h) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
          ENNReal.ofReal (ε / 6) := by
        simpa [ENNReal.ofReal_rpow_of_nonneg hfin] using hh_dist
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp heq
    have h2 : (∫ x : ℝ, (f - h) x ^ 2) = ∫ x : ℝ, ‖(f - h) x‖ ^ (2 : ℝ) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [h2]
    have hnn : 0 ≤ ∫ x : ℝ, ‖(f - h) x‖ ^ (2 : ℝ) := integral_nonneg fun _ => by positivity
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h1 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn] at hsq
    have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hsq
    exact hsq
  -- Uniform continuity of `h`
  have huc : UniformContinuous h := hh_cs.uniformContinuous_of_continuous hh_cont
  set η : ℝ := ε / (6 * Real.sqrt (2 * (Rh + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨δu, hδu, huc_bd⟩ := Metric.uniformContinuous_iff.mp huc η hη
  refine ⟨min (δu / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun δ hδ hδle => ?_⟩
  have hδ_lt : δ < δu := lt_of_le_of_lt (hδle.trans (min_le_left _ _)) (by linarith only [hδu])
  have hδ_half : δ ≤ 1 / 2 := hδle.trans (min_le_right _ _)
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn f (Icc A B) volume := memLp_integrableOn_Icc hf2
    have hind : (Icc A B).indicator f = f := by funext x; by_cases hx : x ∈ Icc A B <;> simp [hx, hsupp]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]; exact h1
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cs
  have hlin : ∀ x : ℝ, boxAvgRight δ f x - f x =
      boxAvgRight δ (f - h) x + (boxAvgRight δ h x - h x) - (f x - h x) := fun x => by
    unfold boxAvgRight
    have hsub : ∫ t in x..(x + δ), (f - h) t =
        (∫ t in x..(x + δ), f t) - ∫ t in x..(x + δ), h t :=
      intervalIntegral.integral_sub hf_int.intervalIntegrable hh_int.intervalIntegrable
    rw [hsub]; ring
  have hcon := boxAvgRight_L2_contraction hδ (hf2.sub hh2) hfg_supp
  -- Pointwise bound on `|boxAvgRight δ h x - h x|`
  have hbar_h_bd : ∀ x : ℝ, |boxAvgRight δ h x - h x| ≤
      if x ∈ Icc (-(Rh + 1)) (Rh + 1) then η else 0 := by
    intro x
    by_cases hx : x ∈ Icc (-(Rh + 1)) (Rh + 1)
    · simp only [hx, ↓reduceIte]
      have hrew : boxAvgRight δ h x - h x = boxAvgRight δ (fun t => h t - h x) x := by
        unfold boxAvgRight
        rw [intervalIntegral.integral_sub hh_int.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, show x + δ - x = δ by ring]
        field_simp [hδ.ne']
      rw [hrew]
      refine abs_boxAvgRight_le hδ fun t ht => ?_
      have hd : dist t x < δu := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith only [ht.1])]
        linarith only [ht.2, hδ_lt]
      exact (show |h t - h x| < η by simpa [Real.dist_eq] using huc_bd hd).le
    · simp only [hx, ↓reduceIte]
      have hx0 : h x = 0 := by
        by_contra hne; have hm := hRh_sub (subset_tsupport h hne)
        exact hx ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
      have hb0 : boxAvgRight δ h x = 0 := boxAvgRight_eq_zero_of hδ fun t ht => by
        by_contra hne; have hm := hRh_sub (subset_tsupport h hne)
        exact hx ⟨by linarith only [hm.1, ht.2, hδ_half], by linarith only [hm.2, ht.1]⟩
      rw [hb0, hx0, sub_zero, abs_zero]
  have hbar_h_sq_int : Integrable (fun x : ℝ => (boxAvgRight δ h x - h x) ^ 2) volume := by
    have hdom : Integrable ((Icc (-(Rh + 1)) (Rh + 1)).indicator fun _ => η ^ 2) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    refine hdom.mono' (((continuous_boxAvgRight hh_int).sub hh_cont).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ Icc (-(Rh + 1)) (Rh + 1)
    · rw [Set.indicator_of_mem hx, ← sq_abs]
      have h1 := hbar_h_bd x; simp only [hx, ↓reduceIte] at h1
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [Set.indicator_of_notMem hx]
      have h1 := hbar_h_bd x; simp only [hx, ↓reduceIte] at h1
      rw [abs_nonpos_iff.mp h1]; simp
  have hbar_h_sq_le : (∫ x : ℝ, (boxAvgRight δ h x - h x) ^ 2) ≤ (ε / 6) ^ 2 := by
    have hdom : Integrable ((Icc (-(Rh + 1)) (Rh + 1)).indicator fun _ => η ^ 2) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    calc (∫ x : ℝ, (boxAvgRight δ h x - h x) ^ 2)
        ≤ ∫ x : ℝ, (Icc (-(Rh + 1)) (Rh + 1)).indicator (fun _ => η ^ 2) x := by
          refine integral_mono hbar_h_sq_int hdom fun x => ?_
          by_cases hx : x ∈ Icc (-(Rh + 1)) (Rh + 1)
          · rw [Set.indicator_of_mem hx, ← sq_abs]
            have h1 := hbar_h_bd x; simp only [hx, ↓reduceIte] at h1
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          · rw [Set.indicator_of_notMem hx]
            have h1 := hbar_h_bd x; simp only [hx, ↓reduceIte] at h1
            rw [abs_nonpos_iff.mp h1]; simp
      _ = (2 * (Rh + 1)) * η ^ 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
            Real.volume_Icc, show Rh + 1 - -(Rh + 1) = 2 * (Rh + 1) by ring,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      _ = (ε / 6) ^ 2 := by
          dsimp only [η]
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [(by positivity : (2 * (Rh + 1) : ℝ) ≠ 0)]
  have hfh_sq_int : Integrable (fun x : ℝ => (f - h) x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hf2.sub hh2).integrable_sq
  have h3sq : ∀ a b c : ℝ, (a + b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  have h12_int : Integrable (fun x : ℝ => (boxAvgRight δ (f - h) x) ^ 2 + (boxAvgRight δ h x - h x) ^ 2) volume :=
    (hcon.1.add hbar_h_sq_int).congr (Eventually.of_forall fun _ => rfl)
  have h123_int : Integrable (fun x : ℝ =>
      (boxAvgRight δ (f - h) x) ^ 2 + (boxAvgRight δ h x - h x) ^ 2 + (f - h) x ^ 2) volume :=
    (h12_int.add hfh_sq_int).congr (Eventually.of_forall fun _ => rfl)
  have h3_int : Integrable (fun x : ℝ =>
      3 * ((boxAvgRight δ (f - h) x) ^ 2 + (boxAvgRight δ h x - h x) ^ 2 + (f - h) x ^ 2)) volume :=
    h123_int.const_mul 3
  have htot_int : Integrable (fun x : ℝ => (boxAvgRight δ f x - f x) ^ 2) volume := by
    refine h3_int.mono'
      ((((continuous_boxAvgRight hf_int).aestronglyMeasurable).sub hf2.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hlin x]
    exact h3sq _ _ _
  refine ⟨htot_int, ?_⟩
  calc (∫ x : ℝ, (boxAvgRight δ f x - f x) ^ 2)
      ≤ ∫ x : ℝ, 3 * ((boxAvgRight δ (f - h) x) ^ 2 + (boxAvgRight δ h x - h x) ^ 2 + (f - h) x ^ 2) :=
        integral_mono htot_int h3_int fun x => by
          rw [hlin x]; exact h3sq _ _ _
    _ = 3 * ((∫ x : ℝ, (boxAvgRight δ (f - h) x) ^ 2) +
          (∫ x : ℝ, (boxAvgRight δ h x - h x) ^ 2) + (∫ x : ℝ, (f - h) x ^ 2)) := by
        rw [integral_const_mul, integral_add h12_int hfh_sq_int,
          integral_add hcon.1 hbar_h_sq_int]
    _ ≤ 3 * ((ε / 6) ^ 2 + (ε / 6) ^ 2 + (ε / 6) ^ 2) := by
        have h1 : (∫ x : ℝ, (boxAvgRight δ (f - h) x) ^ 2) ≤ (ε / 6) ^ 2 :=
          hcon.2.trans hfh_int_sq
        linarith only [h1, hbar_h_sq_le, hfh_int_sq]
    _ ≤ ε ^ 2 := by nlinarith only [sq_nonneg ε]

/-- `L²(ℝ)` approximation by `boxAvgLeft` via reflection `x ↦ -x` applied to `boxAvgRight_L2_approx`. -/
private lemma boxAvgLeft_L2_approx {A B ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf2 : MemLp f 2 volume) (hsupp : ∀ x, x ∉ Icc A B → f x = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Integrable (fun x : ℝ => (boxAvgLeft δ f x - f x) ^ 2) volume ∧
      (∫ x : ℝ, (boxAvgLeft δ f x - f x) ^ 2) ≤ ε ^ 2 := by
  let g : ℝ → ℝ := fun x => f (-x)
  have hg2 : MemLp g 2 volume :=
    hf2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hg_supp : ∀ x, x ∉ Icc (-B) (-A) → g x = 0 := fun x hx =>
    hsupp (-x) fun h => hx ⟨by linarith only [h.2], by linarith only [h.1]⟩
  obtain ⟨δ₀, hδ₀, hδ_half, happrox⟩ := boxAvgRight_L2_approx hε hg2 hg_supp
  refine ⟨δ₀, hδ₀, hδ_half, fun δ hδ hδle => ?_⟩
  obtain ⟨hint_g, hle_g⟩ := happrox δ hδ hδle
  have hrel : ∀ x : ℝ, boxAvgLeft δ f x = boxAvgRight δ g (-x) := fun x => by
    unfold boxAvgLeft boxAvgRight g
    congr 1
    have h1 := intervalIntegral.integral_comp_neg (f := f) (a := -x) (b := -x + δ)
    simp only [neg_neg, neg_add_rev] at h1
    rw [h1, show -δ + x = x - δ by ring]
  have heq : (fun x : ℝ => (boxAvgLeft δ f x - f x) ^ 2) =
      fun x => (boxAvgRight δ g (-x) - g (-x)) ^ 2 :=
    funext fun x => by simp only [hrel, g, neg_neg]
  rw [heq]
  exact ⟨hint_g.comp_neg, by
    rw [MeasureTheory.integral_neg_eq_self (fun x => (boxAvgRight δ g x - g x) ^ 2) volume]
    exact hle_g⟩

set_option maxHeartbeats 1200000 in
/-- **Split-mollification approximation of any `IsPrepFinite` source**:
for any `(g, gu, gv)` with `g.1 =ᵐ gu`, `g.2 =ᵐ gv`, and `IsPrepFinite P J Kout gu gv`
(when `0 < a`, `1 ≤ P`, `0 ≤ J`, `0 < cutPoint Kout P ≤ 2`, and `5 ^ J ≤ P ^ H`),
there is a sequence `g_n : H2Space a` converging to `g` in `H2Space a` such that every `g_n`
satisfies `R10.PreparedLow P H J Kout ((2 + 2 ^ J) * prepFnNorm a P H J Kout gu gv) g_n`. -/
theorem prepared_approx_of_isPrepFinite {a P H J Kout : ℝ}
    (ha : 0 < a) (hP1 : 1 ≤ P) (hJ : 0 ≤ J)
    (hxc_pos : 0 < cutPoint Kout P) (hxc_le2 : cutPoint Kout P ≤ 2)
    (h5J : 5 ^ J ≤ P ^ H)
    {g : H2Space a} {gu gv : ℝ → ℝ}
    (hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)))
    (hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)))
    (hfin : IsPrepFinite P J Kout gu gv) :
    ∃ gseq : ℕ → H2Space a,
      Tendsto gseq atTop (𝓝 g) ∧
      ∀ n : ℕ, R10.PreparedLow P H J Kout ((2 + 2 ^ J) * prepFnNorm a P H J Kout gu gv) (gseq n) := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  set xc : ℝ := cutPoint Kout P
  set ng : ℝ := prepFnNorm a P H J Kout gu gv
  have hgu_meas : AEStronglyMeasurable gu (volume.restrict (Ioi 0)) := by
    have h1 : AEStronglyMeasurable (fun x => (gu x : ℂ)) (ouMeasure a) :=
      (Lp.aestronglyMeasurable g.1).congr hgu_ae
    have h2 : AEStronglyMeasurable (fun x => (gu x : ℂ)) (volume.restrict (Ioi 0)) :=
      h1.mono_ac (ouMeasure_ac a)
    exact Complex.continuous_re.comp_aestronglyMeasurable h2 |>.congr
      (Eventually.of_forall fun x => Complex.ofReal_re (gu x))
  have hgv_meas : AEStronglyMeasurable gv (volume.restrict (Ioi 0)) := by
    have h1 : AEStronglyMeasurable (fun x => (gv x : ℂ)) (ouMeasure a) :=
      (Lp.aestronglyMeasurable g.2).congr hgv_ae
    have h2 : AEStronglyMeasurable (fun x => (gv x : ℂ)) (volume.restrict (Ioi 0)) :=
      h1.mono_ac (ouMeasure_ac a)
    exact Complex.continuous_re.comp_aestronglyMeasurable h2 |>.congr
      (Eventually.of_forall fun x => Complex.ofReal_re (gv x))
  have hgu_sq_int : IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) volume := by
    have h1 := (Lp.memLp g.1).norm.integrable_sq
    have h2 : Integrable (fun x => ‖(gu x : ℂ)‖ ^ 2) (ouMeasure a) :=
      h1.congr (hgu_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
    refine h2.congr (ae_of_all _ fun x => ?_)
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    simp only [hgw, ENNReal.toReal_ofReal (gw_pos a x).le, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgv_sq_int : IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) volume := by
    have h1 := (Lp.memLp g.2).norm.integrable_sq
    have h2 : Integrable (fun x => ‖(gv x : ℂ)‖ ^ 2) (ouMeasure a) :=
      h1.congr (hgv_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
    refine h2.congr (ae_of_all _ fun x => ?_)
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    simp only [hgw, ENNReal.toReal_ofReal (gw_pos a x).le, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm1_sq : ‖g.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gu x ^ 2 * gw a x := by
    rw [norm_sq_eq_integral g.1, integral_ouMeasure a]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hgu_ae)] with x hx hxi
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
  have hnorm2_sq : ‖g.2‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gv x ^ 2 * gw a x := by
    rw [norm_sq_eq_integral g.2, integral_ouMeasure a]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hgv_ae)] with x hx hxi
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
  -- Extract component bounds from `ng = prepFnNorm a P H J Kout gu gv`
  have hsSup1_nn : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ by positivity
  have hsSup2_nn : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici xc) :=
    Real.sSup_nonneg fun _ ⟨x, hx, hEq⟩ => by
      rw [← hEq]
      have hx0 : 0 ≤ x := hxc_pos.le.trans hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith only [hx0]) _) (abs_nonneg _)
  have hng_nn : 0 ≤ ng := by
    unfold ng prepFnNorm prepNorm
    exact add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsSup1_nn)
      (mul_nonneg (Real.rpow_nonneg hP0.le _) hsSup2_nn)
  have hcomp_le_ng : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ ng := by
    intro x hx
    obtain ⟨M₁, hM₁⟩ := hfin.1
    have hbdd : BddAbove ((fun y => |gu y| + |gv y|) '' Icc 0 3) :=
      ⟨M₁, by rintro _ ⟨y, hy, rfl⟩; exact hM₁ y hy⟩
    have h1 : |gu x| + |gv x| ≤ sSup ((fun y => |gu y| + |gv y|) '' Icc 0 3) :=
      le_csSup hbdd ⟨x, hx, rfl⟩
    have h2 : sSup ((fun y => |gu y| + |gv y|) '' Icc 0 3) ≤ ng := by
      unfold ng prepFnNorm prepNorm
      have hterm1 : 0 ≤ √P * √(∫ y in Ioi 0, (gu y ^ 2 + gv y ^ 2) * gw a y) := by positivity
      have hterm3 : 0 ≤ P ^ H * sSup ((fun y => (1 + y) ^ (-J) * |gu y|) '' Ici xc) :=
        mul_nonneg (Real.rpow_nonneg hP0.le _) hsSup2_nn
      dsimp only [xc, cutPoint] at hterm3
      linarith only [hterm1, hterm3]
    exact h1.trans h2
  have htail_le_ng : ∀ x ≥ xc, |gu x| ≤ ng * P ^ (-H) * (1 + x) ^ J := by
    intro x hx
    obtain ⟨M₂, hM₂⟩ := hfin.2
    have hbdd : BddAbove ((fun y => (1 + y) ^ (-J) * |gu y|) '' Ici xc) :=
      ⟨M₂, by rintro _ ⟨y, hy, rfl⟩; exact hM₂ y hy⟩
    have h1 : (1 + x) ^ (-J) * |gu x| ≤ sSup ((fun y => (1 + y) ^ (-J) * |gu y|) '' Ici xc) :=
      le_csSup hbdd ⟨x, hx, rfl⟩
    have h2 : P ^ H * sSup ((fun y => (1 + y) ^ (-J) * |gu y|) '' Ici xc) ≤ ng := by
      unfold ng prepFnNorm prepNorm
      have hterm1 : 0 ≤ √P * √(∫ y in Ioi 0, (gu y ^ 2 + gv y ^ 2) * gw a y) := by positivity
      dsimp only [xc, cutPoint]
      linarith only [hterm1, hsSup1_nn]
    have h3 : P ^ H * ((1 + x) ^ (-J) * |gu x|) ≤ ng :=
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hP0.le _)).trans h2
    have h1x : 0 < 1 + x := by linarith only [hxc_pos, hx]
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (Real.rpow_nonneg hP0.le (-H)) (Real.rpow_nonneg h1x.le J))
    have hinv : P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J)) = 1 := by
      rw [show P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J)) =
        (P ^ (-H) * P ^ H) * ((1 + x) ^ J * (1 + x) ^ (-J)) by ring,
        ← Real.rpow_add hP0, ← Real.rpow_add h1x]; norm_num
    calc |gu x| = (P ^ (-H) * (1 + x) ^ J * (P ^ H * (1 + x) ^ (-J))) * |gu x| := by
          rw [hinv, one_mul]
      _ = P ^ (-H) * (1 + x) ^ J * (P ^ H * ((1 + x) ^ (-J) * |gu x|)) := by ring
      _ ≤ P ^ (-H) * (1 + x) ^ J * ng := h4
      _ = ng * P ^ (-H) * (1 + x) ^ J := by ring
  have hX2_le_ng : √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ ng / √P := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hP0), mul_comm]
    unfold ng prepFnNorm prepNorm
    have hterm3 : 0 ≤ P ^ H * sSup ((fun y => (1 + y) ^ (-J) * |gu y|) '' Ici xc) :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) hsSup2_nn
    dsimp only [xc, cutPoint] at hterm3
    linarith only [hsSup1_nn, hterm3]
  have htot_int : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) volume :=
    (hgu_sq_int.add hgv_sq_int).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hg1_le : ‖g.1‖ ≤ ng / √P := by
    have hle : (∫ x in Ioi (0 : ℝ), gu x ^ 2 * gw a x) ≤
        ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x :=
      setIntegral_mono_on hgu_sq_int htot_int
        measurableSet_Ioi fun x _ => by nlinarith [sq_nonneg (gv x), gw_pos a x]
    have hsq := Real.sqrt_le_sqrt hle
    rw [← hnorm1_sq, Real.sqrt_sq (norm_nonneg _)] at hsq
    exact hsq.trans hX2_le_ng
  have hg2_le : ‖g.2‖ ≤ ng / √P := by
    have hle : (∫ x in Ioi (0 : ℝ), gv x ^ 2 * gw a x) ≤
        ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x :=
      setIntegral_mono_on hgv_sq_int htot_int
        measurableSet_Ioi fun x _ => by nlinarith [sq_nonneg (gu x), gw_pos a x]
    have hsq := Real.sqrt_le_sqrt hle
    rw [← hnorm2_sq, Real.sqrt_sq (norm_nonneg _)] at hsq
    exact hsq.trans hX2_le_ng
  -- Split case `ng = 0` vs `ng > 0`
  rcases eq_or_lt_of_le hng_nn with hng0 | hng_pos
  · have hg0 : g = 0 := by
      have h1 : ‖g.1‖ = 0 := le_antisymm (by rw [← hng0, zero_div] at hg1_le; exact hg1_le) (norm_nonneg _)
      have h2 : ‖g.2‖ = 0 := le_antisymm (by rw [← hng0, zero_div] at hg2_le; exact hg2_le) (norm_nonneg _)
      exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
    refine ⟨fun _ => 0, by rw [hg0]; exact tendsto_const_nhds, fun _ => ?_⟩
    refine ⟨⟨fun _ => 0, fun _ => 0, continuousOn_const, continuousOn_const,
      Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _,
      fun _ _ => ⟨by simp [← hng0], by simp [← hng0]⟩,
      fun x hx0 _ => by simp [← hng0]⟩,
      by simp [← hng0], by simp [← hng0]⟩
  -- Main case: `0 < ng`. For each `n : ℕ`, construct an approximant within `ε_n` in `H2Space a`
  have hexists_n : ∀ n : ℕ, ∃ gn : H2Space a,
      ‖gn - g‖ < 1 / ((n : ℝ) + 1) ∧
      R10.PreparedLow P H J Kout ((2 + 2 ^ J) * ng) gn := by
    intro n
    set ε : ℝ := min (1 / (2 * ((n : ℝ) + 1))) (ng / √P)
    have hε : 0 < ε := lt_min (by positivity) (div_pos hng_pos (Real.sqrt_pos.mpr hP0))
    -- Step A: choose `R ≥ 4` so the `Ioi R` tail in `L²(ouMeasure a)` is `< (ε / 4)²`
    have htail_lim : Tendsto (fun R : ℕ =>
        ∫ x in Ioi ((R : ℝ) + 4), (gu x ^ 2 + gv x ^ 2) * gw a x) atTop (𝓝 0) := by
      have hconv : Tendsto (fun R : ℕ => ∫ x in Ioi (0 : ℝ),
          (Ioi ((R : ℝ) + 4)).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
        conv_rhs => rw [h0]
        refine tendsto_integral_of_dominated_convergence (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x)
          (fun R => htot_int.aestronglyMeasurable.indicator measurableSet_Ioi) htot_int
          (fun R => ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
            by_cases hx : x ∈ Ioi ((R : ℝ) + 4)
            · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity [gw_pos a x])]
            · rw [Set.indicator_of_notMem hx, norm_zero]; positivity [gw_pos a x])
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil x)] with R hR
        have hxle : x ≤ (R : ℝ) + 4 := by
          have : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          have : (Nat.ceil x : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
          linarith
        rw [Set.indicator_of_notMem (show x ∉ Ioi ((R : ℝ) + 4) from not_lt.mpr hxle)]
      refine hconv.congr fun R => ?_
      rw [setIntegral_indicator measurableSet_Ioi]
      have hinter : Ioi (0 : ℝ) ∩ Ioi ((R : ℝ) + 4) = Ioi ((R : ℝ) + 4) :=
        Set.inter_eq_right.mpr fun x hx => lt_trans (show (0 : ℝ) < (R : ℝ) + 4 by positivity) hx
      rw [hinter]
    obtain ⟨Rn, hRn⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp htail_lim) ((ε / 4) ^ 2) (by positivity))
    set R : ℝ := (Rn : ℝ) + 4
    have hR4 : 4 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) Rn]
    have htail_bd : (∫ x in Ioi R, (gu x ^ 2 + gv x ^ 2) * gw a x) < (ε / 4) ^ 2 := by
      have h := hRn Rn le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity [gw_pos a x])] at h
      exact h
    -- Step B: define the 4 compactly supported pieces
    let u₁ : ℝ → ℝ := (Ico 0 xc).indicator gu
    let u₂ : ℝ → ℝ := (Icc xc R).indicator gu
    let v₁ : ℝ → ℝ := (Icc 0 3).indicator gv
    let v₂ : ℝ → ℝ := (Ioc 3 R).indicator gv
    have hmem_piece : ∀ {f : ℝ → ℝ} {s : Set ℝ},
        MeasurableSet s → s ⊆ Icc 0 R →
        AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
        IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) volume →
        MemLp (s.indicator f) 2 volume := by
      intro f s hs hs_sub hf_m hf_sq
      have hgwR : 0 < gw a R := gw_pos a R
      have hm : AEStronglyMeasurable (s.indicator f) volume := by
        have h1 : AEStronglyMeasurable ((s ∩ Ioi 0).indicator f) volume :=
          (aestronglyMeasurable_indicator_iff (hs.inter measurableSet_Ioi)).mpr
            (hf_m.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl))
        refine h1.congr ?_
        have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with x hx
        by_cases hxs : x ∈ s
        · have hxpos : 0 < x := lt_of_le_of_ne (hs_sub hxs).1 hx.symm
          simp [hxs, hxpos]
        · simp [hxs]
      rw [memLp_two_iff_integrable_sq_norm hm]
      have hdom : Integrable ((Ioi (0 : ℝ)).indicator (fun x => (gw a R)⁻¹ * (f x ^ 2 * gw a x))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr (hf_sq.const_mul (gw a R)⁻¹)
      refine hdom.mono' (hm.norm.pow 2) ?_
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hxs : x ∈ s
      · have hxpos : 0 < x := lt_of_le_of_ne (hs_sub hxs).1 hx.symm
        have hxle : x ≤ R := (hs_sub hxs).2
        have hgw_le : gw a R ≤ gw a x := by
          unfold gw; apply Real.exp_le_exp.mpr
          have hsq : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith only [hxpos, hxle]) hxle
          nlinarith only [ha, hsq]
        simp only [Set.indicator_of_mem hxs, Set.indicator_of_mem (mem_Ioi.mpr hxpos),
          Real.norm_eq_abs, sq_abs]
        have h1 : gw a R * f x ^ 2 ≤ f x ^ 2 * gw a x := by nlinarith [sq_nonneg (f x), hgw_le]
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hgwR.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hgwR.ne', one_mul] at h2
      · simp only [Set.indicator_of_notMem hxs, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        by_cases hxi : x ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hxi]; positivity [gw_pos a x]
        · rw [Set.indicator_of_notMem hxi]
    have hu₁_2 : MemLp u₁ 2 volume :=
      hmem_piece measurableSet_Ico (fun x hx => ⟨hx.1, hx.2.le.trans (by linarith only [hxc_le2, hR4])⟩)
        hgu_meas hgu_sq_int
    have hu₂_2 : MemLp u₂ 2 volume :=
      hmem_piece measurableSet_Icc (fun x hx => ⟨hxc_pos.le.trans hx.1, hx.2⟩) hgu_meas hgu_sq_int
    have hv₁_2 : MemLp v₁ 2 volume :=
      hmem_piece measurableSet_Icc (fun x hx => ⟨hx.1, hx.2.trans (by linarith only [hR4])⟩)
        hgv_meas hgv_sq_int
    have hv₂_2 : MemLp v₂ 2 volume :=
      hmem_piece measurableSet_Ioc (fun x hx => ⟨by linarith only [hx.1], hx.2⟩) hgv_meas hgv_sq_int
    -- Step C: choose a single small `δ ∈ (0, 1/2]` for all 4 boxcar averages
    obtain ⟨δ₁, hδ₁, _, hap₁⟩ := boxAvgRight_L2_approx (ε := ε / 4) (by positivity) hu₁_2
      (A := 0) (B := xc) (fun x (hx : x ∉ Icc 0 xc) =>
        Set.indicator_of_notMem (fun (h : x ∈ Ico 0 xc) => hx ⟨h.1, h.2.le⟩) gu)
    obtain ⟨δ₂, hδ₂, _, hap₂⟩ := boxAvgRight_L2_approx (ε := ε / 4) (by positivity) hu₂_2
      (A := xc) (B := R) (fun x hx => Set.indicator_of_notMem hx gu)
    obtain ⟨δ₃, hδ₃, _, hap₃⟩ := boxAvgRight_L2_approx (ε := ε / 4) (by positivity) hv₁_2
      (A := 0) (B := 3) (fun x hx => Set.indicator_of_notMem hx gv)
    obtain ⟨δ₄, hδ₄, _, hap₄⟩ := boxAvgLeft_L2_approx (ε := ε / 4) (by positivity) hv₂_2
      (A := 3) (B := R) (fun x (hx : x ∉ Icc 3 R) =>
        Set.indicator_of_notMem (fun (h : x ∈ Ioc 3 R) => hx ⟨h.1.le, h.2⟩) gv)
    set δ : ℝ := min (min δ₁ δ₂) (min δ₃ (min δ₄ (1 / 2)))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (lt_min hδ₄ (by norm_num)))
    have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨hi₁, hl₁⟩ := hap₁ δ hδ (le_trans (min_le_left _ _) (min_le_left _ _))
    obtain ⟨hi₂, hl₂⟩ := hap₂ δ hδ (le_trans (min_le_left _ _) (min_le_right _ _))
    obtain ⟨hi₃, hl₃⟩ := hap₃ δ hδ (le_trans (min_le_right _ _) (min_le_left _ _))
    obtain ⟨hi₄, hl₄⟩ := hap₄ δ hδ (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    -- Integrability of the 4 pieces for continuity of their boxcar averages
    have hu₁_i : Integrable u₁ volume := by
      have h1 : IntegrableOn u₁ (Icc 0 xc) volume := memLp_integrableOn_Icc hu₁_2
      have heq : (Icc 0 xc).indicator u₁ = u₁ := by
        funext x; by_cases hx : x ∈ Ico 0 xc
        · simp [u₁, hx, hx.1, hx.2.le]
        · simp [u₁, hx]
      rw [← heq, integrable_indicator_iff measurableSet_Icc]; exact h1
    have hu₂_i : Integrable u₂ volume := by
      have h1 : IntegrableOn u₂ (Icc xc R) volume := memLp_integrableOn_Icc hu₂_2
      have heq : (Icc xc R).indicator u₂ = u₂ := by
        funext x; by_cases hx : x ∈ Icc xc R <;> simp [u₂, hx]
      rw [← heq, integrable_indicator_iff measurableSet_Icc]; exact h1
    have hv₁_i : Integrable v₁ volume := by
      have h1 : IntegrableOn v₁ (Icc 0 3) volume := memLp_integrableOn_Icc hv₁_2
      have heq : (Icc 0 3).indicator v₁ = v₁ := by
        funext x; by_cases hx : x ∈ Icc 0 3 <;> simp [v₁, hx]
      rw [← heq, integrable_indicator_iff measurableSet_Icc]; exact h1
    have hv₂_i : Integrable v₂ volume := by
      have h1 : IntegrableOn v₂ (Icc 3 R) volume := memLp_integrableOn_Icc hv₂_2
      have heq : (Icc 3 R).indicator v₂ = v₂ := by
        funext x; by_cases hx : x ∈ Ioc 3 R
        · simp [v₂, hx, hx.1.le, hx.2]
        · simp [v₂, hx]
      rw [← heq, integrable_indicator_iff measurableSet_Icc]; exact h1
    -- Define the mollified continuous pair `(gu_n, gv_n)`
    let gun : ℝ → ℝ := fun x => boxAvgRight δ u₁ x + boxAvgRight δ u₂ x
    let gvn : ℝ → ℝ := fun x => boxAvgRight δ v₁ x + boxAvgLeft δ v₂ x
    have hgun_cont : Continuous gun :=
      (continuous_boxAvgRight hu₁_i).add (continuous_boxAvgRight hu₂_i)
    have hgvn_cont : Continuous gvn :=
      (continuous_boxAvgRight hv₁_i).add (continuous_boxAvgLeft hv₂_i)
    -- `gun` and `gvn` have compact support, hence lie in `MemLp 2 (ouMeasure a)`
    have hgun_supp : ∀ x, x ∉ Icc (-1) (R + 1) → gun x = 0 := fun x hx => by
      have h1 : boxAvgRight δ u₁ x = 0 := boxAvgRight_eq_zero_of hδ fun t ht => by
        apply Set.indicator_of_notMem; intro h; apply hx
        exact ⟨by linarith only [h.1, ht.2, hδ_half], by linarith only [h.2, ht.1, hxc_le2, hR4]⟩
      have h2 : boxAvgRight δ u₂ x = 0 := boxAvgRight_eq_zero_of hδ fun t ht => by
        apply Set.indicator_of_notMem; intro h; apply hx
        exact ⟨by linarith only [h.1, ht.2, hδ_half, hxc_pos], by linarith only [h.2, ht.1]⟩
      simp [gun, h1, h2]
    have hgvn_supp : ∀ x, x ∉ Icc (-1) (R + 1) → gvn x = 0 := fun x hx => by
      have h1 : boxAvgRight δ v₁ x = 0 := boxAvgRight_eq_zero_of hδ fun t ht => by
        apply Set.indicator_of_notMem; intro h; apply hx
        exact ⟨by linarith only [h.1, ht.2, hδ_half], by linarith only [h.2, ht.1, hR4]⟩
      have h2 : boxAvgLeft δ v₂ x = 0 := boxAvgLeft_eq_zero_of hδ fun t ht => by
        apply Set.indicator_of_notMem; intro h; apply hx
        exact ⟨by linarith only [h.1, ht.2], by linarith only [h.2, ht.1, hδ_half]⟩
      simp [gvn, h1, h2]
    have hgun_mem : MemLp (fun x => (gun x : ℂ)) 2 (ouMeasure a) := by
      have hcontC : Continuous (fun x => (gun x : ℂ)) := Complex.continuous_ofReal.comp hgun_cont
      have hbdd : ∃ C, ∀ x, ‖(gun x : ℂ)‖ ≤ C := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontC.continuousOn
        refine ⟨max C 0, fun x => ?_⟩
        by_cases hx : x ∈ Icc (-1) (R + 1)
        · exact (hC x hx).trans (le_max_left _ _)
        · rw [hgun_supp x hx, Complex.ofReal_zero, norm_zero]; exact le_max_right _ _
      obtain ⟨C, hC⟩ := hbdd
      rw [memLp_two_iff_integrable_sq_norm hcontC.aestronglyMeasurable]
      rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hbase : IntegrableOn (fun x => (1 + x) ^ (0 : ℝ) * gw a x) (Ioi 0) :=
        integrableOn_poly_gw' le_rfl ha
      refine (hbase.const_mul (C ^ 2)).mono'
        ((hcontC.aestronglyMeasurable.norm.pow 2).mul
          ((measurable_ouDensity a).ennreal_toReal.aestronglyMeasurable)).restrict
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_)
      have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
      rw [Real.norm_of_nonneg (by positivity), hgw, ENNReal.toReal_ofReal (gw_pos a x).le,
        Real.rpow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (gw_pos a x).le
    have hgvn_mem : MemLp (fun x => (gvn x : ℂ)) 2 (ouMeasure a) := by
      have hcontC : Continuous (fun x => (gvn x : ℂ)) := Complex.continuous_ofReal.comp hgvn_cont
      have hbdd : ∃ C, ∀ x, ‖(gvn x : ℂ)‖ ≤ C := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontC.continuousOn
        refine ⟨max C 0, fun x => ?_⟩
        by_cases hx : x ∈ Icc (-1) (R + 1)
        · exact (hC x hx).trans (le_max_left _ _)
        · rw [hgvn_supp x hx, Complex.ofReal_zero, norm_zero]; exact le_max_right _ _
      obtain ⟨C, hC⟩ := hbdd
      rw [memLp_two_iff_integrable_sq_norm hcontC.aestronglyMeasurable]
      rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hbase : IntegrableOn (fun x => (1 + x) ^ (0 : ℝ) * gw a x) (Ioi 0) :=
        integrableOn_poly_gw' le_rfl ha
      refine (hbase.const_mul (C ^ 2)).mono'
        ((hcontC.aestronglyMeasurable.norm.pow 2).mul
          ((measurable_ouDensity a).ennreal_toReal.aestronglyMeasurable)).restrict
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_)
      have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
      rw [Real.norm_of_nonneg (by positivity), hgw, ENNReal.toReal_ofReal (gw_pos a x).le,
        Real.rpow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (gw_pos a x).le
    let gn : H2Space a := (hgun_mem.toLp (fun x => (gun x : ℂ)), hgvn_mem.toLp (fun x => (gvn x : ℂ)))
    -- Step D: bound `‖gn.1 - g.1‖ ≤ ε` and `‖gn.2 - g.2‖ ≤ ε`
    have hgw_le1 : ∀ x : ℝ, gw a x ≤ 1 := fun x =>
      Real.exp_le_one_iff.mpr (by nlinarith [ha, sq_nonneg x])
    have hgn1_dist : ‖gn.1 - g.1‖ ≤ ε := by
      have hsq : ‖gn.1 - g.1‖ ^ 2 ≤ ε ^ 2 := by
        rw [norm_sq_eq_integral (gn.1 - g.1), integral_ouMeasure a]
        have hae_sub : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
            ‖((gn.1 - g.1 : HSpace a) : ℝ → ℂ) x‖ ^ 2 * ouW a x =
              (gun x - gu x) ^ 2 * gw a x := by
          filter_upwards [ouMeasure_ac a (Lp.coeFn_sub gn.1 g.1),
            ouMeasure_ac a (hgun_mem.coeFn_toLp), ouMeasure_ac a hgu_ae] with x h1 h2 h3
          have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
          rw [h1, Pi.sub_apply, h2, h3, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, hgw]
        have hcongr1 : (∫ x in Ioi (0 : ℝ), ouW a x • ‖((gn.1 - g.1 : HSpace a) : ℝ → ℂ) x‖ ^ 2) =
            ∫ x in Ioi (0 : ℝ), (gun x - gu x) ^ 2 * gw a x := by
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_sub] with x hx hxi
          rw [smul_eq_mul, mul_comm (ouW a x)]; exact hx hxi
        rw [hcongr1]
        have hdom_pt : ∀ x ∈ Ioi (0 : ℝ),
            (gun x - gu x) ^ 2 * gw a x ≤
              3 * ((boxAvgRight δ u₁ x - u₁ x) ^ 2 + (boxAvgRight δ u₂ x - u₂ x) ^ 2) +
                3 * ((Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x) := by
          intro x hx
          have hx0 : 0 < x := mem_Ioi.mp hx
          have h3 : ∀ p q r : ℝ, (p + q - r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
            nlinarith [sq_nonneg (p - q), sq_nonneg (p + r), sq_nonneg (q + r)]
          have hdecomp : gun x - gu x =
              (boxAvgRight δ u₁ x - u₁ x) + (boxAvgRight δ u₂ x - u₂ x) - (Ioi R).indicator gu x := by
            dsimp only [gun, u₁, u₂]
            by_cases h1 : x < xc
            · have h2 : x ∉ Icc xc R := fun h => not_lt.mpr h.1 h1
              have h3' : x ∉ Ioi R := fun h => by linarith only [h1, hxc_le2, hR4, mem_Ioi.mp h]
              simp only [Set.indicator_of_mem (show x ∈ Ico 0 xc from ⟨hx0.le, h1⟩),
                Set.indicator_of_notMem h2, Set.indicator_of_notMem h3']; ring
            · push Not at h1
              have h1' : x ∉ Ico 0 xc := fun h => not_lt.mpr h1 h.2
              by_cases h2 : x ≤ R
              · have h3' : x ∉ Ioi R := not_lt.mpr h2
                simp only [Set.indicator_of_notMem h1',
                  Set.indicator_of_mem (show x ∈ Icc xc R from ⟨h1, h2⟩),
                  Set.indicator_of_notMem h3']; ring
              · push Not at h2
                have h2' : x ∉ Icc xc R := fun h => not_lt.mpr h.2 h2
                simp only [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2',
                  Set.indicator_of_mem (mem_Ioi.mpr h2)]; ring
          rw [hdecomp]
          have hstep := mul_le_mul_of_nonneg_right
            (h3 (boxAvgRight δ u₁ x - u₁ x) (boxAvgRight δ u₂ x - u₂ x) ((Ioi R).indicator gu x))
            (gw_pos a x).le
          refine hstep.trans ?_
          have htail_x : ((Ioi R).indicator gu x) ^ 2 * gw a x ≤
              (Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x := by
            by_cases hr : x ∈ Ioi R
            · simp only [Set.indicator_of_mem hr]; nlinarith [sq_nonneg (gv x), gw_pos a x]
            · simp [Set.indicator_of_notMem hr]
          have h12 : ((boxAvgRight δ u₁ x - u₁ x) ^ 2 + (boxAvgRight δ u₂ x - u₂ x) ^ 2) * gw a x ≤
              (boxAvgRight δ u₁ x - u₁ x) ^ 2 + (boxAvgRight δ u₂ x - u₂ x) ^ 2 :=
            mul_le_of_le_one_right (by positivity) (hgw_le1 x)
          linarith only [htail_x, h12]
        have hsub_i : IntegrableOn (fun x => (gun x - gu x) ^ 2 * gw a x) (Ioi 0) volume := by
          have h : Integrable (fun x => ‖((gn.1 - g.1 : HSpace a) : ℝ → ℂ) x‖ ^ 2)
              ((volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (ouW a x))) :=
            (Lp.memLp (gn.1 - g.1)).norm.integrable_sq
          rw [integrable_withDensity_iff (measurable_ouDensity a)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
          refine h.congr (hae_sub.mono fun x hx => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (ouW_pos a x).le]; exact hx
        have hhi12_base : IntegrableOn
            (fun x => (boxAvgRight δ u₁ x - u₁ x) ^ 2 + (boxAvgRight δ u₂ x - u₂ x) ^ 2)
            (Ioi 0) volume :=
          (hi₁.integrableOn.add hi₂.integrableOn).congr (Eventually.of_forall fun _ => rfl)
        have hhi12 : IntegrableOn
            (fun x => 3 * ((boxAvgRight δ u₁ x - u₁ x) ^ 2 + (boxAvgRight δ u₂ x - u₂ x) ^ 2))
            (Ioi 0) volume :=
          hhi12_base.const_mul 3
        have hhtail1 : IntegrableOn
            (fun x => 3 * (Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x)
            (Ioi 0) volume :=
          (htot_int.indicator measurableSet_Ioi).const_mul 3
        have hdom_i : IntegrableOn
            (fun x => 3 * ((boxAvgRight δ u₁ x - u₁ x) ^ 2 + (boxAvgRight δ u₂ x - u₂ x) ^ 2) +
              3 * (Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x) (Ioi 0) volume :=
          (hhi12.add hhtail1).congr (Eventually.of_forall fun _ => rfl)
        have hle_int := setIntegral_mono_on hsub_i hdom_i measurableSet_Ioi hdom_pt
        rw [integral_add hhi12 hhtail1,
          integral_const_mul, integral_const_mul,
          integral_add hi₁.integrableOn hi₂.integrableOn,
          setIntegral_indicator measurableSet_Ioi] at hle_int
        have hinter : Ioi (0 : ℝ) ∩ Ioi R = Ioi R := Set.inter_eq_right.mpr fun x hx =>
          lt_trans (show (0 : ℝ) < R by linarith only [hR4]) (mem_Ioi.mp hx)
        rw [hinter] at hle_int
        have h1_le : (∫ x in Ioi (0 : ℝ), (boxAvgRight δ u₁ x - u₁ x) ^ 2) ≤ (ε / 4) ^ 2 :=
          (setIntegral_le_integral hi₁ (Eventually.of_forall fun _ => sq_nonneg _)).trans hl₁
        have h2_le : (∫ x in Ioi (0 : ℝ), (boxAvgRight δ u₂ x - u₂ x) ^ 2) ≤ (ε / 4) ^ 2 :=
          (setIntegral_le_integral hi₂ (Eventually.of_forall fun _ => sq_nonneg _)).trans hl₂
        linarith only [hle_int, h1_le, h2_le, htail_bd, sq_nonneg ε]
      exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hε.le hsq
    have hgn2_dist : ‖gn.2 - g.2‖ ≤ ε := by
      have hsq : ‖gn.2 - g.2‖ ^ 2 ≤ ε ^ 2 := by
        rw [norm_sq_eq_integral (gn.2 - g.2), integral_ouMeasure a]
        have hae_sub : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
            ‖((gn.2 - g.2 : HSpace a) : ℝ → ℂ) x‖ ^ 2 * ouW a x =
              (gvn x - gv x) ^ 2 * gw a x := by
          filter_upwards [ouMeasure_ac a (Lp.coeFn_sub gn.2 g.2),
            ouMeasure_ac a (hgvn_mem.coeFn_toLp), ouMeasure_ac a hgv_ae] with x h1 h2 h3
          have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
          rw [h1, Pi.sub_apply, h2, h3, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, hgw]
        have hcongr2 : (∫ x in Ioi (0 : ℝ), ouW a x • ‖((gn.2 - g.2 : HSpace a) : ℝ → ℂ) x‖ ^ 2) =
            ∫ x in Ioi (0 : ℝ), (gvn x - gv x) ^ 2 * gw a x := by
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_sub] with x hx hxi
          rw [smul_eq_mul, mul_comm (ouW a x)]; exact hx hxi
        rw [hcongr2]
        have hdom_pt : ∀ x ∈ Ioi (0 : ℝ),
            (gvn x - gv x) ^ 2 * gw a x ≤
              3 * ((boxAvgRight δ v₁ x - v₁ x) ^ 2 + (boxAvgLeft δ v₂ x - v₂ x) ^ 2) +
                3 * ((Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x) := by
          intro x hx
          have hx0 : 0 < x := mem_Ioi.mp hx
          have h3 : ∀ p q r : ℝ, (p + q - r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
            nlinarith [sq_nonneg (p - q), sq_nonneg (p + r), sq_nonneg (q + r)]
          have hdecomp : gvn x - gv x =
              (boxAvgRight δ v₁ x - v₁ x) + (boxAvgLeft δ v₂ x - v₂ x) - (Ioi R).indicator gv x := by
            dsimp only [gvn, v₁, v₂]
            by_cases h1 : x ≤ 3
            · have h2 : x ∉ Ioc 3 R := fun h => not_lt.mpr h1 h.1
              have h3' : x ∉ Ioi R := fun h => by linarith only [h1, hR4, mem_Ioi.mp h]
              simp only [Set.indicator_of_mem (show x ∈ Icc 0 3 from ⟨hx0.le, h1⟩),
                Set.indicator_of_notMem h2, Set.indicator_of_notMem h3']; ring
            · push Not at h1
              have h1' : x ∉ Icc 0 3 := fun h => not_lt.mpr h.2 h1
              by_cases h2 : x ≤ R
              · have h3' : x ∉ Ioi R := not_lt.mpr h2
                simp only [Set.indicator_of_notMem h1',
                  Set.indicator_of_mem (show x ∈ Ioc 3 R from ⟨h1, h2⟩),
                  Set.indicator_of_notMem h3']; ring
              · push Not at h2
                have h2' : x ∉ Ioc 3 R := fun h => not_lt.mpr h.2 h2
                simp only [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2',
                  Set.indicator_of_mem (mem_Ioi.mpr h2)]; ring
          rw [hdecomp]
          have hstep := mul_le_mul_of_nonneg_right
            (h3 (boxAvgRight δ v₁ x - v₁ x) (boxAvgLeft δ v₂ x - v₂ x) ((Ioi R).indicator gv x))
            (gw_pos a x).le
          refine hstep.trans ?_
          have htail_x : ((Ioi R).indicator gv x) ^ 2 * gw a x ≤
              (Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x := by
            by_cases hr : x ∈ Ioi R
            · simp only [Set.indicator_of_mem hr]; nlinarith [sq_nonneg (gu x), gw_pos a x]
            · simp [Set.indicator_of_notMem hr]
          have h12 : ((boxAvgRight δ v₁ x - v₁ x) ^ 2 + (boxAvgLeft δ v₂ x - v₂ x) ^ 2) * gw a x ≤
              (boxAvgRight δ v₁ x - v₁ x) ^ 2 + (boxAvgLeft δ v₂ x - v₂ x) ^ 2 :=
            mul_le_of_le_one_right (by positivity) (hgw_le1 x)
          linarith only [htail_x, h12]
        have hsub_i : IntegrableOn (fun x => (gvn x - gv x) ^ 2 * gw a x) (Ioi 0) volume := by
          have h : Integrable (fun x => ‖((gn.2 - g.2 : HSpace a) : ℝ → ℂ) x‖ ^ 2)
              ((volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (ouW a x))) :=
            (Lp.memLp (gn.2 - g.2)).norm.integrable_sq
          rw [integrable_withDensity_iff (measurable_ouDensity a)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
          refine h.congr (hae_sub.mono fun x hx => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (ouW_pos a x).le]; exact hx
        have hhi34_base : IntegrableOn
            (fun x => (boxAvgRight δ v₁ x - v₁ x) ^ 2 + (boxAvgLeft δ v₂ x - v₂ x) ^ 2)
            (Ioi 0) volume :=
          (hi₃.integrableOn.add hi₄.integrableOn).congr (Eventually.of_forall fun _ => rfl)
        have hhi34 : IntegrableOn
            (fun x => 3 * ((boxAvgRight δ v₁ x - v₁ x) ^ 2 + (boxAvgLeft δ v₂ x - v₂ x) ^ 2))
            (Ioi 0) volume :=
          hhi34_base.const_mul 3
        have hhtail2 : IntegrableOn
            (fun x => 3 * (Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x)
            (Ioi 0) volume :=
          (htot_int.indicator measurableSet_Ioi).const_mul 3
        have hdom_i : IntegrableOn
            (fun x => 3 * ((boxAvgRight δ v₁ x - v₁ x) ^ 2 + (boxAvgLeft δ v₂ x - v₂ x) ^ 2) +
              3 * (Ioi R).indicator (fun y => (gu y ^ 2 + gv y ^ 2) * gw a y) x) (Ioi 0) volume :=
          (hhi34.add hhtail2).congr (Eventually.of_forall fun _ => rfl)
        have hle_int := setIntegral_mono_on hsub_i hdom_i measurableSet_Ioi hdom_pt
        rw [integral_add hhi34 hhtail2,
          integral_const_mul, integral_const_mul,
          integral_add hi₃.integrableOn hi₄.integrableOn,
          setIntegral_indicator measurableSet_Ioi] at hle_int
        have hinter : Ioi (0 : ℝ) ∩ Ioi R = Ioi R := Set.inter_eq_right.mpr fun x hx =>
          lt_trans (show (0 : ℝ) < R by linarith only [hR4]) (mem_Ioi.mp hx)
        rw [hinter] at hle_int
        have h3_le : (∫ x in Ioi (0 : ℝ), (boxAvgRight δ v₁ x - v₁ x) ^ 2) ≤ (ε / 4) ^ 2 :=
          (setIntegral_le_integral hi₃ (Eventually.of_forall fun _ => sq_nonneg _)).trans hl₃
        have h4_le : (∫ x in Ioi (0 : ℝ), (boxAvgLeft δ v₂ x - v₂ x) ^ 2) ≤ (ε / 4) ^ 2 :=
          (setIntegral_le_integral hi₄ (Eventually.of_forall fun _ => sq_nonneg _)).trans hl₄
        linarith only [hle_int, h3_le, h4_le, htail_bd, sq_nonneg ε]
      exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hε.le hsq
    -- Step E: verify `‖gn - g‖ < 1 / (n + 1)` and `R10.PreparedLow P H J Kout ((2 + 2^J) * ng) gn`
    have h2J_ge1 : (1 : ℝ) ≤ 2 ^ J := Real.one_le_rpow (by norm_num) hJ
    refine ⟨gn, ?_, ⟨⟨fun x => (gun x : ℂ), fun x => (gvn x : ℂ),
      (Complex.continuous_ofReal.comp hgun_cont).continuousOn,
      (Complex.continuous_ofReal.comp hgvn_cont).continuousOn,
      hgun_mem.coeFn_toLp, hgvn_mem.coeFn_toLp, ?_, ?_⟩, ?_, ?_⟩⟩
    · rw [Prod.norm_def]
      have hlt : ε < 1 / ((n : ℝ) + 1) := by
        have h1 : ε ≤ 1 / (2 * ((n : ℝ) + 1)) := min_le_left _ _
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
          one_div_lt_one_div_of_lt hpos (by linarith only [hpos])
        exact h1.trans_lt h2
      exact max_lt (hgn1_dist.trans_lt hlt) (hgn2_dist.trans_lt hlt)
    · intro x hx
      have h1 : |boxAvgRight δ u₁ x| ≤ ng := abs_boxAvgRight_le hδ fun t _ => by
        dsimp only [u₁]
        by_cases ht : t ∈ Ico 0 xc
        · rw [Set.indicator_of_mem ht]
          have h3 : t ∈ Icc (0 : ℝ) 3 := ⟨ht.1, ht.2.le.trans (by linarith only [hxc_le2])⟩
          linarith only [hcomp_le_ng t h3, abs_nonneg (gv t)]
        · rw [Set.indicator_of_notMem ht, abs_zero]; exact hng_nn
      have h2 : |boxAvgRight δ u₂ x| ≤ ng := abs_boxAvgRight_le hδ fun t ht => by
        dsimp only [u₂]
        by_cases htm : t ∈ Icc xc R
        · rw [Set.indicator_of_mem htm]
          by_cases ht3 : t ≤ 3
          · have h3 : t ∈ Icc (0 : ℝ) 3 := ⟨hxc_pos.le.trans htm.1, ht3⟩
            linarith only [hcomp_le_ng t h3, abs_nonneg (gv t)]
          · have ht5 : 1 + t ≤ 5 := by linarith only [hx.2, ht.2, hδ_half]
            have h1t : 0 ≤ 1 + t := by linarith only [hx.1, ht.1]
            have hpow : (1 + t) ^ J ≤ 5 ^ J := Real.rpow_le_rpow h1t ht5 hJ
            have hmul : P ^ (-H) * (1 + t) ^ J ≤ 1 := by
              calc P ^ (-H) * (1 + t) ^ J ≤ P ^ (-H) * 5 ^ J :=
                    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hP0.le _)
                _ ≤ P ^ (-H) * P ^ H := mul_le_mul_of_nonneg_left h5J (Real.rpow_nonneg hP0.le _)
                _ = 1 := by rw [← Real.rpow_add hP0]; norm_num
            calc |gu t| ≤ ng * P ^ (-H) * (1 + t) ^ J := htail_le_ng t htm.1
              _ = ng * (P ^ (-H) * (1 + t) ^ J) := by ring
              _ ≤ ng * 1 := mul_le_mul_of_nonneg_left hmul hng_nn
              _ = ng := mul_one _
        · rw [Set.indicator_of_notMem htm, abs_zero]; exact hng_nn
      have hv1 : |boxAvgRight δ v₁ x| ≤ ng := abs_boxAvgRight_le hδ fun t _ => by
        dsimp only [v₁]
        by_cases ht : t ∈ Icc (0 : ℝ) 3
        · rw [Set.indicator_of_mem ht]
          linarith only [hcomp_le_ng t ht, abs_nonneg (gu t)]
        · rw [Set.indicator_of_notMem ht, abs_zero]; exact hng_nn
      have hv2 : boxAvgLeft δ v₂ x = 0 := boxAvgLeft_eq_zero_of hδ fun t ht =>
        Set.indicator_of_notMem (fun (h : t ∈ Ioc 3 R) => not_lt.mpr (ht.2.trans hx.2) h.1) gv
      constructor
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have htri : |gun x| ≤ |boxAvgRight δ u₁ x| + |boxAvgRight δ u₂ x| := abs_add_le _ _
        nlinarith only [htri, h1, h2, h2J_ge1, hng_nn]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have heq : gvn x = boxAvgRight δ v₁ x := by simp [gvn, hv2]
        rw [heq]
        nlinarith only [hv1, h2J_ge1, hng_nn]
    · intro x hx0 hxt
      have hxc_eq : xof P innerC0 (Kout * Real.log P) = xc := rfl
      rw [hxc_eq] at hxt
      have hu1_0 : boxAvgRight δ u₁ x = 0 := boxAvgRight_eq_zero_of hδ fun t ht =>
        Set.indicator_of_notMem (fun (h : t ∈ Ico 0 xc) => not_le.mpr h.2 (hxt.trans ht.1)) gu
      have hu2_bd : |boxAvgRight δ u₂ x| ≤ (2 ^ J * ng) * P ^ (-H) * (1 + x) ^ J := by
        refine abs_boxAvgRight_le hδ fun t ht => ?_
        dsimp only [u₂]
        by_cases htm : t ∈ Icc xc R
        · rw [Set.indicator_of_mem htm]
          have h1x : 0 < 1 + x := by linarith only [hx0]
          have h1t_le : 1 + t ≤ 2 * (1 + x) := by linarith only [ht.2, hδ_half, hx0]
          have hpow : (1 + t) ^ J ≤ 2 ^ J * (1 + x) ^ J := by
            calc (1 + t) ^ J ≤ (2 * (1 + x)) ^ J := Real.rpow_le_rpow (by linarith only [hx0, ht.1]) h1t_le hJ
              _ = 2 ^ J * (1 + x) ^ J := Real.mul_rpow (by norm_num) h1x.le
          calc |gu t| ≤ ng * P ^ (-H) * (1 + t) ^ J := htail_le_ng t htm.1
            _ ≤ ng * P ^ (-H) * (2 ^ J * (1 + x) ^ J) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg hng_nn (Real.rpow_nonneg hP0.le _))
            _ = (2 ^ J * ng) * P ^ (-H) * (1 + x) ^ J := by ring
        · rw [Set.indicator_of_notMem htm, abs_zero]
          have h1x : 0 ≤ 1 + x := by linarith only [hx0]
          positivity [Real.rpow_nonneg hP0.le (-H), Real.rpow_nonneg h1x J]
      rw [Complex.norm_real, Real.norm_eq_abs, show gun x = boxAvgRight δ u₂ x by simp [gun, hu1_0]]
      refine hu2_bd.trans ?_
      have hfac : 0 ≤ P ^ (-H) * (1 + x) ^ J :=
        mul_nonneg (Real.rpow_nonneg hP0.le (-H)) (Real.rpow_nonneg (by linarith only [hx0]) J)
      calc (2 ^ J * ng) * P ^ (-H) * (1 + x) ^ J
          = (2 ^ J * ng) * (P ^ (-H) * (1 + x) ^ J) := by ring
        _ ≤ ((2 + 2 ^ J) * ng) * (P ^ (-H) * (1 + x) ^ J) :=
            mul_le_mul_of_nonneg_right (by linarith only [hng_nn]) hfac
        _ = (2 + 2 ^ J) * ng * P ^ (-H) * (1 + x) ^ J := by ring
    · have hε_le : ε ≤ ng / √P := min_le_right _ _
      calc ‖gn.1‖ = ‖(gn.1 - g.1) + g.1‖ := by abel_nf
        _ ≤ ‖gn.1 - g.1‖ + ‖g.1‖ := norm_add_le _ _
        _ ≤ ng / √P + ng / √P := add_le_add (hgn1_dist.trans hε_le) hg1_le
        _ = (2 * ng) / √P := by ring
        _ ≤ ((2 + 2 ^ J) * ng) / √P :=
            div_le_div_of_nonneg_right (by nlinarith only [h2J_ge1, hng_nn]) (Real.sqrt_nonneg _)
    · have hε_le : ε ≤ ng / √P := min_le_right _ _
      calc ‖gn.2‖ = ‖(gn.2 - g.2) + g.2‖ := by abel_nf
        _ ≤ ‖gn.2 - g.2‖ + ‖g.2‖ := norm_add_le _ _
        _ ≤ ng / √P + ng / √P := add_le_add (hgn2_dist.trans hε_le) hg2_le
        _ = (2 * ng) / √P := by ring
        _ ≤ ((2 + 2 ^ J) * ng) / √P :=
            div_le_div_of_nonneg_right (by nlinarith only [h2J_ge1, hng_nn]) (Real.sqrt_nonneg _)
  choose gseq hg_dist hg_prep using hexists_n
  refine ⟨gseq, Metric.tendsto_atTop.mpr fun ε hε => ?_, hg_prep⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (hg_dist n).trans ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)

/-- **Lower semicontinuity of `R10.y0Norm`** under `H2Space a` convergence (via `intervalAvgCLM`):
if `U_n → U` in `H2Space a` with `U_n, U ∈ pairFormDomain ha` and `R10.y0Norm (U_n) ≤ B`, then
`R10.y0Norm U ≤ B`. -/
theorem y0Norm_le_of_tendsto {a P M B : ℝ} {Pr : CoupledProfile}
    (ha : 0 < a) (hP : 1 < P) (hM : 0 < M) (hci : innerC0 < P + M * Real.log P)
    {Useq : ℕ → H2Space a} {U : H2Space a}
    (hlim : Tendsto Useq atTop (𝓝 U))
    (hdom_n : ∀ n, R10.pairFormDomain ha (Useq n))
    (hdom : R10.pairFormDomain ha U)
    (hbd : ∀ n, R10.y0Norm ha Pr P M (Useq n) ≤ B) :
    R10.y0Norm ha Pr P M U ≤ B := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  obtain ⟨hstrip_eq, hxlo_nn, hxlo_lt⟩ := ThermoBlowup.Dyn.VIIB.obsStrip_nondegenerate hP hM
  have hxlo_lt' : max 0 (xof P innerC0 (-(M * Real.log P))) < xof P innerC0 (M * Real.log P) :=
    hxlo_lt hci
  -- Convergence of the `SE` term
  have hSE_lim : Tendsto (fun n => a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (Useq n).1‖) atTop
      (𝓝 (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖)) :=
    tendsto_const_nhds.mul
      (((Pr.SE.op.continuous.comp continuous_fst).continuousAt.tendsto.comp hlim).norm)
  set B_strip : ℝ := B - a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖
  have hB_strip_nn : 0 ≤ B_strip := by
    have hlim_sub : Tendsto (fun n => B - a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (Useq n).1‖) atTop (𝓝 B_strip) :=
      tendsto_const_nhds.sub hSE_lim
    refine ge_of_tendsto hlim_sub (Eventually.of_forall fun n => ?_)
    have h1 := hbd n
    have h2 := R10.stripSup_nonneg ha P M (Useq n)
    unfold R10.y0Norm at h1
    linarith only [h1, h2]
  have hstrip_le : R10.stripSup ha P M U ≤ B_strip := by
    refine R10.stripSup_le hB_strip_nn fun x₀ hx₀ => ?_
    rw [hstrip_eq] at hx₀
    constructor
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc1 : ContinuousWithinAt (ouRep ha U.1) (Ici 0) x₀ :=
        (ouRep_spec ha hdom.1).1 x₀ (hxlo_nn.trans hx₀.1)
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc1 ε hε
      obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := ThermoBlowup.Dyn.VIIB.exists_subIoo_near hxlo_lt' hx₀ hδ
      have hp0 : 0 ≤ p := hxlo_nn.trans hap
      have hsub : Ioo p q ⊆ R10.obsStrip P M := by
        rw [hstrip_eq]; intro x hx; exact ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩
      let L : H2Space a →L[ℂ] ℂ :=
        (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq).comp
          (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a))
      have hclose : ‖L U - ouRep ha U.1 x₀‖ ≤ ε :=
        ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_sub_ouRep_le ha hp0 hpq hdom.1 hε.le fun x hx => by
          rw [← dist_eq_norm]
          exact (hnear (hp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hx)).le
      have hL_le : ‖L U‖ ≤ B_strip := by
        have hlimL : Tendsto (fun n => ‖L (Useq n)‖) atTop (𝓝 ‖L U‖) :=
          (L.continuous.continuousAt.tendsto.comp hlim).norm
        have hlimR : Tendsto (fun n => B - a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (Useq n).1‖) atTop (𝓝 B_strip) :=
          tendsto_const_nhds.sub hSE_lim
        refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun n => ?_)
        have h1 := ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_le_stripSup_fst ha hP0 hp0 hpq hsub (hdom_n n)
        have h2 := hbd n
        unfold R10.y0Norm at h2
        change ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (Useq n).1‖ ≤
          B - a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (Useq n).1‖
        linarith only [h1, h2]
      calc ‖ouRep ha U.1 x₀‖ = ‖L U - (L U - ouRep ha U.1 x₀)‖ := by ring_nf
        _ ≤ ‖L U‖ + ‖L U - ouRep ha U.1 x₀‖ := norm_sub_le _ _
        _ ≤ B_strip + ε := add_le_add hL_le hclose
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc2 : ContinuousWithinAt (ouRep ha U.2) (Ici 0) x₀ :=
        (ouRep_spec ha hdom.2).1 x₀ (hxlo_nn.trans hx₀.1)
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc2 ε hε
      obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := ThermoBlowup.Dyn.VIIB.exists_subIoo_near hxlo_lt' hx₀ hδ
      have hp0 : 0 ≤ p := hxlo_nn.trans hap
      have hsub : Ioo p q ⊆ R10.obsStrip P M := by
        rw [hstrip_eq]; intro x hx; exact ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩
      let L : H2Space a →L[ℂ] ℂ :=
        (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq).comp
          (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a))
      have hclose : ‖L U - ouRep ha U.2 x₀‖ ≤ ε :=
        ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_sub_ouRep_le ha hp0 hpq hdom.2 hε.le fun x hx => by
          rw [← dist_eq_norm]
          exact (hnear (hp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hx)).le
      have hL_le : ‖L U‖ ≤ B_strip := by
        have hlimL : Tendsto (fun n => ‖L (Useq n)‖) atTop (𝓝 ‖L U‖) :=
          (L.continuous.continuousAt.tendsto.comp hlim).norm
        have hlimR : Tendsto (fun n => B - a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (Useq n).1‖) atTop (𝓝 B_strip) :=
          tendsto_const_nhds.sub hSE_lim
        refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun n => ?_)
        have h1 := ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_le_stripSup_snd ha hP0 hp0 hpq hsub (hdom_n n)
        have h2 := hbd n
        unfold R10.y0Norm at h2
        change ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (Useq n).2‖ ≤
          B - a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (Useq n).1‖
        linarith only [h1, h2]
      calc ‖ouRep ha U.2 x₀‖ = ‖L U - (L U - ouRep ha U.2 x₀)‖ := by ring_nf
        _ ≤ ‖L U‖ + ‖L U - ouRep ha U.2 x₀‖ := norm_sub_le _ _
        _ ≤ B_strip + ε := add_le_add hL_le hclose
  unfold R10.y0Norm
  linarith only [hstrip_le]

end BoxcarAndLSC

/-! ### Section 5: `DynVIIB1.Need.artificialv4_fullkernel` & Concrete `DynVIIB1` Instantiations -/

section ArtificialFullKernelNeed

open Classical in
/-- Continuous interval-average functional on `Actual.Y0Space a P M` agreeing with
`intervalAvgCLM` on `Actual.toY0 U` (`fst` component). -/
private noncomputable def y0IntervalAvgFst {a P M : ℝ} (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q)
    (hsub : Ioo p q ⊆ R10.obsStrip P M) : Actual.Y0Space a P M →L[ℂ] ℂ :=
  let hfin := (ThermoBlowup.Dyn.VIIB.ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq).2
  let μI := (ouMeasure a (Ioo p q)).toReal
  have hpos := (ThermoBlowup.Dyn.VIIB.ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq).1
  have hμpos : 0 < μI := ENNReal.toReal_pos hpos.ne' hfin
  let evalF : Actual.Y0Space a P M → ℝ → ℂ := fun Y x =>
    if hx : x ∈ R10.obsStrip P M then (Y.1.toBCF ⟨x, hx⟩).1 else 0
  have hint : ∀ Y : Actual.Y0Space a P M, IntegrableOn (evalF Y) (Ioo p q) (ouMeasure a) := by
    intro Y
    have hcont : ContinuousOn (evalF Y) (Ioo p q) := by
      have hc : Continuous (fun x : R10.obsStrip P M => (Y.1.toBCF x).1) :=
        continuous_fst.comp Y.1.toBCF.continuous
      have hcon : ContinuousOn (evalF Y) (R10.obsStrip P M) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hc.congr fun x => by simp [evalF]
      exact hcon.mono hsub
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      (hcont.aestronglyMeasurable measurableSet_Ioo) ‖Y‖
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
        simp only [evalF, dite_eq_left (hsub hx)]
        exact ((norm_fst_le _).trans (Y.1.toBCF.norm_coe_le_norm ⟨x, hsub hx⟩)).trans (norm_fst_le Y))
  LinearMap.mkContinuous
    { toFun := fun Y => (μI : ℂ)⁻¹ * ∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)
      map_add' := fun Y₁ Y₂ => by
        have heq : EqOn (evalF (Y₁ + Y₂)) (fun x => evalF Y₁ x + evalF Y₂ x) (Ioo p q) :=
          fun x hx => by simp only [evalF, dite_eq_left (hsub hx)]; rfl
        rw [setIntegral_congr_fun measurableSet_Ioo heq,
          integral_add (hint Y₁) (hint Y₂), mul_add]
      map_smul' := fun c Y => by
        have heq : EqOn (evalF (c • Y)) (fun x => c * evalF Y x) (Ioo p q) :=
          fun x hx => by simp only [evalF, dite_eq_left (hsub hx)]; rfl
        rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
          RingHom.id_apply, smul_eq_mul]; ring }
    1 (fun Y => by
      change ‖(μI : ℂ)⁻¹ * ∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖ ≤ 1 * ‖Y‖
      rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμpos.le]
      have hbd : ‖∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖ ≤ μI * ‖Y‖ := by
        calc ‖∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖
            ≤ ∫ x in Ioo p q, ‖evalF Y x‖ ∂(ouMeasure a) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioo p q, ‖Y‖ ∂(ouMeasure a) := by
              refine setIntegral_mono_on (hint Y).norm (integrableOn_const hfin) measurableSet_Ioo
                fun x hx => ?_
              simp only [evalF, dite_eq_left (hsub hx)]
              exact ((norm_fst_le _).trans (Y.1.toBCF.norm_coe_le_norm ⟨x, hsub hx⟩)).trans (norm_fst_le Y)
          _ = μI * ‖Y‖ := by rw [setIntegral_const, Measure.real, smul_eq_mul]
      calc μI⁻¹ * ‖∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖
          ≤ μI⁻¹ * (μI * ‖Y‖) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hμpos.le)
        _ = ‖Y‖ := by field_simp [hμpos.ne'])

open Classical in
/-- Continuous interval-average functional on `Actual.Y0Space a P M` agreeing with
`intervalAvgCLM` on `Actual.toY0 U` (`snd` component). -/
private noncomputable def y0IntervalAvgSnd {a P M : ℝ} (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q)
    (hsub : Ioo p q ⊆ R10.obsStrip P M) : Actual.Y0Space a P M →L[ℂ] ℂ :=
  let hfin := (ThermoBlowup.Dyn.VIIB.ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq).2
  let μI := (ouMeasure a (Ioo p q)).toReal
  have hpos := (ThermoBlowup.Dyn.VIIB.ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq).1
  have hμpos : 0 < μI := ENNReal.toReal_pos hpos.ne' hfin
  let evalF : Actual.Y0Space a P M → ℝ → ℂ := fun Y x =>
    if hx : x ∈ R10.obsStrip P M then (Y.1.toBCF ⟨x, hx⟩).2 else 0
  have hint : ∀ Y : Actual.Y0Space a P M, IntegrableOn (evalF Y) (Ioo p q) (ouMeasure a) := by
    intro Y
    have hcont : ContinuousOn (evalF Y) (Ioo p q) := by
      have hc : Continuous (fun x : R10.obsStrip P M => (Y.1.toBCF x).2) :=
        continuous_snd.comp Y.1.toBCF.continuous
      have hcon : ContinuousOn (evalF Y) (R10.obsStrip P M) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hc.congr fun x => by simp [evalF]
      exact hcon.mono hsub
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      (hcont.aestronglyMeasurable measurableSet_Ioo) ‖Y‖
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
        simp only [evalF, dite_eq_left (hsub hx)]
        exact ((norm_snd_le _).trans (Y.1.toBCF.norm_coe_le_norm ⟨x, hsub hx⟩)).trans (norm_fst_le Y))
  LinearMap.mkContinuous
    { toFun := fun Y => (μI : ℂ)⁻¹ * ∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)
      map_add' := fun Y₁ Y₂ => by
        have heq : EqOn (evalF (Y₁ + Y₂)) (fun x => evalF Y₁ x + evalF Y₂ x) (Ioo p q) :=
          fun x hx => by simp only [evalF, dite_eq_left (hsub hx)]; rfl
        rw [setIntegral_congr_fun measurableSet_Ioo heq,
          integral_add (hint Y₁) (hint Y₂), mul_add]
      map_smul' := fun c Y => by
        have heq : EqOn (evalF (c • Y)) (fun x => c * evalF Y x) (Ioo p q) :=
          fun x hx => by simp only [evalF, dite_eq_left (hsub hx)]; rfl
        rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
          RingHom.id_apply, smul_eq_mul]; ring }
    1 (fun Y => by
      change ‖(μI : ℂ)⁻¹ * ∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖ ≤ 1 * ‖Y‖
      rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμpos.le]
      have hbd : ‖∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖ ≤ μI * ‖Y‖ := by
        calc ‖∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖
            ≤ ∫ x in Ioo p q, ‖evalF Y x‖ ∂(ouMeasure a) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioo p q, ‖Y‖ ∂(ouMeasure a) := by
              refine setIntegral_mono_on (hint Y).norm (integrableOn_const hfin) measurableSet_Ioo
                fun x hx => ?_
              simp only [evalF, dite_eq_left (hsub hx)]
              exact ((norm_snd_le _).trans (Y.1.toBCF.norm_coe_le_norm ⟨x, hsub hx⟩)).trans (norm_fst_le Y)
          _ = μI * ‖Y‖ := by rw [setIntegral_const, Measure.real, smul_eq_mul]
      calc μI⁻¹ * ‖∫ x in Ioo p q, evalF Y x ∂(ouMeasure a)‖
          ≤ μI⁻¹ * (μI * ‖Y‖) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hμpos.le)
        _ = ‖Y‖ := by field_simp [hμpos.ne'])

private lemma y0IntervalAvgFst_toY0 {a P M p q : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    {hP0 : 0 < P} (hp : 0 ≤ p) (hpq : p < q) (hsub : Ioo p q ⊆ R10.obsStrip P M)
    {U : H2Space a} (hU : R10.pairFormDomain ha U) :
    y0IntervalAvgFst (a := a) (P := P) (M := M) p q hp hpq hsub (Actual.toY0 ha Pr hP0 U hU) =
      ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp hpq U.1 := by
  rw [ThermoBlowup.Dyn.VIIB.intervalAvgCLM_ouRep_eq ha hp hpq hU.1]
  unfold y0IntervalAvgFst
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [dite_eq_left (hsub hx), Actual.toY0, BurnRows.obsMap_apply]

private lemma y0IntervalAvgSnd_toY0 {a P M p q : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    {hP0 : 0 < P} (hp : 0 ≤ p) (hpq : p < q) (hsub : Ioo p q ⊆ R10.obsStrip P M)
    {U : H2Space a} (hU : R10.pairFormDomain ha U) :
    y0IntervalAvgSnd (a := a) (P := P) (M := M) p q hp hpq hsub (Actual.toY0 ha Pr hP0 U hU) =
      ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp hpq U.2 := by
  rw [ThermoBlowup.Dyn.VIIB.intervalAvgCLM_ouRep_eq ha hp hpq hU.2]
  unfold y0IntervalAvgSnd
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [dite_eq_left (hsub hx), Actual.toY0, BurnRows.obsMap_apply]

set_option maxHeartbeats 800000 in
/-- Elementary `stripSup` bound from `formNormSq` on a bounded strip `obsStrip P M`, used to feed
`Actual.Uobs_PiCenY0_strip` at a fixed `β` (constant allowed to depend on `β`). -/
lemma stripSup_res_bound_at {ν β a P M : ℝ} {D : ProfileCoupledData ν β a}
    (hP0 : 0 < P) {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig D.linOp) :
    ∃ C_r0 : ℝ, 0 ≤ C_r0 ∧ ∀ g : H2Space a,
      R10.stripSup D.ha P M (D.res z₀ g) ≤ C_r0 * ‖g‖ := by
  have ha0 : 0 < a := D.ha
  have hν0 : 0 < ν := by linarith only [D.hν1]
  set R_strip : ℝ := max 1 (xof P innerC0 (M * Real.log P))
  set K_op : ℝ := D.prof.Vm.K + D.prof.Bm.K + (D.prof.Cm hν0).K + (D.prof.Rm hν0).K
  have hKop_nn : 0 ≤ K_op := by
    dsimp only [K_op]; linarith [D.prof.Vm.K0, D.prof.Bm.K0, (D.prof.Cm hν0).K0, (D.prof.Rm hν0).K0]
  set r0 : ℝ := ‖D.res z₀‖
  have hr0_nn : 0 ≤ r0 := norm_nonneg _
  set nz : ℝ := ‖z₀‖
  have hnz_nn : 0 ≤ nz := norm_nonneg _
  set M_g : ℝ := (1 + nz + K_op) * r0 + 1
  have hMg_pos : 0 < M_g := by dsimp only [M_g]; positivity
  set C4 : ℝ := Real.exp (a * R_strip ^ 2) * (4 * M_g ^ 2 * (144 * M_g ^ 2 + a / 2 * M_g ^ 2))
  have hC4_nn : 0 ≤ C4 := by dsimp only [C4]; positivity
  set C_r0 : ℝ := Real.sqrt (Real.sqrt C4)
  refine ⟨C_r0, Real.sqrt_nonneg _, fun g => ?_⟩
  refine R10.stripSup_le (by positivity) fun x hx => ?_
  have hx_le : x ≤ R_strip := by
    have hhi : innerC0 + P * (x - 1) ≤ M * Real.log P := (abs_le.mp hx.2).2
    have hxof : x ≤ xof P innerC0 (M * Real.log P) := by
      unfold xof
      have h1 : P * (x - 1) ≤ M * Real.log P - innerC0 := by linarith only [hhi]
      have h2 : x - 1 ≤ (M * Real.log P - innerC0) / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2]
    exact hxof.trans (le_max_right _ _)
  have hmem : D.res z₀ g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := D.hres.mem z₀ hz₀ g
  let u : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨D.res z₀ g, hmem⟩
  have hr0_le : r0 ≤ M_g := by dsimp only [M_g]; nlinarith only [hnz_nn, hKop_nn, hr0_nn]
  have hu_norm : ‖(u : H2Space a)‖ ≤ M_g * ‖g‖ :=
    ((D.res z₀).le_opNorm g).trans (mul_le_mul_of_nonneg_right hr0_le (norm_nonneg g))
  have hLu_norm : ‖D.linOp u‖ ≤ M_g * ‖g‖ := by
    have hright : z₀ • (u : H2Space a) - D.linOp u = g := D.hres.right z₀ hz₀ g
    have hLu_eq : D.linOp u = z₀ • (u : H2Space a) - g := by
      rw [← hright]; abel
    rw [hLu_eq]
    have hcoeff : nz * r0 + 1 ≤ M_g := by dsimp only [M_g]; nlinarith only [hnz_nn, hKop_nn, hr0_nn]
    calc ‖z₀ • (u : H2Space a) - g‖ ≤ ‖z₀ • (u : H2Space a)‖ + ‖g‖ := norm_sub_le _ _
      _ = nz * ‖(u : H2Space a)‖ + ‖g‖ := by rw [norm_smul]
      _ ≤ nz * (r0 * ‖g‖) + ‖g‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ((D.res z₀).le_opNorm g) hnz_nn) le_rfl
      _ = (nz * r0 + 1) * ‖g‖ := by ring
      _ ≤ M_g * ‖g‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg g)
  have hform := ThermoBlowup.Dyn.VIIA.formNormSq_le_of_coupledLin D u
  have hKr_le : K_op * r0 ≤ M_g := by dsimp only [M_g]; nlinarith only [hnz_nn, hKop_nn, hr0_nn]
  have hK1_le : (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖ ≤ M_g * ‖g‖ := by
    calc (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖
        ≤ K_op * (r0 * ‖g‖) :=
          mul_le_mul (by dsimp only [K_op]; linarith only [(D.prof.Cm hν0).K0, (D.prof.Rm hν0).K0])
            ((D.res z₀).le_opNorm g) (norm_nonneg _) hKop_nn
      _ = (K_op * r0) * ‖g‖ := by ring
      _ ≤ M_g * ‖g‖ := mul_le_mul_of_nonneg_right hKr_le (norm_nonneg g)
  have hK2_le : ((D.prof.Cm hν0).K + (D.prof.Rm hν0).K) * ‖(u : H2Space a)‖ ≤ M_g * ‖g‖ := by
    calc ((D.prof.Cm hν0).K + (D.prof.Rm hν0).K) * ‖(u : H2Space a)‖
        ≤ K_op * (r0 * ‖g‖) :=
          mul_le_mul (by dsimp only [K_op]; linarith only [D.prof.Vm.K0, D.prof.Bm.K0])
            ((D.res z₀).le_opNorm g) (norm_nonneg _) hKop_nn
      _ = (K_op * r0) * ‖g‖ := by ring
      _ ≤ M_g * ‖g‖ := mul_le_mul_of_nonneg_right hKr_le (norm_nonneg g)
  have hf1 : formNormSq D.ha (u : H2Space a).1 ≤ 144 * M_g ^ 2 * ‖g‖ ^ 2 := by
    have hsum : ‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖ ≤
        3 * M_g * ‖g‖ := by
      have h1 := (norm_fst_le (u : H2Space a)).trans hu_norm
      have h2 := (norm_fst_le (D.linOp u)).trans hLu_norm
      linarith only [h1, h2, hK1_le]
    calc formNormSq D.ha (u : H2Space a).1
        ≤ 16 * (‖(u : H2Space a).1‖ + ‖(D.linOp u).1‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : H2Space a)‖) ^ 2 :=
          hform.1
      _ ≤ 16 * (3 * M_g * ‖g‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [D.prof.Vm.K0, D.prof.Bm.K0]) hsum 2) (by norm_num)
      _ = 144 * M_g ^ 2 * ‖g‖ ^ 2 := by ring
  have hf2 : formNormSq D.ha (u : H2Space a).2 ≤ 144 * M_g ^ 2 * ‖g‖ ^ 2 := by
    have hsum : ‖(u : H2Space a).2‖ + ‖(D.linOp u).2‖ + ((D.prof.Cm hν0).K + (D.prof.Rm hν0).K) * ‖(u : H2Space a)‖ ≤
        3 * M_g * ‖g‖ := by
      have h1 := (norm_snd_le (u : H2Space a)).trans hu_norm
      have h2 := (norm_snd_le (D.linOp u)).trans hLu_norm
      linarith only [h1, h2, hK2_le]
    calc formNormSq D.ha (u : H2Space a).2
        ≤ (‖(u : H2Space a).2‖ + ‖(D.linOp u).2‖ + ((D.prof.Cm hν0).K + (D.prof.Rm hν0).K) * ‖(u : H2Space a)‖) ^ 2 :=
          hform.2
      _ ≤ (3 * M_g * ‖g‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity [(D.prof.Cm hν0).K0, (D.prof.Rm hν0).K0]) hsum 2
      _ ≤ 144 * M_g ^ 2 * ‖g‖ ^ 2 := by nlinarith only [sq_nonneg (M_g * ‖g‖)]
  have hexp_le : Real.exp (a * x ^ 2) ≤ Real.exp (a * R_strip ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith only [hx.1, hx_le]) hx_le) ha0.le)
  have hC_pow4 : (C_r0 * ‖g‖) ^ 4 = C4 * ‖g‖ ^ 4 := by
    rw [mul_pow]
    have hsq1 : C_r0 ^ 2 = Real.sqrt C4 := Real.sq_sqrt (Real.sqrt_nonneg C4)
    have hsq2 : C_r0 ^ 4 = C4 := by
      calc C_r0 ^ 4 = (C_r0 ^ 2) ^ 2 := by ring
        _ = (Real.sqrt C4) ^ 2 := by rw [hsq1]
        _ = C4 := Real.sq_sqrt hC4_nn
    rw [hsq2]
  have hstep : ∀ (w : HSpace a) (hw : w ∈ formDomain D.ha),
      ‖w‖ ≤ M_g * ‖g‖ → formNormSq D.ha w ≤ 144 * M_g ^ 2 * ‖g‖ ^ 2 →
      ‖ouRep D.ha w x‖ ≤ C_r0 * ‖g‖ := by
    intro w hw hw_n hw_f
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [hC_pow4]
    refine (CentralSp.norm_ouRep_pow_four_le D.ha hw hx.1).trans ?_
    have hw2 : ‖w‖ ^ 2 ≤ M_g ^ 2 * ‖g‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hw_n 2
      rwa [mul_pow] at this
    have hbr : formNormSq D.ha w + a / 2 * ‖w‖ ^ 2 ≤ (144 * M_g ^ 2 + a / 2 * M_g ^ 2) * ‖g‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ a / 2)
      linarith only [hw_f, h2]
    have hprod : 4 * ‖w‖ ^ 2 * (formNormSq D.ha w + a / 2 * ‖w‖ ^ 2) ≤
        (4 * M_g ^ 2 * (144 * M_g ^ 2 + a / 2 * M_g ^ 2)) * ‖g‖ ^ 4 := by
      have h1 : 4 * ‖w‖ ^ 2 ≤ 4 * M_g ^ 2 * ‖g‖ ^ 2 := by linarith only [hw2]
      calc 4 * ‖w‖ ^ 2 * (formNormSq D.ha w + a / 2 * ‖w‖ ^ 2)
          ≤ (4 * M_g ^ 2 * ‖g‖ ^ 2) * ((144 * M_g ^ 2 + a / 2 * M_g ^ 2) * ‖g‖ ^ 2) :=
            mul_le_mul h1 hbr (by positivity [formNormSq_nonneg' D.ha w]) (by positivity)
        _ = (4 * M_g ^ 2 * (144 * M_g ^ 2 + a / 2 * M_g ^ 2)) * ‖g‖ ^ 4 := by ring
    calc Real.exp (a * x ^ 2) * (4 * ‖w‖ ^ 2 * (formNormSq D.ha w + a / 2 * ‖w‖ ^ 2))
        ≤ Real.exp (a * R_strip ^ 2) * ((4 * M_g ^ 2 * (144 * M_g ^ 2 + a / 2 * M_g ^ 2)) * ‖g‖ ^ 4) :=
          mul_le_mul hexp_le hprod (by positivity [formNormSq_nonneg' D.ha w]) (Real.exp_pos _).le
      _ = C4 * ‖g‖ ^ 4 := by dsimp only [C4]; ring
  exact ⟨hstep (u : H2Space a).1 (R10.pairFormDomain.of_ouDomain hmem).1
      ((norm_fst_le _).trans hu_norm) hf1,
    hstep (u : H2Space a).2 (R10.pairFormDomain.of_ouDomain hmem).2
      ((norm_snd_le _).trans hu_norm) hf2⟩

set_option maxHeartbeats 800000 in
/-- Exact pointwise identification of `S.splitKernel t (g, 0)` (in `Y₀ × ℂ × ℂ`) with ANY
canonical inverse-Fourier kernel `K_Y : ℝ → Actual.YSpace (refA ν β) (refP ν β) M` whose Fourier
transform equals `Actual.MordArt canonK canonK' ν β M wPin (refP ν β) (i ξ) g`. -/
lemma splitKernel_obs_eq_actual_of_fourier {ν β M : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1)
    (hP1 : 1 < refP ν β) (hM : 0 < M) (hci : innerC0 < refP ν β + M * Real.log (refP ν β))
    (hE_eq : (Actual.prof canonK canonK' ν β).E = D.prof.E)
    (hFa_ell : S.ellCLM (refColAt ν β (refA ν β)) = 1)
    (hUobs_eq : ∀ (ξ : ℝ) (g : H2Space (refA ν β)),
      let z : ℂ := (ξ : ℂ) * I
      ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
        Actual.UobsArt canonK canonK' ν β M z g =
          Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (S.artResCLM z g) hU)
    (hpinY0_eq : ∀ {U : H2Space (refA ν β)} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β M wPin
        (Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) S.hP_pos U hU) = S.ellCLM U)
    (hFaY0_eq : Actual.FaY0 canonK canonK' ν β M =
      Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (refColAt ν β (refA ν β))
        (R10.pairFormDomain.of_ouDomain S.hFa_dom))
    (himagB : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp)
    (himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp)
    {g : H2Space (refA ν β)}
    (hF_ifc : Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (g, 0))
      (fun t : ℝ => S.splitKernel t (g, 0)))
    {K_Y : ℝ → Actual.YSpace (refA ν β) (refP ν β) M}
    (hKY_ifc : Actual.IsInvFourierCont
      (fun ξ : ℝ => Actual.MordArt canonK canonK' ν β M wPin (refP ν β) ((ξ : ℂ) * I) g) K_Y) :
    ∀ t : ℝ, t ≠ 0 →
      let out := S.splitKernel t (g, 0)
      let k' := (refP ν β : ℂ) * S.ellCLM out.1
      R10.y0Norm D.ha D.prof (refP ν β) M out.1 + ‖out.2‖ + ‖k'‖ ≤ 4 * ‖K_Y t‖ := by
  let a := refA ν β
  let P := refP ν β
  have hP0 : 0 < P := S.hP_pos
  have ha0 : 0 < a := D.ha
  -- Verify Fourier multiplier identities at `z = i ξ`
  have hmult : ∀ ξ : ℝ,
      let z : ℂ := (ξ : ℂ) * I
      let Wz := (S.resB z (g, 0)).1
      let kz := (S.resB z (g, 0)).2
      let vz := (P : ℂ) * S.ellCLM Wz
      ∃ hWz : R10.pairFormDomain D.ha Wz,
        Actual.MordArt canonK canonK' ν β M wPin P z g =
          (Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) hP0 Wz hWz, (kz, vz)) := by
    intro ξ z Wz kz vz
    have hza : z ≠ -(a : ℂ) := by
      intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith only [this, ha0]
    have hzP : z + (P : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith only [this, hP0]
    have hRA_eq : Wz + kz • refColAt ν β a = S.artResCLM z g :=
      ThermoBlowup.Dyn.VIIB.projR_resB_eq_artResCLM S (himagL ξ) (himagB ξ) hza g
    have hform := ThermoBlowup.Dyn.VIIA.fiveMode_resB_formula S hFa_ell (himagB ξ) hzP g
    have hWz_dom : R10.pairFormDomain D.ha Wz :=
      R10.pairFormDomain.of_ouDomain (Submodule.mem_prod.mp (S.hresB.resolvent.mem z (himagB ξ) (g, 0))).1
    obtain ⟨hRA_dom, hUobs_z⟩ := hUobs_eq ξ g
    have hpin_RA : Actual.pinMArt canonK canonK' ν β M wPin z g = S.ellCLM (S.artResCLM z g) := by
      change Actual.pinY0 canonK canonK' ν β M wPin (Actual.UobsArt canonK canonK' ν β M z g) = _
      rw [hUobs_z]
      exact hpinY0_eq hRA_dom
    have hpinX_RA : R10.pinX D.ha wPin P (profW' ν β) (S.artResCLM z g) = S.ellCLM (S.artResCLM z g) :=
      R10.pinX_eq_pinCLM hP0 S.hwPin.1.continuous S.hwPin.2.1 hRA_dom.2
    have hkz_eq : Actual.kMArt canonK canonK' ν β M wPin P z g = kz := by
      have h1 := congrArg Prod.snd hform
      dsimp only at h1
      rw [hRA_eq] at h1
      unfold R10.filterK at h1
      rw [hpinX_RA] at h1
      change ((P : ℂ) / (z + (P : ℂ))) * Actual.pinMArt canonK canonK' ν β M wPin z g = kz
      rw [hpin_RA]
      exact h1.symm
    have hvz_eq : Actual.vMArt canonK canonK' ν β M wPin P z g = vz := by
      have hℓWz : S.ellCLM Wz = S.ellCLM (S.artResCLM z g) - kz := by
        have h1 : Wz = S.artResCLM z g - kz • refColAt ν β a := by
          rw [← hRA_eq]; abel
        rw [h1, map_sub, map_smul, hFa_ell, smul_eq_mul, mul_one]
      have hkz_f : kz = ((P : ℂ) / (z + (P : ℂ))) * S.ellCLM (S.artResCLM z g) := by
        rw [← hkz_eq]
        change ((P : ℂ) / (z + (P : ℂ))) * Actual.pinMArt canonK canonK' ν β M wPin z g = _
        rw [hpin_RA]
      change (z * (P : ℂ) / (z + (P : ℂ))) * Actual.pinMArt canonK canonK' ν β M wPin z g =
        (P : ℂ) * S.ellCLM Wz
      rw [hpin_RA, hℓWz, hkz_f]
      field_simp [hzP]
      ring
    have hWM_eq : Actual.WMArt canonK canonK' ν β M wPin P z g =
        Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) hP0 Wz hWz_dom := by
      change Actual.UobsArt canonK canonK' ν β M z g -
          Actual.kMArt canonK canonK' ν β M wPin P z g • Actual.FaY0 canonK canonK' ν β M = _
      rw [hUobs_z, hkz_eq, hFaY0_eq]
      have hWz_sub : Wz = S.artResCLM z g - kz • refColAt ν β a := by rw [← hRA_eq]; abel
      have hto : Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) hP0
          (S.artResCLM z g - kz • refColAt ν β a)
          (hRA_dom.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul kz)) =
        Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) hP0 (S.artResCLM z g) hRA_dom -
          kz • Actual.toY0 (M := M) D.ha (Actual.prof canonK canonK' ν β) hP0 (refColAt ν β a)
            (R10.pairFormDomain.of_ouDomain S.hFa_dom) := by
        rw [Actual.toY0_sub (hV := (R10.pairFormDomain.of_ouDomain S.hFa_dom).smul kz), Actual.toY0_smul]
      exact hto.symm.trans (Actual.toY0_congr_vec hWz_sub.symm _ _)
    refine ⟨hWz_dom, ?_⟩
    change (Actual.WMArt canonK canonK' ν β M wPin P z g,
        (Actual.kMArt canonK canonK' ν β M wPin P z g, Actual.vMArt canonK canonK' ν β M wPin P z g)) = _
    rw [hWM_eq, hkz_eq, hvz_eq]; rfl
  -- Extract the 3 CLM projections from `Actual.YSpace a P M`
  let pW : Actual.YSpace a P M →L[ℂ] Actual.Y0Space a P M := ContinuousLinearMap.fst ℂ _ _
  let pK : Actual.YSpace a P M →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
  let pV : Actual.YSpace a P M →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
  -- (1) Exact equality of `k(t)` on all of `ℝ`
  have hk_eq : ∀ t : ℝ, (S.splitKernel t (g, 0)).2 = pK (K_Y t) := by
    have h1 : Actual.IsInvFourierCont (fun ξ : ℝ => (S.resB ((ξ : ℂ) * I) (g, 0)).2)
        (fun t : ℝ => (S.splitKernel t (g, 0)).2) :=
      Actual.isInvFourierCont_comp_clm (ContinuousLinearMap.snd ℂ (H2Space a) ℂ) hF_ifc
    have h2 := Actual.isInvFourierCont_comp_clm pK hKY_ifc
    have hM_eq : (fun ξ : ℝ => (S.resB ((ξ : ℂ) * I) (g, 0)).2) =
        fun ξ : ℝ => pK (Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) g) := by
      funext ξ; obtain ⟨_, hm⟩ := hmult ξ; rw [hm]; rfl
    rw [hM_eq] at h1
    exact congrFun (Actual.isInvFourierCont_unique h1 h2)
  -- (2) Exact equality of `k'(t) = P * ℓ(W(t))` on all of `ℝ`
  have hv_eq : ∀ t : ℝ, (P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1 = pV (K_Y t) := by
    let Lv : AugSpace a →L[ℂ] ℂ := ((P : ℂ) • S.ellCLM).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ)
    have h1 : Actual.IsInvFourierCont (fun ξ : ℝ => Lv (S.resB ((ξ : ℂ) * I) (g, 0)))
        (fun t : ℝ => (P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1) :=
      Actual.isInvFourierCont_comp_clm Lv hF_ifc
    have h2 := Actual.isInvFourierCont_comp_clm pV hKY_ifc
    have hM_eq : (fun ξ : ℝ => Lv (S.resB ((ξ : ℂ) * I) (g, 0))) =
        fun ξ : ℝ => pV (Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) g) := by
      funext ξ; obtain ⟨_, hm⟩ := hmult ξ; rw [hm]; rfl
    rw [hM_eq] at h1
    exact congrFun (Actual.isInvFourierCont_unique h1 h2)
  -- (3) Exact equality of `a^{-1/4} SE.op (W(t).1)` on all of `ℝ`
  have hSE_eq : ∀ t : ℝ,
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (S.splitKernel t (g, 0)).1.1 =
        (pW (K_Y t)).2 := by
    let LSE : AugSpace a →L[ℂ] HSpace a :=
      (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (D.prof.SE.op : HSpace a →L[ℂ] HSpace a)).comp
        ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ))
    let pSE : Actual.YSpace a P M →L[ℂ] HSpace a :=
      (ContinuousLinearMap.snd ℂ _ _).comp pW
    have h1 : Actual.IsInvFourierCont (fun ξ : ℝ => LSE (S.resB ((ξ : ℂ) * I) (g, 0)))
        (fun t : ℝ => ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
          (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (S.splitKernel t (g, 0)).1.1) :=
      Actual.isInvFourierCont_comp_clm LSE hF_ifc
    have h2 := Actual.isInvFourierCont_comp_clm pSE hKY_ifc
    have hSE : (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) =
        ((Actual.prof canonK canonK' ν β).SE.op : HSpace a →L[ℂ] HSpace a) :=
      Actual.prof_SE_eq hE_eq.symm
    have hM_eq : (fun ξ : ℝ => LSE (S.resB ((ξ : ℂ) * I) (g, 0))) =
        fun ξ : ℝ => pSE (Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) g) := by
      funext ξ; obtain ⟨_, hm⟩ := hmult ξ; rw [hm]
      change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) _ =
        ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • ((Actual.prof canonK canonK' ν β).SE.op : HSpace a →L[ℂ] HSpace a) _
      rw [hSE]; rfl
    rw [hM_eq] at h1
    exact congrFun (Actual.isInvFourierCont_unique h1 h2)
  -- (4) Exact equality of `intervalAvgCLM` for every open subinterval `Ioo p q ⊆ obsStrip P M`
  have havg_eq : ∀ (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q) (hsub : Ioo p q ⊆ R10.obsStrip P M) (t : ℝ),
      ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp hpq (S.splitKernel t (g, 0)).1.1 =
        y0IntervalAvgFst p q hp hpq hsub (pW (K_Y t)) ∧
      ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp hpq (S.splitKernel t (g, 0)).1.2 =
        y0IntervalAvgSnd p q hp hpq hsub (pW (K_Y t)) := by
    intro p q hp hpq hsub
    let L1 : AugSpace a →L[ℂ] ℂ :=
      (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp hpq).comp
        ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ))
    let R1 : Actual.YSpace a P M →L[ℂ] ℂ := (y0IntervalAvgFst p q hp hpq hsub).comp pW
    have h1a := Actual.isInvFourierCont_comp_clm L1 hF_ifc
    have h1b := Actual.isInvFourierCont_comp_clm R1 hKY_ifc
    have hM1 : (fun ξ : ℝ => L1 (S.resB ((ξ : ℂ) * I) (g, 0))) =
        fun ξ : ℝ => R1 (Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) g) := by
      funext ξ; obtain ⟨hWz, hm⟩ := hmult ξ; rw [hm]
      exact (y0IntervalAvgFst_toY0 hp hpq hsub hWz).symm
    rw [hM1] at h1a
    have heq1 := Actual.isInvFourierCont_unique h1a h1b
    let L2 : AugSpace a →L[ℂ] ℂ :=
      (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp hpq).comp
        ((ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ))
    let R2 : Actual.YSpace a P M →L[ℂ] ℂ := (y0IntervalAvgSnd p q hp hpq hsub).comp pW
    have h2a := Actual.isInvFourierCont_comp_clm L2 hF_ifc
    have h2b := Actual.isInvFourierCont_comp_clm R2 hKY_ifc
    have hM2 : (fun ξ : ℝ => L2 (S.resB ((ξ : ℂ) * I) (g, 0))) =
        fun ξ : ℝ => R2 (Actual.MordArt canonK canonK' ν β M wPin P ((ξ : ℂ) * I) g) := by
      funext ξ; obtain ⟨hWz, hm⟩ := hmult ξ; rw [hm]
      exact (y0IntervalAvgSnd_toY0 hp hpq hsub hWz).symm
    rw [hM2] at h2a
    have heq2 := Actual.isInvFourierCont_unique h2a h2b
    exact fun t => ⟨congrFun heq1 t, congrFun heq2 t⟩
  -- (5) Deduce `R10.y0Norm out.1 + ‖out.2‖ + ‖k'‖ ≤ 4 * ‖K_Y t‖` for every `t ≠ 0`
  intro t ht
  obtain ⟨hstrip_eq, hxlo_nn, hxlo_lt⟩ := ThermoBlowup.Dyn.VIIB.obsStrip_nondegenerate hP1 hM
  have hxlo_lt' : max 0 (xof P innerC0 (-(M * Real.log P))) < xof P innerC0 (M * Real.log P) :=
    hxlo_lt hci
  have hdom_t : R10.pairFormDomain D.ha (S.splitKernel t (g, 0)).1 :=
    R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S ht g)
  have hstrip_le : R10.stripSup D.ha P M (S.splitKernel t (g, 0)).1 ≤ ‖K_Y t‖ := by
    refine R10.stripSup_le (norm_nonneg _) fun x₀ hx₀ => ?_
    rw [hstrip_eq] at hx₀
    constructor
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc1 := (ouRep_spec D.ha hdom_t.1).1 x₀ (hxlo_nn.trans hx₀.1)
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc1 ε hε
      obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := ThermoBlowup.Dyn.VIIB.exists_subIoo_near hxlo_lt' hx₀ hδ
      have hp0 : 0 ≤ p := hxlo_nn.trans hap
      have hsub : Ioo p q ⊆ R10.obsStrip P M := by
        rw [hstrip_eq]; intro x hx; exact ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩
      have hclose := ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_sub_ouRep_le D.ha hp0 hpq hdom_t.1 hε.le
        fun x hx => by
          rw [← dist_eq_norm]
          exact (hnear (hp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hx)).le
      have havg_bd : ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.1‖ ≤ ‖K_Y t‖ := by
        rw [(havg_eq p q hp0 hpq hsub t).1]
        have h1 : ‖y0IntervalAvgFst (a := a) (P := P) (M := M) p q hp0 hpq hsub‖ ≤ 1 := by
          unfold y0IntervalAvgFst; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
        calc ‖y0IntervalAvgFst (a := a) (P := P) (M := M) p q hp0 hpq hsub (pW (K_Y t))‖
            ≤ 1 * ‖pW (K_Y t)‖ := ((y0IntervalAvgFst p q hp0 hpq hsub).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          _ ≤ ‖K_Y t‖ := by rw [one_mul]; exact norm_fst_le _
      calc ‖ouRep D.ha (S.splitKernel t (g, 0)).1.1 x₀‖
          = ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.1 -
              (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.1 -
                ouRep D.ha (S.splitKernel t (g, 0)).1.1 x₀)‖ := by ring_nf
        _ ≤ ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.1‖ +
              ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.1 -
                ouRep D.ha (S.splitKernel t (g, 0)).1.1 x₀‖ := norm_sub_le _ _
        _ ≤ ‖K_Y t‖ + ε := add_le_add havg_bd hclose
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc2 := (ouRep_spec D.ha hdom_t.2).1 x₀ (hxlo_nn.trans hx₀.1)
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc2 ε hε
      obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := ThermoBlowup.Dyn.VIIB.exists_subIoo_near hxlo_lt' hx₀ hδ
      have hp0 : 0 ≤ p := hxlo_nn.trans hap
      have hsub : Ioo p q ⊆ R10.obsStrip P M := by
        rw [hstrip_eq]; intro x hx; exact ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩
      have hclose := ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_sub_ouRep_le D.ha hp0 hpq hdom_t.2 hε.le
        fun x hx => by
          rw [← dist_eq_norm]
          exact (hnear (hp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hx)).le
      have havg_bd : ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.2‖ ≤ ‖K_Y t‖ := by
        rw [(havg_eq p q hp0 hpq hsub t).2]
        have h1 : ‖y0IntervalAvgSnd (a := a) (P := P) (M := M) p q hp0 hpq hsub‖ ≤ 1 := by
          unfold y0IntervalAvgSnd; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
        calc ‖y0IntervalAvgSnd (a := a) (P := P) (M := M) p q hp0 hpq hsub (pW (K_Y t))‖
            ≤ 1 * ‖pW (K_Y t)‖ := ((y0IntervalAvgSnd p q hp0 hpq hsub).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          _ ≤ ‖K_Y t‖ := by rw [one_mul]; exact norm_fst_le _
      calc ‖ouRep D.ha (S.splitKernel t (g, 0)).1.2 x₀‖
          = ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.2 -
              (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.2 -
                ouRep D.ha (S.splitKernel t (g, 0)).1.2 x₀)‖ := by ring_nf
        _ ≤ ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.2‖ +
              ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a p q hp0 hpq (S.splitKernel t (g, 0)).1.2 -
                ouRep D.ha (S.splitKernel t (g, 0)).1.2 x₀‖ := norm_sub_le _ _
        _ ≤ ‖K_Y t‖ + ε := add_le_add havg_bd hclose
  have hSE_le : a ^ (-(1 / 4 : ℝ)) *
      ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (S.splitKernel t (g, 0)).1.1‖ ≤ ‖K_Y t‖ := by
    have h1 := congrArg norm (hSE_eq t)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ha0.le _)] at h1
    rw [h1]
    exact (norm_snd_le _).trans (norm_fst_le (K_Y t))
  have hk_le : ‖(S.splitKernel t (g, 0)).2‖ ≤ ‖K_Y t‖ := by
    rw [hk_eq t]; exact (norm_fst_le _).trans (norm_snd_le (K_Y t))
  have hv_le : ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖ ≤ ‖K_Y t‖ := by
    rw [hv_eq t]; exact (norm_snd_le _).trans (norm_snd_le (K_Y t))
  unfold R10.y0Norm
  linarith only [hstrip_le, hSE_le, hk_le, hv_le]

/-- For any `C_big > 0`, eventually `C_big * refA ν β ≤ refP ν β`. -/
lemma eventually_mul_refA_le_refP {ν C_big : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hC : 0 < C_big) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, C_big * refA ν β ≤ refP ν β := by
  obtain ⟨A₀, hA₀⟩ := eventually_pow_le_exp_half 1 (c := C_big) hC
  obtain ⟨βA, hβA⟩ := refA_eventually_ge hν1 hν2.le (max A₀ 1)
  refine ⟨βA, fun β hβ => ?_⟩
  have haA₀ : A₀ ≤ refA ν β := le_trans (le_max_left _ _) (hβA β hβ)
  have ha1 : 1 ≤ refA ν β := le_trans (le_max_right _ _) (hβA β hβ)
  have h1 := hA₀ (refA ν β) haA₀
  rw [pow_one] at h1
  have h2 : Real.exp (refA ν β / 2) ≤ refP ν β := by
    have hsq : 1 ≤ Real.sqrt (refA ν β) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans (Pstar_bounds ha1).1
  exact h1.trans h2

set_option maxHeartbeats 2400000 in
/-- **Literal discharge of `DynVIIB1.Need.artificialv4_fullkernel`** for `canonPF_of_framePin_ne_zero`
and ANY admissible `C : CutsData`, via Track A's `ActualK2.artificialv4_fullkernel_actual`,
`Actual.Uobs_PiCenY0_strip`, `Actual.isInvFourierCont_unique`, `DynVIIB1.intervalAvgCLM`, and
Section 4's split-mollification + `y0Norm` lower semicontinuity. -/
theorem canonPF_artificialv4_fullkernel {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_ak : ℝ) (_ : 0 < ε_ak) (hε_le : ε_ak ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_ak)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        ThermoBlowup.Dyn.VIIB.Need.artificialv4_fullkernel
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) C := by
  have hKout_nn : 0 ≤ C.Kout := by
    have h1 := C.hKout_eq
    have h2 : 0 < C.Kin := lt_trans (lt_trans (by linarith [C.hKf]) C.hK0)
      (lt_trans C.hK01 C.hKin_gt_K1)
    have h3 : 0 ≤ |innerC0| := abs_nonneg _
    linarith only [h1, h2, h3]
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  obtain ⟨ε_act, hε_act, hact_all⟩ :=
    Actual.artificialv4_fullkernel_actual canonColdFamily C.hM_pos C.hH hJsp_nn hKout_nn
      zero_lt_one le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_fb, hε_fb, hfb_all⟩ :=
    Actual.family_filtered_and_central_bounds canonColdFamily C.hM_pos C.hH hJsp_nn hKout_nn
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  set ε_ak : ℝ := min (min ε_act ε_fb) canonEpsStar
  have hε_pos : 0 < ε_ak := lt_min (lt_min hε_act hε_fb) canonEpsStar_pos
  have hε_le : ε_ak ≤ canonEpsStar := min_le_right _ _
  refine ⟨ε_ak, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin _ _ => ?_⟩
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  have hL2_act : ν⁻¹ < 1 + ε_act :=
    lt_of_lt_of_le hL2 (add_le_add le_rfl (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hL2_fb : ν⁻¹ < 1 + ε_fb :=
    lt_of_lt_of_le hL2 (add_le_add le_rfl (le_trans (min_le_left _ _) (min_le_right _ _)))
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2c
  let PF := canonPF_of_framePin_ne_zero hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨_, _, b, c, C_pt, C_mom, D_N, β_act, hc0, hcb, _, hCpt0, hCm0, hact_fam⟩ :=
    hact_all hL1 hL2_act
  obtain ⟨_, _, _, _, KN_fb, DN_fb, β_fb, _, _, _, hKNfb, hfb_fam⟩ := hfb_all hL1 hL2_fb
  have hspec := ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved PF
  obtain ⟨βlap, _, hlap⟩ := ThermoBlowup.Dyn.VIIB.uc8_laplace_of PF hspec
  obtain ⟨βaug, _, haug⟩ := ThermoBlowup.Dyn.VIIA.fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨βFa, _, hFa_ell_all⟩ := ThermoBlowup.Dyn.VIIA.refColAt_ouRep_and_ell_eq_one hwPin
  obtain ⟨Ω₁, βloc, hΩ₁, _, hloc⟩ := canonPF_frozenallv4_eig_loc hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := max 10 (C.Kout + 2)) (le_max_left _ _)
  -- Threshold so `cutPoint C.Kout P ∈ (0, 2]`, `5 ^ C.Jsp ≤ P ^ C.H`, `innerC0 + C.M log P < P`,
  -- `|S.eig .weak| < a/64` and `|S.eig .amp| < a/64` (we ensure `a ≥ 300` so `4 < a/64`, and `2 a⁴/((1-ν)P) < a/128`)
  obtain ⟨β_Plg, hβ_Plg⟩ := eventually_mul_refA_le_refP hν1 hν2
    (C_big := max (max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp)) (2 / Ω₁ + 100))
    (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  obtain ⟨_, _, _, β5, _, _, hβ5_ge, hfive5⟩ :=
    canonPF_frozenallv4_five hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨β_amu, hβ_amu⟩ := family_a_mu_large canonColdFamily 0 (μ₀ := 1) one_pos
  obtain ⟨A_w, hA_w⟩ := eventually_pow_le_exp_half 3 (c := 512 / (1 - ν))
    (div_pos (by norm_num) (by linarith only [hν2]))
  obtain ⟨βAw, hβAw⟩ := refA_eventually_ge hν1 hν2.le (max A_w 300)
  set C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by dsimp only [C_mol]; positivity
  set C_N : ℝ := max (2 * KN_fb) (max (4 * C_mol * (C_mom 0 + C_pt)) (C_mom 0 + C_pt) + 1)
  have hCN_pos : 0 < C_N := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set N : PosPoly := PosPoly.oneAddPow C_N hCN_pos (max DN_fb D_N)
  set βstar : ℝ := max (max (max β₁ β_act) (max β_fb βlap))
    (max (max (max βaug βFa) (max βloc βB)) (max (max β_Plg β5) (max β_amu βAw)))
  refine ⟨c, b, N, βstar, hc0, lt_trans hc0 hcb,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβ_act' : β_act ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβs)
  have hβ_fb' : β_fb ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβlap' : βlap ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβaug' : βaug ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβFa' : βFa ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβloc' : βloc ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβB' : βB ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβPlg' : β_Plg ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβ5' : β5 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβ_amu' : β_amu ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβAw' : βAw ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans ((le_max_right _ _).trans hβs))
  have hβc : canonBetaMin ν ≤ β := hβ₁.trans hβ
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨_, _, h2aP, hKpin_ifc, hKpin_pt, hKpin_mom, hϖ_all⟩ := hact_fam β hβ_act'
  obtain ⟨_, _, _, _, _, hFaY0_bd, _, _, _, _, _, _, _, _, _, _⟩ := hfb_fam β hβ_fb'
  obtain ⟨hKprep_ifc, hKburn_ifc, hK_pt, hK_mom⟩ := hϖ_all P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  have hLap_β := hlap β hβ hβlap'
  obtain ⟨_, _, _, _, _, himagB, _, _, _⟩ := haug β hβ hβaug'
  have hFa_ell : S.ellCLM (refColAt ν β a) = 1 := (hFa_ell_all S hβFa').2.2.2
  obtain ⟨hS_64, hA_64, h1_lo, _, h2_lo, _, hfast_lo, _⟩ := hloc β hβ hβloc'
  obtain ⟨_, hS_ge, _, hA_pos, hA_le, _, _, _, _, _, _, _, _⟩ := hfive5 β hβ hβ5'
  have hμ_le1 : refMu ν β ≤ 1 := (hβ_amu β hβ_amu' ν ⟨hν1, hν2.le⟩).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, hlogP_le, _, _, _, _, _, _, _⟩ :=
    hB β hβB' ν ⟨hν1, hν2.le⟩
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha300 : 300 ≤ a := le_trans (le_max_right _ _) (hβAw β hβAw')
  have hP1 : 1 < P := by linarith only [hP8]
  -- Align `Actual.*` canonical objects with `D` and `S`
  have hPr_ex : ∃ Pr : CoupledProfile,
      Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν) ∧
      Pr.μ = mMu canonK ν (Actual.famA canonK canonK' ν β) (mZero canonK canonK' β ν).2.2.1 ∧
      ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) :=
    ⟨D.prof, D.hE_eq, D.hμ_eq, congrFun D.hF_eq⟩
  obtain ⟨hActE, hActμ, hActF⟩ := Actual.prof_spec hPr_ex
  have hE_eq : (Actual.prof canonK canonK' ν β).E = D.prof.E := hActE.trans D.hE_eq.symm
  obtain ⟨hLin_eq, hNonEig_eq, hRes_eq⟩ := Actual.res_eq_of_isResolventOn
    (K := canonK) (K' := canonK') (ν := ν) (β := β) ha0 hν1 hν2.le D.hE_eq D.hμ_eq (congrFun D.hF_eq) D.hres
  -- Note `hLin_eq : D.linOp = Actual.lin ...`, `hNonEig_eq : nonEig D.linOp = nonEig (Actual.lin ...)`,
  -- `hRes_eq : ∀ z ∈ nonEig (Actual.lin ...), D.res z = Actual.res ... z`
  have himagL : ∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp := by
    intro ξ u hu
    by_contra hu0
    have hre : -(a / 32) ≤ ((ξ : ℂ) * I).re := by simp; linarith only [ha0]
    obtain ⟨i, hi⟩ := S.hspec_only u ((ξ : ℂ) * I) hu0 hu hre
    have h0 : S.eig i = 0 := by have := congrArg Complex.re hi; simpa using this.symm
    cases i with
    | weak => linarith only [S.heig_weak_neg, h0]
    | amp => linarith only [hA_pos, h0]
    | frame1 => linarith only [S.heig_pos .frame1 (by simp [unstableModes]), h0]
    | frame2 => linarith only [S.heig_pos .frame2 (by simp [unstableModes]), h0]
    | fast => linarith only [S.heig_pos .fast (by simp [unstableModes]), h0]
  -- Strict inequality `|S.eig .weak| < a / 64` and `|S.eig .amp| < a / 64` for `Uobs_PiCenY0_strip`
  have hS_lt64 : |S.eig .weak| < a / 64 := by
    have h1mν : 0 < 1 - ν := by linarith only [hν2]
    have haAw : A_w ≤ a := le_trans (le_max_left _ _) (hβAw β hβAw')
    have hexp_le : Real.exp (a / 2) ≤ P := by
      have h1 := (Pstar_bounds ha1).1
      have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
      exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans h1
    have hdom : (512 / (1 - ν)) * a ^ 3 ≤ P := (hA_w a haAw).trans hexp_le
    have h1 : 2 * a ^ 4 / ((1 - ν) * P) ≤ a / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 256)]
      have h1' : 512 * a ^ 3 ≤ (1 - ν) * P := by
        have := (div_mul_eq_mul_div 512 (1 - ν) (a ^ 3)).symm ▸ hdom
        have h2' := (div_le_iff₀ h1mν).mp this
        linarith only [h2']
      nlinarith only [h1', ha1]
    rw [abs_of_neg S.heig_weak_neg]
    linarith only [hS_ge, h1, ha0]
  have hA_lt64 : |S.eig .amp| < a / 64 := by
    have hνinv_le2 : ν⁻¹ ≤ 2 := by
      have hν0 : 0 < ν := by linarith only [hν1]
      exact (inv_le_iff_one_le_mul₀ hν0).mpr (by linarith only [hν1])
    have hA_le4 : S.eig .amp ≤ 4 := by
      have h1 : 2 * ν⁻¹ * refMu ν β ≤ 4 := by
        have hμ0 : 0 < refMu ν β := (hβ_amu β hβ_amu' ν ⟨hν1, hν2.le⟩).2.1
        nlinarith only [hνinv_le2, hμ_le1, hμ0]
      linarith only [hA_le, h1]
    rw [abs_of_pos hA_pos]
    linarith only [hA_le4, ha300]
  have hfast_gt64 : a / 32 < S.eig .fast := by
    have hP_big : (2 / Ω₁ + 100) * a ≤ P :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha0.le).trans (hβ_Plg β hβPlg')
    have hΩP2 : a ≤ Ω₁ * P ^ 2 := by
      have h1 : (2 / Ω₁) * a ≤ P := by nlinarith only [hP_big, ha0]
      have h2 : 2 * a ≤ Ω₁ * P := by
        have := (div_mul_eq_mul_div 2 Ω₁ a).symm ▸ h1
        have h2' := (div_le_iff₀ hΩ₁).mp this
        linarith only [h2']
      nlinarith only [h2, hP1, ha0]
    linarith only [hfast_lo, hΩP2, ha0]
  have hSph32_D : sphere (0 : ℂ) (a / 32) ⊆ nonEig D.linOp := by
    have hr : S.centralRad = a / 32 := by change (1 / 32 : ℝ) * a = a / 32; ring
    exact hr ▸ S.hcentralCirc
  have hSph64_D : sphere (0 : ℂ) (a / 64) ⊆ nonEig D.linOp := by
    intro z hz u hu
    by_contra hu0
    have hre : -(a / 32) ≤ z.re := by
      have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have hz' : ‖z‖ = a / 64 := by simpa [mem_sphere_zero_iff_norm] using hz
      rw [hz'] at h1; linarith only [(abs_le.mp h1).1, ha0]
    obtain ⟨i, rfl⟩ := S.hspec_only u z hu0 hu hre
    have hz' : |S.eig i| = a / 64 := by simpa [mem_sphere_zero_iff_norm] using hz
    cases i with
    | weak => linarith only [hz', hS_lt64]
    | amp => linarith only [hz', hA_lt64]
    | frame1 => rw [abs_of_pos (by linarith only [h1_lo, ha0])] at hz'; linarith only [hz', h1_lo, ha0]
    | frame2 => rw [abs_of_pos (by linarith only [h2_lo, ha0])] at hz'; linarith only [hz', h2_lo, ha0]
    | fast => rw [abs_of_pos (by linarith only [hfast_gt64, ha0])] at hz'; linarith only [hz', hfast_gt64, ha0]
  have hU_out_D : ∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig D.linOp := by
    intro z hre hnorm u hu
    by_contra hu0
    obtain ⟨i, rfl⟩ := S.hspec_only u z hu0 hu (by linarith only [(abs_lt.mp hre).1, ha0])
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [Complex.ofReal_re] at hre
    cases i with
    | weak => linarith only [hnorm, hS_lt64, ha0]
    | amp => linarith only [hnorm, hA_lt64, ha0]
    | frame1 => linarith only [h1_lo, (abs_lt.mp hre).2, ha0]
    | frame2 => linarith only [h2_lo, (abs_lt.mp hre).2, ha0]
    | fast => linarith only [hfast_gt64, (abs_lt.mp hre).2, ha0]
  have hspec_strip_D : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 → z ∉ nonEig D.linOp →
      z = (lamS : ℂ) ∨ z = (lamA : ℂ) := by
    refine ⟨S.eig .weak, S.eig .amp, fun z hre hnot => ?_⟩
    have hex : ∃ u : (ouDomain D.ha).prod (ouDomain D.ha),
        (u : H2Space a) ≠ 0 ∧ D.linOp u = z • (u : H2Space a) := by
      by_contra hall; push Not at hall
      exact hnot fun u hu => by by_contra hu0; exact hall u hu0 hu
    obtain ⟨u, hu0, hu⟩ := hex
    obtain ⟨i, rfl⟩ := S.hspec_only u z hu0 hu (by linarith only [(abs_lt.mp hre).1, ha0])
    rw [Complex.ofReal_re] at hre
    cases i with
    | weak => exact Or.inl rfl
    | amp => exact Or.inr rfl
    | frame1 => exfalso; linarith only [h1_lo, (abs_lt.mp hre).2, ha0]
    | frame2 => exfalso; linarith only [h2_lo, (abs_lt.mp hre).2, ha0]
    | fast => exfalso; linarith only [hfast_gt64, (abs_lt.mp hre).2, ha0]
  have hPiCen_eq : Actual.PiCen canonK canonK' ν β = S.projCentral := by
    have hr : S.centralRad = a / 32 := by change (1 / 32 : ℝ) * a = a / 32; ring
    unfold Actual.PiCen FiveModeData.projCentral rieszP cInt
    rw [hr]
    congr 1
    exact circleIntegral.integral_congr (by positivity) fun z hz => by
      dsimp only; rw [(hRes_eq z (hNonEig_eq ▸ hSph32_D hz)).symm]; rfl
  have hP64_eq : rieszP (Actual.res canonK canonK' ν β) 0 (a / 64) = Actual.PiCen canonK canonK' ν β := by
    have h1 : rieszP (Actual.res canonK canonK' ν β) 0 (a / 64) = rieszP D.res 0 (a / 64) := by
      unfold rieszP cInt; congr 1
      exact circleIntegral.integral_congr (by positivity) fun z hz => by
        dsimp only; rw [(hRes_eq z (hNonEig_eq ▸ hSph64_D hz)).symm]; rfl
    rw [h1, hPiCen_eq]
    have hr : S.centralRad = a / 32 := by change (1 / 32 : ℝ) * a = a / 32; ring
    have hcb : closedBall (0 : ℂ) (a / 64) ⊆ ball (0 : ℂ) S.centralRad := fun z hz => by
      rw [mem_closedBall] at hz; rw [mem_ball, hr]; linarith only [hz, ha0]
    exact (rieszP_eq_of_ball_subset_no_eig D.hres D.hres_open D.hres_diff D.hres_cpt
      (by positivity) S.hcentralRad_pos hSph64_D S.hcentralCirc hcb fun u μ hu0 hTu hd => by
        rw [dist_zero_right, hr] at hd
        have hre : -(a / 32) ≤ μ.re := by
          have := Complex.abs_re_le_norm μ; linarith only [(abs_le.mp this).1, hd]
        obtain ⟨i, rfl⟩ := S.hspec_only u μ hu0 hTu hre
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        cases i with
        | weak => exact hS_lt64
        | amp => exact hA_lt64
        | frame1 =>
            rw [Complex.norm_real, Real.norm_eq_abs] at hd
            linarith only [hd, h1_lo, ha0, le_abs_self (S.eig .frame1)]
        | frame2 =>
            rw [Complex.norm_real, Real.norm_eq_abs] at hd
            linarith only [hd, h2_lo, ha0, le_abs_self (S.eig .frame2)]
        | fast =>
            rw [Complex.norm_real, Real.norm_eq_abs] at hd
            linarith only [hd, hfast_gt64, ha0, le_abs_self (S.eig .fast)]).symm
  -- Apply `Actual.Uobs_PiCenY0_strip` using `stripSup_res_bound_at` at `z₀ = (3600 P²) * I`
  have hz₀_D : (((3600 * P ^ 2 : ℝ) : ℂ) * I) ∈ nonEig D.linOp := himagL (3600 * P ^ 2)
  obtain ⟨C_r0, hCr0, hR0_sup_D⟩ := stripSup_res_bound_at (D := D) (P := P) (M := C.M) hP0 hz₀_D
  have hR0_sup_Act : ∀ g : H2Space a,
      R10.stripSup ha0 P C.M (Actual.res canonK canonK' ν β (((3600 * P ^ 2 : ℝ) : ℂ) * I) g) ≤ C_r0 * ‖g‖ := by
    intro g
    rw [← hRes_eq _ (hNonEig_eq ▸ hz₀_D)]
    exact hR0_sup_D g
  obtain ⟨hUobs_strip, _, _, hPiCenY0_spec, _⟩ :=
    Actual.Uobs_PiCenY0_strip (K := canonK) (K' := canonK') (ν := ν) (β := β) (M := C.M)
      ha0 hν1 hν2 hP0 (hNonEig_eq ▸ hSph32_D) (hNonEig_eq ▸ hSph64_D) hP64_eq
      (fun z hre hnorm => hNonEig_eq ▸ hU_out_D z hre hnorm)
      (by obtain ⟨lS, lA, hs⟩ := hspec_strip_D; exact ⟨lS, lA, fun z hre hnot => hs z hre (hNonEig_eq ▸ hnot)⟩)
      (hNonEig_eq ▸ hz₀_D) hCr0 hR0_sup_Act
  -- Bridge `Actual.UobsArt (i ξ) g = toY0 (S.artResCLM (i ξ) g)`
  have hRart_eq : ∀ (ξ : ℝ) (g : H2Space a),
      Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g := by
    intro ξ g
    have hz_Act : (ξ : ℂ) * I ∈ nonEig (Actual.lin canonK canonK' ν β ha0 hν1 hν2.le) :=
      hNonEig_eq ▸ himagL ξ
    have hRQ_act : Actual.RQ canonK canonK' ν β ((ξ : ℂ) * I) =
        Actual.res canonK canonK' ν β ((ξ : ℂ) * I) * Actual.QCen canonK canonK' ν β :=
      SpecChain.reducedRes_eq_mul_Q (Actual.res_spec canonK canonK' ν β ha0 hν1 hν2.le).1
        (by positivity) (hNonEig_eq ▸ hSph32_D)
        ((Actual.res_spec canonK canonK' ν β ha0 hν1 hν2.le).2.1.continuousOn.mono (hNonEig_eq ▸ hSph32_D))
        hz_Act
    have hQC_eq : Actual.QCen canonK canonK' ν β = S.projComp := by
      unfold Actual.QCen FiveModeData.projComp; rw [hPiCen_eq]; rfl
    have hRQ_g : Actual.RQ canonK canonK' ν β ((ξ : ℂ) * I) g = D.res ((ξ : ℂ) * I) (S.projComp g) := by
      rw [hRQ_act]
      change Actual.res canonK canonK' ν β ((ξ : ℂ) * I) (Actual.QCen canonK canonK' ν β g) = _
      rw [← hRes_eq _ hz_Act, hQC_eq]; rfl
    change Actual.RQ canonK canonK' ν β ((ξ : ℂ) * I) g +
        (((ξ : ℂ) * I + (a : ℂ))⁻¹ • Actual.PiCen canonK canonK' ν β g) =
      D.res ((ξ : ℂ) * I) (S.projComp g) + (((ξ : ℂ) * I + (a : ℂ))⁻¹ • S.projCentral g)
    rw [hRQ_g, hPiCen_eq]; rfl
  have hUobsArt_eq : ∀ (ξ : ℝ) (g : H2Space a),
      let z : ℂ := (ξ : ℂ) * I
      ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
        Actual.UobsArt canonK canonK' ν β C.M z g =
          Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) hP0 (S.artResCLM z g) hU := by
    intro ξ g z
    have hz_strip : z ∈ ({w : ℂ | |w.re| < a / 64} : Set ℂ) := by
      show |((ξ : ℂ) * I).re| < a / 64; simp; linarith only [ha0]
    obtain ⟨h1, hU1⟩ := hUobs_strip z hz_strip g
    obtain ⟨h2, hU2⟩ := hPiCenY0_spec g
    have hsum_dom : R10.pairFormDomain D.ha (Actual.Rart canonK canonK' ν β z g) :=
      h1.add (h2.smul _)
    refine ⟨hRart_eq ξ g ▸ hsum_dom, ?_⟩
    change Actual.Uobs canonK canonK' ν β C.M z g +
        ((z + (a : ℂ))⁻¹ • Actual.PiCenY0 canonK canonK' ν β C.M g) = _
    rw [hU1, hU2]
    have hsum : Actual.toY0 (M := C.M) ha0 (Actual.prof canonK canonK' ν β) hP0
        (Actual.Rart canonK canonK' ν β z g) hsum_dom =
      Actual.toY0 (M := C.M) ha0 (Actual.prof canonK canonK' ν β) hP0 (Actual.RQ canonK canonK' ν β z g) h1 +
        (z + (a : ℂ))⁻¹ • Actual.toY0 (M := C.M) ha0 (Actual.prof canonK canonK' ν β) hP0
          (Actual.PiCen canonK canonK' ν β g) h2 := by
      have ha_add := Actual.toY0_add (M := C.M) (Pr := Actual.prof canonK canonK' ν β) (hP0 := hP0)
        h1 (h2.smul (z + (a : ℂ))⁻¹)
      have ha_smul := Actual.toY0_smul (M := C.M) (Pr := Actual.prof canonK canonK' ν β) (hP0 := hP0)
        (z + (a : ℂ))⁻¹ h2
      exact (Actual.toY0_congr_vec
        (rfl : Actual.Rart canonK canonK' ν β z g =
          Actual.RQ canonK canonK' ν β z g + (z + (a : ℂ))⁻¹ • Actual.PiCen canonK canonK' ν β g)
        _ _).trans (ha_add.trans (congrArg _ ha_smul))
    exact hsum.symm.trans (Actual.toY0_congr_vec (hRart_eq ξ g) _ _)
  -- Pin support lies inside `obsStrip P C.M`
  have hci : innerC0 < P + C.M * Real.log P := by
    have h1 : (C.M + 2 * C.Kout + |innerC0| + 10) * a ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_left _ _)) ha0.le) (hβ_Plg β hβPlg')
    have h2 : innerC0 ≤ |innerC0| := le_abs_self _
    have h3 : 0 ≤ C.M * Real.log P := mul_nonneg C.hM_pos.le (Real.log_nonneg hP1.le)
    nlinarith only [h1, h2, h3, ha1, C.hM_pos, hKout_nn, abs_nonneg innerC0]
  have hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P C.M := by
    intro x hx
    have h1 : 1 ≤ C.M * Real.log P := by
      have hCM1 : 1 ≤ C.M := by linarith [C.hM_gt_Kin, C.hKin_gt_prof, C.hH]
      have hlog1 : 1 ≤ Real.log P := by
        have he : Real.exp 1 ≤ P := by
          have h := Real.exp_one_lt_d9; linarith only [h, hP8]
        exact (Real.le_log_iff_exp_le hP0).mpr he
      nlinarith only [hCM1, hlog1]
    have hx0 : 0 ≤ x := by
      have hlo := (abs_le.mp hx).1
      have hPl : |innerC0| + 1 < P := by
        have := abs_innerC0_le_two; linarith only [this, hP8]
      have hci2 : innerC0 ≤ |innerC0| := le_abs_self _
      nlinarith only [hlo, hPl, hci2, hP0]
    exact ⟨hx0, hx.trans h1⟩
  have hpinY0_eq : ∀ {U : H2Space a} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β C.M wPin
        (Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) hP0 U hU) = S.ellCLM U := by
    intro U hU
    rw [Actual.pinY0_toY0_eq_pinX ha0 hP0 hwPin.1.continuous hwPin.2.1 hpin_in hU]
    change R10.pinX D.ha wPin P (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) U = S.ellCLM U
    rw [← pinX_profW'_eq_asmW'_refP D.ha]
    exact R10.pinX_eq_pinCLM hP0 hwPin.1.continuous hwPin.2.1 hU.2
  have hFa_eq : Actual.Fa canonK canonK' ν β = refColAt ν β a := by
    change Canon.Fa canonK canonK' ν β = refColAt ν β a
    exact (refColAt_eq_canonFa ν β).symm
  have hFaY0_eq : Actual.FaY0 canonK canonK' ν β C.M =
      Actual.toY0 D.ha (Actual.prof canonK canonK' ν β) hP0 (refColAt ν β a)
        (R10.pairFormDomain.of_ouDomain S.hFa_dom) := by
    rw [Actual.FaY0_eq ha0 hP0 (hFa_eq ▸ R10.pairFormDomain.of_ouDomain S.hFa_dom)]
    exact Actual.toY0_congr_vec hFa_eq _ _
  have hN_eval : N.eval a = C_N * (1 + a) ^ max DN_fb D_N :=
    PosPoly.eval_oneAddPow C_N hCN_pos _ a
  have h1a : 1 ≤ 1 + a := by linarith only [ha0]
  have hN_ge_fb : 2 * (KN_fb * (a + 1) ^ DN_fb) ≤ N.eval a := by
    rw [hN_eval, add_comm a 1]
    calc 2 * (KN_fb * (1 + a) ^ DN_fb) = (2 * KN_fb) * (1 + a) ^ DN_fb := by ring
      _ ≤ C_N * (1 + a) ^ max DN_fb D_N :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h1a (le_max_left DN_fb D_N))
            (by positivity) hCN_pos.le
  have hN_ge_prep : 4 * C_mol * (C_mom 0 + C_pt) * (a + 1) ^ D_N ≤ N.eval a := by
    rw [hN_eval, add_comm a 1]
    have h1 : 4 * C_mol * (C_mom 0 + C_pt) ≤ C_N :=
      le_trans (le_trans (le_max_left _ _) (by linarith)) (le_max_right _ _)
    exact mul_le_mul h1 (pow_le_pow_right₀ h1a (le_max_right DN_fb D_N)) (by positivity) hCN_pos.le
  have hN_ge_burn : 4 * (C_mom 0 + C_pt) * (a + 1) ^ D_N ≤ N.eval a := by
    have hCmol_ge1 : 1 ≤ C_mol := by dsimp only [C_mol]; linarith [Real.rpow_nonneg zero_le_two C.Jsp]
    have h1 : 4 * (C_mom 0 + C_pt) * (a + 1) ^ D_N ≤ 4 * C_mol * (C_mom 0 + C_pt) * (a + 1) ^ D_N := by
      have hpos : 0 ≤ 4 * (C_mom 0 + C_pt) * (a + 1) ^ D_N := by
        have := hCm0 0; positivity
      nlinarith only [hCmol_ge1, hpos]
    exact h1.trans hN_ge_prep
  -- Helper: continuity of `t ↦ (S.splitKernel t (g, 0)).1` on `Ioi 0` and `Iio 0`, hence
  -- `AEStronglyMeasurable` of `Fobs t g` on `ℝ`!
  have hFobs_aesm : ∀ g : H2Space a,
      AEStronglyMeasurable (fun t : ℝ =>
        let out := S.splitKernel t (g, 0)
        let k' := (P : ℂ) * S.ellCLM out.1
        Real.exp (c * a * |t|) * (R10.y0Norm D.ha D.prof P C.M out.1 + ‖out.2‖ + ‖k'‖)) volume := by
    intro g
    have hcont_pos : ContinuousOn (fun t : ℝ => S.splitKernel t (g, 0)) (Ioi (0 : ℝ)) :=
      (splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL g).1.2.1.mono fun _ ht => ne_of_gt ht
    have hcont_neg : ContinuousOn (fun t : ℝ => S.splitKernel t (g, 0)) (Iio (0 : ℝ)) :=
      (splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL g).1.2.1.mono fun _ ht => ne_of_lt ht
    have hm_on : ∀ {s : Set ℝ}, MeasurableSet s → (∀ t ∈ s, t ≠ 0) →
        ContinuousOn (fun t : ℝ => S.splitKernel t (g, 0)) s →
        AEStronglyMeasurable (fun t : ℝ =>
          let out := S.splitKernel t (g, 0)
          let k' := (P : ℂ) * S.ellCLM out.1
          Real.exp (c * a * |t|) * (R10.y0Norm D.ha D.prof P C.M out.1 + ‖out.2‖ + ‖k'‖))
          (volume.restrict s) := by
      intro s hs hne hcont_s
      have hstrip_m := ThermoBlowup.Dyn.VIIB.stripSup_aestronglyMeasurable_of_continuousOn
        ha0 hP1 C.hM_pos hci hs (continuous_fst.comp_continuousOn hcont_s)
        (fun t ht => R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S (hne t ht) g))
      have hSE_m : AEStronglyMeasurable (fun t : ℝ => a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (S.splitKernel t (g, 0)).1.1‖) (volume.restrict s) :=
        aestronglyMeasurable_const.mul
          (((D.prof.SE.op.continuous.comp (continuous_fst.comp continuous_fst)).comp_continuousOn hcont_s).norm.aestronglyMeasurable hs)
      have hk_m : AEStronglyMeasurable (fun t : ℝ => ‖(S.splitKernel t (g, 0)).2‖) (volume.restrict s) :=
        ((continuous_snd.comp_continuousOn hcont_s).norm).aestronglyMeasurable hs
      have hv_m : AEStronglyMeasurable (fun t : ℝ => ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖)
          (volume.restrict s) :=
        (((continuous_const.mul (S.ellCLM.continuous.comp continuous_fst)).comp_continuousOn hcont_s).norm).aestronglyMeasurable hs
      have hexp_m : AEStronglyMeasurable (fun t : ℝ => Real.exp (c * a * |t|)) (volume.restrict s) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      exact hexp_m.mul (((hstrip_m.add hSE_m).add hk_m).add hv_m)
    have hpos_m := hm_on measurableSet_Ioi (fun _ ht => ne_of_gt (mem_Ioi.mp ht)) hcont_pos
    have hneg_m := hm_on measurableSet_Iio (fun _ ht => ne_of_lt (mem_Iio.mp ht)) hcont_neg
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (mem_Iio.mp hx1).le (mem_Ioi.mp hx2)
    have hu : AEStronglyMeasurable (fun t : ℝ =>
        let out := S.splitKernel t (g, 0)
        let k' := (P : ℂ) * S.ellCLM out.1
        Real.exp (c * a * |t|) * (R10.y0Norm D.ha D.prof P C.M out.1 + ‖out.2‖ + ‖k'‖))
        (volume.restrict (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))) := by
      rw [Measure.restrict_union hdisj measurableSet_Ioi]
      exact aestronglyMeasurable_add_measure_iff.mpr ⟨hneg_m, hpos_m⟩
    have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = {0} := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff]
        constructor
        · intro h; push Not at h; linarith
        · rintro rfl; simp
      rw [ae_eq_univ, hcompl, measure_singleton]
    rwa [Measure.restrict_congr_set hae, Measure.restrict_univ] at hu
  -- Assemble all 3 conjuncts of `DynVIIB1.Need.artificialv4_fullkernel`!
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ N.eval a * P`
    have h1 := Actual.y0Norm_le_two_mul_norm_toY0 (M := C.M) (Pr := Actual.prof canonK canonK' ν β)
      (hP0 := hP0) (R10.pairFormDomain.of_ouDomain S.hFa_dom)
    rw [← hFaY0_eq, y0Norm_congr_E D.ha hE_eq] at h1
    calc R10.y0Norm D.ha D.prof P C.M (refColAt ν β a)
        ≤ 2 * ‖Actual.FaY0 canonK canonK' ν β C.M‖ := h1
      _ ≤ 2 * (KN_fb * (a + 1) ^ DN_fb * P) := mul_le_mul_of_nonneg_left hFaY0_bd zero_le_two
      _ = (2 * (KN_fb * (a + 1) ^ DN_fb)) * P := by ring
      _ ≤ N.eval a * P := mul_le_mul_of_nonneg_right hN_ge_fb hP0.le
  · -- (2) Prepared source filtered bounds (via Section 4 split-mollification + LSC!)
    intro g gu gv hgu_ae hgv_ae hfin
    set ng : ℝ := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    -- Verify `0 < cutPoint C.Kout P ≤ 2` and `5 ^ C.Jsp ≤ P ^ C.H`
    have hxc_pos : 0 < cutPoint C.Kout P := by
      unfold cutPoint
      have h1 : |innerC0| ≤ 2 := abs_innerC0_le_two
      have h2 : 0 ≤ C.Kout * Real.log P := mul_nonneg hKout_nn (Real.log_nonneg hP1.le)
      have h3 : innerC0 < P := by linarith only [h1, le_abs_self innerC0, hP8]
      rw [show (1 : ℝ) + (C.Kout * Real.log P - innerC0) / P =
        (P - innerC0 + C.Kout * Real.log P) / P by field_simp [hP0.ne']; ring]
      exact div_pos (by linarith only [h2, h3]) hP0
    have hxc_le2 : cutPoint C.Kout P ≤ 2 := by
      unfold cutPoint
      have h1 : (C.M + 2 * C.Kout + |innerC0| + 10) * a ≤ P :=
        le_trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) ha0.le) (hβ_Plg β hβPlg')
      have h2 : C.Kout * Real.log P - innerC0 ≤ P := by
        have h3 : -innerC0 ≤ |innerC0| := neg_le_abs _
        have h4 : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
        nlinarith only [h1, h3, h4, ha1, C.hM_pos, hKout_nn, abs_nonneg innerC0]
      have hdiv : (C.Kout * Real.log P - innerC0) / P ≤ 1 := (div_le_one hP0).mpr h2
      linarith only [hdiv]
    have h5J : 5 ^ C.Jsp ≤ P ^ C.H := by
      have h1 : 5 ^ C.Jsp ≤ P := by
        have h := hβ_Plg β hβPlg'
        have hle : 5 ^ C.Jsp ≤ max (max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp)) (2 / Ω₁ + 100) :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        nlinarith only [h, hle, ha1, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) C.Jsp]
      calc 5 ^ C.Jsp ≤ P := h1
        _ = P ^ (1 : ℝ) := (Real.rpow_one P).symm
        _ ≤ P ^ C.H := Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith [C.hH])
    obtain ⟨gseq, hg_lim, hg_prep⟩ :=
      prepared_approx_of_isPrepFinite ha0 hP1.le hJsp_nn hxc_pos hxc_le2 h5J hgu_ae hgv_ae hfin
    have hng_nn : 0 ≤ ng := by
      have h := (hg_prep 0).hnorm_fst
      have h1 : 0 ≤ (2 + 2 ^ C.Jsp) * ng / √P := le_trans (norm_nonneg _) h
      have h2 : 0 ≤ C_mol * ng := (div_nonneg_iff.mp h1).resolve_right
        (fun hc => by linarith [Real.sqrt_pos.mpr hP0, hc.2]) |>.1
      exact nonneg_of_mul_nonneg_right h2 hCmol_pos
    -- Pointwise bound on `Fobs t g ≤ 4 * C_mol * ‖KprepFull t‖ * ng` for every `t ≠ 0`
    have hFobs_pt : ∀ t : ℝ, t ≠ 0 →
        let out := S.splitKernel t (g, 0)
        let k' := (P : ℂ) * S.ellCLM out.1
        R10.y0Norm D.ha D.prof P C.M out.1 + ‖out.2‖ + ‖k'‖ ≤
          4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by
      intro t ht
      have hbound_n : ∀ n : ℕ,
          let outn := S.splitKernel t (gseq n, 0)
          let kn' := (P : ℂ) * S.ellCLM outn.1
          R10.y0Norm D.ha D.prof P C.M outn.1 + ‖outn.2‖ + ‖kn'‖ ≤
            4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by
        intro n
        obtain ⟨vn, hvn_emb, hvn_norm⟩ :=
          BurnRows.ofPreparedLow hP0 (mul_nonneg hCmol_pos.le hng_nn) (hg_prep n)
        have hF_n := (splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL (gseq n)).1
        have hKY_n : Actual.IsInvFourierCont
            (fun ξ : ℝ => Actual.MprepArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P ((ξ : ℂ) * I) vn)
            (fun t : ℝ => Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn) :=
          Actual.isInvFourierCont_comp_clm
            (ContinuousLinearMap.apply ℂ (Actual.YSpace a P C.M) vn) hKprep_ifc
        have hM_eq : (fun ξ : ℝ =>
              Actual.MprepArt canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P ((ξ : ℂ) * I) vn) =
            fun ξ : ℝ => Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I) (gseq n) := by
          funext ξ
          change Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)
              (Actual.embG canonK canonK' ν β C.H C.Jsp C.Kout vn) = _
          exact congrArg (Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)) hvn_emb
        rw [hM_eq] at hKY_n
        have hstep := splitKernel_obs_eq_actual_of_fourier S hν1 hν2 hP1 C.hM_pos hci hE_eq
          hFa_ell hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hF_n hKY_n t ht
        refine hstep.trans ?_
        have hop : ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖ ≤
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * (C_mol * ng) :=
          ((Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t).le_opNorm vn).trans
            (mul_le_mul_of_nonneg_left hvn_norm (norm_nonneg _))
        calc 4 * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t vn‖
            ≤ 4 * (‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * (C_mol * ng)) :=
              mul_le_mul_of_nonneg_left hop (by norm_num)
          _ = 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng := by ring
      -- Pass `n → ∞` using continuity of `x ↦ S.splitKernel t (x, 0)` and `y0Norm_le_of_tendsto`
      have hsplit_cont : Continuous (fun x : H2Space a => S.splitKernel t (x, 0)) := by
        unfold FiveModeData.splitKernel
        by_cases hpos : 0 < t
        · simp only [hpos, ↓reduceIte]
          exact ((S.augSemigroup t).comp S.projStable).continuous.comp (continuous_id.prodMk continuous_const)
        · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht
          simp only [hpos, hneg, ↓reduceIte]
          refine Continuous.neg (continuous_finsetSum unstableModes fun j _ => ?_)
          exact (continuous_const (y := ((Real.exp (S.eig j * t) : ℝ) : ℂ))).smul
            (((S.PsiAug j).continuous.comp
              (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))).smul
              (continuous_const (y := S.PhiAug j)))
      have hlim_out : Tendsto (fun n => S.splitKernel t (gseq n, 0)) atTop (𝓝 (S.splitKernel t (g, 0))) :=
        hsplit_cont.continuousAt.tendsto.comp hg_lim
      have hlim_k : Tendsto (fun n => ‖(S.splitKernel t (gseq n, 0)).2‖) atTop
          (𝓝 ‖(S.splitKernel t (g, 0)).2‖) :=
        (continuous_snd.continuousAt.tendsto.comp hlim_out).norm
      have hlim_v : Tendsto (fun n => ‖(P : ℂ) * S.ellCLM (S.splitKernel t (gseq n, 0)).1‖) atTop
          (𝓝 ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) :=
        ((continuous_const.mul (S.ellCLM.continuous.comp continuous_fst)).continuousAt.tendsto.comp hlim_out).norm
      set B_tot : ℝ := 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlim_kv : Tendsto (fun n => ‖(S.splitKernel t (gseq n, 0)).2‖ +
            ‖(P : ℂ) * S.ellCLM (S.splitKernel t (gseq n, 0)).1‖) atTop
          (𝓝 (‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖)) :=
        hlim_k.add hlim_v
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim_kv) ε hε)
      have hy0_le : R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 ≤
          B_tot - (‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) + ε := by
        refine y0Norm_le_of_tendsto ha0 hP1 C.hM_pos hci
          ((continuous_fst.continuousAt.tendsto.comp hlim_out).comp (tendsto_add_atTop_nat N₀))
          (fun m => R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S ht (gseq (m + N₀))))
          (R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S ht g))
          (fun m => ?_)
        have hbn := hbound_n (m + N₀)
        have hcl := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
        rw [Real.dist_eq] at hcl
        dsimp only [Function.comp_apply]
        linarith only [hbn, (abs_lt.mp hcl).1]
      linarith only [hy0_le]
    -- Deduce integrability + `L¹` and pointwise bounds from `hK_mom 0` and `hK_pt`!
    have hmom0 := (hK_mom 0).1
    have hmom0_le := (hK_mom 0).2.1
    have hdom_int : Integrable (fun t : ℝ =>
        Real.exp (c * a * |t|) *
          (4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng)) volume := by
      have heq : (fun t : ℝ => Real.exp (c * a * |t|) *
            (4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng)) =
          fun t : ℝ => (4 * C_mol * ng) *
            (|t| ^ (0 : ℕ) * Real.exp (c * a * |t|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) := by
        funext t; simp only [pow_zero, one_mul]; ring
      rw [heq]; exact hmom0.const_mul _
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    have hint_g : Integrable (fun t : ℝ =>
        let out := S.splitKernel t (g, 0)
        let k' := (P : ℂ) * S.ellCLM out.1
        Real.exp (c * a * |t|) * (R10.y0Norm D.ha D.prof P C.M out.1 + ‖out.2‖ + ‖k'‖)) volume := by
      refine hdom_int.mono' (hFobs_aesm g) ?_
      filter_upwards [hne0] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by
        have := R10.y0Norm_nonneg (ha := ha0) (Pr := D.prof) (P := P) (M := C.M) (S.splitKernel t (g, 0)).1
        linarith only [this, norm_nonneg (S.splitKernel t (g, 0)).2,
          norm_nonneg ((P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1)]))]
      exact mul_le_mul_of_nonneg_left (hFobs_pt t ht) (Real.exp_pos _).le
    refine ⟨hint_g, fun t ht => ?_⟩
    have hL1_le : (∫ s : ℝ,
        Real.exp (c * a * |s|) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel s (g, 0)).1 +
            ‖(S.splitKernel s (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel s (g, 0)).1‖)) ≤
        4 * C_mol * (C_mom 0 * (a + 1) ^ D_N / P) * ng := by
      have h1 : (∫ s : ℝ, Real.exp (c * a * |s|) *
            (R10.y0Norm D.ha D.prof P C.M (S.splitKernel s (g, 0)).1 +
              ‖(S.splitKernel s (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel s (g, 0)).1‖)) ≤
          ∫ s : ℝ, (4 * C_mol * ng) * (|s| ^ (0 : ℕ) * Real.exp (c * a * |s|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P s‖) := by
        refine integral_mono_ae hint_g (hmom0.const_mul _) ?_
        filter_upwards [hne0] with s hs
        simp only [pow_zero, one_mul]
        have h := mul_le_mul_of_nonneg_left (hFobs_pt s hs) (Real.exp_pos (c * a * |s|)).le
        linarith only [h]
      rw [integral_const_mul] at h1
      simp only [pow_zero, mul_one] at hmom0_le
      calc _ ≤ (4 * C_mol * ng) * (C_mom 0 * (a + 1) ^ D_N / P) :=
            h1.trans (mul_le_mul_of_nonneg_left hmom0_le (by positivity))
        _ = 4 * C_mol * (C_mom 0 * (a + 1) ^ D_N / P) * ng := by ring
    have hpt_le : |t| * Real.exp (b * a * |t|) *
        (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 +
          ‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) ≤
        4 * C_mol * (C_pt * (a + 1) ^ D_N / P) * ng := by
      have h1 := mul_le_mul_of_nonneg_left (hFobs_pt t ht)
        (mul_nonneg (abs_nonneg t) (Real.exp_pos (b * a * |t|)).le)
      have h2 := (hK_pt t ht).1
      calc _ ≤ (4 * C_mol * ng) * (|t| * Real.exp (b * a * |t|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) := by linarith only [h1]
        _ ≤ (4 * C_mol * ng) * (C_pt * (a + 1) ^ D_N / P) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * C_mol * (C_pt * (a + 1) ^ D_N / P) * ng := by ring
    calc _ ≤ 4 * C_mol * (C_mom 0 * (a + 1) ^ D_N / P) * ng +
            4 * C_mol * (C_pt * (a + 1) ^ D_N / P) * ng := add_le_add hL1_le hpt_le
      _ = (4 * C_mol * (C_mom 0 + C_pt) * (a + 1) ^ D_N) / P * ng := by ring
      _ ≤ N.eval a / P * ng :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN_ge_prep hP0.le) hng_nn
  · -- (3) Burning source filtered bounds and raw burning pin bound
    intro h
    set src : H2Space a := R10.burnSource ν D.prof h
    have hsrc_eq : src = Actual.burnOp canonK canonK' ν β h := by
      change R10.burnSource ν D.prof h = R10.burnSource ν (Actual.prof canonK canonK' ν β) h
      exact congrArg (fun op => op h) (Actual.prof_burnSource_eq hE_eq.symm)
    have hF_b := (splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL src).1
    have hA_b := (splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL src).2
    -- (3a) Filtered burning output `Fobs t src ≤ 4 * ‖KburnFull t‖ * ‖h‖`
    have hKY_b : Actual.IsInvFourierCont
        (fun ξ : ℝ => Actual.MburnArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I) h)
        (fun t : ℝ => Actual.KburnFull canonK canonK' ν β C.M wPin P t h) :=
      Actual.isInvFourierCont_comp_clm
        (ContinuousLinearMap.apply ℂ (Actual.YSpace a P C.M) h) hKburn_ifc
    have hMb_eq : (fun ξ : ℝ =>
          Actual.MburnArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I) h) =
        fun ξ : ℝ => Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I) src := by
      funext ξ
      change Actual.MordArt canonK canonK' ν β C.M wPin P ((ξ : ℂ) * I)
          (Actual.burnOp canonK canonK' ν β h) = _
      rw [← hsrc_eq]
    rw [hMb_eq] at hKY_b
    have hFobs_b : ∀ t : ℝ, t ≠ 0 →
        R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (src, 0)).1 +
          ‖(S.splitKernel t (src, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (src, 0)).1‖ ≤
        4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖ := by
      intro t ht
      have h1 := splitKernel_obs_eq_actual_of_fourier S hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hF_b hKY_b t ht
      change R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (src, 0)).1 +
          ‖(S.splitKernel t (src, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (src, 0)).1‖ ≤
        4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t h‖ at h1
      have h2 := (Actual.KburnFull canonK canonK' ν β C.M wPin P t).le_opNorm h
      calc _ ≤ 4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t h‖ := h1
        _ ≤ 4 * (‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖ := by ring
    have hbmom0 := (hK_mom 0).2.2.1
    have hbmom0_le := (hK_mom 0).2.2.2
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    have hdom_b : Integrable (fun t : ℝ =>
        (4 * ‖h‖) * (|t| ^ (0 : ℕ) * Real.exp (c * a * |t|) *
          ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖)) volume :=
      hbmom0.const_mul _
    have hint_b : Integrable (fun t : ℝ =>
        Real.exp (c * a * |t|) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (src, 0)).1 +
            ‖(S.splitKernel t (src, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (src, 0)).1‖)) volume := by
      refine hdom_b.mono' (hFobs_aesm src) ?_
      filter_upwards [hne0] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by
        have := R10.y0Norm_nonneg (ha := ha0) (Pr := D.prof) (P := P) (M := C.M) (S.splitKernel t (src, 0)).1
        linarith only [this, norm_nonneg (S.splitKernel t (src, 0)).2,
          norm_nonneg ((P : ℂ) * S.ellCLM (S.splitKernel t (src, 0)).1)]))]
      simp only [pow_zero, one_mul]
      have h1 := mul_le_mul_of_nonneg_left (hFobs_b t ht) (Real.exp_pos (c * a * |t|)).le
      linarith only [h1]
    -- (3b) Raw burning pin `S.ellCLM (S.fieldKernelA t src) = Actual.KpinFull t h` EVERYWHERE!
    have hpin_eq : ∀ t : ℝ, S.ellCLM (S.fieldKernelA t src) =
        Actual.KpinFull canonK canonK' ν β C.M wPin t h := by
      have h1 : Actual.IsInvFourierCont
          (fun ξ : ℝ => S.ellCLM (S.artResCLM ((ξ : ℂ) * I) src))
          (fun t : ℝ => S.ellCLM (S.fieldKernelA t src)) :=
        Actual.isInvFourierCont_comp_clm S.ellCLM hA_b
      have h2 : Actual.IsInvFourierCont
          (fun ξ : ℝ => Actual.MpinArt canonK canonK' ν β C.M wPin ((ξ : ℂ) * I) h)
          (fun t : ℝ => Actual.KpinFull canonK canonK' ν β C.M wPin t h) :=
        Actual.isInvFourierCont_comp_clm
          (ContinuousLinearMap.apply ℂ ℂ h) hKpin_ifc
      have hMp_eq : (fun ξ : ℝ => S.ellCLM (S.artResCLM ((ξ : ℂ) * I) src)) =
          fun ξ : ℝ => Actual.MpinArt canonK canonK' ν β C.M wPin ((ξ : ℂ) * I) h := by
        funext ξ
        change _ = Actual.pinY0 canonK canonK' ν β C.M wPin
            (Actual.UobsArt canonK canonK' ν β C.M ((ξ : ℂ) * I) (Actual.burnOp canonK canonK' ν β h))
        rw [← hsrc_eq]
        obtain ⟨hU, hUo⟩ := hUobsArt_eq ξ src
        rw [hUo]
        exact (hpinY0_eq hU).symm
      rw [hMp_eq] at h1
      exact congrFun (Actual.isInvFourierCont_unique h1 h2)
    have hpin_mom0 := (hKpin_mom 0).1
    have hpin_mom0_le := (hKpin_mom 0).2
    have hint_pin : Integrable (fun t : ℝ =>
        Real.exp (c * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖) volume := by
      have hdom_p : Integrable (fun t : ℝ =>
          ‖h‖ * (|t| ^ (0 : ℕ) * Real.exp (c * a * |t|) *
            ‖Actual.KpinFull canonK canonK' ν β C.M wPin t‖)) volume :=
        hpin_mom0.const_mul _
      have haesm_p : AEStronglyMeasurable (fun t : ℝ =>
          Real.exp (c * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖) volume :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
          (S.ellCLM.continuous.comp_aestronglyMeasurable hA_b.1.aestronglyMeasurable).norm
      refine hdom_p.mono' haesm_p (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity), hpin_eq t, pow_zero, one_mul]
      have h1 : ‖Actual.KpinFull canonK canonK' ν β C.M wPin t h‖ ≤
          ‖Actual.KpinFull canonK canonK' ν β C.M wPin t‖ * ‖h‖ :=
        (Actual.KpinFull canonK canonK' ν β C.M wPin t).le_opNorm h
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c * a * |t|)).le
      exact h2.trans_eq (by ring)
    refine ⟨hint_b, fun t ht => ?_, hint_pin, fun t ht => ?_⟩
    · have hL1_b : (∫ s : ℝ, Real.exp (c * a * |s|) *
            (R10.y0Norm D.ha D.prof P C.M (S.splitKernel s (src, 0)).1 +
              ‖(S.splitKernel s (src, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel s (src, 0)).1‖)) ≤
          4 * (C_mom 0 * (a + 1) ^ D_N) * ‖h‖ := by
        have h1 : (∫ s : ℝ, Real.exp (c * a * |s|) *
              (R10.y0Norm D.ha D.prof P C.M (S.splitKernel s (src, 0)).1 +
                ‖(S.splitKernel s (src, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel s (src, 0)).1‖)) ≤
            ∫ s : ℝ, (4 * ‖h‖) * (|s| ^ (0 : ℕ) * Real.exp (c * a * |s|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P s‖) := by
          refine integral_mono_ae hint_b hdom_b ?_
          filter_upwards [hne0] with s hs
          simp only [pow_zero, one_mul]
          have h1' := mul_le_mul_of_nonneg_left (hFobs_b s hs) (Real.exp_pos (c * a * |s|)).le
          linarith only [h1']
        rw [integral_const_mul] at h1
        simp only [pow_zero, div_one] at hbmom0_le
        calc _ ≤ (4 * ‖h‖) * (C_mom 0 * (a + 1) ^ D_N) :=
              h1.trans (mul_le_mul_of_nonneg_left hbmom0_le (by positivity))
          _ = 4 * (C_mom 0 * (a + 1) ^ D_N) * ‖h‖ := by ring
      have hpt_b : |t| * Real.exp (b * a * |t|) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (src, 0)).1 +
            ‖(S.splitKernel t (src, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (src, 0)).1‖) ≤
          4 * (C_pt * (a + 1) ^ D_N) * ‖h‖ := by
        have h1 := mul_le_mul_of_nonneg_left (hFobs_b t ht)
          (mul_nonneg (abs_nonneg t) (Real.exp_pos (b * a * |t|)).le)
        have h2 := (hK_pt t ht).2
        calc _ ≤ (4 * ‖h‖) * (|t| * Real.exp (b * a * |t|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) := by linarith only [h1]
          _ ≤ (4 * ‖h‖) * (C_pt * (a + 1) ^ D_N) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 4 * (C_pt * (a + 1) ^ D_N) * ‖h‖ := by ring
      calc _ ≤ 4 * (C_mom 0 * (a + 1) ^ D_N) * ‖h‖ + 4 * (C_pt * (a + 1) ^ D_N) * ‖h‖ :=
            add_le_add hL1_b hpt_b
        _ = (4 * (C_mom 0 + C_pt) * (a + 1) ^ D_N) * ‖h‖ := by ring
        _ ≤ N.eval a * ‖h‖ := mul_le_mul_of_nonneg_right hN_ge_burn (norm_nonneg h)
    · have hL1_p : (∫ s : ℝ, Real.exp (c * a * |s|) * ‖S.ellCLM (S.fieldKernelA s src)‖) ≤
          (C_mom 0 * (a + 1) ^ D_N / P) * ‖h‖ := by
        have h1 : (∫ s : ℝ, Real.exp (c * a * |s|) * ‖S.ellCLM (S.fieldKernelA s src)‖) ≤
            ∫ s : ℝ, ‖h‖ * (|s| ^ (0 : ℕ) * Real.exp (c * a * |s|) *
              ‖Actual.KpinFull canonK canonK' ν β C.M wPin s‖) := by
          refine integral_mono hint_pin (hpin_mom0.const_mul _) fun s => ?_
          rw [hpin_eq s, pow_zero, one_mul]
          have h1' : ‖Actual.KpinFull canonK canonK' ν β C.M wPin s h‖ ≤
              ‖Actual.KpinFull canonK canonK' ν β C.M wPin s‖ * ‖h‖ :=
            (Actual.KpinFull canonK canonK' ν β C.M wPin s).le_opNorm h
          have h2' := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (c * a * |s|)).le
          exact h2'.trans_eq (by ring)
        rw [integral_const_mul] at h1
        simp only [pow_zero, mul_one] at hpin_mom0_le
        calc _ ≤ ‖h‖ * (C_mom 0 * (a + 1) ^ D_N / P) :=
              h1.trans (mul_le_mul_of_nonneg_left hpin_mom0_le (norm_nonneg h))
          _ = (C_mom 0 * (a + 1) ^ D_N / P) * ‖h‖ := by ring
      have hpt_p : |t| * Real.exp (b * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖ ≤
          (C_pt * (a + 1) ^ D_N / P) * ‖h‖ := by
        rw [hpin_eq t]
        have h1 : ‖Actual.KpinFull canonK canonK' ν β C.M wPin t h‖ ≤
            ‖Actual.KpinFull canonK canonK' ν β C.M wPin t‖ * ‖h‖ :=
          (Actual.KpinFull canonK canonK' ν β C.M wPin t).le_opNorm h
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (abs_nonneg t) (Real.exp_pos (b * a * |t|)).le)
        have h3 := hKpin_pt t ht
        calc _ ≤ ‖h‖ * (|t| * Real.exp (b * a * |t|) *
              ‖Actual.KpinFull canonK canonK' ν β C.M wPin t‖) :=
            h2.trans_eq (by ring)
          _ ≤ ‖h‖ * (C_pt * (a + 1) ^ D_N / P) := mul_le_mul_of_nonneg_left h3 (norm_nonneg h)
          _ = (C_pt * (a + 1) ^ D_N / P) * ‖h‖ := by ring
      have hN_ge_pin : (C_mom 0 + C_pt) * (a + 1) ^ D_N ≤ N.eval a := by
        have hpos : 0 ≤ (C_mom 0 + C_pt) * (a + 1) ^ D_N := by have := hCm0 0; positivity
        linarith only [hN_ge_burn, hpos]
      calc _ ≤ (C_mom 0 * (a + 1) ^ D_N / P) * ‖h‖ + (C_pt * (a + 1) ^ D_N / P) * ‖h‖ :=
            add_le_add hL1_p hpt_p
        _ = ((C_mom 0 + C_pt) * (a + 1) ^ D_N) / P * ‖h‖ := by ring
        _ ≤ N.eval a / P * ‖h‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN_ge_pin hP0.le) (norm_nonneg h)

/-! #### Concrete instantiations of ALL FOUR delivered theorems of `DynVIIB1.lean` on `canonPF` -/

/-- Concrete instantiation of **#54 Lemma `uc8:trick`** on `canonPF` (zero remaining `Need.*`). -/
theorem canonPF_uc8_trick {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    uc8_trick_statement' (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) :=
  ThermoBlowup.Dyn.VIIB.uc8_trick_of _ (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved _)

/-- Concrete instantiation of **#42 Lemma `uc8:laplace`** on `canonPF` (zero remaining `Need.*`). -/
theorem canonPF_uc8_laplace {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    uc8_laplace_statement' (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) :=
  ThermoBlowup.Dyn.VIIB.uc8_laplace_of _ (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved _)

/-- Concrete instantiation of **#43 Lemma `uc8:rawobs`** on `canonPF` (zero remaining `Need.*`). -/
theorem canonPF_uc8_rawobs {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_ak : ℝ) (_ : 0 < ε_ak) (hε_le : ε_ak ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_ak)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        uc8_rawobs_statement'
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) C := by
  obtain ⟨ε_ak, hε_pos, hε_le, hfk⟩ := canonPF_artificialv4_fullkernel hwPin C
  exact ⟨ε_ak, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin =>
    ThermoBlowup.Dyn.VIIB.uc8_rawobs_of _ C (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved _)
      (hfk hL1 hL2 hβ₁ hpin)⟩

/-- Concrete instantiation of **#44 Lemma `uc8:Sj`** on `canonPF` (zero remaining `Need.*`). -/
theorem canonPF_uc8_Sj {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_sj : ℝ) (_ : 0 < ε_sj) (hε_le : ε_sj ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_sj)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        uc8_Sj_statement'
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) C := by
  obtain ⟨ε_k, hε_k, hε_k_le, hkern⟩ := canonPF_frozenallv4_kernel
  obtain ⟨ε_ak, hε_ak, hε_ak_le, hfk⟩ := canonPF_artificialv4_fullkernel hwPin C
  set ε_sj : ℝ := min ε_k ε_ak
  have hε_pos : 0 < ε_sj := lt_min hε_k hε_ak
  have hε_le : ε_sj ≤ canonEpsStar := le_trans (min_le_left _ _) hε_k_le
  refine ⟨ε_sj, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin => ?_⟩
  have hL2k : ν⁻¹ < 1 + ε_k := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_left _ _))
  have hL2ak : ν⁻¹ < 1 + ε_ak := lt_of_lt_of_le hL2 (add_le_add le_rfl (min_le_right _ _))
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  exact ThermoBlowup.Dyn.VIIB.uc8_Sj_of _ C (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved _)
    (canonPF_frozenallv4_five hL1 hL2c hwPin hβ₁ hpin)
    (hkern hL1 hL2k hwPin hβ₁ hpin)
    (hfk hL1 hL2ak hβ₁ hpin)

end ArtificialFullKernelNeed

/-! ### Section 6: Repaired `prelowv4_circle_bounds` (adding missing `IsPrepFinite`) -/

section PrelowCircleNeed

set_option maxHeartbeats 1600000 in
/-- **Repaired `DynVIIA3.Need.prelowv4_circle_bounds` (adding `IsPrepFinite P C.Jsp C.Kout gu gv`)**:
NOTE: `DynVIIA3.Need.prelowv4_circle_bounds` omitted `IsPrepFinite P C.Jsp C.Kout gu gv`; without it,
an `L²`-integrable unbounded spike at `0` forces Lean's `Real.sSup` on `[0, 3]` to return `0`,
making the unguarded statement false. With `IsPrepFinite P C.Jsp C.Kout gu gv` added (which holds
for every prepared source in Track EVIIA), the circle resolvent and prepared-observation bounds
hold cleanly for `canonPF_of_framePin_ne_zero` at `ε = 1 / 4`. -/
theorem canonPF_prelowv4_circle_bounds_of_isPrepFinite
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (C : CutsData) :
    let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
    ∃ (ε : ℝ) (N₀ : PosPoly) (β₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 4 ∧ β₁ ≤ β₀ ∧
      ∀ β (hβ : β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        ∀ j ∈ frameModes,
          sphere (S.eig j : ℂ) (ε * a) ⊆ nonEig D.linOp ∧
          ∀ ζ ∈ sphere (S.eig j : ℂ) (ε * a),
            ‖D.res ζ‖ ≤ N₀.eval a ∧
            ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
              (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
              (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
              IsPrepFinite P C.Jsp C.Kout gu gv →
              R10.y0Norm D.ha D.prof P C.M
                  (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g)) +
                ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g)‖ ≤
                N₀.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hKout_nn : 0 ≤ C.Kout := by
    have h1 := C.hKout_eq
    have h2 : 0 < C.Kin := lt_trans (lt_trans (by linarith [C.hKf]) C.hK0)
      (lt_trans C.hK01 C.hKin_gt_K1)
    linarith only [h1, h2, abs_nonneg innerC0]
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  -- Thick compact annulus around `{1, 2}` covering both `sphere (λ_1/a) (1/4)` and `sphere (λ_2/a) (1/4)`
  let 𝒵 : Set ℂ :=
    ({z : ℂ | (1 / 8 : ℝ) ≤ ‖z - 1‖ ∧ ‖z - 1‖ ≤ 3 / 8} ∪
     {z : ℂ | (1 / 8 : ℝ) ≤ ‖z - 2‖ ∧ ‖z - 2‖ ≤ 3 / 8})
  have h𝒵_c : IsCompact 𝒵 := by
    have h1 : IsCompact {z : ℂ | (1 / 8 : ℝ) ≤ ‖z - 1‖ ∧ ‖z - 1‖ ≤ 3 / 8} :=
      (isCompact_closedBall (1 : ℂ) (3 / 8)).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
          (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const))
        fun z hz => by rw [mem_closedBall, dist_eq_norm]; exact hz.2
    have h2 : IsCompact {z : ℂ | (1 / 8 : ℝ) ≤ ‖z - 2‖ ∧ ‖z - 2‖ ≤ 3 / 8} :=
      (isCompact_closedBall (2 : ℂ) (3 / 8)).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
          (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const))
        fun z hz => by rw [mem_closedBall, dist_eq_norm]; exact hz.2
    exact h1.union h2
  have h𝒵_sub : ∀ ζ ∈ 𝒵, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    rcases hζ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hre : |ζ.re - 1| ≤ 3 / 8 := by
        have := Complex.abs_re_le_norm (ζ - 1); simpa using this.trans hhi
      refine ⟨by linarith only [(abs_le.mp hre).1], ?_, ?_, ?_⟩
      · intro h0; rw [h0] at hre; norm_num at hre
      · intro h1; rw [h1, sub_self, norm_zero] at hlo; norm_num at hlo
      · intro h2; rw [h2] at hre; norm_num at hre
    · have hre : |ζ.re - 2| ≤ 3 / 8 := by
        have := Complex.abs_re_le_norm (ζ - 2); simpa using this.trans hhi
      refine ⟨by linarith only [(abs_le.mp hre).1], ?_, ?_, ?_⟩
      · intro h0; rw [h0] at hre; norm_num at hre
      · intro h1; rw [h1] at hre; norm_num at hre
      · intro h2; rw [h2, sub_self, norm_zero] at hlo; norm_num at hlo
  obtain ⟨δ_th, C_Q, C_pin, D_pin, _, _, β_pre, hδ_th, hCQ, hCpin, hDpin, _, _, _, hpre⟩ :=
    canonPF'_prelow (M := C.M) (H := C.H) (J := C.Jsp) (Kg := C.Kout) (C_N := 1) (D_N := 0)
      (ρ := 1 / 64) hL1 hL2 hwPin h𝒵_c h𝒵_sub (by norm_num) (by norm_num)
      C.hM_pos.le C.hH hJsp_nn hKout_nn zero_le_one le_rfl
  obtain ⟨KR, DR, hKR, hDR, β_fl, hfl⟩ :=
    fixedlowv4_resolvent_annulus_family canonColdFamily (ν := ν) (ρ := 1 / 8) (B := 3 / 2)
      (ε := 1 / 8) hν1 hν2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, β5, _, _, _, hfive⟩ := canonPF_frozenallv4_five hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨β2t, _, hβ2t⟩ := canonPF_prelowv4_lambda2_asymp hL1 hL2 hwPin hβ₁ hpin (1 / 20) (by norm_num)
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := max 10 (C.Kout + 2)) (le_max_left _ _)
  obtain ⟨β_Plg, hβ_Plg⟩ := eventually_mul_refA_le_refP hν1 hν2
    (C_big := max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp))
    (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  set C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by dsimp only [C_mol]; positivity
  set C_tot : ℝ := max (KR + 1) (C_mol * (C_Q + C_pin) + 1)
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set N₀ : PosPoly := PosPoly.oneAddPow C_tot hCtot_pos (max (Nat.ceil DR) (Nat.ceil D_pin))
  set β₀ : ℝ := max (max (max β₁ β_pre) (max β_fl β5)) (max (max βB β_Plg) β2t)
  refine ⟨1 / 4, N₀, β₀, by norm_num, le_rfl,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs j hj => ?_⟩
  have hβ_pre' : β_pre ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβs)
  have hβ_fl' : β_fl ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβ5' : β5 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβB' : βB ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβs))
  have hβPlg' : β_Plg ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβs))
  have hβ2t' : β2t ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβs)
  have hβc : canonBetaMin ν ≤ β := hβ₁.trans hβ
  let a := refA ν β
  let P := refP ν β
  let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, hlogP_le, _, _, _, _, _, _, _⟩ :=
    hB β hβB' ν ⟨hν1, hν2.le⟩
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP1 : 1 < P := by linarith only [hP8]
  obtain ⟨_, _, _, _, _, _, h1_lo, h1_hi, _, _, _, _, _⟩ := hfive β hβ hβ5'
  have h2_tight : |S.eig .frame2 / a - 2| ≤ 1 / 10 := by
    have h := hβ2t β hβ hβ2t'
    have heq : S.eig .frame2 / a - 2 = 2 * (S.eig .frame2 / (2 * a) - 1) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h]
  obtain ⟨_, _, _, _, _, _, hprep_all⟩ := hpre β hβc hβ_pre'
  obtain ⟨ha_fl, Pr_fl, R_fl, hPE_fl, hPμ_fl, hPF_fl, HR_fl, hfl_pts⟩ := hfl β hβ_fl'
  have hL_fl : coupledLin ha_fl D.hν1 D.hν2 Pr_fl.Vm Pr_fl.Bm
      (Pr_fl.Cm (lt_of_lt_of_le (by norm_num) D.hν1))
      (Pr_fl.Rm (lt_of_lt_of_le (by norm_num) D.hν1)) = D.linOp :=
    Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha_fl hPE_fl hPμ_fl hPF_fl
  rw [hL_fl] at HR_fl
  -- Geometry: for every `ζ ∈ sphere (S.eig j) (a / 4)`, `w := ζ / a ∈ 𝒵` and `b := w / 2 ∈ lowAnnulus`
  have hgeom : ∀ ζ ∈ sphere (S.eig j : ℂ) ((1 / 4 : ℝ) * a),
      let w : ℂ := ζ / (a : ℂ)
      let b : ℂ := w / 2
      w ∈ 𝒵 ∧ b ∈ lowAnnulus (1 / 8) (3 / 2) ∧ (1 / 16 : ℝ) ≤ ‖b - 1 / 2‖ ∧ (1 / 16 : ℝ) ≤ ‖b - 1‖ := by
    intro ζ hζ w b
    have hζ_d : ‖ζ - (S.eig j : ℂ)‖ = (1 / 4 : ℝ) * a := by simpa [mem_sphere_iff_norm] using hζ
    have hw_d : ‖w - ((S.eig j / a : ℝ) : ℂ)‖ = 1 / 4 := by
      have h1 : w - ((S.eig j / a : ℝ) : ℂ) = (ζ - (S.eig j : ℂ)) / (a : ℂ) := by
        dsimp only [w]; push_cast; ring
      rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, hζ_d]
      field_simp [ha0.ne']
    have hmem_frame : j = .frame1 ∨ j = .frame2 := by simpa [frameModes] using hj
    rcases hmem_frame with rfl | rfl
    · have hlam : |S.eig .frame1 / a - 1| ≤ 1 / 10 := by
        rw [abs_le]
        constructor
        · have := (le_div_iff₀ ha0).mpr (by linarith only [h1_lo] : (9 / 10 : ℝ) * a ≤ S.eig .frame1)
          linarith only [this]
        · have := (div_le_iff₀ ha0).mpr (by linarith only [h1_hi] : S.eig .frame1 ≤ (11 / 10 : ℝ) * a)
          linarith only [this]
      have hd1_lo : 1 / 8 ≤ ‖w - 1‖ := by
        have htri2 := norm_sub_norm_le (w - ((S.eig .frame1 / a : ℝ) : ℂ)) (1 - ((S.eig .frame1 / a : ℝ) : ℂ))
        have hsub : w - ((S.eig .frame1 / a : ℝ) : ℂ) - (1 - ((S.eig .frame1 / a : ℝ) : ℂ)) = w - 1 := by ring
        rw [hsub, hw_d] at htri2
        have hnorm_l : ‖(1 : ℂ) - ((S.eig .frame1 / a : ℝ) : ℂ)‖ ≤ 1 / 10 := by
          rw [show (1 : ℂ) - ((S.eig .frame1 / a : ℝ) : ℂ) = (((1 - S.eig .frame1 / a : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact hlam
        linarith only [htri2, hnorm_l]
      have hd1_hi : ‖w - 1‖ ≤ 3 / 8 := by
        have htri := norm_add_le (w - ((S.eig .frame1 / a : ℝ) : ℂ)) (((S.eig .frame1 / a : ℝ) : ℂ) - 1)
        have hadd : w - ((S.eig .frame1 / a : ℝ) : ℂ) + (((S.eig .frame1 / a : ℝ) : ℂ) - 1) = w - 1 := by ring
        rw [hadd, hw_d] at htri
        have hnorm_l : ‖((S.eig .frame1 / a : ℝ) : ℂ) - 1‖ ≤ 1 / 10 := by
          rw [show ((S.eig .frame1 / a : ℝ) : ℂ) - 1 = (((S.eig .frame1 / a - 1 : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]
          exact hlam
        linarith only [htri, hnorm_l]
      have hw_re : 5 / 8 ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - 1)).trans hd1_hi
        simp only [Complex.sub_re, Complex.one_re] at this; linarith only [(abs_le.mp this).1]
      have hw_norm_hi : ‖w‖ ≤ 11 / 8 := by
        have h1 := norm_add_le (w - 1) 1; simp only [sub_add_cancel, norm_one] at h1
        linarith only [h1, hd1_hi]
      have hw_norm_lo : 5 / 8 ≤ ‖w‖ := hw_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm w))
      have hb_norm : ‖b‖ = ‖w‖ / 2 := by dsimp only [b]; rw [norm_div, Complex.norm_ofNat]
      have hb_re : b.re = w.re / 2 := by dsimp only [b]; simp
      have hb1 : ‖b - 1 / 2‖ = ‖w - 1‖ / 2 := by
        dsimp only [b]; rw [show w / 2 - 1 / 2 = (w - 1) / 2 by ring, norm_div, Complex.norm_ofNat]
      have hb2 : ‖b - 1‖ = ‖w - 2‖ / 2 := by
        dsimp only [b]; rw [show w / 2 - 1 = (w - 2) / 2 by ring, norm_div, Complex.norm_ofNat]
      have hw2_lo : 5 / 8 ≤ ‖w - 2‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (w - 1)
        rw [norm_one, show (1 : ℂ) - (w - 1) = -(w - 2) by ring, norm_neg] at htri
        linarith only [htri, hd1_hi]
      refine ⟨Or.inl ⟨hd1_lo, hd1_hi⟩, ⟨by linarith only [hb_re, hw_re],
        by linarith only [hb_norm, hw_norm_lo], by linarith only [hb_norm, hw_norm_hi]⟩,
        by linarith only [hb1, hd1_lo], by linarith only [hb2, hw2_lo]⟩
    · have hd2_lo : 1 / 8 ≤ ‖w - 2‖ := by
        have htri2 := norm_sub_norm_le (w - ((S.eig .frame2 / a : ℝ) : ℂ)) (2 - ((S.eig .frame2 / a : ℝ) : ℂ))
        have hsub : w - ((S.eig .frame2 / a : ℝ) : ℂ) - (2 - ((S.eig .frame2 / a : ℝ) : ℂ)) = w - 2 := by ring
        rw [hsub, hw_d] at htri2
        have hnorm_l : ‖(2 : ℂ) - ((S.eig .frame2 / a : ℝ) : ℂ)‖ ≤ 1 / 10 := by
          rw [show (2 : ℂ) - ((S.eig .frame2 / a : ℝ) : ℂ) = (((2 - S.eig .frame2 / a : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact h2_tight
        linarith only [htri2, hnorm_l]
      have hd2_hi : ‖w - 2‖ ≤ 3 / 8 := by
        have htri := norm_add_le (w - ((S.eig .frame2 / a : ℝ) : ℂ)) (((S.eig .frame2 / a : ℝ) : ℂ) - 2)
        have hadd : w - ((S.eig .frame2 / a : ℝ) : ℂ) + (((S.eig .frame2 / a : ℝ) : ℂ) - 2) = w - 2 := by ring
        rw [hadd, hw_d] at htri
        have hnorm_l : ‖((S.eig .frame2 / a : ℝ) : ℂ) - 2‖ ≤ 1 / 10 := by
          rw [show ((S.eig .frame2 / a : ℝ) : ℂ) - 2 = (((S.eig .frame2 / a - 2 : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]
          exact h2_tight
        linarith only [htri, hnorm_l]
      have hw_re : 13 / 8 ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - 2)).trans hd2_hi
        simp only [Complex.sub_re, Complex.re_ofNat] at this; linarith only [(abs_le.mp this).1]
      have hw_norm_hi : ‖w‖ ≤ 19 / 8 := by
        have h1 := norm_add_le (w - 2) 2; simp only [sub_add_cancel, Complex.norm_ofNat] at h1
        linarith only [h1, hd2_hi]
      have hw_norm_lo : 13 / 8 ≤ ‖w‖ := hw_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm w))
      have hb_norm : ‖b‖ = ‖w‖ / 2 := by dsimp only [b]; rw [norm_div, Complex.norm_ofNat]
      have hb_re : b.re = w.re / 2 := by dsimp only [b]; simp
      have hb1 : ‖b - 1 / 2‖ = ‖w - 1‖ / 2 := by
        dsimp only [b]; rw [show w / 2 - 1 / 2 = (w - 1) / 2 by ring, norm_div, Complex.norm_ofNat]
      have hb2 : ‖b - 1‖ = ‖w - 2‖ / 2 := by
        dsimp only [b]; rw [show w / 2 - 1 = (w - 2) / 2 by ring, norm_div, Complex.norm_ofNat]
      have hw1_lo : 5 / 8 ≤ ‖w - 1‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (w - 2)
        rw [norm_one, show (1 : ℂ) - (w - 2) = -(w - 3) by ring] at htri
        have htri' := norm_sub_norm_le (1 : ℂ) (-(w - 2))
        rw [norm_one, norm_neg, show (1 : ℂ) - -(w - 2) = w - 1 by ring] at htri'
        linarith only [htri', hd2_hi]
      refine ⟨Or.inr ⟨hd2_lo, hd2_hi⟩, ⟨by linarith only [hb_re, hw_re],
        by linarith only [hb_norm, hw_norm_lo], by linarith only [hb_norm, hw_norm_hi]⟩,
        by linarith only [hb1, hw1_lo], by linarith only [hb2, hd2_lo]⟩
  have h1a : 1 ≤ 1 + a := by linarith only [ha0]
  have hN0_eval : N₀.eval a = C_tot * (1 + a) ^ max (Nat.ceil DR) (Nat.ceil D_pin) :=
    PosPoly.eval_oneAddPow C_tot hCtot_pos _ a
  have ha_pow_le : ∀ {r : ℝ}, 0 ≤ r → a ^ r ≤ (1 + a) ^ Nat.ceil r := fun {r} hr => by
    calc a ^ r ≤ (1 + a) ^ r := Real.rpow_le_rpow ha0.le (by linarith) hr
      _ ≤ (1 + a) ^ (Nat.ceil r : ℝ) := Real.rpow_le_rpow_of_exponent_le h1a (Nat.le_ceil r)
      _ = (1 + a) ^ Nat.ceil r := Real.rpow_natCast (1 + a) (Nat.ceil r)
  have hci : innerC0 < P + C.M * Real.log P := by
    have h1 : (C.M + 2 * C.Kout + |innerC0| + 10) * a ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le) (hβ_Plg β hβPlg')
    have h2 : innerC0 ≤ |innerC0| := le_abs_self _
    have h3 : 0 ≤ C.M * Real.log P := mul_nonneg C.hM_pos.le (Real.log_nonneg hP1.le)
    nlinarith only [h1, h2, h3, ha1, C.hM_pos, hKout_nn, abs_nonneg innerC0]
  have hxc_pos : 0 < cutPoint C.Kout P := by
    unfold cutPoint
    have h1 : |innerC0| ≤ 2 := abs_innerC0_le_two
    have h2 : 0 ≤ C.Kout * Real.log P := mul_nonneg hKout_nn (Real.log_nonneg hP1.le)
    have h3 : innerC0 < P := by linarith only [h1, le_abs_self innerC0, hP8]
    rw [show (1 : ℝ) + (C.Kout * Real.log P - innerC0) / P =
      (P - innerC0 + C.Kout * Real.log P) / P by field_simp [hP0.ne']; ring]
    exact div_pos (by linarith only [h2, h3]) hP0
  have hxc_le2 : cutPoint C.Kout P ≤ 2 := by
    unfold cutPoint
    have h1 : (C.M + 2 * C.Kout + |innerC0| + 10) * a ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le) (hβ_Plg β hβPlg')
    have h2 : C.Kout * Real.log P - innerC0 ≤ P := by
      have h3 : -innerC0 ≤ |innerC0| := neg_le_abs _
      have h4 : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
      nlinarith only [h1, h3, h4, ha1, C.hM_pos, hKout_nn, abs_nonneg innerC0]
    have hdiv : (C.Kout * Real.log P - innerC0) / P ≤ 1 := (div_le_one hP0).mpr h2
    linarith only [hdiv]
  have h5J : 5 ^ C.Jsp ≤ P ^ C.H := by
    have h1 : 5 ^ C.Jsp ≤ P := by
      have h := hβ_Plg β hβPlg'
      have hle : 5 ^ C.Jsp ≤ max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp) := le_max_right _ _
      nlinarith only [h, hle, ha1, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) C.Jsp]
    calc 5 ^ C.Jsp ≤ P := h1
      _ = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ P ^ C.H := Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith [C.hH])
  -- Assemble sphere inclusion + resolvent norm + prepared observation bound
  have hsph_sub : sphere (S.eig j : ℂ) ((1 / 4 : ℝ) * a) ⊆ nonEig D.linOp := by
    intro ζ hζ
    obtain ⟨_, hb_ann, hb1, hb2⟩ := hgeom ζ hζ
    have h2ab : 2 * (a : ℂ) * (ζ / (a : ℂ) / 2) = ζ := by
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
      field_simp [ha_ne]
    have h := (hfl_pts (ζ / (a : ℂ) / 2) hb_ann (by norm_num; exact hb1) (by norm_num; exact hb2)).1
    rw [hL_fl] at h
    change 2 * (a : ℂ) * (ζ / (a : ℂ) / 2) ∈ nonEig D.linOp at h
    rwa [h2ab] at h
  refine ⟨hsph_sub, fun ζ hζ => ?_⟩
  obtain ⟨hw_mem, hb_ann, hb1, hb2⟩ := hgeom ζ hζ
  have h2ab : 2 * (a : ℂ) * (ζ / (a : ℂ) / 2) = ζ := by
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    field_simp [ha_ne]
  have hζ_nonEig : ζ ∈ nonEig D.linOp := hsph_sub hζ
  refine ⟨?_, ?_⟩
  · -- (1) `‖D.res ζ‖ ≤ N₀.eval a`
    have hfl_n := (hfl_pts (ζ / (a : ℂ) / 2) hb_ann (by norm_num; exact hb1) (by norm_num; exact hb2)).2
    change ‖R_fl (2 * (a : ℂ) * (ζ / (a : ℂ) / 2))‖ ≤ KR * a ^ DR at hfl_n
    rw [h2ab, res_eq_of_isResolventOn D HR_fl hζ_nonEig] at hfl_n
    refine hfl_n.trans ?_
    rw [hN0_eval]
    calc KR * a ^ DR ≤ C_tot * (1 + a) ^ Nat.ceil DR :=
          mul_le_mul (le_trans (by linarith) (le_max_left _ _)) (ha_pow_le hDR) (by positivity) hCtot_pos.le
      _ ≤ C_tot * (1 + a) ^ max (Nat.ceil DR) (Nat.ceil D_pin) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1a (le_max_left _ _)) hCtot_pos.le
  · -- (2) Prepared observation bound via `canonPF'_prelow` + Section 4 split-mollification + LSC
    intro g gu gv hgu_ae hgv_ae hfin
    set ng : ℝ := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    obtain ⟨gseq, hg_lim, hg_prep⟩ :=
      prepared_approx_of_isPrepFinite ha0 hP1.le hJsp_nn hxc_pos hxc_le2 h5J hgu_ae hgv_ae hfin
    have hng_nn : 0 ≤ ng := by
      have h := (hg_prep 0).hnorm_fst
      have h1 : 0 ≤ C_mol * ng / √P := le_trans (norm_nonneg _) h
      have h2 : 0 ≤ C_mol * ng := (div_nonneg_iff.mp h1).resolve_right
        (fun hc => by linarith [Real.sqrt_pos.mpr hP0, hc.2]) |>.1
      exact nonneg_of_mul_nonneg_right h2 hCmol_pos
    rcases eq_or_lt_of_le hng_nn with hng0 | hng_pos
    · have hg0 : g = 0 := by
        have h1 : ∀ n, gseq n = 0 := fun n => by
          have hp := hg_prep n
          have h1' : ‖(gseq n).1‖ ≤ 0 := by
            have := hp.hnorm_fst
            change ‖(gseq n).1‖ ≤ (2 + 2 ^ C.Jsp) * ng / √P at this
            simpa [← hng0] using this
          have h2' : ‖(gseq n).2‖ ≤ 0 := by
            have := hp.hnorm_snd
            change ‖(gseq n).2‖ ≤ (2 + 2 ^ C.Jsp) * ng / √P at this
            simpa [← hng0] using this
          exact Prod.ext (norm_eq_zero.mp (le_antisymm h1' (norm_nonneg _)))
            (norm_eq_zero.mp (le_antisymm h2' (norm_nonneg _)))
        have hl0 : Tendsto gseq atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun n => (h1 n).symm
        exact tendsto_nhds_unique hg_lim hl0
      rw [hg0, map_zero]
      have h0dom : R10.pairFormDomain D.ha (0 : H2Space a) :=
        R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
      have hpin0 : R10.pinX D.ha wPin P (profW' ν β) (0 : H2Space a) = 0 := by
        rw [R10.pinX_eq_pinCLM hP0 hwPin.1.continuous hwPin.2.1 h0dom.2, map_zero]
      have hproj0 : R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (0 : H2Space a) = 0 := by
        unfold R10.pinProj; rw [hpin0, zero_smul, sub_zero]
      rw [hproj0, hpin0, norm_zero, add_zero]
      have hy00 : R10.y0Norm D.ha D.prof P C.M (0 : H2Space a) = 0 := by
        have h := Actual.y0Norm_le_two_mul_norm_toY0 (M := C.M) (Pr := D.prof) (hP0 := hP0) h0dom
        have hto0 : Actual.toY0 (M := C.M) D.ha D.prof hP0 (0 : H2Space a) h0dom = 0 := by
          have h1 := Actual.toY0_smul (M := C.M) (Pr := D.prof) (hP0 := hP0) (0 : ℂ) h0dom
          simpa using h1
        rw [hto0, norm_zero, mul_zero] at h
        exact le_antisymm h (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) (0 : H2Space a))
      rw [hy00, ← hng0, mul_zero]
    -- Main case `0 < ng`: rescale each `gseq n` by `(C_mol * ng)⁻¹` to enter the unit `PreparedLow` ball!
    have hcm_pos : 0 < C_mol * ng := mul_pos hCmol_pos hng_pos
    have hbound_n : ∀ n : ℕ,
        R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ (gseq n))) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ (gseq n))‖ ≤
          N₀.eval a * P⁻¹ * ng := by
      intro n
      set c_sc : ℝ := (C_mol * ng)⁻¹
      have hc_pos : 0 < c_sc := inv_pos.mpr hcm_pos
      let gn' : H2Space a := (c_sc : ℂ) • gseq n
      have hgn'_prep : R10.PreparedLow P C.H C.Jsp C.Kout (1 * a ^ (0 : ℝ)) gn' := by
        simp only [Real.rpow_zero, mul_one]
        obtain ⟨⟨gu', gv', hcu', hcv', haeu', haev', hcomp', htail'⟩, hn1', hn2'⟩ := hg_prep n
        refine ⟨⟨fun x => (c_sc : ℂ) * gu' x, fun x => (c_sc : ℂ) * gv' x,
          continuousOn_const.mul hcu', continuousOn_const.mul hcv', ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_smul (c_sc : ℂ) (gseq n).1, haeu'] with x h1 h2
          dsimp only [gn']; rw [Prod.smul_fst, h1, Pi.smul_apply, smul_eq_mul, h2]
        · filter_upwards [Lp.coeFn_smul (c_sc : ℂ) (gseq n).2, haev'] with x h1 h2
          dsimp only [gn']; rw [Prod.smul_snd, h1, Pi.smul_apply, smul_eq_mul, h2]
        · intro x hx
          have hc1 : c_sc * (C_mol * ng) = 1 := inv_mul_cancel₀ hcm_pos.ne'
          constructor
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
            exact (mul_le_mul_of_nonneg_left (hcomp' x hx).1 hc_pos.le).trans_eq hc1
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
            exact (mul_le_mul_of_nonneg_left (hcomp' x hx).2 hc_pos.le).trans_eq hc1
        · intro x hx0 hxt
          have hc1 : c_sc * (C_mol * ng) = 1 := inv_mul_cancel₀ hcm_pos.ne'
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          calc c_sc * ‖gu' x‖ ≤ c_sc * (C_mol * ng * P ^ (-C.H) * (1 + x) ^ C.Jsp) :=
                mul_le_mul_of_nonneg_left (htail' x hx0 hxt) hc_pos.le
            _ = (c_sc * (C_mol * ng)) * P ^ (-C.H) * (1 + x) ^ C.Jsp := by ring
            _ = 1 * P ^ (-C.H) * (1 + x) ^ C.Jsp := by rw [hc1]
        · show ‖(c_sc : ℂ) • (gseq n).1‖ ≤ 1 / √P
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          calc c_sc * ‖(gseq n).1‖ ≤ c_sc * (C_mol * ng / √P) :=
                mul_le_mul_of_nonneg_left hn1' hc_pos.le
            _ = (c_sc * (C_mol * ng)) / √P := by ring
            _ = 1 / √P := by rw [inv_mul_cancel₀ hcm_pos.ne']
        · show ‖(c_sc : ℂ) • (gseq n).2‖ ≤ 1 / √P
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          calc c_sc * ‖(gseq n).2‖ ≤ c_sc * (C_mol * ng / √P) :=
                mul_le_mul_of_nonneg_left hn2' hc_pos.le
            _ = (c_sc * (C_mol * ng)) / √P := by ring
            _ = 1 / √P := by rw [inv_mul_cancel₀ hcm_pos.ne']
      have hw_th : ζ / (a : ℂ) ∈ Metric.thickening δ_th 𝒵 :=
        Metric.self_subset_thickening hδ_th 𝒵 hw_mem
      have haz : (a : ℂ) * (ζ / (a : ℂ)) = ζ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha0.ne')
      obtain ⟨_, hdom', hbd'⟩ := (hprep_all gn' hgn'_prep).1 (ζ / (a : ℂ)) hw_th
      rw [haz] at hdom' hbd'
      change R10.pairFormDomain D.ha (D.res ζ gn') at hdom'
      change R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ gn')) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ gn')‖ ≤ (C_Q + C_pin) * a ^ D_pin / P at hbd'
      -- Rescale back by `C_mol * ng`
      have hres_eq : D.res ζ (gseq n) = ((C_mol * ng : ℝ) : ℂ) • D.res ζ gn' := by
        dsimp only [gn']; rw [map_smul, smul_smul]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hcm_pos.ne', Complex.ofReal_one, one_smul]
      have hpin_eq : R10.pinX D.ha wPin P (profW' ν β) (D.res ζ (gseq n)) =
          ((C_mol * ng : ℝ) : ℂ) * R10.pinX D.ha wPin P (profW' ν β) (D.res ζ gn') := by
        have hdom_n := R10.pairFormDomain.of_ouDomain (D.hres.mem ζ hζ_nonEig (gseq n))
        rw [R10.pinX_eq_pinCLM hP0 hwPin.1.continuous hwPin.2.1 hdom_n.2,
          R10.pinX_eq_pinCLM hP0 hwPin.1.continuous hwPin.2.1 hdom'.2, hres_eq, map_smul, smul_eq_mul]
      have hproj_eq : R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ (gseq n)) =
          ((C_mol * ng : ℝ) : ℂ) •
            R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ gn') := by
        unfold R10.pinProj; rw [hpin_eq, hres_eq, smul_sub, smul_smul]
      have hproj_dom' : R10.pairFormDomain D.ha
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ gn')) :=
        hdom'.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)
      have hy0_sc := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP0
        ((C_mol * ng : ℝ) : ℂ) hproj_dom'
      rw [← hproj_eq, Complex.norm_real, Real.norm_of_nonneg hcm_pos.le] at hy0_sc
      have hpin_sc : ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ (gseq n))‖ =
          (C_mol * ng) * ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ gn')‖ := by
        rw [hpin_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcm_pos.le]
      have hsum_sc : R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ (gseq n))) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ (gseq n))‖ ≤
          (C_mol * ng) * ((C_Q + C_pin) * a ^ D_pin / P) := by
        have h1 := mul_le_mul_of_nonneg_left hbd' hcm_pos.le
        linarith only [hy0_sc, hpin_sc, h1]
      refine hsum_sc.trans ?_
      have hC_le : C_mol * (C_Q + C_pin) * a ^ D_pin ≤ N₀.eval a := by
        rw [hN0_eval]
        calc C_mol * (C_Q + C_pin) * a ^ D_pin
            ≤ C_tot * (1 + a) ^ Nat.ceil D_pin :=
              mul_le_mul (le_trans (by linarith) (le_max_right _ _)) (ha_pow_le hDpin) (by positivity) hCtot_pos.le
          _ ≤ C_tot * (1 + a) ^ max (Nat.ceil DR) (Nat.ceil D_pin) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1a (le_max_right _ _)) hCtot_pos.le
      calc (C_mol * ng) * ((C_Q + C_pin) * a ^ D_pin / P)
          = (C_mol * (C_Q + C_pin) * a ^ D_pin) * P⁻¹ * ng := by ring
        _ ≤ N₀.eval a * P⁻¹ * ng :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr hP0.le)) hng_nn
    -- Pass `n → ∞` using continuity of `D.res ζ` and `S.ellCLM` + `y0Norm_le_of_tendsto`!
    have hres_lim : Tendsto (fun n => D.res ζ (gseq n)) atTop (𝓝 (D.res ζ g)) :=
      (D.res ζ).continuous.continuousAt.tendsto.comp hg_lim
    have hpin_eq_clm : ∀ x : H2Space a,
        R10.pinX D.ha wPin P (profW' ν β) (D.res ζ x) = S.ellCLM (D.res ζ x) := fun x =>
      R10.pinX_eq_pinCLM hP0 hwPin.1.continuous hwPin.2.1
        (R10.pairFormDomain.of_ouDomain (D.hres.mem ζ hζ_nonEig x)).2
    have hpin_lim : Tendsto (fun n => ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ (gseq n))‖)
        atTop (𝓝 ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g)‖) := by
      simp_rw [hpin_eq_clm]
      exact (S.ellCLM.continuous.continuousAt.tendsto.comp hres_lim).norm
    have hproj_lim : Tendsto (fun n =>
          R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ (gseq n)))
        atTop (𝓝 (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))) := by
      have heq : ∀ x : H2Space a,
          R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ x) =
            D.res ζ x - S.ellCLM (D.res ζ x) • refColAt ν β a := fun x => by
        unfold R10.pinProj; rw [hpin_eq_clm x]
      simp_rw [heq]
      exact hres_lim.sub ((S.ellCLM.continuous.continuousAt.tendsto.comp hres_lim).smul tendsto_const_nhds)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hpin_lim) ε hε)
    have hy0_le : R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g)) ≤
        N₀.eval a * P⁻¹ * ng - ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g)‖ + ε := by
      refine y0Norm_le_of_tendsto ha0 hP1 C.hM_pos hci
        (hproj_lim.comp (tendsto_add_atTop_nat N₁))
        (fun m => (R10.pairFormDomain.of_ouDomain (D.hres.mem ζ hζ_nonEig (gseq (m + N₁)))).sub
          ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _))
        ((R10.pairFormDomain.of_ouDomain (D.hres.mem ζ hζ_nonEig g)).sub
          ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _))
        (fun m => ?_)
      have hbn := hbound_n (m + N₁)
      have hcl := hN₁ (m + N₁) (Nat.le_add_left N₁ m)
      rw [Real.dist_eq] at hcl
      change R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ (gseq (m + N₁)))) ≤ _
      linarith only [hbn, (abs_lt.mp hcl).1]
    linarith only [hy0_le]

end PrelowCircleNeed

end ThermoBlowup.Dyn.PF


