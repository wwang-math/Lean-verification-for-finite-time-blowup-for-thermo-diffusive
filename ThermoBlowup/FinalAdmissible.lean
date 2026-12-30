import ThermoBlowup.DynVIIC6
import ThermoBlowup.FinalQfree
import ThermoBlowup.FinalInst
import ThermoBlowup.DynV2
import ThermoBlowup.FinalAux
import ThermoBlowup.FinalDatum
import Batteries.Tactic.OpenPrivate

/-!
# Theorem `rc9:admissible` from the column statements of the final family

The proof of `VIIC.rc9_admissible_of_cols` with three repaired hypotheses: the statement of `rc9:Qfree` (only its first part
is used), the statement of `rc9:amp` for large analysis cuts `C.K` only, and the static inputs `AdmInputs`. In
`Need.AdmissibleInputs` the threshold for `β₀` comes before the parameter box (`M₀`, `P_f`, `P_amp`) on which the data are
asked to be smooth; for a large box `1 + 2b₀(α)` has zeros, where `h₀(α)` is not even bounded. Here smoothness is asked where
`1 + 2b₀(α) > 0`, and the proof shows that the box lies there for large `β₀`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup.Dyn.VIIC

open private abs_sum4_le abs_le_one_of_Icc etaCoord_mono NmultBounds nmult_scale_bounds n0_scale_bounds adm_cold_part
  adm_strip_part adm_hot_part adm_sign_cap_part adm_gauss_g12_part adm_gauss_g3_part from ThermoBlowup.DynVIIC6

namespace ThermoBlowup.Dyn.Final

/-- The static inputs of Theorem `rc9:admissible`: (H1)–(H9) with a polynomial that does not depend on the cuts, the position
of `λ₂`, the frame factor `ϖ₁`, the amplitude pin coefficient, the reference temperature on compact sets, and the joint
smoothness of the four-parameter data where `1 + 2b₀(α) > 0`. -/
def AdmInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (χ : ℝ → ℝ) : Prop :=
  ∃ (Np : PosPoly) (ch Cf cf ηh : ℝ) (Naux : PosPoly), 0 < ch ∧ 0 < Cf ∧ 0 < cf ∧
    (∀ Cbig : CutsData, ∃ βH : ℝ, βmin ≤ βH ∧ ∀ β ≥ βH, ProfileHypH1_H9 ν β Cbig Np ch Cf cf ηh) ∧
    (∃ βaux : ℝ, βmin ≤ βaux ∧ ∀ β₀ (hβ₀ : βmin ≤ β₀), βaux ≤ β₀ →
      let a₀ := refA ν β₀; let P₀ := refP ν β₀
      let S₀ := PF.five β₀ hβ₀
      (∀ x ≥ 0, 0 ≤ profF ν β₀ x) ∧
      a₀ + refMu ν β₀ ≤ S₀.eig .frame2 ∧
      frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) ∧
      |S₀.pinCoeff .amp| ≤ Naux.eval a₀ / P₀ ∧
      (∀ i ∈ selectedModes, ContDiff ℝ 1 (S₀.chiU i) ∧ ContDiff ℝ 1 (S₀.chiV i)) ∧
      (∀ K₀ ∈ Icc C.Kminus C.Kplus, ∀ h₀ : ℝ, |h₀| ≤ 1 → ∀ x ∈ Icc 0 (C.Xc + 1),
        |(ChartState.mk β₀ K₀ h₀ 0 0).yh ν x| ≤ Naux.eval a₀ * P₀) ∧
      (∀ K₀ : ℝ,
        (∀ α : Fin 4 → ℝ, 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α →
          ContDiff ℝ ∞ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) ∧ ContDiff ℝ ∞ (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)) ∧
        ∀ k : ℕ,
          ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
            ({α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ) ∧
          ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
            ({α : Fin 4 → ℝ | 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α} ×ˢ univ)))

/-- The static inputs of `rc9:admissible` hold for the final family. -/
theorem admInputs_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : AdmInputs Φ.PF ρ C χ := by
  have hν := hνI Φ
  obtain ⟨Np, hNp⟩ := PF.profileHypH1_H9_unif
  obtain ⟨N1, h1⟩ := pinCoeff_central_le Φ
  obtain ⟨β₂, -, h2⟩ := columns_contDiff Φ.PF
  have hω : 0 < omega0 ρ / 2 := by
    have := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ) : (1 : ℝ) < ρ)
    unfold omega0; linarith
  have hXc := C.five_lt_Xc
  have hc : 0 < 3 * (C.Xc + 2) := by linarith
  refine ⟨Np, 1 / 800, 40000, 1 / 100, 21, N1.add (PosPoly.const (3 * (C.Xc + 2)) hc), by norm_num, by norm_num,
    by norm_num, fun Cb => ?_, ?_⟩
  · obtain ⟨βs, hs⟩ := hNp Cb
    exact ⟨max Φ.β₁ βs, le_max_left _ _, fun β hβ => hs β ((le_max_right _ _).trans hβ) ν hν⟩
  · obtain ⟨βa, ha⟩ := eventually_atTop.mp ((ev_profF_nonneg hν Φ.hν2).and ((eig_frame2_ge Φ).and
      ((frameVarpi_frame1_le Φ Np hω).and (h1.and ((yh_le hν Φ.hν2).and ((Terminal.ev_scales hν).and
        (eventually_ge_atTop β₂)))))))
    refine ⟨max Φ.β₁ (max βa 4), le_max_left _ _, fun β₀ hβ₀ hb => ?_⟩
    obtain ⟨-, b2⟩ := max_le_iff.mp hb
    obtain ⟨b3, b4⟩ := max_le_iff.mp b2
    obtain ⟨q1, q2, q3, q4, q5, ⟨s1, s2, s3, s4, s5, -⟩, q6⟩ := ha β₀ b3
    obtain ⟨c1, c2, -, -, c3⟩ := h2 β₀ hβ₀ q6
    have ha0 : 0 ≤ refA ν β₀ := by linarith
    have hP0 : 0 < refP ν β₀ := by linarith
    refine ⟨fun x _ => q1 x, q2 hβ₀, q3 hβ₀, (q4 hβ₀ .amp (by simp [centralModes])).trans ?_,
      fun i _ => ⟨(c3 i).2.2.1.of_le (by exact_mod_cast le_top), (c3 i).2.2.2.of_le (by exact_mod_cast le_top)⟩,
      fun K₀ _ h₀ hh x hx => (q5 K₀ h₀ 0 0 hh x hx.1).trans ?_,
      fun K₀ => family_smooth hβ₀ ρ C hχ K₀ (b4.trans s5) c1 c2 fun i => (c3 i).2.2⟩
    · refine div_le_div_of_nonneg_right ?_ hP0.le
      rw [PosPoly.eval_add, PosPoly.eval_const]; linarith
    · rw [PosPoly.eval_add, PosPoly.eval_const]
      have e1 : 0 ≤ N1.eval (refA ν β₀) := N1.eval_nonneg ha0
      have e2 : 3 * refP ν β₀ * (1 + x) ≤ 3 * (C.Xc + 2) * refP ν β₀ := by
        have := mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ C.Xc + 2) (by positivity : 0 ≤ 3 * refP ν β₀)
        linarith
      nlinarith [mul_nonneg e1 hP0.le]

/-- The bounds of the common polynomial factor (a copy of the auxiliary structure of `DynVIIC6`). -/
private structure NmBounds (CX Cst Np Nlay Naux Nfc Nrel Nsc Nm : ℝ) : Prop where
  ge1 : 1 ≤ Nm
  lay : Nlay ≤ Nm
  aux : 2 * Naux ≤ Nm
  fc : Nfc ≤ Nm
  rel : Nrel ≤ Nm
  sc : 1 + Nsc + 2 * Naux ≤ Nm
  np3 : 3 * (1 + Np) ^ 3 ≤ Nm
  cst3 : 3 * (3 * Cst + 2) ≤ Nm
  cx3 : 3 * (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) ≤ Nm
  cx3_pure : CX ^ 3 ≤ Nm
  npAdd : 3 * ((1 + Np) ^ 3 + Np) ≤ Nm
  g1 : 25 * CX ^ 3 * (1 + Np) ^ 4 ≤ Nm
  g3 : 64 * CX ^ 4 * (1 + Np) ^ 6 * (1 + Nsc + Naux) ≤ Nm

private lemma nm_bounds {CX Cst Np Nlay Naux Nfc Nrel Nsc Nm : ℝ}
    (h : NmultBounds CX Cst Np Nlay Naux Nfc Nrel Nsc Nm) : NmBounds CX Cst Np Nlay Naux Nfc Nrel Nsc Nm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

set_option maxHeartbeats 3200000 in
/-- Helper: **Theorem `rc9:admissible` (#68)** given within-track `rc9_layer`, `rc9_Qfree`,
`rc9_frames`, `rc9_fast`, `rc9_amp`, `rc9_relfour`, cross-track `coldtrajv5:scalarcut`,
`hottempv5:initialdata`, `uc8:fastcol`, `uc8:familylemma`, and `Need.AdmissibleInputs`. -/
theorem rc9_admissible_of_final_cols {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hQfree : rc9_Qfree_final_statement PF)
    (hFrames : rc9_frames_statement' PF)
    (hFast : rc9_fast_statement' PF)
    (hAmp : ∃ K₀ : ℝ, ∀ C : CutsData, K₀ ≤ C.K → rc9_amp_statement PF C)
    (hRel : rc9_relfour_statement' PF)
    (hScalarCut : coldtrajv5_scalarcut_statement' ν ρ C.Kminus C.Kplus)
    (hInitData : hottempv5_initialdata_statement' ν ρ C.Kminus C.Kplus C.R χ)
    (hFastCol : uc8_fastcol_statement' PF)
    (hFamLemma : uc8_familylemma_statement' PF ρ C χ)
    (hIn : AdmInputs PF ρ C χ) :
    rc9_admissible_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  have hν0 : 0 < ν := by linarith
  have hν_ge23 : 2 / 3 ≤ ν := hν1.le
  have hν_ge12 : 1 / 2 ≤ ν := by linarith
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν_ge12, hν2.le⟩
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp_gt1 : 1 < pExp ρ := by
    unfold pExp; rw [one_lt_div (by linarith : (0 : ℝ) < (ρ : ℝ) - 1)]; linarith
  have hω₀_pos : 0 < omega0 ρ := by unfold omega0; linarith
  -- Extract inputs from `Need.AdmissibleInputs` and all within-/cross-track statements
  obtain ⟨ell, hell⟩ := exists_hotFlattening C.hR_pos
  obtain ⟨Np, ch, Cf, cf, ηh, Naux, hch, hCf, hcf, hProfAll, ⟨βaux, hβaux_min, hAux⟩⟩ := hIn
  obtain ⟨Mstar, _hMstar, hQfM⟩ := hQfree hν_ge23 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kstar_fr, _hKfr, hFrK⟩ := hFrames hν_ge23 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨c₂, hc₂_pos, hFast_c⟩ := hFast hν_ge23 hν2
  obtain ⟨Kstar_fa, _hKfa, hFaK⟩ := hFast_c Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨Kf_fc, Kstar_fc, _hKf_fc, _hKstar_fc, hFcC⟩ :=
    hFastCol hν_ge23 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  set Ke : ℝ := 2 * C.Kf + 1
  have hKe_pos : 0 < Ke := by unfold Ke; linarith [C.hKf]
  obtain ⟨Kstar_rel, _hKrel, hRelK⟩ := hRel hν_ge23 hν2 Np ch Cf cf ηh Ke hch hCf hcf hKe_pos
  obtain ⟨Nb_fam, Ninit, βfam, hβfam_min, hFam⟩ := hFamLemma hν1 hν2 hρ hpL hχ M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨_N2_lay, _Ne_lay, Nlay, _Clay, βlay, hN2_lay_ge2, _hNe_lay, _hClay, _hβlay, hLay⟩ :=
    rc9_layer_proved' ν C hν_ge12 hν2
  clear _hNe_lay _hClay _hβlay
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Choose a single `Cbig` dominating `C.K`, `Kstar_fr`, `Kstar_fa`, `Kstar_fc`, `Kstar_rel`, `4 * Ke`
  obtain ⟨Kamp, hAmpK⟩ := hAmp
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = max C.K Kamp := ⟨_, rfl⟩
  have hCK1 : C.K ≤ CK := by rw [hCK]; exact le_max_left _ _
  have hCK2 : Kamp ≤ CK := by rw [hCK]; exact le_max_right _ _
  set Kin_b : ℝ := max 146 Kf_fc
  set M_b : ℝ := max (max 149 Mstar) (Kin_b + 3)
  have hMb_ge : max 149 (Kin_b + 3) ≤ M_b :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  set Kbig : ℝ := max
    (max (max Kstar_fr Kstar_fa) (max (max Kstar_fc Kstar_rel) (max (4 * Ke) (CK + 2))))
    (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) + 2
  have hKbig_K : max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1) ≤ Kbig + 2 := by
    have h1 := le_max_right
      (max (max Kstar_fr Kstar_fa) (max (max Kstar_fc Kstar_rel) (max (4 * Ke) (CK + 2))))
      (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1))
    unfold Kbig; linarith
  let Cbig : CutsData := cutsDataWithKKinM (Kbig + 2) Kin_b M_b (le_max_left _ _) hMb_ge hKbig_K
  set M_in1 := max Kstar_fr Kstar_fa
  set M_in2 := max (max Kstar_fc Kstar_rel) (max (4 * Ke) (CK + 2))
  have hKbig_M1 : M_in1 ≤ Kbig := by
    have h1 : M_in1 ≤ max M_in1 M_in2 := le_max_left _ _
    have h2 : max M_in1 M_in2 ≤
        max (max M_in1 M_in2) (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) :=
      le_max_left _ _
    change _ ≤ max (max M_in1 M_in2) _ + 2
    linarith only [h1, h2]
  have hKbig_M2 : M_in2 ≤ Kbig := by
    have h1 : M_in2 ≤ max M_in1 M_in2 := le_max_right _ _
    have h2 : max M_in1 M_in2 ≤
        max (max M_in1 M_in2) (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) :=
      le_max_left _ _
    change _ ≤ max (max M_in1 M_in2) _ + 2
    linarith only [h1, h2]
  have hCK_le_Kbig : CK + 2 ≤ Kbig := by
    have h1 : CK + 2 ≤ max (4 * Ke) (CK + 2) := le_max_right _ _
    have h2 : max (4 * Ke) (CK + 2) ≤ M_in2 := le_max_right _ _
    linarith only [h1, h2, hKbig_M2]
  have hK_le_Kbig : C.K ≤ Kbig := by linarith only [hCK_le_Kbig, hCK1]
  have hKbig_pos : 0 < Kbig := by linarith only [hK_le_Kbig, C.hK_ge_Kf, C.hKf]
  obtain ⟨βH, hβH_min, hProf⟩ := hProfAll Cbig
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ :=
    hQfM Cbig (by rw [cutsDataWithKKinM_M]; exact (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Nfc, βfc, hβfc_min, hFc⟩ :=
    hFcC Cbig (by rw [cutsDataWithKKinM_H]) (by rw [cutsDataWithKKinM_Kin]; exact le_max_right _ _)
      (by
        rw [cutsDataWithKKinM_K]
        have h1 : Kstar_fc ≤ max Kstar_fc Kstar_rel := le_max_left _ _
        have h2 : max Kstar_fc Kstar_rel ≤ M_in2 := le_max_left _ _
        linarith only [h1, h2, hKbig_M2])
  obtain ⟨Nfr, βfr, hβfr_min, hFr⟩ := hFrK Cbig Kbig (by rw [cutsDataWithKKinM_H])
    (by
      have h1 : Kstar_fr ≤ M_in1 := le_max_left _ _
      linarith only [h1, hKbig_M1])
    (by rw [cutsDataWithKKinM_K]; linarith)
  obtain ⟨Nfa, βfa, hβfa_min, hFa⟩ := hFaK Cbig Kbig (by rw [cutsDataWithKKinM_H])
    (by
      have h1 : Kstar_fa ≤ M_in1 := le_max_right _ _
      linarith only [h1, hKbig_M1])
    (by rw [cutsDataWithKKinM_K]; linarith)
  obtain ⟨Namp, βamp, hβamp_min, hAmp'⟩ := hAmpK Cbig (by rw [cutsDataWithKKinM_K]; linarith only [hCK_le_Kbig, hCK2])
  obtain ⟨η₀_rel, Nrel, βrel, hη₀_nn, hβrel_min, hRel'⟩ := hRelK Cbig (by
    rw [cutsDataWithKKinM_K]
    refine max_le ?_ ?_
    · have h1 : 4 * Ke ≤ max (4 * Ke) (CK + 2) := le_max_left _ _
      have h2 : max (4 * Ke) (CK + 2) ≤ M_in2 := le_max_right _ _
      linarith only [h1, h2, hKbig_M2]
    · have h1 : Kstar_rel ≤ max Kstar_fc Kstar_rel := le_max_right _ _
      have h2 : max Kstar_fc Kstar_rel ≤ M_in2 := le_max_left _ _
      linarith only [h1, h2, hKbig_M2])
  -- Base initial data & scalar cut (with phase bound `|h₀| ≤ Nh(a₀) Δ₀`)
  obtain ⟨Nh_b0, hNh_b0_all⟩ : ∃ Nh_b0 : PosPoly, ∀ x, Nh_b0.eval x = 4 * Naux.eval x + 2 :=
    ⟨((PosPoly.const 4 (by norm_num)).mul Naux).add (PosPoly.const 2 (by norm_num)), fun x => by
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]⟩
  obtain ⟨_N0_sc, βsc, _hβsc1, hSc_main, _hSc_rest⟩ :=
    hScalarCut hν_ge12 hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Nh_b0 C.R 2 C.hR_pos (by norm_num)
  clear _hSc_rest
  obtain ⟨Cbd_base, βinit, hCbd_base_pos, _hβinit1, hInit_main⟩ :=
    hInitData hν_ge12 hν2 hρ hpL C.hKminus_pos C.hKmp C.hR_pos hχ M₀ Nh_b0
      (PosPoly.const 1 one_pos) C.Kh 1 (lt_trans (by linarith [C.hKf]) C.hKh) le_rfl
  -- Output `Cbd`, `N0_scale`, and opaque polynomial `Nout`!
  set CX : ℝ := C.Xc + 2
  have hCX_ge7 : 7 ≤ CX := by unfold CX; linarith [C.five_lt_Xc]
  obtain ⟨N0_scale, hN0_scale_all⟩ : ∃ N0_scale : PosPoly, ∀ x,
      N0_scale.eval x =
        21 * (1 + Np.eval x) * (1 + Nfr.eval x + Nfa.eval x + Namp.eval x) := by
    let p1 := (PosPoly.const 21 (by norm_num)).mul ((PosPoly.const 1 one_pos).add Np)
    let p2 := (((PosPoly.const 1 one_pos).add Nfr).add Nfa).add Namp
    exact ⟨p1.mul p2, fun x => by
      simp only [p1, p2, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]⟩
  obtain ⟨Nmult, hNmult_all⟩ : ∃ Nmult : PosPoly, ∀ x,
      Nmult.eval x =
        256 * CX ^ 6 * (Cst + 2) * (1 + Np.eval x) ^ 6 *
          (1 + Nlay.eval x + Naux.eval x + Nfc.eval x + Nrel.eval x + _N0_sc.eval x) := by
    let pC := PosPoly.const (256 * CX ^ 6 * (Cst + 2)) (by positivity)
    let pNp6 := ((PosPoly.const 1 one_pos).add Np).pow 6
    let pS := (((((PosPoly.const 1 one_pos).add Nlay).add Naux).add Nfc).add Nrel).add _N0_sc
    exact ⟨pC.mul (pNp6.mul pS), fun x => by
      simp only [pC, pNp6, pS, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_add, PosPoly.eval_const]; ring⟩
  obtain ⟨Nout, hNout_all⟩ : ∃ Nout : PosPoly, ∀ x,
      Nout.eval x = Nmult.eval x * N0_scale.eval x :=
    ⟨Nmult.mul N0_scale, fun x => by simp only [PosPoly.eval_mul]⟩
  -- Opaque polynomial `Ndom` dominating `Nout`, `M₀`, `Np` for asymptotic thresholds
  obtain ⟨Ndom, hNdom_all⟩ : ∃ Ndom : PosPoly, ∀ x,
      Ndom.eval x = (1 + Nout.eval x) ^ 2 * (1 + M₀.eval x) ^ 2 * (1 + Np.eval x) ^ 2 := by
    let p1 := ((PosPoly.const 1 one_pos).add Nout).pow 2
    let p2 := ((PosPoly.const 1 one_pos).add M₀).pow 2
    let p3 := ((PosPoly.const 1 one_pos).add Np).pow 2
    exact ⟨p1.mul (p2.mul p3), fun x => by
      simp only [p1, p2, p3, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_add, PosPoly.eval_const]; ring⟩
  obtain ⟨A_dom, _hAdom, hA_dom⟩ := exists_poly_le_exp_half Ndom (10 ^ 4 * (1 + CX ^ 6))
  -- Decay of `Ndec(a₀) * β₀^(1 - p)` (for `|z.1| ≤ f/2`, `|2 b₀| ≤ 1/4`, and `|y_h + z.2| / q₀ ≤ Θ₀ / 2`)
  set CρK : ℝ := 1 + 2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hCρK_ge1 : 1 ≤ CρK := by
    unfold CρK
    have h1 : 0 ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ :=
      Real.rpow_nonneg (mul_nonneg (by linarith) (lt_of_lt_of_le C.hKminus_pos C.hKmp).le) _
    linarith
  obtain ⟨Ndec, hNdec_all⟩ : ∃ Ndec : PosPoly, ∀ x,
      Ndec.eval x = 64 * (1 + 2 * Ke * x + η₀_rel) * CρK * Ndom.eval x := by
    let p1 := PosPoly.linear (1 + η₀_rel) (2 * Ke) (by positivity) (by positivity)
    exact ⟨(((PosPoly.const (64 * CρK) (by positivity)).mul p1).mul Ndom), fun x => by
      simp only [p1, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_const]; ring⟩
  obtain ⟨A_dec, hA_dec⟩ :=
    posPoly_mul_exp_neg_eventually_lt_one Ndec (show (0 : ℝ) < (pExp ρ - 1) / 3 by linarith)
  -- Also ensure `_N2_lay.eval a₀ ≤ exp(a₀ / 16)` so `0 ≤ xe` in `rc9_layer` (giving `P₀ ≤ Nlay * β₀`)
  obtain ⟨A_lay, hA_lay⟩ :=
    posPoly_mul_exp_neg_eventually_lt_one _N2_lay (show (0 : ℝ) < 1 / 16 by norm_num)
  set K_gap : ℝ := max (Kbig + 2 - C.K) 1
  set A_cut : ℝ := max
    (max (max A_dom A_dec) (max A_lay (max 200 (2 * Real.log 32 / omega0 ρ + 4))))
    (max (192 * (Kbig + |innerC0| + 3))
      (max (768 * K_gap + 64) (384 * (1 + c₂⁻¹))))
  set βK_cut : ℝ := (4 * (ρ : ℝ) * C.Kplus) ^ pExp ρ + 16
  -- Also ensure `β₀^(1 - p) * (4 * ρ * K_+)^p ≤ 1/2` (for `|z.2| / y₀.q ≤ y₀.Theta / 2`):
  -- since `β₀ ≥ ((4 * ρ * K_+)^p)^(1 / (p - 1))`? Easier: set `βK_cut2 = (2 * (ρ * C.Kplus)^p)^(1 / (pExp ρ - 1)) + 16`!
  set βK_pow : ℝ := (2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ + 1) ^ (1 / (pExp ρ - 1)) + 16
  set βstar : ℝ :=
    max (max (max (max βaux βH) (max βqf βfc)) (max (max βfr βfa) (max βamp βrel)))
      (max (max (max βfam βlay) (max βsc βinit)) (max βCF (max (Real.exp A_cut) (max βK_cut βK_pow))))
  have hβstar_min : βmin ≤ βstar :=
    hβaux_min.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨2 * Cbd_base + 2, Nout, Ninit, Np, βstar, by linarith, hβstar_min,
    fun β₀ K₀ hβ₀ hβ₀s hKlo hKhi => ?_⟩
  have hβ_aux : βaux ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_H : βH ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_qf : βqf ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fc : βfc ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fr : βfr ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fa : βfa ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_amp : βamp ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_rel : βrel ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fam : βfam ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_lay : βlay ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_sc : βsc ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_init : βinit ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_CF : βCF ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ₀s
  have hβ_Ac : Real.exp A_cut ≤ β₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ₀s
  have hβ_Kp : βK_pow ≤ β₀ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ₀s
  have CF₀ := hCF β₀ hβ_CF ν hν_mem
  have hH₀ := hProf β₀ hβ_H
  have hAux₀ := hAux β₀ hβ₀ hβ_aux
  have hQf₀ := hQf β₀ hβ₀ hβ_qf hH₀
  have hFc₀ := hFc β₀ hβ₀ hβ_fc hH₀ (hQf₀.1 .fast (by simp [unstableModes]))
  have hFr₀ := hFr β₀ hβ₀ hβ_fr hH₀
  have hFa₀ := hFa β₀ hβ₀ hβ_fa hH₀
  have hAmp₀ := hAmp' β₀ hβ₀ hβ_amp
  have hRel₀ := hRel' β₀ hβ₀ hβ_rel hH₀
  have hLay₀ := hLay β₀ hβ_lay
  have hFam₀ := hFam β₀ K₀ hβ₀ hβ_fam hKlo hKhi
  have hH_gw1 := hH₀.1.1
  have hH_Pgw1 := hH₀.1.2.1
  have hH_mu := hH₀.1.2.2.1
  have hH_mu2 := hH₀.1.2.2.2.1
  have hH_f := hH₀.1.2.2.2.2
  have hAux_fnn := hAux₀.1
  have hAux_eig2 := hAux₀.2.1
  have hAux_ϖ1 := hAux₀.2.2.1
  have hAux_ampPin := hAux₀.2.2.2.1
  have hAux_cd := hAux₀.2.2.2.2.1
  have hAux_yh := hAux₀.2.2.2.2.2.1
  have hAux_box := hAux₀.2.2.2.2.2.2 K₀
  have hFc_pin := hFc₀.2.2.2.2.2.1
  have hbox_fam := hFam₀.2.2.2.2.2.1
  have hFr1_hot := (hFr₀ .frame1 (by simp [frameModes])).1
  have hFr1_strip := (hFr₀ .frame1 (by simp [frameModes])).2.1
  have hFr1_cold := (hFr₀ .frame1 (by simp [frameModes])).2.2
  have hFr2_hot := (hFr₀ .frame2 (by simp [frameModes])).1
  have hFr2_strip := (hFr₀ .frame2 (by simp [frameModes])).2.1
  have hFr2_cold := (hFr₀ .frame2 (by simp [frameModes])).2.2
  have hFa_cold := hFa₀.1
  have hFa_strip := hFa₀.2.1
  have hFa_hot := hFa₀.2.2
  have hAmp_cold := hAmp₀.1
  have hAmp_strip := hAmp₀.2.1
  have hAmp_hot := hAmp₀.2.2
  have hLay_U0 := hLay₀.2.1
  have hLay_f0 := hLay₀.2.2.2.2.2.1
  clear hQfree hFrames hFast hAmpK hRel hScalarCut hInitData hFastCol hFamLemma
    hProfAll hQfM hFcC hFrK hFaK hRelK hFast_c hCF hProf hAux hQf hFc hFr hFa hAmp' hRel' hLay hFam
    hH₀ hAux₀ hQf₀ hFc₀ hFr₀ hFa₀ hAmp₀ hLay₀ hFam₀
    hch hCf hcf _hMstar _hKfr _hKfa _hKf_fc _hKstar_fc _hKrel hβaux_min hβfam_min hβH_min hβqf_min
    hβfc_min hβfr_min hβfa_min hβamp_min hβrel_min hβstar_min _hβsc1 _hβinit1 _hAdom
    hβ_aux hβ_H hβ_qf hβ_fc hβ_fr hβ_fa hβ_amp hβ_rel hβ_fam hβ_lay hβ_CF
    hKbig_M1 hKbig_M2 hβ₀s hK2
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set Δb₀ := deltaFlat ρ P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀
  set Z₀ := C.K * Real.log P₀
  set xc := cutPoint (-C.K) P₀
  set xZ := cutPoint C.K P₀
  set ηe := 2 * C.Kf * Real.log P₀ + 1
  set d₀ := refDepth ν β₀
  set f₀ := profF ν β₀
  set xc_big := cutPoint (-Kbig) P₀
  set xZ_big := cutPoint Kbig P₀
  have ha₀50 : 50000 ≤ a₀ := CF₀.ha
  have ha₀0 : 0 < a₀ := by linarith
  have hP₀b : 10 ^ 8 ≤ P₀ := CF₀.hPb
  have hP₀1 : 1 < P₀ := by linarith
  have hP₀0 : 0 < P₀ := by linarith
  have hμ₀0 : 0 < μ₀ := CF₀.hmu
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hβ₀16 : 16 ≤ β₀ := by
    have hbase_nn : 0 ≤ 2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ + 1 := by
      have h1 : 0 ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ :=
        Real.rpow_nonneg (mul_nonneg (by linarith only [hρR]) (lt_of_lt_of_le C.hKminus_pos C.hKmp).le) _
      linarith only [h1]
    have : 0 ≤ (2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ + 1) ^ (1 / (pExp ρ - 1)) :=
      Real.rpow_nonneg hbase_nn _
    unfold βK_pow at hβ_Kp; linarith only [this, hβ_Kp]
  have hβ₀_pos : 0 < β₀ := by linarith
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hΔ₀_le_M₀ : Δ₀ ≤ M₀.eval a₀ :=
    mul_le_of_le_one_right (M₀.eval_nonneg ha₀0.le)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hPf_rec : Pf.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPf1.trans (PosPoly.eval_ge_const Pf ha₀0.le))
  have hPamp_rec : Pamp.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPamp1.trans (PosPoly.eval_ge_const Pamp ha₀0.le))
  have hΔb₀_le : Δb₀ ≤ Δ₀ :=
    mul_le_of_le_one_right hΔ₀_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hP₀1.le (by linarith))
  have hAcut_le : A_cut ≤ a₀ := by
    have h1 : A_cut ≤ Real.log β₀ := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Ac; rwa [Real.log_exp] at this
    exact h1.trans CF₀.hloga
  have hP₀_pow3 : a₀ ^ 3 / 48 ≤ P₀ := by
    have h1 : a₀ ^ 3 / 48 ≤ Real.exp (a₀ / 2) := by
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ a₀ / 2 by linarith) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h2
      have e : (a₀ / 2) ^ 3 / (1 * 2 * 3) = a₀ ^ 3 / 48 := by ring
      have hn1 : 0 ≤ a₀ / 2 := by positivity
      have hn2 : 0 ≤ (a₀ / 2) ^ 2 / (1 * 2) := by positivity
      linarith
    exact h1.trans CF₀.hexpP
  have hlogP₀_le : Real.log P₀ ≤ 2 * a₀ := by
    have h1 : Real.log P₀ ≤ a₀ := CF₀.hlogP
    linarith only [h1, ha₀0]
  have hlogP₀_ge_half_a : a₀ / 2 ≤ Real.log P₀ := by
    have h1 := Real.log_le_log (Real.exp_pos _) CF₀.hexpP; rwa [Real.log_exp] at h1
  have hlogP₀_ge3 : 3 ≤ Real.log P₀ := by linarith only [hlogP₀_ge_half_a, ha₀50]
  have hNdom_le_P₀ : 10 ^ 4 * Ndom.eval a₀ ≤ P₀ := by
    have hraw := (hA_dom a₀ ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)).trans CF₀.hexpP
    have hCX0 : 0 ≤ CX := by linarith only [hCX_ge7]
    have h1 : 10 ^ 4 ≤ 10 ^ 4 * (1 + CX ^ 6) :=
      le_mul_of_one_le_right (by positivity) (by have := pow_nonneg hCX0 6; linarith only [this])
    exact (mul_le_mul_of_nonneg_right h1 (Ndom.eval_nonneg ha₀0.le)).trans hraw
  have hNp_pos : 0 < Np.eval a₀ := Np.eval_pos ha₀0.le
  have hN0_ge := n0_scale_bounds hNp_pos (Nfr.eval_nonneg ha₀0.le) (Nfa.eval_nonneg ha₀0.le)
    (Namp.eval_nonneg ha₀0.le) (hN0_scale_all a₀)
  have hNm : NmBounds CX Cst (Np.eval a₀) (Nlay.eval a₀) (Naux.eval a₀) (Nfc.eval a₀)
      (Nrel.eval a₀) (_N0_sc.eval a₀) (Nmult.eval a₀) :=
    nm_bounds (nmult_scale_bounds hCX_ge7 hCst_pos hNp_pos (Nlay.eval_nonneg ha₀0.le)
      (Naux.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le) (Nrel.eval_nonneg ha₀0.le)
      (_N0_sc.eval_nonneg ha₀0.le) (hNmult_all a₀))
  have hNout_ge1 : 1 ≤ Nout.eval a₀ := by
    rw [hNout_all a₀]; exact one_le_mul_of_one_le_of_one_le hNm.ge1 hN0_ge.1
  have hNout_le_Ndom : Nout.eval a₀ ≤ Ndom.eval a₀ ∧ Np.eval a₀ ≤ Ndom.eval a₀ ∧ M₀.eval a₀ ≤ Ndom.eval a₀ := by
    rw [hNdom_all a₀]
    have hM0_nn := M₀.eval_nonneg ha₀0.le
    have h1 : 1 ≤ (1 + Nout.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNout_ge1])
    have h2 : 1 ≤ (1 + M₀.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hM0_nn])
    have h3 : 1 ≤ (1 + Np.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNp_pos])
    have ha1 : Nout.eval a₀ ≤ (1 + Nout.eval a₀) ^ 2 :=
      (by linarith only : Nout.eval a₀ ≤ 1 + Nout.eval a₀).trans (le_self_pow₀ (by linarith only [hNout_ge1]) (by norm_num))
    have ha2 : M₀.eval a₀ ≤ (1 + M₀.eval a₀) ^ 2 :=
      (by linarith only : M₀.eval a₀ ≤ 1 + M₀.eval a₀).trans (le_self_pow₀ (by linarith only [hM0_nn]) (by norm_num))
    have ha3 : Np.eval a₀ ≤ (1 + Np.eval a₀) ^ 2 :=
      (by linarith only : Np.eval a₀ ≤ 1 + Np.eval a₀).trans (le_self_pow₀ (by linarith only [hNp_pos]) (by norm_num))
    have hNout_nn : 0 ≤ Nout.eval a₀ := by linarith only [hNout_ge1]
    exact ⟨(ha1.trans (le_mul_of_one_le_right (by positivity) h2)).trans (le_mul_of_one_le_right (by positivity) h3),
      ha3.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2)),
      (ha2.trans (le_mul_of_one_le_left (by positivity) h1)).trans (le_mul_of_one_le_right (by positivity) h3)⟩
  -- Geometry of `1/2 ≤ xc_Cbig ≤ xc_big ≤ xc < 1 < xZ ≤ xZ_big ≤ xZ_Cbig ≤ 2 < 5 < C.Xc`
  let xc_Cbig := cutPoint (-Cbig.K) P₀
  let xZ_Cbig := cutPoint Cbig.K P₀
  have hCbigK_eq : Cbig.K = Kbig + 2 := cutsDataWithKKinM_K _ _ _ _ _ _
  have hCbigK_nn : 0 ≤ Cbig.K := by rw [hCbigK_eq]; linarith only [hKbig_pos]
  have hCbigK_P₀ : 4 * (Cbig.K * Real.log P₀ + |innerC0|) ≤ P₀ :=
    kp_small_of_a3 ha₀50 hCbigK_nn
      (by
        have h1 : 192 * (Kbig + |innerC0| + 3) ≤ a₀ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans hAcut_le)
        rw [hCbigK_eq]; linarith only [h1])
      hlogP₀_le hP₀_pow3
  have hKbig_P₀ : 4 * (Kbig * Real.log P₀ + |innerC0|) ≤ P₀ := by
    have : Kbig * Real.log P₀ ≤ Cbig.K * Real.log P₀ :=
      mul_le_mul_of_nonneg_right (by rw [hCbigK_eq]; linarith) (Real.log_nonneg hP₀1.le)
    linarith only [this, hCbigK_P₀]
  have hxc_Cbig_ge12 : 1 / 2 ≤ xc_Cbig :=
    (mem_Icc_half_three_of_eta hP₀1 hCbigK_nn hCbigK_P₀
      (by rw [etaCoord_cutPoint hP₀0, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg hCbigK_nn (Real.log_nonneg hP₀1.le))])).1
  have hxc_Cbig_le_xcbig : xc_Cbig ≤ xc_big := cutPoint_mono hP₀1.le (by rw [hCbigK_eq]; linarith)
  have hxc_big_ge12 : 1 / 2 ≤ xc_big := hxc_Cbig_ge12.trans hxc_Cbig_le_xcbig
  have hxc_big_le_xc : xc_big ≤ xc := cutPoint_mono hP₀1.le (by linarith only [hK_le_Kbig])
  have hxc_lt1 : xc < 1 := by
    show cutPoint (-C.K) P₀ < 1; unfold cutPoint
    have hc0 : -innerC0 ≤ 5 / 4 := by linarith only [innerC0_bounds.1]
    have hK8 : 8 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
    have hmul : 24 ≤ C.K * Real.log P₀ := by nlinarith only [hK8, hlogP₀_ge3]
    have hnum : -C.K * Real.log P₀ - innerC0 < 0 := by linarith only [hmul, hc0]
    linarith only [div_neg_of_neg_of_pos hnum hP₀0]
  have h1_lt_xZ : 1 < xZ := by
    show 1 < cutPoint C.K P₀; unfold cutPoint
    have hc0 : innerC0 ≤ 5 / 4 := by linarith only [innerC0_bounds.2]
    have hK8 : 8 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
    have hmul : 24 ≤ C.K * Real.log P₀ := by nlinarith only [hK8, hlogP₀_ge3]
    have hnum : 0 < C.K * Real.log P₀ - innerC0 := by linarith only [hmul, hc0]
    linarith only [div_pos hnum hP₀0]
  have hxZ_le_xZbig : xZ ≤ xZ_big := cutPoint_mono hP₀1.le hK_le_Kbig
  have hxZbig_le_xZCbig : xZ_big ≤ xZ_Cbig := cutPoint_mono hP₀1.le (by rw [hCbigK_eq]; linarith)
  have hxZCbig_le2 : xZ_Cbig ≤ 2 := by
    show cutPoint Cbig.K P₀ ≤ 2; unfold cutPoint
    have hnn := mul_nonneg hCbigK_nn (Real.log_nonneg hP₀1.le)
    have h1 : Cbig.K * Real.log P₀ - innerC0 ≤ P₀ :=
      by linarith only [hCbigK_P₀, neg_abs_le innerC0, le_abs_self innerC0, hnn]
    linarith only [(div_le_one hP₀0).mpr h1]
  have hxZbig_le2 : xZ_big ≤ 2 := hxZbig_le_xZCbig.trans hxZCbig_le2
  have hηe_lt_Z₀ : ηe < Z₀ := by
    unfold ηe Z₀
    have h1 := C.hK_ge_Kf
    nlinarith only [h1, C.hKf, hlogP₀_ge3]
  have hgap_Cbig_le : xZ_Cbig - xZ ≤ (4 * a₀)⁻¹ := by
    have heq : xZ_Cbig - xZ = (Cbig.K - C.K) * Real.log P₀ / P₀ := by unfold xZ_Cbig xZ cutPoint; ring
    rw [heq, div_le_iff₀ hP₀0]
    have hKg_nn : 0 ≤ K_gap := by unfold K_gap; linarith only [le_max_right (Kbig + 2 - C.K) (1 : ℝ)]
    have h1 : 768 * K_gap ≤ a₀ := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAcut_le
      linarith only [this]
    have h2 : (Cbig.K - C.K) * Real.log P₀ ≤ 2 * K_gap * a₀ := by
      have h1' : Cbig.K - C.K ≤ K_gap := by rw [hCbigK_eq]; exact le_max_left _ _
      have h2' := mul_le_mul h1' hlogP₀_le (Real.log_nonneg hP₀1.le) hKg_nn
      linarith only [h2']
    have h3 : 8 * K_gap * a₀ ^ 2 ≤ a₀ ^ 3 / 48 := by
      have ha2 : 0 ≤ a₀ ^ 2 := sq_nonneg a₀
      have h4 := mul_le_mul_of_nonneg_right h1 ha2
      have e : a₀ * a₀ ^ 2 = a₀ ^ 3 := by ring
      have hnn := mul_nonneg hKg_nn ha2
      linarith only [h4, e, hnn]
    have h4 : 4 * a₀ * ((Cbig.K - C.K) * Real.log P₀) ≤ P₀ := by
      have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * a₀ by linarith only [ha₀0])
      have e : 4 * a₀ * (2 * K_gap * a₀) = 8 * K_gap * a₀ ^ 2 := by ring
      linarith only [h5, e, h3, hP₀_pow3]
    have h5 : (Cbig.K - C.K) * Real.log P₀ ≤ (4 * a₀)⁻¹ * P₀ := by
      rw [inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < 4 * a₀ by linarith only [ha₀0])]
      linarith only [h4]
    exact h5
  have hgap_le : xZ_big - xZ ≤ (4 * a₀)⁻¹ := by linarith only [hgap_Cbig_le, hxZbig_le_xZCbig]
  have hc2_decay : Real.log P₀ ≤ c₂ * P₀ * (4 * a₀)⁻¹ := by
    have h1 : 384 * c₂⁻¹ ≤ a₀ := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAcut_le
      linarith only [this, inv_pos.mpr hc₂_pos]
    have h2 : 8 * a₀ ^ 2 ≤ c₂ * (a₀ ^ 3 / 48) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg a₀)) hc₂_pos.le
      have e1 : c₂ * (384 * c₂⁻¹ * a₀ ^ 2) = 384 * a₀ ^ 2 := by field_simp [hc₂_pos.ne']
      have e2 : c₂ * (a₀ * a₀ ^ 2) = c₂ * a₀ ^ 3 := by ring
      linarith only [h3, e1, e2]
    have h3 : c₂ * (a₀ ^ 3 / 48) ≤ c₂ * P₀ := mul_le_mul_of_nonneg_left hP₀_pow3 hc₂_pos.le
    have h4 : 4 * a₀ * Real.log P₀ ≤ c₂ * P₀ := by
      have h5 := mul_le_mul_of_nonneg_left hlogP₀_le (show (0 : ℝ) ≤ 4 * a₀ by linarith only [ha₀0])
      have e : 4 * a₀ * (2 * a₀) = 8 * a₀ ^ 2 := by ring
      linarith only [h5, e, h2, h3]
    rw [← div_eq_mul_inv, le_div_iff₀ (show (0 : ℝ) < 4 * a₀ by linarith only [ha₀0])]
    linarith only [h4]
  have hxc_Cbig_small : a₀ / ν * (1 - xc_Cbig) ≤ 1 :=
    xc_small_of_a3 ha₀50 hν_ge23 hCbigK_nn hP₀0
      (by
        have h1 : 192 * (Kbig + |innerC0| + 3) ≤ a₀ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans hAcut_le)
        rw [hCbigK_eq]; linarith only [h1])
      hlogP₀_le hP₀_pow3 (by linarith only [hxc_Cbig_le_xcbig, hxc_big_le_xc, hxc_lt1]) (by unfold xc_Cbig cutPoint; ring)
  have hgwNu_edge : ∀ x ≥ xc_Cbig, gwNu a₀ ν x ≤ 3 * (1 + Np.eval a₀) ^ 3 * μ₀ := by
    intro x hx
    have hmono : gwNu a₀ ν x ≤ gwNu a₀ ν xc_Cbig := by
      unfold gwNu; apply Real.exp_le_exp.mpr
      have hsq : xc_Cbig ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_Cbig_ge12, hx]
      have hpos : 0 ≤ a₀ / ν / 2 := by positivity
      have e1 : -(a₀ / ν * x ^ 2) / 2 = -(a₀ / ν / 2 * x ^ 2) := by ring
      have e2 : -(a₀ / ν * xc_Cbig ^ 2) / 2 = -(a₀ / ν / 2 * xc_Cbig ^ 2) := by ring
      rw [e1, e2]; nlinarith only [hsq, hpos]
    exact hmono.trans (gwNu_xc_le_3mu ha₀0 hν_ge23 hν2 hP₀1 hNp_pos (by linarith only [hxc_Cbig_ge12])
      (by linarith only [hxc_Cbig_le_xcbig, hxc_big_le_xc, hxc_lt1])
      hxc_Cbig_small hH_Pgw1 hH_mu)
  have hgw_edge : ∀ x ≥ xc_Cbig, gw a₀ x ≤ 3 * Np.eval a₀ / P₀ := by
    intro x hx
    have hmono : gw a₀ x ≤ gw a₀ xc_Cbig := by
      unfold gw; apply Real.exp_le_exp.mpr
      have hsq : xc_Cbig ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_Cbig_ge12, hx]
      have e1 : -(a₀ * x ^ 2) / 2 = -(a₀ / 2 * x ^ 2) := by ring
      have e2 : -(a₀ * xc_Cbig ^ 2) / 2 = -(a₀ / 2 * xc_Cbig ^ 2) := by ring
      rw [e1, e2]; nlinarith only [hsq, ha₀0]
    exact hmono.trans (gw_xc_le_3Np_div_P ha₀0 hν0 hν2.le hP₀0 hNp_pos (by linarith only [hxc_Cbig_ge12])
      (by linarith only [hxc_Cbig_le_xcbig, hxc_big_le_xc, hxc_lt1])
      hxc_Cbig_small hH_Pgw1)
  have hmu_div_gwNu1 : μ₀ / gwNu a₀ ν 1 ≤ (1 + Np.eval a₀) ^ 3 :=
    mu_div_gwNu_one_le hν_ge23 hν2 hP₀0 hNp_pos hH_gw1 hH_mu2
  -- `P₀ ≤ Nlay.eval a₀ * β₀` from `rc9_layer_proved'` (`hLay₀`) at `x = 0`!
  have hP₀_le_Nlayβ : P₀ ≤ Nlay.eval a₀ * β₀ := by
    have ha_lay : A_lay ≤ a₀ :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hAcut_le
    have hN2_lt : _N2_lay.eval a₀ * Real.exp (-(1 / 16 * a₀)) < 1 := hA_lay a₀ ha_lay
    have hN2_le : _N2_lay.eval a₀ ≤ Real.exp (a₀ / 16) := by
      have h1 : _N2_lay.eval a₀ < Real.exp (1 / 16 * a₀) := by
        rw [Real.exp_neg] at hN2_lt
        have h2 := mul_lt_mul_of_pos_right hN2_lt (Real.exp_pos (1 / 16 * a₀))
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, one_mul] at h2
        exact h2
      have e : 1 / 16 * a₀ = a₀ / 16 := by ring
      rw [e] at h1; exact h1.le
    have hlogN2 : Real.log (_N2_lay.eval a₀) ≤ a₀ / 16 := by
      have h1 := Real.log_le_log (_N2_lay.eval_pos ha₀0.le) hN2_le
      rwa [Real.log_exp] at h1
    have hxe_nn : 0 ≤ xc - 4 * (a₀ * ν⁻¹)⁻¹ * Real.log (_N2_lay.eval a₀) := by
      have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
      have haL : a₀ ≤ a₀ * ν⁻¹ := le_mul_of_one_le_right ha₀0.le hL1
      have hinv : (a₀ * ν⁻¹)⁻¹ ≤ a₀⁻¹ := inv_anti₀ ha₀0 haL
      have hle_bd : 4 * (a₀ * ν⁻¹)⁻¹ * Real.log (_N2_lay.eval a₀) ≤ 1 / 4 := by
        have hlog_nn : 0 ≤ Real.log (_N2_lay.eval a₀) := by
          apply Real.log_nonneg
          have h2 : 2 ≤ _N2_lay.eval a₀ := hN2_lay_ge2.trans (PosPoly.eval_ge_const _ ha₀0.le)
          linarith
        calc 4 * (a₀ * ν⁻¹)⁻¹ * Real.log (_N2_lay.eval a₀)
            ≤ 4 * a₀⁻¹ * (a₀ / 16) := mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hlogN2 hlog_nn (by positivity)
          _ = 1 / 4 := by field_simp [ha₀0.ne']; ring
      linarith
    have hU0_le1 : refU0 ν β₀ 0 ≤ 1 := (hLay_U0 0 ⟨le_rfl, hxe_nn⟩).2
    have hf0_ge : P₀ / Nlay.eval a₀ ≤ f₀ 0 := hLay_f0 0 ⟨le_rfl, hxe_nn⟩
    have hf0_leβ : f₀ 0 ≤ β₀ := by
      unfold refU0 at hU0_le1
      have h1 : ν⁻¹ * f₀ 0 ≤ β₀ := by simpa only [one_mul] using (div_le_iff₀ hβ₀_pos).mp hU0_le1
      have h2 : f₀ 0 ≤ ν⁻¹ * f₀ 0 := le_mul_of_one_le_left (hAux_fnn 0 le_rfl) ((one_le_inv₀ hν0).mpr hν2.le)
      linarith only [h1, h2]
    exact (div_le_iff₀ (Nlay.eval_pos ha₀0.le)).mp (hf0_ge.trans hf0_leβ) |>.trans (le_of_eq (mul_comm _ _))
  clear hLay_U0 hLay_f0 hH_mu hH_mu2 hA_lay hA_dom
  -- Common decay bound: `Ndec.eval a₀ * β₀ ^ (1 - pExp ρ) ≤ 1`
  have hdec_le1 : Ndec.eval a₀ * β₀ ^ (1 - pExp ρ) ≤ 1 := by
    have ha_dec : A_dec ≤ a₀ :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le
    have h1 := (hA_dec a₀ ha_dec).le
    have hpow_le : β₀ ^ (1 - pExp ρ) ≤ Real.exp (-((pExp ρ - 1) / 3 * a₀)) := by
      rw [Real.rpow_def_of_pos hβ₀_pos]
      apply Real.exp_le_exp.mpr
      have ha3 : a₀ ≤ 3 * Real.log β₀ := CF₀.halog
      have h2 : (pExp ρ - 1) * (a₀ / 3) ≤ (pExp ρ - 1) * Real.log β₀ :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_left hpow_le (Ndec.eval_nonneg ha₀0.le)).trans h1
  -- Auxiliary `4 * P₀^(-ω₀) ≤ 1/8` and `2 * Nfc / P₀ ≤ 1/8`
  have h4ω : 4 * P₀ ^ (-omega0 ρ) ≤ 1 / 8 := by
    have ha1 : 2 * Real.log 32 / omega0 ρ ≤ a₀ := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hAcut_le
      linarith
    have h1 : Real.log 32 ≤ omega0 ρ * Real.log P₀ := by
      have e : 2 * Real.log 32 / omega0 ρ = 2 * (Real.log 32 / omega0 ρ) := by ring
      have h2 : Real.log 32 / omega0 ρ ≤ Real.log P₀ := by linarith only [ha1, hlogP₀_ge_half_a, e]
      exact (div_le_iff₀ hω₀_pos).mp h2 |>.trans (le_of_eq (mul_comm _ _))
    have h2 : Real.exp (-(omega0 ρ * Real.log P₀)) ≤ (32 : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 32)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h1)
    have hpow : P₀ ^ (-omega0 ρ) = Real.exp (-(omega0 ρ * Real.log P₀)) := by
      rw [Real.rpow_def_of_pos hP₀0]; congr 1; ring
    rw [hpow]; linarith
  have h2fc : 2 * Nfc.eval a₀ / P₀ ≤ 1 / 8 := by
    rw [div_le_iff₀ hP₀0]
    have h1 : Nfc.eval a₀ ≤ Nout.eval a₀ := by
      rw [hNout_all a₀]; exact hNm.fc.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
    linarith only [h1, hNout_le_Ndom.1, hNdom_le_P₀, Nfc.eval_nonneg ha₀0.le]
  -- `ϖ₁ ≤ P₀^(ω₀/2)` and `ϖ₂ ≤ 21 * (1 + Np)`
  have hϖ1_le : frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) := hAux_ϖ1
  have hϖ2_le : frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ 21 * (1 + Np.eval a₀) :=
    frameVarpi_le_of_eig_ge (Np := Np) hν_ge23 hν2 ha₀0 hP₀1 hlogP₀_ge3 hAux_eig2
  have hb0_all : ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α → |familyB0 PF β₀ hβ₀ α| ≤ 1 / 8 := by
    intro α hα
    have hb0_bd := familyB0_bound_of_alphaRange PF hβ₀ hα hFc_pin hAux_ampPin
      hP₀1 ha₀0.le hΔ₀_pos hPf1 (Nfc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le) h4ω h2fc
    have h2Naux_le_Nout : 2 * Naux.eval a₀ ≤ Nout.eval a₀ := by
      rw [hNout_all a₀]; exact hNm.aux.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
    have hb0_Nout : |familyB0 PF β₀ hβ₀ α| ≤ (Nout.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ := by
      have h1 : 2 * Naux.eval a₀ * Pamp.recip a₀ ≤ Nout.eval a₀ * Pamp.recip a₀ :=
        mul_le_mul_of_nonneg_right h2Naux_le_Nout (inv_nonneg.mpr (Pamp.eval_nonneg ha₀0.le))
      exact hb0_bd.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) hΔ₀_pos.le)
    have hNout_Δ_small : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * Δ₀ ≤ 1 := by
      have hprod : Nout.eval a₀ * M₀.eval a₀ ≤ Ndom.eval a₀ := by
        rw [hNdom_all a₀]
        have hM0_nn := M₀.eval_nonneg ha₀0.le
        have hNout_nn : 0 ≤ Nout.eval a₀ := by linarith only [hNout_ge1]
        have h1' : Nout.eval a₀ ≤ (1 + Nout.eval a₀) ^ 2 :=
          (by linarith only : Nout.eval a₀ ≤ 1 + Nout.eval a₀).trans (le_self_pow₀ (by linarith only [hNout_ge1]) (by norm_num))
        have h2' : M₀.eval a₀ ≤ (1 + M₀.eval a₀) ^ 2 :=
          (by linarith only : M₀.eval a₀ ≤ 1 + M₀.eval a₀).trans (le_self_pow₀ (by linarith only [hM0_nn]) (by norm_num))
        have h3' : 1 ≤ (1 + Np.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNp_pos])
        exact (mul_le_mul h1' h2' hM0_nn (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) h3')
      have h1 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) ≤ Ndec.eval a₀ := by
        rw [hNdec_all a₀]
        have hfac_nn : 0 ≤ 64 * (1 + 2 * Ke * a₀ + η₀_rel) := by
          have := mul_nonneg hKe_pos.le ha₀0.le
          linarith only [this, hη₀_nn]
        have hle1 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) ≤
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * Ndom.eval a₀ :=
          mul_le_mul_of_nonneg_left hprod hfac_nn
        have hle2 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Ndom.eval a₀ ≤
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * CρK * Ndom.eval a₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hfac_nn hCρK_ge1)
            (Ndom.eval_nonneg ha₀0.le)
        exact hle1.trans hle2
      unfold Δ₀ deltaScale
      have heq : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) =
          64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) * β₀ ^ (1 - pExp ρ) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ₀_pos (1 - pExp ρ)).le).trans hdec_le1
    have hb0_le18 : |familyB0 PF β₀ hβ₀ α| ≤ 1 / 8 := by
      have h1 : (Nout.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ≤ 2 * Nout.eval a₀ * Δ₀ := by
        have ha : Nout.eval a₀ * Pamp.recip a₀ ≤ Nout.eval a₀ :=
          mul_le_of_le_one_right (by linarith only [hNout_ge1]) hPamp_rec
        exact mul_le_mul_of_nonneg_right (by linarith only [ha, hNout_ge1]) hΔ₀_pos.le
      have h2 : 1 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
        have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
      have h3 : 64 * Nout.eval a₀ * Δ₀ ≤ 1 := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 64))
          (mul_nonneg (by linarith only [hNout_ge1]) hΔ₀_pos.le)
        have e1 : 64 * 1 * (Nout.eval a₀ * Δ₀) = 64 * Nout.eval a₀ * Δ₀ := by ring
        have e2 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * Δ₀) =
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * Δ₀ := by ring
        rw [e1, e2] at ha
        exact ha.trans hNout_Δ_small
      linarith only [hb0_Nout, h1, h3]
    exact hb0_le18
  have hpos_all : ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α → 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α :=
    fun α hα => by have := (abs_le.mp (hb0_all α hα)).1; linarith only [this]
  have hAux_sm : ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α →
      ContDiff ℝ ∞ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) ∧ ContDiff ℝ ∞ (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) :=
    fun α hα => hAux_box.1 α (hpos_all α hα)
  have hAux_cont : ∀ k : ℕ,
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
        ({α : Fin 4 → ℝ | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α} ×ˢ Icc (-(2 * C.R + 1)) (2 * C.R + 1)) ∧
      ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
        ({α : Fin 4 → ℝ | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α} ×ˢ Icc (-(2 * C.R + 1)) (2 * C.R + 1)) :=
    fun k => ⟨(hAux_box.2 k).1.mono (Set.prod_mono (fun α hα => hpos_all α hα) (subset_univ _)),
      (hAux_box.2 k).2.mono (Set.prod_mono (fun α hα => hpos_all α hα) (subset_univ _))⟩
  clear hAux_box
  clear hAux_ϖ1 hAux_eig2 hA_dec hAcut_le hβ_Ac hβ_Kp hP₀_pow3 hlogP₀_ge_half_a hCbigK_P₀ hKbig_P₀ hxc_Cbig_small
  -- Now split into Part 1 (`C_b^Kdeg` continuity) and Part 2 (pointwise `α` properties)!
  dsimp only
  refine ⟨?_, ?_⟩
  · -- Part 1: Continuity of `α ↦ (familyF0, familyT0)` into `C_b^Kdeg(ℝ)^2` for EVERY `Kdeg : ℕ`
    intro Kdeg α0 hα0 ε hε
    let box : Set (Fin 4 → ℝ) := {α | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α}
    let R₀ : ℝ := 2 * C.R + 1
    have hR₀ : 0 < R₀ := by dsimp only [R₀]; linarith only [C.hR_pos]
    have hsuppF : ∀ k : ℕ, ∀ α ∈ box, ∀ X : ℝ, R₀ ≤ |X| →
        iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) X = 0 := fun k α _ X hX =>
      iteratedDeriv_zero_outside (R := 2 * C.R) (fun Y hY => by
        unfold familyF0; dsimp only; rw [hχ.2.2.2.2 Y hY, mul_zero, zero_mul]) k hX
    have hsuppT : ∀ k : ℕ, ∀ α ∈ box, ∀ X : ℝ, R₀ ≤ |X| →
        iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) X = 0 := fun k α _ X hX =>
      iteratedDeriv_zero_outside (R := 2 * C.R) (fun Y hY => by
        unfold familyT0; dsimp only; rw [hχ.2.2.2.2 Y hY, zero_mul]) k hX
    have hper : ∀ k : ℕ, ∃ δ > 0, ∀ α ∈ box, (∀ i : Fin 4, |α i - α0 i| < δ) → ∀ X : ℝ,
        |iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) X -
          iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α0) X| < ε ∧
        |iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) X -
          iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α0) X| < ε := by
      intro k
      obtain ⟨δF, hδF, hF⟩ := uniform_cont_of_compact_support hR₀ (hsuppF k) (hAux_cont k).1 hα0 hε
      obtain ⟨δT, hδT, hT⟩ := uniform_cont_of_compact_support hR₀ (hsuppT k) (hAux_cont k).2 hα0 hε
      exact ⟨min δF δT, lt_min hδF hδT, fun α hα hαd X =>
        ⟨hF α hα (fun i => lt_of_lt_of_le (hαd i) (min_le_left _ _)) X,
         hT α hα (fun i => lt_of_lt_of_le (hαd i) (min_le_right _ _)) X⟩⟩
    choose δk hδk_pos hδk using hper
    have hne : (Finset.range (Kdeg + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ Kdeg)⟩
    refine ⟨(Finset.range (Kdeg + 1)).inf' hne δk,
      (Finset.lt_inf'_iff hne).mpr fun k _ => hδk_pos k,
      fun α hα hαd k hk X => ?_⟩
    have hmem : k ∈ Finset.range (Kdeg + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle : (Finset.range (Kdeg + 1)).inf' hne δk ≤ δk k := Finset.inf'_le _ hmem
    exact hδk k α hα (fun i => lt_of_lt_of_le (hαd i) hle) X
  · -- Part 2: Pointwise properties for every `α` in `InAlphaRange`
    intro α hα
    set F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
    set T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
    set y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
    set z := familyZ PF C β₀ hβ₀ α
    set Fconst : ℝ → ℝ → ℝ := fun _ X => F₀ X
    set Tconst : ℝ → ℝ → ℝ := fun _ X => T₀ X
    set k₀ := pinFnAt wPin ν β₀ (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
    set y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
    set epsStar := alphaEpsStar ν β₀ ρ M₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α
    set sumU : ℝ → ℝ := fun x =>
      α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
        α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
    set sumV : ℝ → ℝ := fun x =>
      α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
        α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
    -- Define `S0_sum = ∑ |α_i| θ_i(N0_scale)` and relate it to `epsStar * Δ₀`!
    set S0_sum : ℝ :=
      |α 0| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
      |α 1| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
      |α 2| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
      |α 3| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp
    have hθ_ratio : ∀ i : ModeIdx,
        colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i =
        Nmult.eval a₀ * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i :=
      fun i => colScale_eq_mul_of_eval (hNout_all a₀)
    have hϖ1_nn : 0 ≤ frameVarpi ν β₀ (S₀.eig .frame1) Np := by
      unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg hNp_pos.le hP₀0.le) _
    have hcs_N0_nn : ∀ i : ModeIdx,
        0 ≤ colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i :=
      fun i => colScale_nonneg (N := N0_scale) (Np := Np) (lam1 := S₀.eig .frame1)
        (c1 := S₀.pinCoeff .frame1) (c2 := S₀.pinCoeff .frame2) (i := i) ha₀0.le hP₀0 hϖ1_nn
    have hcs_Nout_nn : ∀ i : ModeIdx,
        0 ≤ colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i :=
      fun i => colScale_nonneg (N := Nout) (Np := Np) (lam1 := S₀.eig .frame1)
        (c1 := S₀.pinCoeff .frame1) (c2 := S₀.pinCoeff .frame2) (i := i) ha₀0.le hP₀0 hϖ1_nn
    have hEps_eq : epsStar * Δ₀ = Nmult.eval a₀ * S0_sum := by
      unfold epsStar alphaEpsStar S0_sum
      dsimp only
      rw [hθ_ratio .frame1, hθ_ratio .frame2, hθ_ratio .fast, hθ_ratio .amp]
      change Δ₀⁻¹ * _ * Δ₀ = _
      have hne : Δ₀ ≠ 0 := hΔ₀_pos.ne'
      field_simp [hne]
    have hS0_nn : 0 ≤ S0_sum := by
      unfold S0_sum
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (hcs_N0_nn .frame1))
        (mul_nonneg (abs_nonneg _) (hcs_N0_nn .frame2)))
        (mul_nonneg (abs_nonneg _) (hcs_N0_nn .fast))) (mul_nonneg (abs_nonneg _) (hcs_N0_nn .amp))
    have hEps_nn : 0 ≤ epsStar := by
      have h1 : 0 ≤ epsStar * Δ₀ := by rw [hEps_eq]; exact mul_nonneg (by linarith only [hNm.ge1]) hS0_nn
      exact nonneg_of_mul_nonneg_left h1 hΔ₀_pos
    have hS0_le_8N : S0_sum ≤ 8 * N0_scale.eval a₀ * Δ₀ := by
      unfold S0_sum colScale; dsimp only
      have hnorm1 : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
      have hnorm2 : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
      rw [hnorm1, hnorm2, abs_one, mul_one, mul_one]
      have h0 : |α 0| * (N0_scale.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np) ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have h1 : Δb₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ Δ₀ := by
          unfold Δb₀ deltaFlat
          have h2 : P₀ ^ (-omega0 ρ) * frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ 1 := by
            have h3 := mul_le_mul_of_nonneg_left hϖ1_le (Real.rpow_pos_of_pos hP₀0 (-omega0 ρ)).le
            have h4 : P₀ ^ (-omega0 ρ) * P₀ ^ (omega0 ρ / 2) = P₀ ^ (-(omega0 ρ / 2)) := by
              rw [← Real.rpow_add hP₀0]; congr 1; ring
            have h5 : P₀ ^ (-(omega0 ρ / 2)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hP₀1.le (by linarith only [hω₀_pos])
            linarith only [h3, h4, h5]
          calc Δ₀ * P₀ ^ (-omega0 ρ) * frameVarpi ν β₀ (S₀.eig .frame1) Np
              = Δ₀ * (P₀ ^ (-omega0 ρ) * frameVarpi ν β₀ (S₀.eig .frame1) Np) := by ring
            _ ≤ Δ₀ * 1 := mul_le_mul_of_nonneg_left h2 hΔ₀_pos.le
            _ = Δ₀ := mul_one _
        have h2 := mul_le_mul_of_nonneg_right hα.1 (mul_nonneg (N0_scale.eval_nonneg ha₀0.le) hϖ1_nn)
        have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * N0_scale.eval a₀ by linarith only [hN0_ge.1])
        exact h2.trans ((le_of_eq (by ring)).trans h3)
      have h1 : |α 1| * N0_scale.eval a₀ ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have h1a : |α 1| ≤ 2 * Δ₀ := hα.2.1.trans (by unfold Δb₀ at hΔb₀_le; linarith only [hΔb₀_le])
        have h1b := mul_le_mul_of_nonneg_right h1a (N0_scale.eval_nonneg ha₀0.le)
        exact h1b.trans (le_of_eq (by ring))
      have h2 : |α 2| * (N0_scale.eval a₀ * P₀) ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have ha2 : |α 2| ≤ 2 * Δ₀ / P₀ := by
          have h2a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2)) hΔ₀_pos.le
          exact hα.2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [h2a]) hP₀0.le)
        have h3 := mul_le_mul_of_nonneg_right ha2 (mul_nonneg (N0_scale.eval_nonneg ha₀0.le) hP₀0.le)
        have e : 2 * Δ₀ / P₀ * (N0_scale.eval a₀ * P₀) = 2 * N0_scale.eval a₀ * Δ₀ := by field_simp [hP₀0.ne']
        exact h3.trans (le_of_eq e)
      have h3 : |α 3| * (N0_scale.eval a₀ / P₀) ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have ha3 : |α 3| ≤ 2 * P₀ * Δ₀ := by
          have h3a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num : (0 : ℝ) ≤ 2)) hP₀0.le) hΔ₀_pos.le
          have h3b := hα.2.2.2
          linarith only [h3a, h3b]
        have h4 := mul_le_mul_of_nonneg_right ha3 (div_nonneg (N0_scale.eval_nonneg ha₀0.le) hP₀0.le)
        have e : 2 * P₀ * Δ₀ * (N0_scale.eval a₀ / P₀) = 2 * N0_scale.eval a₀ * Δ₀ := by field_simp [hP₀0.ne']
        exact h4.trans (le_of_eq e)
      linarith only [h0, h1, h2, h3]
    -- Also `|familyB0| ≤ (Nout * Pamp.recip + 1/4) * Δ₀`, `|h₀| ≤ Nh_b0 * Δ₀`, `|h₀| ≤ 1`!
    have hb0_bd := familyB0_bound_of_alphaRange PF hβ₀ hα hFc_pin hAux_ampPin
      hP₀1 ha₀0.le hΔ₀_pos hPf1 (Nfc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le) h4ω h2fc
    have h2Naux_le_Nout : 2 * Naux.eval a₀ ≤ Nout.eval a₀ := by
      rw [hNout_all a₀]; exact hNm.aux.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
    have hb0_Nout : |familyB0 PF β₀ hβ₀ α| ≤ (Nout.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ := by
      have h1 : 2 * Naux.eval a₀ * Pamp.recip a₀ ≤ Nout.eval a₀ * Pamp.recip a₀ :=
        mul_le_mul_of_nonneg_right h2Naux_le_Nout (inv_nonneg.mpr (Pamp.eval_nonneg ha₀0.le))
      exact hb0_bd.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) hΔ₀_pos.le)
    have hNout_Δ_small : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * Δ₀ ≤ 1 := by
      have hprod : Nout.eval a₀ * M₀.eval a₀ ≤ Ndom.eval a₀ := by
        rw [hNdom_all a₀]
        have hM0_nn := M₀.eval_nonneg ha₀0.le
        have hNout_nn : 0 ≤ Nout.eval a₀ := by linarith only [hNout_ge1]
        have h1' : Nout.eval a₀ ≤ (1 + Nout.eval a₀) ^ 2 :=
          (by linarith only : Nout.eval a₀ ≤ 1 + Nout.eval a₀).trans (le_self_pow₀ (by linarith only [hNout_ge1]) (by norm_num))
        have h2' : M₀.eval a₀ ≤ (1 + M₀.eval a₀) ^ 2 :=
          (by linarith only : M₀.eval a₀ ≤ 1 + M₀.eval a₀).trans (le_self_pow₀ (by linarith only [hM0_nn]) (by norm_num))
        have h3' : 1 ≤ (1 + Np.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNp_pos])
        exact (mul_le_mul h1' h2' hM0_nn (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) h3')
      have h1 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) ≤ Ndec.eval a₀ := by
        rw [hNdec_all a₀]
        have hfac_nn : 0 ≤ 64 * (1 + 2 * Ke * a₀ + η₀_rel) := by
          have := mul_nonneg hKe_pos.le ha₀0.le
          linarith only [this, hη₀_nn]
        have hle1 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) ≤
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * Ndom.eval a₀ :=
          mul_le_mul_of_nonneg_left hprod hfac_nn
        have hle2 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Ndom.eval a₀ ≤
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * CρK * Ndom.eval a₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hfac_nn hCρK_ge1)
            (Ndom.eval_nonneg ha₀0.le)
        exact hle1.trans hle2
      unfold Δ₀ deltaScale
      have heq : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) =
          64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) * β₀ ^ (1 - pExp ρ) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ₀_pos (1 - pExp ρ)).le).trans hdec_le1
    have hb0_le18 : |familyB0 PF β₀ hβ₀ α| ≤ 1 / 8 := by
      have h1 : (Nout.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ≤ 2 * Nout.eval a₀ * Δ₀ := by
        have ha : Nout.eval a₀ * Pamp.recip a₀ ≤ Nout.eval a₀ :=
          mul_le_of_le_one_right (by linarith only [hNout_ge1]) hPamp_rec
        exact mul_le_mul_of_nonneg_right (by linarith only [ha, hNout_ge1]) hΔ₀_pos.le
      have h2 : 1 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
        have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
      have h3 : 64 * Nout.eval a₀ * Δ₀ ≤ 1 := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 64))
          (mul_nonneg (by linarith only [hNout_ge1]) hΔ₀_pos.le)
        have e1 : 64 * 1 * (Nout.eval a₀ * Δ₀) = 64 * Nout.eval a₀ * Δ₀ := by ring
        have e2 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * Δ₀) =
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * Δ₀ := by ring
        rw [e1, e2] at ha
        exact ha.trans hNout_Δ_small
      linarith only [hb0_Nout, h1, h3]
    have hh0_bd : |y₀.h| ≤ Nh_b0.eval a₀ * Δ₀ ∧ |y₀.h| ≤ 1 := by
      have h2b : |2 * familyB0 PF β₀ hβ₀ α| ≤ 1 / 4 := by
        rw [abs_mul, abs_two]; linarith only [hb0_le18]
      have hh_eq : y₀.h = 1 / 2 * Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) := by
        unfold y₀ initStateOfAlpha familyH0; dsimp only; ring
      have htb := tube_h_bound hh_eq (show |familyB0 PF β₀ hβ₀ α| ≤ 3 / 2 * (1 / 12) by linarith only [hb0_le18]) h2b
      have h1 : (4 / 3) * |familyB0 PF β₀ hβ₀ α| ≤ Nh_b0.eval a₀ * Δ₀ := by
        rw [hNh_b0_all a₀]
        have hNaux_nn := Naux.eval_nonneg ha₀0.le
        have h2 : (4 / 3) * (2 * Naux.eval a₀ * Pamp.recip a₀ + 1 / 4) ≤ 4 * Naux.eval a₀ + 2 := by
          have ha : Naux.eval a₀ * Pamp.recip a₀ ≤ Naux.eval a₀ :=
            mul_le_of_le_one_right hNaux_nn hPamp_rec
          linarith only [ha, hNaux_nn]
        have h3 := (mul_le_mul_of_nonneg_left hb0_bd (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 hΔ₀_pos.le))
        exact h3
      exact ⟨htb.1.trans h1, by linarith only [htb.2]⟩
    -- Base datum & scalar cut properties at `y₀` (unpack leaves immediately & clear!)
    have hSc₀ := hSc_main y₀ hβ_sc hKlo hKhi hh0_bd.1
    have hInit₀ := hInit_main ell hell β₀ K₀ y₀.h hβ_init hKlo hKhi hh0_bd.1
    have hd₀_nn : ∀ x ≥ 0, 0 ≤ d₀ x := hSc₀.2.1
    have hSc_Wh : |sSup (profW ν β₀ '' Ici 0) - y₀.Wh| ≤ _N0_sc.eval a₀ := hSc₀.2.2
    have hInit_T0_nn : ∀ X, 0 ≤ baseT0Fn ν ρ χ β₀ K₀ y₀.h X := hInit₀.2.1.nonneg
    have hInit_cap := hInit₀.2.2.1
    clear hSc₀ hInit₀ hSc_main hInit_main hAux_cont hell ell hβ_sc hβ_init
    -- Differentiability of `sumU, sumV, z.1, z.2`
    have hdiff_chiU : ∀ i ∈ selectedModes, Differentiable ℝ (S₀.chiU i) := fun i hi =>
      (hAux_cd i hi).1.differentiable one_ne_zero
    have hdiff_chiV : ∀ i ∈ selectedModes, Differentiable ℝ (S₀.chiV i) := fun i hi =>
      (hAux_cd i hi).2.differentiable one_ne_zero
    have hdiff_sumU : Differentiable ℝ sumU :=
      ((((hdiff_chiU .frame1 (by simp [selectedModes])).const_mul (α 0)).add
        ((hdiff_chiU .frame2 (by simp [selectedModes])).const_mul (α 1))).add
        ((hdiff_chiU .fast (by simp [selectedModes])).const_mul (α 2))).add
        ((hdiff_chiU .amp (by simp [selectedModes])).const_mul (α 3))
    have hdiff_sumV : Differentiable ℝ sumV :=
      ((((hdiff_chiV .frame1 (by simp [selectedModes])).const_mul (α 0)).add
        ((hdiff_chiV .frame2 (by simp [selectedModes])).const_mul (α 1))).add
        ((hdiff_chiV .fast (by simp [selectedModes])).const_mul (α 2))).add
        ((hdiff_chiV .amp (by simp [selectedModes])).const_mul (α 3))
    have hderiv_sumU : ∀ x, deriv sumU x =
        α 0 * deriv (S₀.chiU .frame1) x + α 1 * deriv (S₀.chiU .frame2) x +
        α 2 * deriv (S₀.chiU .fast) x + α 3 * deriv (S₀.chiU .amp) x := by
      intro x
      have h1 := ((hdiff_chiU .frame1 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 0)
      have h2 := ((hdiff_chiU .frame2 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 1)
      have h3 := ((hdiff_chiU .fast (by simp [selectedModes])) x).hasDerivAt.const_mul (α 2)
      have h4 := ((hdiff_chiU .amp (by simp [selectedModes])) x).hasDerivAt.const_mul (α 3)
      exact (((h1.add h2).add h3).add h4).deriv
    have hderiv_sumV : ∀ x, deriv sumV x =
        α 0 * deriv (S₀.chiV .frame1) x + α 1 * deriv (S₀.chiV .frame2) x +
        α 2 * deriv (S₀.chiV .fast) x + α 3 * deriv (S₀.chiV .amp) x := by
      intro x
      have h1 := ((hdiff_chiV .frame1 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 0)
      have h2 := ((hdiff_chiV .frame2 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 1)
      have h3 := ((hdiff_chiV .fast (by simp [selectedModes])) x).hasDerivAt.const_mul (α 2)
      have h4 := ((hdiff_chiV .amp (by simp [selectedModes])) x).hasDerivAt.const_mul (α 3)
      exact (((h1.add h2).add h3).add h4).deriv
    have hdiff_κ1 : Differentiable ℝ (kappa1Cutoff C.Xc) :=
      (isKappa1_kappa1Cutoff C.Xc).1.differentiable (by simp)
    have hdiff_κ2η : Differentiable ℝ (fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) :=
      ((isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1.differentiable (by simp)).comp
        (((differentiable_id.sub_const 1).const_mul P₀).const_add innerC0)
    have hdiff_z1 : Differentiable ℝ z.1 := by
      have hz1_eq : z.1 = (kappa1Cutoff C.Xc *
          fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) * sumU := rfl
      rw [hz1_eq]; exact (hdiff_κ1.mul hdiff_κ2η).mul hdiff_sumU
    have hdiff_z2 : Differentiable ℝ z.2 := by
      have hz2_eq : z.2 = kappa1Cutoff C.Xc * sumV := rfl
      rw [hz2_eq]; exact hdiff_κ1.mul hdiff_sumV
    -- Derivative bounds for `kappa1Cutoff` and `kappa2Cutoff ∘ etaCoord`
    have hκ1'_bd : ∀ x, |deriv (kappa1Cutoff C.Xc) x| ≤ Cst := by
      intro x
      have hd : HasDerivAt (kappa1Cutoff C.Xc) (deriv smoothTransition (C.Xc + 1 - x) * (-1)) x := by
        unfold kappa1Cutoff
        exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x
          ((hasDerivAt_id x).const_sub (C.Xc + 1))
      rw [hd.deriv, mul_neg_one, abs_neg]; exact hCst _
    have hκ2'_bd : ∀ x, |deriv (fun t => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) x| ≤ Cst * P₀ := by
      intro x
      have hlin : HasDerivAt (fun t => 2 * (C.Kf * Real.log P₀) + 1 - (innerC0 + P₀ * (t - 1))) (-P₀) x := by
        have h1 : HasDerivAt (fun t => innerC0 + P₀ * (t - 1)) P₀ x := by
          have := ((hasDerivAt_id x).sub_const 1).const_mul P₀ |>.const_add innerC0
          simpa using this
        exact h1.const_sub _
      have hd : HasDerivAt (fun t => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (t - 1)))
          (deriv smoothTransition (2 * (C.Kf * Real.log P₀) + 1 - (innerC0 + P₀ * (x - 1))) * (-P₀)) x := by
        unfold kappa2Cutoff
        exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x hlin
      rw [hd.deriv, abs_mul, abs_neg, abs_of_pos hP₀0]
      exact mul_le_mul_of_nonneg_right (hCst _) hP₀0.le
    have hlogP₀_pos : 0 < Real.log P₀ := by linarith only [hlogP₀_ge3]
    have hCK_pos : 0 < C.K := by linarith only [C.hK_ge_Kf, C.hKf]
    -- Strip `|η| ≤ Kbig * log P₀` bounds on `sumU, sumV, deriv sumU, deriv sumV` (using `S0_sum`!)
    have hSum_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ Kbig * Real.log P₀ →
        |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤ S0_sum := by
      intro x hx hη
      have hη_amp : |etaCoord P₀ x| ≤ Cbig.K * Real.log P₀ := by
        rw [cutsDataWithKKinM_K]
        exact hη.trans (mul_le_mul_of_nonneg_right (by linarith only) (Real.log_nonneg hP₀1.le))
      have hb1 := hFr1_strip x hx hη
      have hb2 := hFr2_strip x hx hη
      have hb3 := hFa_strip x hx hη
      have hb4 := hAmp_strip x hx hη_amp
      have hsc1 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 := by
        unfold colScale; dsimp only
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN0_ge.2.1
          hϖ1_nn) (abs_nonneg _)
      have hsc2 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 := by
        unfold colScale; dsimp only
        have h1 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ N0_scale.eval a₀ :=
          ((mul_le_mul_of_nonneg_left hϖ2_le (Nfr.eval_nonneg ha₀0.le)).trans (le_of_eq (by ring))).trans hN0_ge.2.2.1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have hsc3 : Nfa.eval a₀ * P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast := by
        unfold colScale; dsimp only; exact mul_le_mul_of_nonneg_right hN0_ge.2.2.2.1 hP₀0.le
      have hsc4 : Namp.eval a₀ / P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp := by
        unfold colScale; dsimp only; exact div_le_div_of_nonneg_right hN0_ge.2.2.2.2 hP₀0.le
      have htU : |sumU x| ≤ |α 0| * |S₀.chiU .frame1 x| + |α 1| * |S₀.chiU .frame2 x| +
          |α 2| * |S₀.chiU .fast x| + |α 3| * |S₀.chiU .amp x| :=
        abs_sum4_le _ _ _ _ _ _ _ _
      have htV : |sumV x| ≤ |α 0| * |S₀.chiV .frame1 x| + |α 1| * |S₀.chiV .frame2 x| +
          |α 2| * |S₀.chiV .fast x| + |α 3| * |S₀.chiV .amp x| :=
        abs_sum4_le _ _ _ _ _ _ _ _
      have htU' : |deriv sumU x| ≤ |α 0| * |deriv (S₀.chiU .frame1) x| + |α 1| * |deriv (S₀.chiU .frame2) x| +
          |α 2| * |deriv (S₀.chiU .fast) x| + |α 3| * |deriv (S₀.chiU .amp) x| := by
        rw [hderiv_sumU x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have htV' : |deriv sumV x| ≤ |α 0| * |deriv (S₀.chiV .frame1) x| + |α 1| * |deriv (S₀.chiV .frame2) x| +
          |α 2| * |deriv (S₀.chiV .fast) x| + |α 3| * |deriv (S₀.chiV .amp) x| := by
        rw [hderiv_sumV x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have hP' := mul_le_mul_of_nonneg_left (add_le_add htU' htV') (inv_nonneg.mpr hP₀0.le)
      have hm1 := mul_le_mul_of_nonneg_left (hb1.trans hsc1) (abs_nonneg (α 0))
      have hm2 := mul_le_mul_of_nonneg_left (hb2.trans hsc2) (abs_nonneg (α 1))
      have hm3 := mul_le_mul_of_nonneg_left (hb3.trans hsc3) (abs_nonneg (α 2))
      have hm4 := mul_le_mul_of_nonneg_left (hb4.trans hsc4) (abs_nonneg (α 3))
      have hL : |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤
          |α 0| * (|S₀.chiU .frame1 x| + |S₀.chiV .frame1 x| + P₀⁻¹ * (|deriv (S₀.chiU .frame1) x| + |deriv (S₀.chiV .frame1) x|)) +
          |α 1| * (|S₀.chiU .frame2 x| + |S₀.chiV .frame2 x| + P₀⁻¹ * (|deriv (S₀.chiU .frame2) x| + |deriv (S₀.chiV .frame2) x|)) +
          |α 2| * (|S₀.chiU .fast x| + |S₀.chiV .fast x| + P₀⁻¹ * (|deriv (S₀.chiU .fast) x| + |deriv (S₀.chiV .fast) x|)) +
          |α 3| * (|S₀.chiU .amp x| + |S₀.chiV .amp x| + P₀⁻¹ * (|deriv (S₀.chiU .amp) x| + |deriv (S₀.chiV .amp) x|)) :=
        (add_le_add (add_le_add htU htV) hP').trans (le_of_eq (by ring))
      exact hL.trans (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4)
    -- Helper `S0_sum` scale comparisons (reused across `(b)`, `(c)`, `(e)`, `(g)`)
    have hsc_N0 :
        Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 ∧
        Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 ∧
        Nfa.eval a₀ * P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast ∧
        Namp.eval a₀ / P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold colScale; dsimp only
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN0_ge.2.1
          hϖ1_nn) (abs_nonneg _)
      · unfold colScale; dsimp only
        have h1 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ N0_scale.eval a₀ :=
          ((mul_le_mul_of_nonneg_left hϖ2_le (Nfr.eval_nonneg ha₀0.le)).trans (le_of_eq (by ring))).trans hN0_ge.2.2.1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · unfold colScale; dsimp only; exact mul_le_mul_of_nonneg_right hN0_ge.2.2.2.1 hP₀0.le
      · unfold colScale; dsimp only; exact div_le_div_of_nonneg_right hN0_ge.2.2.2.2 hP₀0.le
    -- (b) Cold `[0, xc]` bounds via `adm_cold_part`
    obtain ⟨hCold_S0, hPart_b⟩ := adm_cold_part
      (ν := ν) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kbig := Kbig) (CbigK := Cbig.K)
      (a₀ := a₀) (P₀ := P₀) (μ₀ := μ₀) (Δ₀ := Δ₀) (Np_a := Np.eval a₀)
      (Namp_a := Namp.eval a₀) (Nfa_a := Nfa.eval a₀) (Nm_a := Nmult.eval a₀)
      (S0_sum := S0_sum) (epsStar := epsStar)
      (α0 := α 0) (α1 := α 1) (α2 := α 2) (α3 := α 3)
      (θ0 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1|)
      (θ1 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2|)
      (cs0 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1)
      (cs1 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2)
      (cs2 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast)
      (cs3 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp)
      (z1 := z.1) (z2 := z.2) (sumU := sumU) (sumV := sumV) (d0 := d₀)
      (u0 := S₀.chiU .frame1) (u1 := S₀.chiU .frame2) (u2 := S₀.chiU .fast) (u3 := S₀.chiU .amp)
      (v0 := S₀.chiV .frame1) (v1 := S₀.chiV .frame2) (v2 := S₀.chiV .fast) (v3 := S₀.chiV .amp)
      C.five_lt_Xc C.hKf hP₀0 hμ₀0 hNp_pos (Namp.eval_nonneg ha₀0.le) (Nfa.eval_nonneg ha₀0.le)
      hlogP₀_pos hKbig_pos hCK_pos hCbigK_nn hxc_lt1 hxc_Cbig_le_xcbig
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hderiv_sumU hderiv_sumV rfl hS0_nn hEps_eq
      hNm.ge1 hNm.np3 hsc_N0.1 hsc_N0.2.1 hsc_N0.2.2.1 hsc_N0.2.2.2
      (hcs_N0_nn .frame1) (hcs_N0_nn .frame2) (hcs_N0_nn .fast) hd₀_nn
      (fun x hx => (hFr1_cold x hx).2) (fun x hx => (hFr2_cold x hx).2)
      (fun x hx => ⟨(hFa_cold x hx).2.2.1, (hFa_cold x hx).2.2.2.1, (hFa_cold x hx).2.2.2.2⟩)
      (fun x hx => (hAmp_cold x hx).2) hAmp_strip hSum_strip hgwNu_edge hgw_edge
    -- (c) Strip `|η| ≤ Z₀` via `adm_strip_part`
    obtain ⟨hStrip_S0, hPart_c⟩ := adm_strip_part
      (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kbig := Kbig) (P₀ := P₀) (Δ₀ := Δ₀)
      (Cst := Cst) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀) (S0_sum := S0_sum) (epsStar := epsStar)
      (z1 := z.1) (z2 := z.2) (sumU := sumU) (sumV := sumV)
      hP₀0 hP₀1 hCst_pos hK_le_Kbig hS0_nn hEps_nn hΔ₀_pos hNm.ge1 hNm.cst3 hNout_ge1 hEps_eq
      rfl rfl hdiff_κ1 hdiff_κ2η hdiff_sumU hdiff_sumV hκ1'_bd hκ2'_bd hSum_strip
    -- (d) Hot fuel and `ηe ≤ η → z.1 x = 0`
    have hZu_zero_ηe : ∀ x ≥ 0, ηe ≤ etaCoord P₀ x → z.1 x = 0 := fun x _ hη =>
      familyZ_hot_fuel_zero PF C β₀ hβ₀ α (by unfold ηe at hη; linarith only [hη])
    have hPart_d : ∀ x ≥ 0, 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x → z.1 x = 0 :=
      fun x hx hη => hZu_zero_ηe x hx (by unfold ηe; linarith only [hη])
    -- (e) Hot temperature `x ≥ xZ` via `adm_hot_part`
    have hϖ2_nn : 0 ≤ frameVarpi ν β₀ (S₀.eig .frame2) Np := by
      unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg hNp_pos.le hP₀0.le) _
    have hxZ_nn : 0 ≤ xZ := by
      have h1' : xc ≤ xZ := cutPoint_mono hP₀1.le (by linarith only [hCK_pos])
      linarith only [hxc_Cbig_ge12, hxc_Cbig_le_xcbig, hxc_big_le_xc, h1']
    obtain ⟨hHotV_S0, hPart_e1, hPart_e2⟩ := adm_hot_part
      (Xc := C.Xc) (K := C.K) (Kbig := Kbig) (CbigK := Cbig.K) (CX := CX)
      (a₀ := a₀) (P₀ := P₀) (Δ₀ := Δ₀) (Cst := Cst) (c₂ := c₂)
      (Nfa_a := Nfa.eval a₀) (Namp_a := Namp.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (S0_sum := S0_sum) (epsStar := epsStar)
      (α0 := α 0) (α1 := α 1) (α2 := α 2) (α3 := α 3)
      (θ0 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1|)
      (θ1 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2|)
      (cs0 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1)
      (cs1 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2)
      (cs2 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast)
      (cs3 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp)
      (z2 := z.2) (sumU := sumU) (sumV := sumV) (u3 := S₀.chiU .amp)
      (v0 := S₀.chiV .frame1) (v1 := S₀.chiV .frame2) (v2 := S₀.chiV .fast) (v3 := S₀.chiV .amp)
      ha₀0 hP₀0 hP₀1 hCst_pos hc₂_pos rfl hCX_ge7 (Nfa.eval_nonneg ha₀0.le) (Namp.eval_nonneg ha₀0.le)
      hlogP₀_pos hKbig_pos hCK_pos hCbigK_nn hxZ_nn hxZbig_le_xZCbig hgap_le hgap_Cbig_le hc2_decay
      rfl hS0_nn hEps_nn hΔ₀_pos hEps_eq hNm.cx3 hNm.cx3_pure hNout_ge1
      hsc_N0.1 hsc_N0.2.1 hsc_N0.2.2.1 hsc_N0.2.2.2
      (mul_nonneg (mul_nonneg (Nfr.eval_nonneg ha₀0.le) hϖ1_nn) (abs_nonneg _))
      (mul_nonneg (mul_nonneg (Nfr.eval_nonneg ha₀0.le) hϖ2_nn) (abs_nonneg _))
      rfl (fun x hx => familyZ_far_temp_zero PF C β₀ hβ₀ α hx)
      (fun x hx => familyZ_deriv_far_temp_zero PF C β₀ hβ₀ α hx (hdiff_z2 x))
      hdiff_κ1 hdiff_sumV hκ1'_bd (fun _ => rfl) hderiv_sumV hSum_strip hAmp_strip
      (fun x hx => (hFr1_hot x hx).1) (fun x hx => (hFr2_hot x hx).1)
      (fun x hx => ⟨(hFa_hot x hx).1, (hFa_hot x hx).2.1⟩) hAmp_hot
    -- (a) Relative fuel bound + admissibility & caps via `adm_sign_cap_part`
    have hSumU_rel : ∀ x ≥ 0, etaCoord P₀ x ≤ Ke * Real.log P₀ →
        |sumU x| ≤ epsStar * Δ₀ * (1 + 2 * Ke * a₀ + η₀_rel) * f₀ x := by
      intro x hx hη_Ke
      have h1_le_K : ∀ t : ℝ, t ≤ Ke * Real.log P₀ → 1 + t ≤ 1 + 2 * Ke * a₀ + η₀_rel := fun t ht => by
        have h1' := mul_le_mul_of_nonneg_left hlogP₀_le hKe_pos.le
        have e : Ke * (2 * a₀) = 2 * Ke * a₀ := by ring
        linarith only [ht, h1', e, hη₀_nn]
      have hbound_i : ∀ i ∈ selectedModes,
          |S₀.chiU i x| ≤ colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i *
            (1 + 2 * Ke * a₀ + η₀_rel) * f₀ x := by
        intro i hi
        have hNrel_le_Nout : Nrel.eval a₀ ≤ Nout.eval a₀ := by
          rw [hNout_all a₀]
          exact hNm.rel.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
        have hcs_le : colScale ν β₀ Np Nrel (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i ≤
            colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i := by
          cases i <;> unfold colScale <;> dsimp only
          · exact div_le_div_of_nonneg_right hNrel_le_Nout hP₀0.le
          · exact div_le_div_of_nonneg_right hNrel_le_Nout hP₀0.le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNrel_le_Nout hϖ1_nn) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right hNrel_le_Nout (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right hNrel_le_Nout hP₀0.le
        have hrel := hRel₀ i hi
        rcases le_total (etaCoord P₀ x) η₀_rel with hle | hge
        · have h2' : 1 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
            have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
          exact (hrel.2 x hx hle).trans (mul_le_mul_of_nonneg_right
            (hcs_le.trans (le_mul_of_one_le_right (hcs_Nout_nn i) h2')) (hAux_fnn x hx))
        · exact (hrel.1 x hx hge hη_Ke).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hcs_le (h1_le_K _ hη_Ke) (by linarith only [hge, hη₀_nn]) (hcs_Nout_nn i)) (hAux_fnn x hx))
      have m0 := mul_le_mul_of_nonneg_left (hbound_i .frame1 (by simp [selectedModes])) (abs_nonneg (α 0))
      have m1 := mul_le_mul_of_nonneg_left (hbound_i .frame2 (by simp [selectedModes])) (abs_nonneg (α 1))
      have m2 := mul_le_mul_of_nonneg_left (hbound_i .fast (by simp [selectedModes])) (abs_nonneg (α 2))
      have m3 := mul_le_mul_of_nonneg_left (hbound_i .amp (by simp [selectedModes])) (abs_nonneg (α 3))
      have heq_e : epsStar * Δ₀ =
          |α 0| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
          |α 1| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
          |α 2| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
          |α 3| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp := by
        rw [hEps_eq, hθ_ratio .frame1, hθ_ratio .frame2, hθ_ratio .fast, hθ_ratio .amp]
        unfold S0_sum; ring
      rw [heq_e]
      exact (abs_sum4_le _ _ _ _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans (le_of_eq (by ring)))
    obtain ⟨hFuel_rel, hAdmiss_F0, hAdmiss_T0⟩ := adm_sign_cap_part
      (ν := ν) (ρ := ρ) (R := C.R) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kminus := C.Kminus) (Kplus := C.Kplus) (χ := χ)
      (β₀ := β₀) (K₀ := K₀) (h₀ := y₀.h) (a₀ := a₀) (P₀ := P₀) (Δ₀ := Δ₀)
      (Cbd_base := Cbd_base) (Ke := Ke) (η₀_rel := η₀_rel)
      (Np_a := Np.eval a₀) (N0_a := N0_scale.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (Naux_a := Naux.eval a₀) (Nsc_a := _N0_sc.eval a₀) (Nlay_a := Nlay.eval a₀)
      (Ndom_a := Ndom.eval a₀) (Ndec_a := Ndec.eval a₀) (CρK := CρK) (M0_a := M₀.eval a₀)
      (CX := CX) (S0_sum := S0_sum) (epsStar := epsStar)
      (F₀ := F₀) (T₀ := T₀) (z1 := z.1) (z2 := z.2) (sumU := sumU) (f0 := f₀) (d0 := d₀) (y₀ := y₀)
      hν0 hρ hρR hp_gt1 C.hR_pos hχ hβ₀_pos hK₀_pos C.hKminus_pos C.hKmp hKhi
      ha₀0 hP₀0 hP₀1 hΔ₀_pos hCbd_base_pos hKe_pos rfl hη₀_nn hlogP₀_ge3
      hNp_pos (M₀.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le) (_N0_sc.eval_nonneg ha₀0.le) (Nlay.eval_nonneg ha₀0.le)
      hN0_ge.1 (Nmult.eval_nonneg ha₀0.le) hNm.sc hNm.lay hNm.cx3_pure
      (hNout_all a₀) hNout_ge1 (hNdom_all a₀) rfl hCρK_ge1 (hNdec_all a₀) hdec_le1 hP₀_le_Nlayβ
      hS0_nn hS0_le_8N hEps_eq hNout_Δ_small rfl
      (fun x => by unfold d₀ refDepth ChartState.yh; dsimp only [y₀, initStateOfAlpha]; ring) hd₀_nn hAux_fnn hSc_Wh
      (fun x hx => hAux_yh K₀ ⟨hKlo, hKhi⟩ y₀.h hh0_bd.2 x hx)
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (hAux_sm α hα).1 (hAux_sm α hα).2 hInit_cap hInit_T0_nn
      hSumU_rel hZu_zero_ηe (fun x hx => (hPart_b x hx).1) (fun x hx hη => (hPart_c x hx hη).1)
      (fun x hx => (hHotV_S0.1 x hx).1) hHotV_S0.2.2
    -- (f) Augmented form from `uc8_familylemma_statement'` (`hbox_fam`) + `hb0_Nout`
    obtain ⟨_, hpin0, hG0, hNeg_u0, hNeg_Qu0, _, _, _, _, hI0, _⟩ := hbox_fam α hα
    -- (g) Continuity + Gaussian bounds via `adm_gauss_g12_part` & `adm_gauss_g3_part`
    have hcont_z1 : Continuous z.1 := hdiff_z1.continuous
    have hcont_z2 : Continuous z.2 := hdiff_z2.continuous
    have hcont_dz1 : Continuous (deriv z.1) := by
      have hz1_eq : z.1 = fun x => kappa1Cutoff C.Xc x *
          kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1)) * sumU x := rfl
      rw [hz1_eq]
      have hc1 : ContDiff ℝ 1 (kappa1Cutoff C.Xc) := ((isKappa1_kappa1Cutoff C.Xc).1).of_le (by simp)
      have hc2 : ContDiff ℝ 1 (fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) :=
        (((isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1).of_le (by simp)).comp
          (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hcU : ContDiff ℝ 1 sumU := by
        show ContDiff ℝ 1 (fun x => α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
          α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x)
        exact (((contDiff_const.mul (hAux_cd .frame1 (by simp [selectedModes])).1).add
          (contDiff_const.mul (hAux_cd .frame2 (by simp [selectedModes])).1)).add
          (contDiff_const.mul (hAux_cd .fast (by simp [selectedModes])).1)).add
          (contDiff_const.mul (hAux_cd .amp (by simp [selectedModes])).1)
      exact (contDiff_one_iff_deriv.mp ((hc1.mul hc2).mul hcU)).2
    have hcont_dz2 : Continuous (deriv z.2) := by
      have hz2_eq : z.2 = fun x => kappa1Cutoff C.Xc x * sumV x := rfl
      rw [hz2_eq]
      have hc1 : ContDiff ℝ 1 (kappa1Cutoff C.Xc) := ((isKappa1_kappa1Cutoff C.Xc).1).of_le (by simp)
      have hcV : ContDiff ℝ 1 sumV := by
        show ContDiff ℝ 1 (fun x => α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
          α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x)
        exact (((contDiff_const.mul (hAux_cd .frame1 (by simp [selectedModes])).2).add
          (contDiff_const.mul (hAux_cd .frame2 (by simp [selectedModes])).2)).add
          (contDiff_const.mul (hAux_cd .fast (by simp [selectedModes])).2)).add
          (contDiff_const.mul (hAux_cd .amp (by simp [selectedModes])).2)
      exact (contDiff_one_iff_deriv.mp (hc1.mul hcV)).2
    obtain ⟨hPart_g1, hPart_g2⟩ := adm_gauss_g12_part
      (ν := ν) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (CX := CX) (Cst := Cst)
      (a₀ := a₀) (P₀ := P₀) (μ₀ := μ₀) (Δ₀ := Δ₀) (Np_a := Np.eval a₀)
      (N0_a := N0_scale.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (S0_sum := S0_sum) (epsStar := epsStar) (z1 := z.1) (z2 := z.2)
      hν0 hν2 C.five_lt_Xc rfl hCX_ge7 (by linarith only [ha₀50]) ha₀0 hP₀0 hP₀1 hμ₀0 hCst_pos hNp_pos hΔ₀_pos
      hS0_nn hEps_nn hEps_eq hN0_ge.1 (Nmult.eval_nonneg ha₀0.le) (hNout_all a₀) hNout_ge1
      hNm.cst3 hNm.cx3 hNm.npAdd hNm.g1 hxc_lt1 (hxZ_le_xZbig.trans hxZbig_le2) hηe_lt_Z₀
      hH_gw1 hH_Pgw1 hmu_div_gwNu1
      (fun x hx => hgw_edge x ((hxc_Cbig_le_xcbig.trans hxc_big_le_xc).trans hx))
      hcont_dz1 hcont_dz2
      (fun x hη => familyZ_deriv_hot_fuel_zero PF C β₀ hβ₀ α hP₀0 (by linarith only [hη]) (hdiff_z1 x))
      (fun x hx => familyZ_deriv_far_temp_zero PF C β₀ hβ₀ α hx (hdiff_z2 x))
      (fun x hx => (hPart_b x hx).2) (fun x hx hη => (hStrip_S0 x hx hη).2)
      (fun x hx => (hHotV_S0.1 x hx).2) hHotV_S0.2.1
    have hPart_g3 : x2Norm a₀ z.1 z.2 ≤ Nout.eval a₀ * P₀ * Δ₀ := adm_gauss_g3_part
      (ν := ν) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kbig := Kbig) (CbigK := Cbig.K) (CX := CX)
      (a₀ := a₀) (P₀ := P₀) (μ₀ := μ₀) (Δ₀ := Δ₀) (Np_a := Np.eval a₀)
      (N0_a := N0_scale.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (Nsc_a := _N0_sc.eval a₀) (Naux_a := Naux.eval a₀) (S0_sum := S0_sum)
      (α0 := α 0) (α1 := α 1) (α2 := α 2) (α3 := α 3)
      (θ0 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1|)
      (θ1 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2|)
      (θ2 := Nfa.eval a₀ * P₀) (θ3 := Namp.eval a₀ / P₀)
      (cs0 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1)
      (cs1 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2)
      (cs2 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast)
      (cs3 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp)
      (z1 := z.1) (z2 := z.2) (sumU := sumU) (f0 := f₀) (d0 := d₀)
      (u0 := S₀.chiU .frame1) (u1 := S₀.chiU .frame2) (u2 := S₀.chiU .fast) (u3 := S₀.chiU .amp)
      hν0 C.five_lt_Xc rfl hCX_ge7 ha₀0 hP₀0 hP₀1 hNp_pos (_N0_sc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le)
      (N0_scale.eval_nonneg ha₀0.le) hΔ₀_pos hKbig_pos hK_le_Kbig hxc_Cbig_ge12 hxc_Cbig_le_xcbig
      hxc_big_le_xc hxc_lt1 hηe_lt_Z₀ rfl hS0_nn hS0_le_8N (hNout_all a₀) hNm.g3
      hsc_N0.1 hsc_N0.2.1 hsc_N0.2.2.1 hsc_N0.2.2.2
      (hcs_N0_nn .frame1) (hcs_N0_nn .frame2) (hcs_N0_nn .fast) (hcs_N0_nn .amp) hmu_div_gwNu1
      rfl (fun _ => rfl) hdiff_z1 hcont_z1 hcont_z2
      (fun x hx => ⟨familyZ_far_fuel_zero PF C β₀ hβ₀ α hx, familyZ_far_temp_zero PF C β₀ hβ₀ α hx⟩)
      hAux_fnn (fun x hx => (hH_f x hx).2.1.trans (hH_f x hx).2.2)
      (fun x hx => ⟨(hFr1_cold x ⟨hx.1, hx.2.trans hxc_Cbig_le_xcbig⟩).1,
        (hFr2_cold x ⟨hx.1, hx.2.trans hxc_Cbig_le_xcbig⟩).1,
        (hFa_cold x ⟨hx.1, hx.2.trans hxc_Cbig_le_xcbig⟩).2.1, (hAmp_cold x hx).1⟩)
      (fun x hx hη => by
        have hst := hSum_strip x hx hη
        have h1 : 0 ≤ |sumV x| := abs_nonneg _
        have h2 : 0 ≤ P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) := by positivity
        linarith only [hst, h1, h2])
      hZu_zero_ηe (fun x hx => ⟨(hCold_S0 x hx).1, (hCold_S0 x hx).2.1⟩)
      (fun x hx hη => (hStrip_S0 x hx hη).1) (fun x hx => (hHotV_S0.1 x hx).1)
      (fun x hx => by
        have hyh_bd : |y₀.yh ν x| ≤ Naux.eval a₀ * P₀ := hAux_yh K₀ ⟨hKlo, hKhi⟩ y₀.h hh0_bd.2 x hx
        have heq : d₀ x = (sSup (profW ν β₀ '' Ici 0) - y₀.Wh) - y₀.yh ν x := by
          unfold d₀ refDepth ChartState.yh; dsimp only [y₀, initStateOfAlpha]; ring
        have h2' : 1 + _N0_sc.eval a₀ ≤ (1 + _N0_sc.eval a₀) * P₀ :=
          le_mul_of_one_le_right (by linarith only [_N0_sc.eval_nonneg ha₀0.le]) hP₀1.le
        rw [heq]; linarith only [(abs_le.mp hSc_Wh).2, (abs_le.mp hyh_bd).1, h2'])
    -- Assemble all conjuncts `(a)`–`(g)` of `rc9_admissible_statement'`!
    exact ⟨hAdmiss_F0.1, hAdmiss_T0.1, fun X => ⟨hAdmiss_F0.2 X, hAdmiss_T0.2 X⟩,
      hFuel_rel, hZu_zero_ηe, hPart_b, hPart_c, hPart_d,
      hPart_e1, hPart_e2, hHotV_S0.2.2,
      hpin0, hG0, hb0_Nout, hNeg_u0, hNeg_Qu0, hI0,
      hPart_g1, hPart_g2, hPart_g3⟩

/-- **Theorem `rc9:admissible` for the final family**, from Lemma `uc8:familylemma` for the same cuts. -/
theorem rc9_admissible_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) (ρ : ℕ)
    (C : CutsData) (χ : ℝ → ℝ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ) :
    rc9_admissible_statement' Φ.PF ρ C χ := by
  intro h1 h2 h3 h4 hχ
  exact rc9_admissible_of_final_cols Φ.PF ρ C χ hF.Qfree hF.frames hF.fast hF.amp hF.relfour
    (V.coldtrajv5_scalarcut_of ν ρ C.Kminus C.Kplus) (V.hottempv5_initialdata_of ν ρ C.Kminus C.Kplus C.R χ)
    hF.fastcol hFam (admInputs_final Φ h3 C hχ.1) h1 h2 h3 h4 hχ

end ThermoBlowup.Dyn.Final
