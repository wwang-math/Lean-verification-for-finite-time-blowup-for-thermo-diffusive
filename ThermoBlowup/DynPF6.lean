import ThermoBlowup.DynPF5
import ThermoBlowup.DynV4
import ThermoBlowup.DynVI_3
import ThermoBlowup.DynVIIA4
import ThermoBlowup.DynVIIC10
import ThermoBlowup.ActualK3
import ThermoBlowup.ActualK4

/-!
# Round 11 — Track E0, Part (d.2): Discharging `DynVI_3`, `DynVIIA4`, `DynVIIC10`, and `DynV4`

Using the audited and coordinator-cleared modules `DynPF5`, `DynV4`, `DynVI_3`, `DynVIIA4`,
`DynVIIC10`, `ActualK3`, and `ActualK4`, this file establishes:

1. **Section 1 (`DynVI_3`, `DynVIIA4`, `DynVIIC10` literal `Need.*` discharges & zero-`Need.*` instantiations)**:
   - `canonPF_centralpinv4_theorem_all_VI3`: **literal discharge of `DynVI_3.Need.centralpinv4_theorem_all`**,
     with zero-`Need.*` instantiations on `canonPF` of **#13 `filteredprepv6:pinned`**
     (`canonPF_filteredprepv6_pinned`, `canonPF_filteredprepv6_pinned_exists_cut`) and
     **#15 `filteredprepv6:rawreserve`** (`canonPF_filteredprepv6_rawreserve`).
   - `canonPF_prelowv4_lambda2_asymp_VIIA4`: **literal discharge of `DynVIIA4.Need.prelowv4_lambda2_asymp`**.
   - `canonPF_centralspacev4_hot_of_large_Kin`: **literal discharge of `DynVIIA4.Need.centralspacev4_hot`**
     for every `C : CutsData` with `C.H ≤ Hmax` and `K_need ≤ C.Kin`, together with a zero-`Need.*`
     instantiation of **#33 `fimiv7:P32`** (`canonPF_fimiv7_P32_of_large_Kin`)!
   - `canonPF_originInputs`: **literal discharge of `DynVIIC10.Need.OriginInputs ν βmin`** (pure static
     Part III origin asymptotics `(profW ν β 0 - calW β) / β → -1`, `0 ≤ a ≤ 3 log β`, `β ≤ P ≤ N_P(a) β`),
     together with a concrete **zero-`Need.*` instantiation of #77 `evo:origin`** (`canonPF_evo_origin`)!
2. **Section 2 (Sharp `‖Actual.Fa‖ ≤ N_Fa(a) * √P` & Measurability)**:
   - `canon_norm_Fa_le_sqrtP`: sharp Gaussian-weighted ambient bound `‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa(a) * √P`
     proved from `canon_profile_H1`, `canon_profile_H8`, `canon_profile_H9`, and `Fa_family` via the exact
     exponent cancellation `P^{2 - 2/ν} * P^{2/ν - 1} = P`.
   - `aestronglyMeasurable_toLpOU_of_measurable` & `aestronglyMeasurable_augYNorm_splitKernel`:
     joint-measurability bridge `t ↦ S.augYNorm C.M (S.splitKernel (s - t) (src t, 0))` (and `‖(·).1‖`)
     via `hermiteBasis`, `StronglyMeasurable.integral_prod_right'`, `Sectorial.semigroup_hasDerivAt`,
     and a countable rational `iSup` representation of `R10.stripSup` via `intervalAvgCLM`.
3. **Section 3 (`DynV4.Need.allpairv4_burning_kernel` + Zero-`Need.*` Instantiations of `DynV4`)**:
   - `actual_fourier_bridge_of_canonPF`: reusable alignment package between `Actual.*` and `canonPF`.
   - `canonPF_allpairv4_burning_kernel`: **literal discharge of `DynV4.Need.allpairv4_burning_kernel`**
     combining `ActualK2.artificialv4_fullkernel_actual` (`KburnFull`), `ActualK4.ordinarykernelv4_theorem_actual`
     (`KordFull`), `DynPF5.splitKernel_obs_eq_actual_of_fourier`, and `aestronglyMeasurable_augYNorm_splitKernel`.
   - `canonPF_reactbridgev5_convolution_gen` & `canonPF_reactbridgev5_convolution`: **concrete zero-`Need.*`
     instantiations** on `canonPF` of `DynV4.reactbridgev5_convolution_gen_statement` and
     **#7 `reactbridgev5:convolution`**.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real Complex Metric
open scoped Real NNReal ENNReal

namespace ThermoBlowup.Dyn.PF

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### Section 1: Literal Discharges for `DynVI_3`, `DynVIIA4`, and `DynVIIC10` -/

section QuickDischarges

/-- **Literal discharge of `DynVI_3.Need.centralpinv4_theorem_all`** for `canonPF_of_framePin_ne_zero`. -/
theorem canonPF_centralpinv4_theorem_all_VI3 {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem_all
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) :=
  canonPF_centralpinv4_theorem_all hL1 hL2 hwPin hβ₁ hpin

/-- Concrete zero-`Need.*` instantiation of **#13 Lemma `filteredprepv6:pinned`** (`DynVI_3`) on `canonPF`. -/
theorem canonPF_filteredprepv6_pinned {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (C : CutsData) :
    ThermoBlowup.Dyn.VI.filteredprepv6_pinned_statement''
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) C :=
  ThermoBlowup.Dyn.VI.filteredprepv6_pinned_of _ C
    (canonPF_centralpinv4_theorem_all_VI3 hL1 hL2 hwPin hβ₁ hpin)

/-- Existential-cut zero-`Need.*` instantiation of **#13 Lemma `filteredprepv6:pinned`** on `canonPF`. -/
theorem canonPF_filteredprepv6_pinned_exists_cut {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (H : ℝ) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin →
      filteredprepv6_pinned_statement' (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) C :=
  ThermoBlowup.Dyn.VI.filteredprepv6_pinned_exists_cut _
    (canonPF_centralpinv4_theorem_all_VI3 hL1 hL2 hwPin hβ₁ hpin) H

/-- Concrete zero-`Need.*` instantiation of **#15 Lemma `filteredprepv6:rawreserve`** (`DynVI_3`) on `canonPF`. -/
theorem canonPF_filteredprepv6_rawreserve {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    filteredprepv6_rawreserve_statement'
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) ρ C χ :=
  ThermoBlowup.Dyn.VI.filteredprepv6_rawreserve_of _ ρ C χ

/-- **Literal discharge of `DynVIIA4.Need.prelowv4_lambda2_asymp`** for `canonPF_of_framePin_ne_zero`. -/
theorem canonPF_prelowv4_lambda2_asymp_VIIA4 {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ThermoBlowup.Dyn.VIIA.Need.prelowv4_lambda2_asymp
      (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) :=
  canonPF_prelowv4_lambda2_asymp hL1 hL2 hwPin hβ₁ hpin

set_option maxHeartbeats 1600000 in
/-- **Literal discharge of `DynVIIA4.Need.centralspacev4_hot`** for every `C : CutsData` with
`C.H ≤ Hmax` and `K_need ≤ C.Kin` (matching the paper's `K_in ≥ K_h(H)` cut admissibility). -/
theorem canonPF_centralspacev4_hot_of_large_Kin {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    {Hmax : ℝ} (hHmax : 6 ≤ Hmax) :
    ∃ K_need : ℝ, 20 ≤ K_need ∧
      ∀ C : CutsData, C.H ≤ Hmax → K_need ≤ C.Kin →
        ThermoBlowup.Dyn.VIIA.Need.centralspacev4_hot
          (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) C := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K_h, C_h, _, _, _, _, _, _, hKh20, hCh0, _, _, _, _, _, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family canonColdFamily hν1 hν2 le_rfl (r := 1 / 4)
      (by norm_num) (by norm_num) (K_strip := 0) le_rfl (Hexp := Hmax + 1) (by linarith) (q := 0) le_rfl
  refine ⟨196 * K_h + 30, by linarith only [hKh20], fun C hCH hKin => ?_⟩
  let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith [C.hH])
  obtain ⟨β_H3, hH3⟩ := canon_profile_H3
  obtain ⟨β_B, _, hB⟩ := canon_scale_bridge (Kc := C.Kin) (by linarith only [hKh20, hKin])
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨Npin, β_pin, _, hpin_bd⟩ := canonPF_centralpinv4_theorem hL1 hL2 hwPin hβ₁ hpin 1
  obtain ⟨_, _, _, β_eig, _, _, _, hfive_eig⟩ := canonPF_frozenallv4_five hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨Ω₁, β_loc, hΩ₁, _, hloc_eig⟩ := canonPF_frozenallv4_eig_loc hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨β_Plg, hβ_Plg⟩ := eventually_mul_refA_le_refP hν1 hν2 (C_big := 2 / Ω₁ + 100) (by positivity)
  obtain ⟨β_aN0, hβ_aN0⟩ := refA_eventually_ge hν1 hν2.le (24 * pocketN0 + 100)
  let C_scale : ℝ := (130 : ℝ) ^ (Nat.ceil Hmax + 1)
  have hCsc_pos : 0 < C_scale := by positivity
  let N_phi : PosPoly := PosPoly.oneAddPow (C_scale * (C_h + 1)) (by positivity) 22
  let N_fa : PosPoly := Npin.smulPos 5 (by norm_num)
  let N : PosPoly := N_phi.add N_fa
  let βstar : ℝ := max (max (max β₁ β_hot) (max β_hp β_H3))
    (max (max β_B (max β_Z (max β_A β_cf))) (max (max β_pin (max β_eig β_loc)) (max β_Plg β_aN0)))
  refine ⟨N, βstar,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβ_hot' : β_hot ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβs)
  have hβ_hp' : β_hp ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβ_H3' : β_H3 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβ_B' : β_B ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)
  have hβ_Z' : β_Z ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs))
  have hβ_A' : β_A ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)))
  have hβ_cf' : β_cf ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)))
  have hβ_pin' : β_pin ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  have hβ_eig' : β_eig ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs)))
  have hβ_loc' : β_loc ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs)))
  have hβ_Plg' : β_Plg ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  have hβ_aN0' : β_aN0 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z' ν hν
  have Fasm := hA β hβ_A' ν hν _ hy hy0
  have hCF := hcf β hβ_cf' ν hν
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ := hB β hβ_B' ν hν
  change 50000 ≤ a at ha50
  change 10 ^ 8 ≤ P at hP8
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  obtain ⟨ha_h, Pr_h, _, Ps_h, lamS_h, lamA_h, φS_h, φA_h, _,
    hPrE, hPrμ, hPrF, _, _, _, hPsh0, hdir_h, _,
    hlamS_neg, hlamS_le1, hlamS_asy, hφS_eig, hφS_norm, hφS_star, _,
    _, hlamA_lt, hlamA_le_Ps, hlamA_le1, hφA_eig, hφA_zero, hφA_norm_lo, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hhotS, hhotA, _⟩ := hhot β hβ_hot'
  obtain ⟨hμ_a_le, hhot_prof⟩ := hhp β hβ_hp' ν hν
  obtain ⟨_, hH3_2⟩ := hH3 β hβ_H3' ν hν
  obtain ⟨_, _, _, hA_pos_5, _, _, _, _, _, _, _, _, _⟩ := hfive_eig β hβ hβ_eig'
  obtain ⟨_, _, h1_lo, _, h2_lo, _, hfast_lo, _⟩ := hloc_eig β hβ hβ_loc'
  change (9 / 10 : ℝ) * a ≤ S.eig .frame1 at h1_lo
  change (18 / 10 : ℝ) * a ≤ S.eig .frame2 at h2_lo
  change Ω₁ * P ^ 2 ≤ S.eig .fast at hfast_lo
  have hPs_lo : P / 130 ≤ Ps_h := by
    have h1 := (hH3_2 2 le_rfl).1
    have h2 := (hdir_h.hH3ii 2 le_rfl).2
    have hE_eq2 : Pr_h.E 2 = profEvalE ν β 2 := hPrE ▸ rfl
    rw [hE_eq2] at h2
    have h3 : (1 / 800 : ℝ) * P ^ 2 * (1 + (2 : ℝ)) ^ (-2 : ℝ) ≤ 20 * Ps_h ^ 2 / (1 + 2) ^ 2 :=
      h1.trans h2
    have hpow : (1 + (2 : ℝ)) ^ (-2 : ℝ) = 1 / 9 := by norm_num
    rw [hpow] at h3
    have hsq : (P / 130) ^ 2 ≤ Ps_h ^ 2 := by nlinarith only [h3]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hPsh0.le hsq
  have hPs_hi : Ps_h ≤ 100 * P := by
    have h1 := (hdir_h.hH3ii 2 le_rfl).1
    have h2 := (hH3_2 2 le_rfl).2.1
    have hE_eq2 : Pr_h.E 2 = profEvalE ν β 2 := hPrE ▸ rfl
    rw [hE_eq2] at h1
    have h3 : Ps_h ^ 2 / (400 * (1 + 2) ^ 2) ≤ 24 * P ^ 2 * (1 + (2 : ℝ)) ^ (-2 : ℝ) :=
      h1.trans h2
    have hpow : (1 + (2 : ℝ)) ^ (-2 : ℝ) = 1 / 9 := by norm_num
    rw [hpow] at h3
    have hsq : Ps_h ^ 2 ≤ (100 * P) ^ 2 := by nlinarith only [h3]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
  have hLin_h : coupledLin ha_h hν1 hν2.le Pr_h.Vm Pr_h.Bm
      (Pr_h.Cm (ν := ν) (by linarith)) (Pr_h.Rm (ν := ν) (by linarith)) = D.linOp :=
    (Canon.coupledLin_eq_canonL D.hν1 D.hν2 ha_h hPrE hPrμ hPrF).trans
      (Canon.coupledLin_eq_canonL D.hν1 D.hν2 D.ha D.hE_eq D.hμ_eq (congrFun D.hF_eq)).symm
  have hφS_ne : (φS_h.1 : H2Space a) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; norm_num at hφS_norm
  have hφA_ne : (φA_h.1 : H2Space a) ≠ 0 := by
    intro h0
    have hlo : 1 / (12 * (a + 1)) ≤ ‖φA_h.1‖ := hφA_norm_lo
    rw [h0, norm_zero] at hlo
    have hpos : 0 < 1 / (12 * (a + 1)) := by positivity
    linarith only [hlo, hpos]
  have hlamS_eq : lamS_h = S.eig .weak := by
    have hre : -(a / 32) ≤ (lamS_h : ℂ).re := by
      simp only [Complex.ofReal_re]; linarith only [(abs_le.mp hlamS_le1).1, ha50]
    obtain ⟨i, hi⟩ := S.hspec_only φS_h (lamS_h : ℂ) hφS_ne (by rw [← hLin_h]; exact hφS_eig) hre
    have heq : lamS_h = S.eig i := by exact_mod_cast hi
    cases i with
    | weak => exact heq
    | amp => linarith only [hlamS_neg, hA_pos_5, heq]
    | frame1 => linarith only [hlamS_neg, S.heig_pos .frame1 (by simp [unstableModes]), heq]
    | frame2 => linarith only [hlamS_neg, S.heig_pos .frame2 (by simp [unstableModes]), heq]
    | fast => linarith only [hlamS_neg, S.heig_pos .fast (by simp [unstableModes]), heq]
  have hlamA_eq : lamA_h = S.eig .amp := by
    have hre : -(a / 32) ≤ (lamA_h : ℂ).re := by
      simp only [Complex.ofReal_re]; linarith only [(abs_le.mp hlamA_le1).1, ha50]
    obtain ⟨i, hi⟩ := S.hspec_only φA_h (lamA_h : ℂ) hφA_ne (by rw [← hLin_h]; exact hφA_eig) hre
    have heq : lamA_h = S.eig i := by exact_mod_cast hi
    cases i with
    | weak =>
        change |lamS_h * ((1 - ν) * Ps_h / a ^ 4) + 1| ≤ 1 / 2 at hlamS_asy
        have h1 : 1 / 2 ≤ -lamS_h * ((1 - ν) * Ps_h / a ^ 4) := by
          have h1' := (abs_le.mp hlamS_asy).2
          have hrew : -lamS_h * ((1 - ν) * Ps_h / a ^ 4) = -(lamS_h * ((1 - ν) * Ps_h / a ^ 4)) := by ring
          linarith only [h1', hrew]
        have h2 : |lamA_h| ≤ 12 * pocketN0 * a ^ 2 / Ps_h := hlamA_lt.le.trans hlamA_le_Ps
        have h1m : 0 < 1 - ν := by linarith only [hν2]
        have h1m_le : 1 - ν ≤ 1 / 2 := by linarith only [hν1]
        have h3 : a ^ 4 / (2 * (1 - ν) * Ps_h) ≤ -lamS_h := by
          rw [div_le_iff₀ (by positivity)]
          have h1' := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ a ^ 4)
          have hrew : -lamS_h * ((1 - ν) * Ps_h / a ^ 4) * a ^ 4 = -lamS_h * ((1 - ν) * Ps_h) := by
            field_simp [ha0.ne']
          linarith only [h1', hrew]
        have hlt_a : 12 * pocketN0 * a ^ 2 / Ps_h < a ^ 4 / (2 * (1 - ν) * Ps_h) := by
          rw [div_lt_div_iff₀ hPsh0 (by positivity)]
          have ha_N0 : 24 * pocketN0 + 100 ≤ a := hβ_aN0 β hβ_aN0'
          have h12 : 12 * pocketN0 < a ^ 2 := by nlinarith only [ha_N0, ha50]
          have hmul1 : 2 * (1 - ν) ≤ 1 := by linarith only [h1m_le]
          have hN0a2_nn : 0 ≤ 12 * pocketN0 * a ^ 2 := by
            have := (le_div_iff₀ hPsh0).mp ((abs_nonneg lamA_h).trans h2)
            linarith only [this]
          have h4 : 12 * pocketN0 * a ^ 2 * (2 * (1 - ν)) < a ^ 4 := by
            calc 12 * pocketN0 * a ^ 2 * (2 * (1 - ν))
                ≤ 12 * pocketN0 * a ^ 2 * 1 := mul_le_mul_of_nonneg_left hmul1 hN0a2_nn
              _ = 12 * pocketN0 * a ^ 2 := mul_one _
              _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right h12 (sq_pos_of_pos ha0)
              _ = a ^ 4 := by ring
          nlinarith only [h4, hPsh0]
        have habs : -lamS_h ≤ |lamA_h| := by rw [heq, ← hlamS_eq]; exact neg_le_abs _
        linarith only [h2, h3, hlt_a, habs]
    | amp => exact heq
    | frame1 => linarith only [h1_lo, (abs_le.mp hlamA_le1).2, ha50, heq]
    | frame2 => linarith only [h2_lo, (abs_le.mp hlamA_le1).2, ha50, heq]
    | fast =>
        have hP_big : (2 / Ω₁ + 100) * a ≤ P := hβ_Plg β hβ_Plg'
        have hΩP2 : 2 * a ≤ Ω₁ * P ^ 2 := by
          have h1 : (2 / Ω₁) * a ≤ P := by nlinarith only [hP_big, ha0]
          have h2 : 2 * a ≤ Ω₁ * P := by
            have h1' : 2 * a / Ω₁ ≤ P := by rw [mul_div_right_comm]; exact h1
            have h2' := (div_le_iff₀ hΩ₁).mp h1'
            linarith only [h2']
          nlinarith only [h2, hP1, ha0]
        linarith only [hfast_lo, hΩP2, (abs_le.mp hlamA_le1).2, ha50, heq]
  have hφS_eq : (φS_h.1 : H2Space a) = (S.phi .weak : H2Space a) ∨
      (φS_h.1 : H2Space a) = -(S.phi .weak : H2Space a) :=
    FiveModeData.real_eigen_supnorm_unique_sign S .weak (Or.inl rfl) φS_h
      (by rw [← hLin_h, ← hlamS_eq]; exact hφS_eig) hφS_star hφS_norm
  have hφA_eq : (φA_h.1 : H2Space a) = (S.phi .amp : H2Space a) :=
    congrArg Subtype.val (FiveModeData.amp_eigen_unique S φA_h
      (by rw [← hLin_h, ← hlamA_eq]; exact hφA_eig) hφA_zero)
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have he : Real.exp 10 ≤ P := by
      have h1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (3 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
      rw [h2]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 10).trans (h3.trans hP8)
    exact (Real.le_log_iff_exp_le hP0).mpr he
  have hcut_hot : xof Ps_h innerC0 (K_h * Real.log Ps_h) ≤ cutPoint C.Kin P := by
    unfold xof cutPoint
    have hlogPs_le' : Real.log Ps_h ≤ Real.log P + 5 := by
      have h1 : Real.log Ps_h ≤ Real.log (100 * P) := Real.log_le_log hPsh0 hPs_hi
      rw [Real.log_mul (by norm_num) hP0.ne'] at h1
      have h100 : Real.log 100 ≤ 5 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 5)
      linarith only [h1, h100]
    have hnum_pos : 0 ≤ K_h * Real.log Ps_h - innerC0 := by
      have h1 : |innerC0| ≤ 2 := abs_innerC0_le_two
      have hlogPs_ge : Real.log (P / 130) ≤ Real.log Ps_h := Real.log_le_log (by positivity) hPs_lo
      rw [Real.log_div hP0.ne' (by norm_num)] at hlogPs_ge
      have h130 : Real.log 130 ≤ 5 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 5)
      nlinarith only [hKh20, hlogP_ge10, hlogPs_ge, h130, h1, le_abs_self innerC0]
    have hdiv_le : (K_h * Real.log Ps_h - innerC0) / Ps_h ≤ (130 * (K_h * Real.log Ps_h - innerC0)) / P := by
      rw [div_le_div_iff₀ hPsh0 hP0]
      have h1 : P ≤ 130 * Ps_h := by linarith only [hPs_lo]
      nlinarith only [hnum_pos, h1]
    have hci_le : |innerC0| ≤ 2 := abs_innerC0_le_two
    have hnum_le : 130 * (K_h * Real.log Ps_h - innerC0) ≤ C.Kin * Real.log P - innerC0 := by
      have hci1 : -innerC0 ≤ 2 := by linarith only [hci_le, neg_le_abs innerC0]
      have hci2 : innerC0 ≤ 2 := (le_abs_self innerC0).trans hci_le
      nlinarith only [hlogPs_le', hlogP_ge10, hKh20, hKin, hci1, hci2]
    have h2 : (130 * (K_h * Real.log Ps_h - innerC0)) / P ≤ (C.Kin * Real.log P - innerC0) / P :=
      div_le_div_of_nonneg_right hnum_le hP0.le
    linarith only [hdiv_le, h2]
  have hcut_prof : aR β (mZero canonK canonK' β ν) +
      20 * (C.H + 1) * Real.log P / P ≤ cutPoint C.Kin P := by
    have hR_eq : aR β (mZero canonK canonK' β ν) = 1 + (cutZ β - innerC0) / P := by
      have hηR : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β := Fasm.hηR
      have h1 : aR β (mZero canonK canonK' β ν) - 1 = (cutZ β - innerC0) / P :=
        (eq_div_iff hP0.ne').mpr (by linarith only [hηR])
      linarith only [h1]
    have hZ_le : cutZ β ≤ 6 * Real.log P := by
      unfold cutZ
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hCF.hβ]) hCF.hPβ) (by norm_num)
    unfold cutPoint
    rw [hR_eq]
    have hdiv : (cutZ β - innerC0) / P + 20 * (C.H + 1) * Real.log P / P ≤
        (C.Kin * Real.log P - innerC0) / P := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      nlinarith only [hZ_le, C.hKin_gt_prof, hlogP_ge10]
    linarith only [hdiv]
  have hPs_pow : Ps_h ^ (-(Hmax + 1)) ≤ C_scale * P ^ (-C.H) := by
    have hP_pos' : 0 < P / 130 := by positivity
    have h1 : Ps_h ^ (-(Hmax + 1)) ≤ (P / 130) ^ (-(Hmax + 1)) :=
      Real.rpow_le_rpow_of_nonpos hP_pos' hPs_lo (by linarith only [hHmax])
    rw [Real.div_rpow hP0.le (by norm_num : (0 : ℝ) ≤ 130)] at h1
    have h130_inv : ((130 : ℝ) ^ (-(Hmax + 1)))⁻¹ = (130 : ℝ) ^ (Hmax + 1) := by
      rw [Real.rpow_neg (by norm_num), inv_inv]
    rw [div_eq_mul_inv, h130_inv] at h1
    have h130_le : (130 : ℝ) ^ (Hmax + 1) ≤ C_scale := by
      dsimp only [C_scale]
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith only [Nat.le_ceil Hmax]
    have hP_exp : P ^ (-(Hmax + 1)) ≤ P ^ (-C.H) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hCH])
    calc Ps_h ^ (-(Hmax + 1)) ≤ P ^ (-(Hmax + 1)) * (130 : ℝ) ^ (Hmax + 1) := h1
      _ ≤ P ^ (-C.H) * C_scale :=
          mul_le_mul hP_exp h130_le (by positivity) (by positivity)
      _ = C_scale * P ^ (-C.H) := mul_comm _ _
  dsimp only
  intro i hi x hx
  have hx0 : 0 ≤ x := by
    have h1 : 1 ≤ xof Ps_h innerC0 (K_h * Real.log Ps_h) := by
      unfold xof
      have hci : |innerC0| ≤ 2 := abs_innerC0_le_two
      have hlogPs_ge : Real.log (P / 130) ≤ Real.log Ps_h := Real.log_le_log (by positivity) hPs_lo
      rw [Real.log_div hP0.ne' (by norm_num)] at hlogPs_ge
      have h130 : Real.log 130 ≤ 5 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 5)
      have hnum : 0 ≤ K_h * Real.log Ps_h - innerC0 := by
        nlinarith only [hKh20, hlogP_ge10, hlogPs_ge, h130, hci, le_abs_self innerC0]
      linarith only [div_nonneg hnum hPsh0.le]
    linarith only [h1, hcut_hot, hx]
  have h1x : 1 ≤ 1 + x := by linarith only [hx0]
  have h1x_pos : 0 < 1 + x := by linarith only [hx0]
  have hphi_bd : |S.phiU i x| ≤ C_scale * (C_h + 1) * (1 + a) ^ 22 * P ^ (-C.H) * (1 + x) ^ (1 / 2 : ℝ) := by
    have hxh : xof Ps_h innerC0 (K_h * Real.log Ps_h) ≤ x := hcut_hot.trans hx
    have hnorm_le : |S.phiU i x| ≤ C_h * (a + 1) ^ 22 * Ps_h ^ (-(Hmax + 1)) * (1 + x) ^ (1 / 2 : ℝ) := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hraw := (hhotS x hxh).2.1
        have heq_norm : ‖ouRep D.ha (S.phi .weak : H2Space a).1 x‖ = ‖ouRep ha_h φS_h.1.1 x‖ := by
          rcases hφS_eq with hpos | hneg
          · have : φS_h.1.1 = (S.phi .weak : H2Space a).1 := congrArg Prod.fst hpos
            rw [this]; rfl
          · have h1 : φS_h.1.1 = -((S.phi .weak : H2Space a).1) := congrArg Prod.fst hneg
            have hf1 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .weak).2).1⟩
            have hf2 := mem_formDomain_of_ouDomain ha_h ⟨_, (Submodule.mem_prod.mp φS_h.2).1⟩
            have hsm := ouRep_smul_of_mem D.ha (-1 : ℂ) hf1 (by rw [neg_one_smul, ← h1]; exact hf2) hx0
            rw [neg_one_smul, ← h1] at hsm
            change ‖ouRep D.ha (S.phi .weak : H2Space a).1 x‖ = ‖ouRep D.ha φS_h.1.1 x‖
            rw [hsm, neg_one_mul, norm_neg]
        unfold FiveModeData.phiU
        rw [abs_of_nonneg hx0]
        exact (Complex.abs_re_le_norm _).trans (heq_norm.le.trans hraw)
      · have hraw := (hhotA x hxh).2.1
        have heq_norm : ‖ouRep D.ha (S.phi .amp : H2Space a).1 x‖ = ‖ouRep ha_h φA_h.1.1 x‖ := by
          have : φA_h.1.1 = (S.phi .amp : H2Space a).1 := congrArg Prod.fst hφA_eq
          rw [this]; rfl
        unfold FiveModeData.phiU
        rw [abs_of_nonneg hx0]
        exact (Complex.abs_re_le_norm _).trans (heq_norm.le.trans hraw)
    have hCh_le : C_h * (a + 1) ^ 22 ≤ (C_h + 1) * (1 + a) ^ 22 := by
      rw [add_comm a 1]
      exact mul_le_mul_of_nonneg_right (by linarith only) (pow_nonneg (by linarith only [ha0]) 22)
    calc |S.phiU i x|
        ≤ C_h * (a + 1) ^ 22 * Ps_h ^ (-(Hmax + 1)) * (1 + x) ^ (1 / 2 : ℝ) := hnorm_le
      _ ≤ (C_h + 1) * (1 + a) ^ 22 * (C_scale * P ^ (-C.H)) * (1 + x) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hCh_le hPs_pow (by positivity) (by positivity))
            (Real.rpow_nonneg h1x_pos.le _)
      _ = C_scale * (C_h + 1) * (1 + a) ^ 22 * P ^ (-C.H) * (1 + x) ^ (1 / 2 : ℝ) := by ring
  have hfa_bd : |S.pinCoeff i * refFaU ν β x| ≤ 5 * Npin.eval a * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) := by
    have hci_le : |S.pinCoeff i| ≤ Npin.eval a / P := (hpin_bd β hβ hβ_pin' i hi).1
    have hhp_x := hhot_prof x (hcut_prof.trans hx)
    have hFaU_eq : |refFaU ν β x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
      unfold refFaU profF'; simp [hx0]
    have hFaU_le : |refFaU ν β x| ≤ 5 * P * (P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ)) := by
      rw [hFaU_eq]
      have h1 := hhp_x.2.1
      have h2 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
          P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ) :=
        hhp_x.1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1x hμ_a_le) (Real.rpow_nonneg hP0.le _))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hP0.le))
    rw [abs_mul]
    have hP_le : P ^ (-(C.H + 1)) ≤ P ^ (-C.H) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    calc |S.pinCoeff i| * |refFaU ν β x|
        ≤ (Npin.eval a / P) * (5 * P * (P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ))) :=
          mul_le_mul hci_le hFaU_le (abs_nonneg _) (div_nonneg (Npin.eval_nonneg ha0.le) hP0.le)
      _ = 5 * Npin.eval a * P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ) := by
          field_simp [hP0.ne']
      _ ≤ 5 * Npin.eval a * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP_le (mul_nonneg (by norm_num) (Npin.eval_nonneg ha0.le)))
            (Real.rpow_nonneg h1x_pos.le _)
  -- Combine `|S.chiU i x| ≤ |S.phiU i x| + |S.pinCoeff i * refFaU ν β x|` and absorb `(1+x)^{1/2} ≤ (1+x)^{C.Jsp}`
  have hchi_le : |S.chiU i x| ≤ N.eval a * P ^ (-C.H) * (1 + x) ^ C.Jsp := by
    have htri : |S.chiU i x| ≤ |S.phiU i x| + |S.pinCoeff i * refFaU ν β x| := abs_sub _ _
    have hpow1 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ C.Jsp :=
      Real.rpow_le_rpow_of_exponent_le h1x (by linarith [C.hJsp])
    have hpow2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ C.Jsp :=
      Real.rpow_le_rpow_of_exponent_le h1x (by linarith [C.hJsp])
    have hN_eval : N.eval a = C_scale * (C_h + 1) * (1 + a) ^ 22 + 5 * Npin.eval a := by
      dsimp only [N, N_phi, N_fa]
      rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_smulPos]
    have h1 := hphi_bd.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have h2 := hfa_bd.trans (mul_le_mul_of_nonneg_left hpow2 (mul_nonneg
      (mul_nonneg (by norm_num) (Npin.eval_nonneg ha0.le)) (Real.rpow_nonneg hP0.le _)))
    rw [hN_eval]
    linarith only [htri, h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hchi_le (Real.rpow_nonneg h1x_pos.le (-C.Jsp))
  refine hmul.trans_eq ?_
  have hcancel : (1 + x) ^ (-C.Jsp) * (1 + x) ^ C.Jsp = 1 := by
    rw [← Real.rpow_add h1x_pos, neg_add_cancel, Real.rpow_zero]
  calc (1 + x) ^ (-C.Jsp) * (N.eval a * P ^ (-C.H) * (1 + x) ^ C.Jsp)
      = N.eval a * P ^ (-C.H) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ C.Jsp) := by ring
    _ = N.eval a * P ^ (-C.H) := by rw [hcancel, mul_one]

/-- Concrete zero-`Need.*` instantiation of **#33 Lemma `fimiv7:P32`** (`DynVIIA4`) on `canonPF`
for every `C : CutsData` with `C.H ≤ Hmax` and `K_need ≤ C.Kin`. -/
theorem canonPF_fimiv7_P32_of_large_Kin {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    {Hmax : ℝ} (hHmax : 6 ≤ Hmax) :
    ∃ K_need : ℝ, 20 ≤ K_need ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H ≤ Hmax → K_need ≤ C.Kin →
        fimiv7_P32_statement' (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) ρ C χ := by
  obtain ⟨K_need, hK20, hhot⟩ := canonPF_centralspacev4_hot_of_large_Kin hL1 hL2 hwPin hβ₁ hpin hHmax
  exact ⟨K_need, hK20, fun ρ C χ hCH hKin =>
    ThermoBlowup.Dyn.VIIA.fimiv7_P32_of _ ρ C χ
      (canonPF_filteredprepv6_rawreserve hL1 hL2 hwPin hβ₁ hpin ρ C χ)
      (canonPF_filteredprepv6_columns hL1 hL2 hwPin hβ₁ hpin C)
      (hhot C hCH hKin)⟩

/-- Helper: asymptotic comparison `|Wint a 1 - Pstar a / a| ≤ (8 / √a) * (Pstar a / a) + 2` for `a ≥ 100`. -/
private lemma Wint_one_asymp {a : ℝ} (ha : 100 ≤ a) :
    Pstar a / a - 2 ≤ Wint a 1 ∧
      Wint a 1 ≤ (1 - 4 / √a)⁻¹ * (Pstar a / a) + (2 / a) * (Pstar a / a) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hsqa_ge10 : 10 ≤ √a := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ha
  have hsqa0 : 0 < √a := by linarith only [hsqa_ge10]
  have hWd1 : Wd a 1 = Pstar a := by
    unfold Wd Pstar; simp only [one_pow, mul_one]
  -- Exact FTC identity `a * ∫ s in 0..1, s * Wd a s = Pstar a - 2 * a`
  have hftc : a * (∫ s in (0 : ℝ)..1, s * Wd a s) = Pstar a - 2 * a := by
    have hcont_ftc : Continuous (fun s : ℝ => a * s * Wd a s + 2 * a) :=
      ((continuous_const.mul continuous_id).mul (continuous_Wd a)).add continuous_const
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Wd a) (f' := fun s => a * s * Wd a s + 2 * a) (a := 0) (b := 1)
      (fun s _ => hasDerivAt_Wd a s) (hcont_ftc.intervalIntegrable 0 1)
    rw [hWd1, Wd_zero, sub_zero] at h1
    have h2 : (∫ s in (0 : ℝ)..1, (a * s * Wd a s + 2 * a)) =
        a * (∫ s in (0 : ℝ)..1, s * Wd a s) + 2 * a := by
      have hi1 : IntervalIntegrable (fun s => a * s * Wd a s) volume 0 1 :=
        ((continuous_const.mul continuous_id).mul (continuous_Wd a)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
      have heq : (fun s => a * s * Wd a s) = fun s => a * (s * Wd a s) := funext fun s => by ring
      rw [heq, intervalIntegral.integral_const_mul]
    linarith only [h1, h2]
  have hsWd_eq : ∫ s in (0 : ℝ)..1, s * Wd a s = (Pstar a - 2 * a) / a := by
    rw [eq_div_iff ha0.ne']; linarith only [hftc]
  constructor
  · -- Lower bound: `∫ s * Wd ≤ ∫ Wd = Wint a 1`
    have hle : (∫ s in (0 : ℝ)..1, s * Wd a s) ≤ Wint a 1 := by
      unfold Wint
      refine intervalIntegral.integral_mono_on zero_le_one
        (continuous_id.mul (continuous_Wd a) |>.intervalIntegrable _ _)
        ((continuous_Wd a).intervalIntegrable _ _) fun s hs => ?_
      exact mul_le_of_le_one_left (Wd_nonneg ha0.le hs.1) hs.2
    rw [hsWd_eq] at hle
    have hdiv : (Pstar a - 2 * a) / a = Pstar a / a - 2 := by field_simp [ha0.ne']
    linarith only [hle, hdiv]
  · -- Upper bound: split `[0, 1]` at `c := 1 - 4 / √a ∈ (1/2, 1)`
    let ε : ℝ := 4 / √a
    have hε0 : 0 < ε := by positivity
    have hε_le : ε ≤ 2 / 5 := by
      dsimp only [ε]; rw [div_le_div_iff₀ hsqa0 (by norm_num)]; linarith only [hsqa_ge10]
    let c : ℝ := 1 - ε
    have hc_pos : 0 < c := by dsimp only [c]; linarith only [hε_le]
    have hc_lt1 : c < 1 := by dsimp only [c]; linarith only [hε0]
    have hsplit : Wint a 1 = (∫ s in (0 : ℝ)..c, Wd a s) + ∫ s in c..1, Wd a s := by
      unfold Wint
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_Wd a).intervalIntegrable 0 c)
        ((continuous_Wd a).intervalIntegrable c 1)).symm
    -- Part 1: on `[c, 1]`, `Wd a s ≤ c⁻¹ * (s * Wd a s)`
    have hpart2 : (∫ s in c..1, Wd a s) ≤ c⁻¹ * (Pstar a / a) := by
      have h1 : (∫ s in c..1, Wd a s) ≤ ∫ s in c..1, c⁻¹ * (s * Wd a s) :=
        intervalIntegral.integral_mono_on hc_lt1.le
          ((continuous_Wd a).intervalIntegrable _ _)
          ((continuous_const.mul (continuous_id.mul (continuous_Wd a))).intervalIntegrable _ _)
          fun s hs => by
            have hle : c * Wd a s ≤ s * Wd a s :=
              mul_le_mul_of_nonneg_right hs.1 (Wd_nonneg ha0.le (hc_pos.le.trans hs.1))
            calc Wd a s = c⁻¹ * (c * Wd a s) := by field_simp [hc_pos.ne']
              _ ≤ c⁻¹ * (s * Wd a s) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 : (∫ s in c..1, s * Wd a s) ≤ ∫ s in (0 : ℝ)..1, s * Wd a s := by
        have hcs : Continuous (fun s : ℝ => s * Wd a s) := continuous_id.mul (continuous_Wd a)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hcs.intervalIntegrable (μ := volume) 0 c)
          (hcs.intervalIntegrable (μ := volume) c 1)
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..c, s * Wd a s :=
          intervalIntegral.integral_nonneg hc_pos.le fun s hs =>
            mul_nonneg hs.1 (Wd_nonneg ha0.le hs.1)
        linarith only [hadj, hnn]
      have h3 : (Pstar a - 2 * a) / a ≤ Pstar a / a :=
        div_le_div_of_nonneg_right (by linarith only [ha0]) ha0.le
      rw [hsWd_eq] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr hc_pos.le))
    -- Part 2: on `[0, c]`, `Wd a s ≤ 2 * a * exp (a * c^2 / 2) ≤ (2 / a) * (Pstar a / a)`
    have hpart1 : (∫ s in (0 : ℝ)..c, Wd a s) ≤ (2 / a) * (Pstar a / a) := by
      have hpt : ∀ s ∈ Icc (0 : ℝ) c, Wd a s ≤ 2 * a * Real.exp (a * c ^ 2 / 2) := fun s hs => by
        unfold Wd
        have hgi : (∫ t in (0 : ℝ)..s, Real.exp (-(a * t ^ 2) / 2)) ≤ 1 := by
          have hcont_g : Continuous (fun t : ℝ => Real.exp (-(a * t ^ 2) / 2)) :=
            Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).neg).div_const 2)
          calc (∫ t in (0 : ℝ)..s, Real.exp (-(a * t ^ 2) / 2))
              ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
                intervalIntegral.integral_mono_on hs.1
                  (hcont_g.intervalIntegrable 0 s)
                  intervalIntegrable_const fun t _ =>
                    Real.exp_le_one_iff.mpr (by nlinarith [ha0, sq_nonneg t])
            _ = s := by simp
            _ ≤ 1 := hs.2.trans hc_lt1.le
        have hexp : Real.exp (a * s ^ 2 / 2) ≤ Real.exp (a * c ^ 2 / 2) := by
          have hsq : s ^ 2 ≤ c ^ 2 := by nlinarith only [hs.1, hs.2]
          exact Real.exp_le_exp.mpr (by nlinarith only [ha0, hsq])
        calc 2 * a * Real.exp (a * s ^ 2 / 2) * ∫ t in (0 : ℝ)..s, Real.exp (-(a * t ^ 2) / 2)
            ≤ 2 * a * Real.exp (a * s ^ 2 / 2) * 1 :=
              mul_le_mul_of_nonneg_left hgi (by positivity)
          _ = 2 * a * Real.exp (a * s ^ 2 / 2) := mul_one _
          _ ≤ 2 * a * Real.exp (a * c ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
      have hint_le : (∫ s in (0 : ℝ)..c, Wd a s) ≤ 2 * a * Real.exp (a * c ^ 2 / 2) := by
        calc (∫ s in (0 : ℝ)..c, Wd a s)
            ≤ ∫ _ in (0 : ℝ)..c, (2 * a * Real.exp (a * c ^ 2 / 2)) :=
              intervalIntegral.integral_mono_on hc_pos.le
                ((continuous_Wd a).intervalIntegrable _ _) intervalIntegrable_const hpt
          _ = c * (2 * a * Real.exp (a * c ^ 2 / 2)) := by simp; ring
          _ ≤ 1 * (2 * a * Real.exp (a * c ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hc_lt1.le (by positivity)
          _ = 2 * a * Real.exp (a * c ^ 2 / 2) := one_mul _
      -- Compare `2 * a * exp(a * c^2 / 2)` with `(2 / a) * (Pstar a / a)` via `exp(-2 √a) ≤ 1 / (a^2 √a)`
      have hc2 : a * c ^ 2 / 2 ≤ a / 2 - 2 * √a := by
        have hsq : c ^ 2 = 1 - 8 / √a + 16 / a := by
          dsimp only [c, ε]
          rw [sub_sq, show (4 / √a) ^ 2 = 16 / a by rw [div_pow, Real.sq_sqrt ha0.le]; norm_num]
          ring
        have h1 : a * c ^ 2 / 2 = a / 2 - 4 * √a + 8 := by
          rw [hsq]
          have ha_sq : a / √a = √a := by
            rw [div_eq_iff hsqa0.ne', Real.mul_self_sqrt ha0.le]
          calc a * (1 - 8 / √a + 16 / a) / 2
              = a / 2 - 4 * (a / √a) + 8 * (a / a) := by ring
            _ = a / 2 - 4 * √a + 8 := by rw [ha_sq, div_self ha0.ne', mul_one]
        linarith only [h1, hsqa_ge10]
      have hexp_dec : Real.exp (-(2 * √a)) ≤ 1 / (a ^ 2 * √a) := by
        have h8 : (2 * √a) ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp (2 * √a) :=
          Real.pow_div_factorial_le_exp (2 * √a) (by positivity) 8
        have h8' : a ^ 2 * √a ≤ (2 * √a) ^ 8 / (Nat.factorial 8 : ℝ) := by
          have hpow : (2 * √a) ^ 8 = 256 * a ^ 4 := by
            rw [mul_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, Real.sq_sqrt ha0.le]; norm_num
          have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
          rw [hpow, hfac, le_div_iff₀ (by norm_num : (0 : ℝ) < 40320)]
          have hsq_le : √a ≤ a / 10 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
            have := Real.mul_self_sqrt ha0.le; nlinarith only [this, hsqa_ge10]
          have h1 : 40320 * √a ≤ 256 * a ^ 2 := by nlinarith only [hsq_le, ha]
          have h2 : a ^ 2 * √a * 40320 = a ^ 2 * (40320 * √a) := by ring
          have h3 : 256 * a ^ 4 = a ^ 2 * (256 * a ^ 2) := by ring
          rw [h2, h3]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (h8'.trans h8)
      have hPb : √a * Real.exp (a / 2) ≤ Pstar a := (Pstar_bounds (by linarith only [ha])).1
      calc (∫ s in (0 : ℝ)..c, Wd a s)
          ≤ 2 * a * Real.exp (a * c ^ 2 / 2) := hint_le
        _ ≤ 2 * a * Real.exp (a / 2 - 2 * √a) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc2) (by positivity)
        _ = 2 * a * (Real.exp (a / 2) * Real.exp (-(2 * √a))) := by rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ 2 * a * (Real.exp (a / 2) * (1 / (a ^ 2 * √a))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_dec (Real.exp_pos _).le) (by positivity)
        _ = (2 / a) * ((√a * Real.exp (a / 2)) / a) := by
            have hsq : √a * √a = a := Real.mul_self_sqrt ha0.le
            field_simp [ha0.ne', hsqa0.ne']
            nlinarith only [hsq]
        _ ≤ (2 / a) * (Pstar a / a) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hPb ha0.le) (by positivity)
    linarith only [hsplit, hpart1, hpart2]

set_option maxHeartbeats 800000 in
/-- **Literal discharge of `DynVIIC10.Need.OriginInputs ν βmin`** (pure static Part III origin
asymptotics: `(profW ν β 0 - calW β) / β → -1`, `0 ≤ a ≤ 3 log β`, `β ≤ P ≤ N_P(a) β`). -/
theorem canonPF_originInputs (ν βmin : ℝ) :
    ThermoBlowup.Dyn.VIIC.Need.OriginInputs ν βmin := by
  intro hν23 hν2
  have hν1 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨β_sc, hsc⟩ := assembled_scales canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_B, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  have ha_tend : Tendsto (fun β => refA ν β) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max β_cf (Real.exp M), fun β hβ => ?_⟩
    have hCF := hcf β ((le_max_left _ _).trans hβ) ν hν
    have h1 : M ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos M) ((le_max_right _ _).trans hβ)
      rwa [Real.log_exp] at this
    exact h1.trans hCF.hloga
  refine ⟨?_, PosPoly.oneAddPow 2 (by norm_num) 1, max (max β_cf β_B) (max βmin 2) + 1,
    max_lt_iff.mpr ⟨by linarith [le_max_right (max β_cf β_B) (max βmin 2), le_max_left βmin 2],
      by linarith [le_max_right (max β_cf β_B) (max βmin 2), le_max_right βmin 2]⟩, ?_⟩
  · -- Prove `(profW ν β 0 - calW β) / β → -1`
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose `β_big` large enough so `a ≥ max 100 (100 / ε)^2` and `β ≥ 100 / ε`
    let A_big : ℝ := max 100 ((40 / ε + 10) ^ 2)
    obtain ⟨β_A, hβ_A⟩ := Filter.eventually_atTop.mp (ha_tend.eventually (eventually_ge_atTop A_big))
    refine ⟨max (max (max β_cf β_sc) (max β_Z β_A)) (max (40 / ε + 10) 100), fun β hβ => ?_⟩
    have hβ_cf' : β_cf ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ)
    have hβ_sc' : β_sc ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ)
    have hβ_Z' : β_Z ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ)
    have hβ_A' : β_A ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ)
    have hβ_eps : 40 / ε + 10 ≤ β := le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ)
    have hβ_100 : 100 ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβ)
    have hβ0 : 0 < β := by linarith only [hβ_100]
    have hCF := hcf β hβ_cf' ν hν
    obtain ⟨hy, hy0⟩ := hZ β hβ_Z' ν hν
    obtain ⟨_, hP_ba, _⟩ := hsc β hβ_sc' ν hν _ hy hy0
    let a := refA ν β
    let P := refP ν β
    have ha_ge : A_big ≤ a := hβ_A β hβ_A'
    have ha100 : 100 ≤ a := le_trans (le_max_left _ _) ha_ge
    have ha0 : 0 < a := by linarith only [ha100]
    have hsqa_ge : 40 / ε + 10 ≤ √a := by
      have h1 : (40 / ε + 10) ^ 2 ≤ a := le_trans (le_max_right _ _) ha_ge
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 40 / ε + 10)]
      exact Real.sqrt_le_sqrt h1
    have hsqa0 : 0 < √a := by positivity
    -- Combine `CF.hd 0`, `CF.hW`, `Wint_one_asymp`, and `|Pstar a - β * a| ≤ 4 * β`!
    have hd0 : depth a 1 |0| - 13 ≤ refWmax canonK canonK' ν β - refW canonK canonK' ν β 0 ∧
        refWmax canonK canonK' ν β - refW canonK canonK' ν β 0 ≤ depth a 1 |0| + 10 :=
      hCF.hshape 0 (by norm_num)
    have hWmax := hCF.hW
    have hW0_eq : profW ν β 0 = refW canonK canonK' ν β 0 := by
      unfold profW; rw [refW_eq_abs]
    have hdepth0 : depth a 1 0 = Wint a 1 := by
      unfold depth Wint; simp
    rw [abs_zero, hdepth0] at hd0
    have hsub_bd : |(profW ν β 0 - calW β) + Wint a 1| ≤ 18 := by
      rw [hW0_eq]
      have h1 : (refW canonK canonK' ν β 0 - calW β) + Wint a 1 =
          (refWmax canonK canonK' ν β - calW β) - ((refWmax canonK canonK' ν β - refW canonK canonK' ν β 0) - Wint a 1) := by ring
      rw [h1]
      have h2 : |(refWmax canonK canonK' ν β - refW canonK canonK' ν β 0) - Wint a 1| ≤ 13 :=
        abs_le.mpr ⟨by linarith only [hd0.1], by linarith only [hd0.2]⟩
      calc |(refWmax canonK canonK' ν β - calW β) -
              ((refWmax canonK canonK' ν β - refW canonK canonK' ν β 0) - Wint a 1)|
          ≤ |refWmax canonK canonK' ν β - calW β| +
              |(refWmax canonK canonK' ν β - refW canonK canonK' ν β 0) - Wint a 1| := abs_sub _ _
        _ ≤ 5 + 13 := add_le_add hWmax h2
        _ = 18 := by norm_num
    obtain ⟨hW_lo, hW_hi⟩ := Wint_one_asymp ha100
    have hP_eq : Pstar a = P := rfl
    rw [hP_eq] at hW_lo hW_hi
    have hPβ : β ≤ P := hCF.hPβ
    have hP0_nn : 0 ≤ P := by linarith only [hPβ, hβ0]
    have hsqa10 : 10 ≤ √a := by
      have : 0 < 40 / ε := by positivity
      linarith only [hsqa_ge, this]
    have hPa_eq : |P / a - β| ≤ 4 * β / a := by
      have h1 : P / a - β = (P - β * a) / a := by field_simp [ha0.ne']
      rw [h1, abs_div, abs_of_pos ha0]
      exact div_le_div_of_nonneg_right hP_ba ha0.le
    have hW_sub_β : |Wint a 1 / β - 1| ≤ 18 / √a + 2 / β := by
      have hPa_β_lo : 1 - 4 / a ≤ P / a / β := by
        have h1 := (abs_le.mp hPa_eq).1
        have h2 := div_le_div_of_nonneg_right (show β - 4 * β / a ≤ P / a by linarith only [h1]) hβ0.le
        refine (le_of_eq ?_).trans h2
        field_simp [hβ0.ne', ha0.ne']
      have hPa_β_hi : P / a / β ≤ 1 + 4 / a := by
        have h1 := (abs_le.mp hPa_eq).2
        have h2 := div_le_div_of_nonneg_right (show P / a ≤ β + 4 * β / a by linarith only [h1]) hβ0.le
        exact h2.trans_eq (by field_simp [hβ0.ne', ha0.ne'])
      have hc_inv : (1 - 4 / √a)⁻¹ ≤ 1 + 8 / √a := by
        have hpos : 0 < 1 - 4 / √a := by
          have : 4 / √a ≤ 2 / 5 := by rw [div_le_div_iff₀ hsqa0 (by norm_num)]; linarith only [hsqa10]
          linarith only [this]
        rw [inv_le_comm₀ hpos (by positivity)]
        have hmul : (1 + 8 / √a) * (1 - 4 / √a) = 1 + 4 / √a - 32 / a := by
          have hsq : (√a) ^ 2 = a := Real.sq_sqrt ha0.le
          field_simp [hsqa0.ne', ha0.ne']
          nlinarith only [hsq]
        have hge : 1 ≤ (1 + 8 / √a) * (1 - 4 / √a) := by
          rw [hmul]
          have h1 : 32 / a ≤ 4 / √a := by
            rw [div_le_div_iff₀ ha0 hsqa0]
            have hsq : a = √a * √a := (Real.mul_self_sqrt ha0.le).symm
            nlinarith only [hsq, hsqa10]
          linarith only [h1]
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
        linarith only [hge]
      have h4a : 4 / a ≤ 4 / √a := div_le_div_of_nonneg_left (by norm_num) hsqa0
        (by nlinarith only [Real.sq_sqrt ha0.le, hsqa10])
      have h2a : 2 / a ≤ 2 / √a := div_le_div_of_nonneg_left (by norm_num) hsqa0
        (by nlinarith only [Real.sq_sqrt ha0.le, hsqa10])
      have hlo' : 1 - 18 / √a - 2 / β ≤ Wint a 1 / β := by
        have h1 := div_le_div_of_nonneg_right hW_lo hβ0.le
        rw [sub_div] at h1
        have h4_18 : 4 / √a ≤ 18 / √a := div_le_div_of_nonneg_right (by norm_num) hsqa0.le
        linarith only [h1, hPa_β_lo, h4a, h4_18]
      have hhi' : Wint a 1 / β ≤ 1 + 18 / √a + 2 / β := by
        have h1 := div_le_div_of_nonneg_right hW_hi hβ0.le
        rw [add_div, mul_div_assoc, mul_div_assoc] at h1
        have hPa_pos : 0 ≤ P / a / β := div_nonneg (div_nonneg hP0_nn ha0.le) hβ0.le
        have hPa_le2 : P / a / β ≤ 2 := by
          have : 4 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [ha100]
          linarith only [hPa_β_hi, this]
        have h2 : (1 - 4 / √a)⁻¹ * (P / a / β) ≤ (1 + 8 / √a) * (1 + 4 / a) :=
          mul_le_mul hc_inv hPa_β_hi hPa_pos (by positivity)
        have h3 : (1 + 8 / √a) * (1 + 4 / a) ≤ 1 + 14 / √a := by
          have h4a_q : 4 / a ≤ 1 / 4 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith only [ha100]
          have h8pos : 0 ≤ 8 / √a := by positivity
          have hprod_le : (8 / √a) * (4 / a) ≤ (8 / √a) * (1 / 4) :=
            mul_le_mul_of_nonneg_left h4a_q h8pos
          have hcomb14 : 8 / √a + 4 / √a + (8 / √a) * (1 / 4) = 14 / √a := by ring
          nlinarith only [h4a, hprod_le, hcomb14]
        have h4 : (2 / a) * (P / a / β) ≤ 4 / √a := by
          have h2_4 : (2 / √a) * 2 = 4 / √a := by ring
          have hm := mul_le_mul h2a hPa_le2 hPa_pos (by positivity)
          linarith only [hm, h2_4]
        have h14_4 : 14 / √a + 4 / √a = 18 / √a := by ring
        have h2β : 0 ≤ 2 / β := by positivity
        linarith only [h1, h2, h3, h4, h14_4, h2β]
      exact abs_le.mpr ⟨by linarith only [hlo'], by linarith only [hhi']⟩
    rw [Real.dist_eq, sub_neg_eq_add]
    have hsplit : (profW ν β 0 - calW β) / β + 1 =
        ((profW ν β 0 - calW β) + Wint a 1) / β - (Wint a 1 / β - 1) := by field_simp [hβ0.ne']; ring
    rw [hsplit]
    have htri : |((profW ν β 0 - calW β) + Wint a 1) / β - (Wint a 1 / β - 1)| ≤
        18 / β + (18 / √a + 2 / β) := by
      calc _ ≤ |((profW ν β 0 - calW β) + Wint a 1) / β| + |Wint a 1 / β - 1| := abs_sub _ _
        _ = |(profW ν β 0 - calW β) + Wint a 1| / β + |Wint a 1 / β - 1| := by
            rw [abs_div, abs_of_pos hβ0]
        _ ≤ 18 / β + (18 / √a + 2 / β) :=
            add_le_add (div_le_div_of_nonneg_right hsub_bd hβ0.le) hW_sub_β
    have h18sq : 18 / √a < ε / 2 := by
      have h1 : 40 < √a * ε := by
        have h0 : 40 / ε < √a := by linarith only [hsqa_ge]
        exact (div_lt_iff₀ hε).mp h0
      rw [div_lt_div_iff₀ hsqa0 two_pos]; linarith only [h1]
    have h20β : 20 / β < ε / 2 := by
      have h1 : 40 < β * ε := by
        have h0 : 40 / ε < β := by linarith only [hβ_eps]
        exact (div_lt_iff₀ hε).mp h0
      rw [div_lt_div_iff₀ hβ0 two_pos]; linarith only [h1]
    have hadd_eq : 18 / β + (18 / √a + 2 / β) = 18 / √a + 20 / β := by ring
    linarith only [htri, h18sq, h20β, hadd_eq]
  · -- Static scale inequalities `0 ≤ a ≤ 3 log β`, `β ≤ P ≤ 2 * (1 + a) * β`
    intro β hβ
    have hβ_cf' : β_cf ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by linarith))
    have hβ_B' : β_B ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (by linarith))
    have hCF := hcf β hβ_cf' ν hν
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB β hβ_B' ν hν
    have ha0 : 0 ≤ refA ν β := by linarith only [ha50]
    have hβ0 : 0 < β := by linarith [hCF.hβ]
    have ha_le : refA ν β ≤ 3 * Real.log β := hCF.halog
    refine ⟨ha0, ha_le, hCF.hPβ, ?_⟩
    rw [PosPoly.eval_oneAddPow, pow_one]
    have h1 : refP ν β ≤ 2 * β * refA ν β := hCF.hPβa
    nlinarith only [h1, hβ0]

/-- Concrete zero-`Need.*` instantiation of **#77 Corollary `evo:origin`** (`DynVIIC10`) on `canonPF`. -/
theorem canonPF_evo_origin {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    evo_origin_statement' (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) ρ C χ :=
  ThermoBlowup.Dyn.VIIC.evo_origin_of _ ρ C χ (canonPF_originInputs ν β₁)

end QuickDischarges

/-! ### Section 2: Sharp `‖Actual.Fa‖ ≤ N_Fa(a) * √P` and Measurability of `splitKernel` Norms -/

section SharpFaAndMeasurability

set_option maxHeartbeats 1200000 in
/-- **Sharp Gaussian-weighted ambient bound `‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa(a) * √P`**,
proved cleanly from `canon_profile_H1`, `canon_profile_H8`, `canon_profile_H9`, and `Fa_family`
via the exact cold-side exponent cancellation `P^{2 - 2/ν} * P^{2/ν - 1} = P`. -/
theorem canon_norm_Fa_le_sqrtP :
    ∃ (N_Fa : PosPoly) (β_Fa : ℝ), 2 ≤ β_Fa ∧
      ∀ β ≥ β_Fa, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        ‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa.eval (refA ν β) * √(refP ν β) := by
  let C10 : CutsData :=
    mkCutsData 6 4 8 1 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
      one_pos one_pos one_pos one_pos (by norm_num)
  obtain ⟨N1, β1, hH1⟩ := canon_profile_H1 C10
  obtain ⟨N8, β8, hH8⟩ := canon_profile_H8 C10
  obtain ⟨N9, β9, hH9⟩ := canon_profile_H9 C10
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨_, _, βDFa, hDFa⟩ := DFa_family canonColdFamily
  obtain ⟨βB, hβB2, hB⟩ := canon_scale_bridge (Kc := C10.K) (by linarith [cutsData_K_ge_thousand C10])
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  have hCK_nn : 0 ≤ C10.K := by linarith [cutsData_K_ge_thousand C10]
  obtain ⟨A_K, hA_K⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (2 * C10.K + 2 * |innerC0| + 10) (1 / 2) 1 (by norm_num))
  have hMi := integrableOn_poly4_gw
  let M4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  -- Bound the squared integral by `(N_Fa(a))² * P` with `N_Fa` combining `N1`, `N8`, `N9`, `M4`, `C10.K`!
  let N_tot : PosPoly :=
    ((N8.mul (N1.pow 4)).add (N9.mul N1)).add
      ((PosPoly.oneAddPow (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) (by positivity) 2).mul N1)
  let N_Fa : PosPoly := N_tot.smulPos 200 (by norm_num)
  let β_Fa : ℝ := max (max (max β1 β8) (max β9 βFa))
    (max (max βDFa βB) (max (max βZ βR) (max βcf (Real.exp A_K))))
  refine ⟨N_Fa, β_Fa, le_trans hβB2 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))),
    fun β hβ ν hν => ?_⟩
  have hβ1 : β1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ)
  have hβ8 : β8 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ)
  have hβ9 : β9 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ)
  have hβFa' : βFa ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ)
  have hβDFa : βDFa ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβ)
  have hβB' : βB ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβ)
  have hβZ' : βZ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hβR' : βR ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hβcf' : βcf ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hβAK' : Real.exp A_K ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hCF := hcf β hβcf' ν hν
  obtain ⟨hN1_lo, hN1_hi, _, hμ_hi, _⟩ := hH1 β hβ1 ν hν
  obtain ⟨hH8_cold, _⟩ := hH8 β hβ8 ν hν
  obtain ⟨hH9_cold, _⟩ := hH9 β hβ9 ν hν
  obtain ⟨hFa_pt, hFa_int, _⟩ := hFa β hβFa' ν hν
  obtain ⟨hDFa_int, _⟩ := hDFa β hβDFa ν hν
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, hlogP_le, _, _, _, _, _, hxc_le1, _⟩ :=
    hB β hβB' ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ' ν hν
  obtain ⟨F_rel, _⟩ := hR β hβR' ν hν _ hy hy0
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let xc := cutPoint (-C10.K) P
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hν1 : 1 / 2 ≤ ν := hν.1
  have hν2 : ν ≤ 1 := hν.2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL_ge1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2
  have hL_le2 : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  -- Represent `Actual.Fa` components as `refFaU` and `refFaV`
  obtain ⟨hFa_dom, hFa_rep1, hFa_rep2⟩ := ThermoBlowup.BurnRows.refCol_pairFormDomain F_rel hFa_pt hDFa_int
  have hou_gw : ∀ x, ouW a x = gw a x := fun x => by unfold ouW gw; congr 1; ring
  have hFa_eq_ref : Actual.Fa canonK canonK' ν β = refColAt ν β a := (refColAt_eq_canonFa ν β).symm
  have hN1_ge1 : 1 ≤ N1.eval a := by
    have h1 : (N1.eval a)⁻¹ ≤ N1.eval a := hN1_lo.trans hN1_hi
    have hpos : 0 < N1.eval a := N1.eval_pos ha0.le
    have hsq : 1 ≤ (N1.eval a) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this; linarith only [this]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hpos.le (by simpa using hsq)
  have hgw1_pos : 0 < gw a 1 := gw_pos a 1
  have hgw1_lo : (N1.eval a * P)⁻¹ ≤ gw a 1 := by
    rw [mul_comm (N1.eval a) P, mul_inv, inv_mul_eq_div, div_le_iff₀ hP0]
    linarith only [hN1_lo]
  have hgw1_hi : gw a 1 ≤ N1.eval a / P := (le_div_iff₀ hP0).mpr (by linarith only [hN1_hi])
  have hxc_ge0 : 0 ≤ xc := by
    unfold xc cutPoint
    have hK_le : C10.K * Real.log P + innerC0 ≤ P := by
      have hlog : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
      have ha_AK : A_K ≤ a := by
        have h1 : A_K ≤ Real.log β := by
          have := Real.log_le_log (Real.exp_pos A_K) hβAK'
          rwa [Real.log_exp] at this
        exact h1.trans hCF.hloga
      have hP_big : (2 * C10.K + 2 * |innerC0| + 10) * (a + 1) ≤ P := by
        have h1 := hA_K a ha_AK
        rw [pow_one, show (1 / 2 : ℝ) * a = a / 2 by ring] at h1
        exact h1.trans hCF.hexpP
      have hci2 : innerC0 ≤ |innerC0| := le_abs_self innerC0
      nlinarith only [hlog, hCK_nn, hP_big, hci2, ha50, abs_nonneg innerC0]
    have hdiv : -1 ≤ (-C10.K * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith only [hK_le]
    linarith only [hdiv]
  have hxc_le1' : xc ≤ 1 := hxc_le1
  -- Pointwise bound on `((x F')^2 + (x W' + 2)^2) * gw a x` across all 3 regions `(0, xc]`, `(xc, 1]`, `(1, ∞)`!
  -- Region 1 (`0 < x ≤ xc`): `H8` gives `|x F'|² * gw ≤ N8² * N1^6 * P`; `H9` gives `|x W' + 2|² * gw ≤ 2 N9² * (1 + N1 * P)`
  have hreg1 : ∀ x ∈ Ioc (0 : ℝ) xc,
      ((x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 +
        (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2) * gw a x ≤
      (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx_mem : x ∈ Icc 0 xc := ⟨hx0, hx.2⟩
    have hx1 : x ≤ 1 := hx.2.trans hxc_le1'
    have hgw_ge : gw a 1 ≤ gw a x := by
      have hxsq : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
      unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha0, hxsq])
    -- Fuel term via `H8` + exact exponent cancellation!
    have hfu : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x ≤
        N8.eval a ^ 2 * N1.eval a ^ 6 * P := by
      have h8 := hH8_cold x hx_mem
      have hdil_eq : |dilOp (profF ν β) x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
        have hder : HasDerivAt (profF ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) x := by
          have hst : HasDerivAt (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) x :=
            (F_rel.ode x hx0).1
          refine hst.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hx.1] with t ht
          unfold profF; rw [abs_of_pos ht]
        unfold dilOp; rw [hder.deriv, abs_neg]
      have hgwNu_pos : 0 < gwNu a ν x := by unfold gwNu; exact Real.exp_pos _
      have hdil_le : gwNu a ν x * |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
          N8.eval a * μ * P := by
        rw [← hdil_eq]
        have h1 : |dilOp (profF ν β) x| ≤
            |profF ν β x - refSdotU ν β x| + |dilOp (profF ν β) x| + |dilOp (refSdotU ν β) x| := by
          linarith only [abs_nonneg (profF ν β x - refSdotU ν β x), abs_nonneg (dilOp (refSdotU ν β) x)]
        exact (mul_le_mul_of_nonneg_left h1 hgwNu_pos.le).trans h8
      have hsq1 : (gwNu a ν x) ^ 2 * (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 ≤
          (N8.eval a * μ * P) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hdil_le 2
        rw [mul_pow, sq_abs] at h; exact h
      have hgwNu_sq : (gwNu a ν x) ^ 2 = (gw a x) ^ (2 * ν⁻¹) := by
        unfold gwNu gw
        rw [← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1; push_cast; ring
      have hle_div : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x ≤
          (N8.eval a * μ * P) ^ 2 * (gw a x) ^ (1 - 2 * ν⁻¹) := by
        have hpos_gw : 0 < gw a x := gw_pos a x
        have hmul : (gw a x) ^ (2 * ν⁻¹) * (gw a x) ^ (1 - 2 * ν⁻¹) = gw a x := by
          rw [← Real.rpow_add hpos_gw, show 2 * ν⁻¹ + (1 - 2 * ν⁻¹) = 1 by ring, Real.rpow_one]
        calc (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x
            = ((gwNu a ν x) ^ 2 * (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2) *
                (gw a x) ^ (1 - 2 * ν⁻¹) := by
              rw [hgwNu_sq]; calc _ = (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 *
                  ((gw a x) ^ (2 * ν⁻¹) * (gw a x) ^ (1 - 2 * ν⁻¹)) := by rw [hmul]
                _ = _ := by ring
          _ ≤ (N8.eval a * μ * P) ^ 2 * (gw a x) ^ (1 - 2 * ν⁻¹) :=
              mul_le_mul_of_nonneg_right hsq1 (Real.rpow_nonneg hpos_gw.le _)
      have hgw_rpow : (gw a x) ^ (1 - 2 * ν⁻¹) ≤ N1.eval a ^ 4 * P ^ (2 * ν⁻¹ - 1) := by
        have hexp_neg : 1 - 2 * ν⁻¹ ≤ 0 := by linarith only [hL_ge1]
        have h1 : (gw a x) ^ (1 - 2 * ν⁻¹) ≤ (gw a 1) ^ (1 - 2 * ν⁻¹) :=
          Real.rpow_le_rpow_of_nonpos hgw1_pos hgw_ge hexp_neg
        have h2 : (gw a 1) ^ (1 - 2 * ν⁻¹) ≤ ((N1.eval a * P)⁻¹) ^ (1 - 2 * ν⁻¹) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hgw1_lo hexp_neg
        have h3 : ((N1.eval a * P)⁻¹) ^ (1 - 2 * ν⁻¹) = (N1.eval a * P) ^ (2 * ν⁻¹ - 1) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          congr 1; ring
        rw [h3, Real.mul_rpow (N1.eval_pos ha0.le).le hP0.le] at h2
        have hN_pow : (N1.eval a) ^ (2 * ν⁻¹ - 1) ≤ N1.eval a ^ 4 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hN1_ge1 (by push_cast; linarith only [hL_le2])
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hN_pow (Real.rpow_nonneg hP0.le _))
      have hμ_sq : (N8.eval a * μ * P) ^ 2 ≤ N8.eval a ^ 2 * N1.eval a ^ 2 * P ^ (2 - 2 * ν⁻¹) := by
        have hμ0 : 0 ≤ μ := by
          have := (hH1 β hβ1 ν hν).2.2.1; exact le_trans (by positivity) this
        have h1 : μ ^ 2 ≤ (N1.eval a * P ^ (-ν⁻¹)) ^ 2 := pow_le_pow_left₀ hμ0 hμ_hi 2
        rw [mul_pow, ← Real.rpow_natCast (P ^ (-ν⁻¹)), ← Real.rpow_mul hP0.le] at h1
        have hP_comb : P ^ (-ν⁻¹ * (2 : ℕ)) * P ^ 2 = P ^ (2 - 2 * ν⁻¹) := by
          rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
        calc (N8.eval a * μ * P) ^ 2 = N8.eval a ^ 2 * (μ ^ 2 * P ^ 2) := by ring
          _ ≤ N8.eval a ^ 2 * ((N1.eval a ^ 2 * P ^ (-ν⁻¹ * (2 : ℕ))) * P ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
          _ = N8.eval a ^ 2 * N1.eval a ^ 2 * (P ^ (-ν⁻¹ * (2 : ℕ)) * P ^ 2) := by ring
          _ = N8.eval a ^ 2 * N1.eval a ^ 2 * P ^ (2 - 2 * ν⁻¹) := by rw [hP_comb]
      have hP_cancel : P ^ (2 - 2 * ν⁻¹) * P ^ (2 * ν⁻¹ - 1) = P := by
        rw [← Real.rpow_add hP0, show (2 - 2 * ν⁻¹) + (2 * ν⁻¹ - 1) = 1 by ring, Real.rpow_one]
      calc (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x
          ≤ (N8.eval a * μ * P) ^ 2 * (gw a x) ^ (1 - 2 * ν⁻¹) := hle_div
        _ ≤ (N8.eval a ^ 2 * N1.eval a ^ 2 * P ^ (2 - 2 * ν⁻¹)) *
              (N1.eval a ^ 4 * P ^ (2 * ν⁻¹ - 1)) :=
            mul_le_mul hμ_sq hgw_rpow (Real.rpow_nonneg (gw_pos a x).le _) (by positivity)
        _ = N8.eval a ^ 2 * N1.eval a ^ 6 * (P ^ (2 - 2 * ν⁻¹) * P ^ (2 * ν⁻¹ - 1)) := by ring
        _ = N8.eval a ^ 2 * N1.eval a ^ 6 * P := by rw [hP_cancel]
    -- Temperature term via `H9`!
    have hfv : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 * gw a x ≤
        4 * N9.eval a ^ 2 * N1.eval a * P := by
      have h9 := hH9_cold x hx_mem
      have hEq : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
        unfold refFaV profW'; simp only [hx0, ↓reduceIte]
        rw [show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
            -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
      rw [hEq] at h9
      have hsq : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 ≤
          (N9.eval a * (1 + x ^ 2 / gw a x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h9 2
      have h1 : (1 + x ^ 2 / gw a x) ^ 2 * gw a x ≤ 2 * (gw a x + x ^ 4 / gw a x) := by
        have hgw0 : 0 < gw a x := gw_pos a x
        have hab : (1 + x ^ 2 / gw a x) ^ 2 ≤ 2 * (1 + (x ^ 2 / gw a x) ^ 2) := by
          nlinarith [sq_nonneg (1 - x ^ 2 / gw a x)]
        have hmul := mul_le_mul_of_nonneg_right hab hgw0.le
        refine hmul.trans_eq ?_
        field_simp [hgw0.ne']
      have hgw_le1 : gw a x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha0, sq_nonneg x])
      have hinv_le : x ^ 4 / gw a x ≤ N1.eval a * P := by
        have hx4 : x ^ 4 ≤ 1 := by
          have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
          nlinarith only [hx2, sq_nonneg x]
        have hinv : (gw a x)⁻¹ ≤ N1.eval a * P := by
          rw [inv_le_comm₀ (gw_pos a x) (by positivity)]
          exact hgw1_lo.trans hgw_ge
        calc x ^ 4 / gw a x = x ^ 4 * (gw a x)⁻¹ := div_eq_mul_inv _ _
          _ ≤ 1 * (N1.eval a * P) := mul_le_mul hx4 hinv (inv_nonneg.mpr (gw_pos a x).le) zero_le_one
          _ = N1.eval a * P := one_mul _
      have hcomb : gw a x + x ^ 4 / gw a x ≤ 2 * (N1.eval a * P) := by
        have : 1 ≤ N1.eval a * P := by nlinarith only [hN1_ge1, hP1]
        linarith only [hgw_le1, hinv_le, this]
      calc (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 * gw a x
          ≤ N9.eval a ^ 2 * ((1 + x ^ 2 / gw a x) ^ 2 * gw a x) := by
            have := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
            linarith only [this]
        _ ≤ N9.eval a ^ 2 * (2 * (2 * (N1.eval a * P))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcomb zero_le_two)) (sq_nonneg _)
        _ = 4 * N9.eval a ^ 2 * N1.eval a * P := by ring
    linarith only [hfu, hfv]
  -- Combine the 3 integral regions `(0, xc]`, `(xc, 1]`, `(1, ∞)`!
  let G : ℝ → ℝ := fun x => ((x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 +
      (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2) * gw a x
  have hG_nn : ∀ x, 0 ≤ G x := fun x => mul_nonneg (by positivity) (gw_pos a x).le
  have hG_int : IntegrableOn G (Ioi 0) := hFa_int
  have hI1 : (∫ x in Ioc (0 : ℝ) xc, G x) ≤
      (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P := by
    calc (∫ x in Ioc (0 : ℝ) xc, G x)
        ≤ ∫ _ in Ioc (0 : ℝ) xc, (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P :=
          setIntegral_mono_on (hG_int.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hreg1
      _ = xc * ((N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hxc_ge0, smul_eq_mul]
      _ ≤ 1 * ((N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P) :=
          mul_le_mul_of_nonneg_right hxc_le1' (by positivity)
      _ = _ := one_mul _
  have hI2' : (∫ x in Ioc xc (1 : ℝ), G x) ≤ 14400 * (C10.K + |innerC0| + 1) * (1 + a) * P := by
    have hpt2 : ∀ x ∈ Ioc xc (1 : ℝ), G x ≤ 7200 * P ^ 2 := fun x hx => by
      have hx0 : 0 ≤ x := hxc_ge0.trans hx.1.le
      have hx1 : x ≤ 1 := hx.2
      have h1 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) ∧
          |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) :=
        hFa_pt x hx0
      have hgw1 : gw a x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha0, sq_nonneg x])
      have hsq1 : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 ≤ (60 * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.1.trans (by nlinarith only [hx1, hP0])) 2
      have hsq2 : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 ≤ (60 * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.2.trans (by nlinarith only [hx1, hP0])) 2
      exact (mul_le_of_le_one_right (by positivity) hgw1).trans (by nlinarith only [hsq1, hsq2])
    have hlen : 1 - xc ≤ (C10.K + |innerC0| + 1) * (2 * (1 + a)) / P := by
      unfold xc cutPoint
      have h1 : 1 - (1 + (-C10.K * Real.log P - innerC0) / P) = (C10.K * Real.log P + innerC0) / P := by ring
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      have hlog : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
      have hci : innerC0 ≤ |innerC0| := le_abs_self _
      nlinarith only [hlog, hCK_nn, hci, ha1, abs_nonneg innerC0]
    calc (∫ x in Ioc xc (1 : ℝ), G x)
        ≤ ∫ _ in Ioc xc (1 : ℝ), (7200 * P ^ 2) :=
          setIntegral_mono_on (hG_int.mono_set (fun x hx => lt_of_le_of_lt hxc_ge0 hx.1))
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hpt2
      _ = (1 - xc) * (7200 * P ^ 2) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hxc_le1'), smul_eq_mul]
      _ ≤ ((C10.K + |innerC0| + 1) * (2 * (1 + a)) / P) * (7200 * P ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 14400 * (C10.K + |innerC0| + 1) * (1 + a) * P := by field_simp [hP0.ne']; ring
  have hN1_nn : 0 ≤ N1.eval a := N1.eval_nonneg ha0.le
  have hI3 : (∫ x in Ioi (1 : ℝ), G x) ≤ 3600 * M4 * N1.eval a * P := by
    have hpt3 : ∀ x ∈ Ioi (1 : ℝ), G x ≤ 3600 * (N1.eval a * P) * ((1 + x) ^ 4 * gw 1 x) := fun x hx => by
      have hx1 : 1 < x := mem_Ioi.mp hx
      have hx0 : 0 ≤ x := by linarith only [hx1]
      have h1 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) ∧
          |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) :=
        hFa_pt x hx0
      have hsq1 : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.1 2
      have hsq2 : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.2 2
      have hgw_split : gw a x ≤ 2 * (gw a 1 * gw 1 x) := by
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1e : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hlt4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
          exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (by linarith only [h1e, hlt4])
        have hstep : gw a x ≤ Real.exp (1 / 2 : ℝ) * (gw a 1 * gw 1 x) := by
          unfold gw; rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hxsq : 1 < x ^ 2 := by nlinarith only [hx1]
          nlinarith only [ha50, hxsq]
        exact hstep.trans (mul_le_mul_of_nonneg_right hexp_half (mul_nonneg (gw_pos a 1).le (gw_pos 1 x).le))
      have h1x2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := by
        have : 1 ≤ 1 + x := by linarith only [hx0]
        exact pow_le_pow_right₀ this (by norm_num)
      calc G x ≤ (1800 * P ^ 2 * (1 + x) ^ 2) * (2 * (gw a 1 * gw 1 x)) :=
            mul_le_mul (by nlinarith only [hsq1, hsq2]) hgw_split (gw_pos a x).le (by positivity)
        _ ≤ (1800 * P ^ 2 * (1 + x) ^ 4) * (2 * ((N1.eval a / P) * gw 1 x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1x2 (by positivity))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgw1_hi (gw_pos 1 x).le) zero_le_two)
              (mul_nonneg zero_le_two (mul_nonneg (gw_pos a 1).le (gw_pos 1 x).le)) (by positivity)
        _ = 3600 * (N1.eval a * P) * ((1 + x) ^ 4 * gw 1 x) := by field_simp [hP0.ne']; ring
    calc (∫ x in Ioi (1 : ℝ), G x)
        ≤ ∫ x in Ioi (1 : ℝ), (3600 * (N1.eval a * P)) * ((1 + x) ^ 4 * gw 1 x) :=
          setIntegral_mono_on (hG_int.mono_set (Ioi_subset_Ioi zero_le_one))
            ((hMi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _) measurableSet_Ioi hpt3
      _ = 3600 * (N1.eval a * P) * ∫ x in Ioi (1 : ℝ), (1 + x) ^ 4 * gw 1 x :=
          integral_const_mul _ _
      _ ≤ 3600 * (N1.eval a * P) * M4 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hMi (Eventually.of_forall fun x =>
              mul_nonneg (show 0 ≤ (1 + x) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)
                (gw_pos 1 x).le)
              (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))) (by positivity)
      _ = 3600 * M4 * N1.eval a * P := by ring
  -- Combine all 3 disjoint pieces `Ioi 0 = Ioc 0 xc ∪ Ioc xc 1 ∪ Ioi 1`!
  have hI_tot : (∫ x in Ioi (0 : ℝ), G x) ≤ (N_Fa.eval a) ^ 2 * P := by
    have hunion1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj1 : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 (mem_Ioi.mp h2)
    have hunion2 : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) xc ∪ Ioc xc 1 := (Set.Ioc_union_Ioc_eq_Ioc hxc_ge0 hxc_le1').symm
    have hdisj2 : Disjoint (Ioc (0 : ℝ) xc) (Ioc xc 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2.1
    have hsplit_int : (∫ x in Ioi (0 : ℝ), G x) =
        (∫ x in Ioc (0 : ℝ) xc, G x) + (∫ x in Ioc xc (1 : ℝ), G x) + ∫ x in Ioi (1 : ℝ), G x := by
      rw [hunion1, setIntegral_union hdisj1 measurableSet_Ioi
        (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set (Ioi_subset_Ioi zero_le_one)),
        hunion2, setIntegral_union hdisj2 measurableSet_Ioc
        (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set fun x hx => lt_of_le_of_lt hxc_ge0 hx.1)]
    have hNFa_eval : N_Fa.eval a = 200 * (N8.eval a * N1.eval a ^ 4 + N9.eval a * N1.eval a +
        (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 * N1.eval a) := by
      dsimp only [N_Fa, N_tot]
      rw [PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul,
        PosPoly.eval_pow, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    have hN8_nn : 0 ≤ N8.eval a := N8.eval_nonneg ha0.le
    have hN9_nn : 0 ≤ N9.eval a := N9.eval_nonneg ha0.le
    have hA_le : N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a +
        14400 * (C10.K + |innerC0| + 1) * (1 + a) + 3600 * M4 * N1.eval a ≤ (N_Fa.eval a) ^ 2 := by
      rw [hNFa_eval]
      set X1 : ℝ := N8.eval a * N1.eval a ^ 4
      set X2 : ℝ := N9.eval a * N1.eval a
      set X3 : ℝ := (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 * N1.eval a
      have hX1 : 0 ≤ X1 := by positivity
      have hX2 : 0 ≤ X2 := by positivity
      have hX3 : 0 ≤ X3 := by positivity
      have ht1 : N8.eval a ^ 2 * N1.eval a ^ 6 ≤ X1 ^ 2 := by
        dsimp only [X1]; rw [mul_pow, ← pow_mul]
        have : N1.eval a ^ 6 ≤ N1.eval a ^ 8 := pow_le_pow_right₀ hN1_ge1 (by norm_num)
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      have ht2 : 4 * N9.eval a ^ 2 * N1.eval a ≤ 4 * X2 ^ 2 := by
        dsimp only [X2]; rw [mul_pow]
        have : N1.eval a ≤ N1.eval a ^ 2 := by nlinarith only [hN1_ge1]
        nlinarith only [this, sq_nonneg (N9.eval a)]
      have h1a : 1 ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith only [ha1])
      have hX3_ge1 : 1 ≤ X3 := by
        dsimp only [X3]
        have hcoef : 1 ≤ 200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1) := by
          linarith only [hCK_nn, hM4_nn, abs_nonneg innerC0]
        have h12 : 1 ≤ (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 :=
          one_le_mul_of_one_le_of_one_le hcoef h1a
        exact one_le_mul_of_one_le_of_one_le h12 hN1_ge1
      have ht3 : 14400 * (C10.K + |innerC0| + 1) * (1 + a) ≤ 100 * X3 := by
        dsimp only [X3]
        have h1a' : 1 + a ≤ (1 + a) ^ 2 := by nlinarith only [ha1]
        have hcoef : 144 * (C10.K + |innerC0| + 1) ≤ 200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1) := by
          linarith only [hCK_nn, hM4_nn, abs_nonneg innerC0]
        have hm1 : 144 * (C10.K + |innerC0| + 1) * (1 + a) ≤
            (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 :=
          mul_le_mul hcoef h1a' (by linarith only [ha1]) (by positivity)
        have hm2 : (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 ≤
            (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 * N1.eval a :=
          le_mul_of_one_le_right (by positivity) hN1_ge1
        have hm3 := hm1.trans hm2
        nlinarith only [hm3]
      have ht4 : 3600 * M4 * N1.eval a ≤ 100 * X3 := by
        dsimp only [X3]
        have hcoef : 36 * M4 ≤ 200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1) := by
          linarith only [hCK_nn, hM4_nn, abs_nonneg innerC0]
        have hm1 : 36 * M4 ≤ (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 :=
          hcoef.trans (le_mul_of_one_le_right (by positivity) h1a)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hN1_nn
        nlinarith only [hm2]
      nlinarith only [ht1, ht2, ht3, ht4, hX1, hX2, hX3, hX3_ge1]
    rw [hsplit_int]
    have hsum := add_le_add (add_le_add hI1 hI2') hI3
    have hrew : (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P +
        14400 * (C10.K + |innerC0| + 1) * (1 + a) * P + 3600 * M4 * N1.eval a * P =
        (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a +
          14400 * (C10.K + |innerC0| + 1) * (1 + a) + 3600 * M4 * N1.eval a) * P := by ring
    rw [hrew] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right hA_le hP0.le)
  -- Conclude `‖Actual.Fa‖ = max ‖Fa.1‖ ‖Fa.2‖ ≤ √(∫ G) ≤ N_Fa.eval a * √P`!
  have hNFa_nn : 0 ≤ N_Fa.eval a := N_Fa.eval_nonneg ha0.le
  have hcomp_le : ∀ (u : HSpace a) (hu : u ∈ formDomain ha0) (g : ℝ → ℝ),
      (∀ x ≥ 0, ouRep ha0 u x = (g x : ℂ)) →
      (∀ x ∈ Ioi (0 : ℝ), g x ^ 2 * gw a x ≤ G x) →
      ‖u‖ ≤ N_Fa.eval a * √P := by
    intro u hu g hrep hgle
    have hsq : ‖u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x := by
      rw [norm_sq_eq_integral_ouRep ha0 hu, integral_ouMeasure]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [smul_eq_mul, hou_gw, mul_comm, hrep x (le_of_lt hx), Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hu_int : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi (0 : ℝ)) volume := by
      have hm : Integrable (fun x => ‖(u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
        (Lp.memLp u).integrable_norm_pow (by norm_num)
      have hm' : Integrable (fun x => ‖ouRep ha0 u x‖ ^ 2) (ouMeasure a) :=
        hm.congr (by filter_upwards [(ouRep_spec ha0 hu).2.1] with x hx; rw [hx])
      have hm'' : IntegrableOn (fun x => ‖ouRep ha0 u x‖ ^ 2 *
          (ENNReal.ofReal (ouW a x)).toReal) (Ioi (0 : ℝ)) volume := by
        unfold ouMeasure at hm'
        exact (integrable_withDensity_iff (measurable_ouDensity _)
          (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm'
      refine hm''.congr_fun (fun x hx => ?_) measurableSet_Ioi
      dsimp only
      rw [ENNReal.toReal_ofReal (hou_gw x ▸ (gw_pos a x).le), hou_gw, hrep x (le_of_lt hx),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq_le : ‖u‖ ^ 2 ≤ (N_Fa.eval a * √P) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt hP0.le]
      exact (setIntegral_mono_on hu_int hG_int measurableSet_Ioi hgle).trans hI_tot
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (mul_nonneg hNFa_nn (Real.sqrt_nonneg P)) hsq_le
  let Fa0 : H2Space a := R10.refCol a (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
    (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
  change ‖Fa0‖ ≤ N_Fa.eval a * √P
  refine max_le ?_ ?_
  · exact hcomp_le Fa0.1 hFa_dom.1
      (fun x => -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) hFa_rep1
      (fun x _ => by dsimp only [G]; rw [neg_sq]; nlinarith [sq_nonneg (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2), gw_pos a x])
  · exact hcomp_le Fa0.2 hFa_dom.2
      (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) hFa_rep2
      (fun x _ => by
        dsimp only [G]
        have hsq' : (-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) ^ 2 =
            (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 := by ring
        rw [hsq']
        nlinarith [sq_nonneg (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x), gw_pos a x])

/-- Joint measurability bridge into `HSpace a`: if `r(t, x)` is jointly measurable on
`[s₀, s₁] × (0, ∞)` and square-integrable against `gw a` for each `t ∈ [s₀, s₁]`, then
`t ↦ R10.toLpOU a (fun x => (r t x : ℂ))` is `AEStronglyMeasurable` on `Icc s₀ s₁`. -/
lemma aestronglyMeasurable_toLpOU_of_measurable {a s₀ s₁ : ℝ} (ha : 0 < a)
    {r : ℝ → ℝ → ℝ}
    (hr_m : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r)))
    (hr_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => r t x ^ 2 * gw a x) (Ioi 0)) :
    AEStronglyMeasurable (fun t : ℝ => R10.toLpOU a (fun x => (r t x : ℂ)))
      (volume.restrict (Icc s₀ s₁)) := by
  let b := hermiteBasis ha
  let Rind : ℝ × ℝ → ℝ := (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r)
  let c : ℕ → ℝ → ℂ := fun n t =>
    let ψn : ℝ → ℂ := (Lp.aestronglyMeasurable (b n)).mk (b n : ℝ → ℂ)
    ∫ x in Ioi (0 : ℝ), (ouW a x : ℂ) * (star (ψn x) * (Rind (t, x) : ℂ))
  have hc_sm : ∀ n : ℕ, StronglyMeasurable (c n) := fun n => by
    let ψn : ℝ → ℂ := (Lp.aestronglyMeasurable (b n)).mk (b n : ℝ → ℂ)
    have hψ_m : Measurable ψn := (Lp.aestronglyMeasurable (b n)).stronglyMeasurable_mk.measurable
    have hprod_m : Measurable (fun p : ℝ × ℝ =>
        (ouW a p.2 : ℂ) * (star (ψn p.2) * (Rind p : ℂ))) := by
      have h1 : Measurable (fun p : ℝ × ℝ => (ouW a p.2 : ℂ)) := by
        have hou_cont : Continuous (ouW a) := by
          unfold ouW
          exact Real.continuous_exp.comp
            ((((continuous_const (y := a)).mul (continuous_pow 2)).div_const 2).neg)
        exact Complex.continuous_ofReal.measurable.comp (hou_cont.measurable.comp measurable_snd)
      have h2 : Measurable (fun p : ℝ × ℝ => star (ψn p.2)) :=
        continuous_star.measurable.comp (hψ_m.comp measurable_snd)
      have h3 : Measurable (fun p : ℝ × ℝ => (Rind p : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp hr_m
      exact h1.mul (h2.mul h3)
    exact hprod_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  let F : ℕ → ℝ → HSpace a := fun N t => ∑ n ∈ Finset.range N, c n t • b n
  have hF_sm : ∀ N : ℕ, AEStronglyMeasurable (F N) (volume.restrict (Icc s₀ s₁)) := fun N => by
    have h : StronglyMeasurable (F N) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ =>
        (hc_sm n).smul stronglyMeasurable_const
    exact h.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hF_sm
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
  -- Prove `MemLp (fun x => (r t x : ℂ)) 2 (ouMeasure a)` and `c n t = b.repr (toLpOU ...) n`
  have hrt_meas : AEStronglyMeasurable (fun x : ℝ => (r t x : ℂ)) (ouMeasure a) := by
    have h1 : Measurable (fun x : ℝ => (Rind (t, x) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hr_m.comp (measurable_const.prodMk measurable_id))
    have hae : (fun x : ℝ => (Rind (t, x) : ℂ)) =ᵐ[ouMeasure a] (fun x : ℝ => (r t x : ℂ)) := by
      refine (ae_pos_ouMeasure a).mono fun x hx => ?_
      dsimp only [Rind]
      rw [Set.indicator_of_mem (show (t, x) ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) from ⟨ht, hx⟩)]
      rfl
    exact h1.aestronglyMeasurable.congr hae
  have hrt_mem : MemLp (fun x : ℝ => (r t x : ℂ)) 2 (ouMeasure a) := by
    rw [memLp_two_iff_integrable_sq_norm hrt_meas]
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hr_int t ht).congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    have hgw : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcoeff : ∀ n : ℕ, c n t = b.repr (R10.toLpOU a (fun x => (r t x : ℂ))) n := fun n => by
    rw [HilbertBasis.repr_apply_apply, L2.inner_def, integral_ouMeasure a]
    let ψn : ℝ → ℂ := (Lp.aestronglyMeasurable (b n)).mk (b n : ℝ → ℂ)
    have hψ_ae : (b n : ℝ → ℂ) =ᵐ[ouMeasure a] ψn := (Lp.aestronglyMeasurable (b n)).ae_eq_mk
    have hrt_ae : (R10.toLpOU a (fun x => (r t x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => (r t x : ℂ)) := R10.toLpOU_coeFn_of_memLp hrt_mem
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hψ_ae),
      (ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hrt_ae)] with x h1 h2 hx
    have hR : Rind (t, x) = r t x := by
      dsimp only [Rind]
      rw [Set.indicator_of_mem (show (t, x) ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) from ⟨ht, hx⟩)]; rfl
    rw [h1 hx, h2 hx, hR, Complex.real_smul, RCLike.inner_apply, starRingEnd_apply]
    ring
  have hFeq : (fun N => F N t) = fun N => ∑ n ∈ Finset.range N,
      b.repr (R10.toLpOU a (fun x => (r t x : ℂ))) n • b n := by
    funext N; dsimp only [F]; refine Finset.sum_congr rfl fun n _ => by rw [hcoeff n]
  rw [hFeq]
  exact (b.hasSum_repr (R10.toLpOU a (fun x => (r t x : ℂ)))).tendsto_sum_nat

set_option maxHeartbeats 1200000 in
/-- Joint measurability of `t ↦ S.augYNorm M (S.splitKernel (s - t) (src t, 0))` and
`t ↦ ‖(S.splitKernel (s - t) (src t, 0)).1‖` on `Icc s₀ s₁` whenever `src : ℝ → H2Space a` is
`AEStronglyMeasurable` on `Icc s₀ s₁`. -/
lemma aestronglyMeasurable_augYNorm_splitKernel {ν β a M s₀ s₁ s : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hP1 : 1 < refP ν β) (hM : 0 < M) (hci : innerC0 < refP ν β + M * Real.log (refP ν β))
    {src : ℝ → H2Space a}
    (hsrc_m : AEStronglyMeasurable src (volume.restrict (Icc s₀ s₁))) :
    AEStronglyMeasurable (fun t : ℝ => S.augYNorm M (S.splitKernel (s - t) (src t, 0)))
      (volume.restrict (Icc s₀ s₁)) ∧
    AEStronglyMeasurable (fun t : ℝ => ‖(S.splitKernel (s - t) (src t, 0)).1‖)
      (volume.restrict (Icc s₀ s₁)) := by
  let P := refP ν β
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  -- Step 1: `out : ℝ → AugSpace a := fun t => S.splitKernel (s - t) (src t, 0)` is `AEStronglyMeasurable` on `Icc s₀ s₁`
  let out : ℝ → AugSpace a := fun t => S.splitKernel (s - t) (src t, 0)
  have hout_m : AEStronglyMeasurable out (volume.restrict (Icc s₀ s₁)) := by
    let Spos : Set ℝ := Icc s₀ s₁ ∩ Iio s
    let Sneg : Set ℝ := Icc s₀ s₁ ∩ Ioi s
    have hSpos_meas : MeasurableSet Spos := measurableSet_Icc.inter measurableSet_Iio
    have hSneg_meas : MeasurableSet Sneg := measurableSet_Icc.inter measurableSet_Ioi
    have hdisj : Disjoint Spos Sneg :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr (mem_Iio.mp h1.2).le (mem_Ioi.mp h2.2)
    -- On `Spos` (`s - t > 0`): approximate `s - t` by `max (1 / (k + 1)) (s - t)`
    have hpos_m : AEStronglyMeasurable out (volume.restrict Spos) := by
      have hS_cont_pos : ContinuousOn S.augSemigroup (Ioi (0 : ℝ)) := fun τ hτ =>
        ((Sectorial.semigroup_hasDerivAt S.hresB hτ).differentiableAt.continuousAt).continuousWithinAt
      let Gk : ℕ → ℝ → AugSpace a := fun k t =>
        S.augSemigroup (max (1 / ((k : ℝ) + 1)) (s - t)) (S.projStable (src t, 0))
      have hpair : AEStronglyMeasurable (fun t : ℝ => (s - t, ((src t, (0 : ℂ)) : AugSpace a)))
          (volume.restrict Spos) :=
        (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
          ((hsrc_m.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).prodMk
            aestronglyMeasurable_const)
      have hGk_m : ∀ k : ℕ, AEStronglyMeasurable (Gk k) (volume.restrict Spos) := fun k => by
        have h1 : Continuous (fun p : ℝ × AugSpace a =>
            S.augSemigroup (max (1 / ((k : ℝ) + 1)) p.1)) :=
          hS_cont_pos.comp_continuous (continuous_const.max continuous_fst) fun p =>
            lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (le_max_left _ _)
        have h2 : Continuous (fun p : ℝ × AugSpace a => S.projStable p.2) :=
          S.projStable.continuous.comp continuous_snd
        have hF_cont : Continuous (fun p : ℝ × AugSpace a =>
            S.augSemigroup (max (1 / ((k : ℝ) + 1)) p.1) (S.projStable p.2)) :=
          (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := AugSpace a) (F := AugSpace a)).continuous.comp
            (h1.prodMk h2)
        exact hF_cont.comp_aestronglyMeasurable hpair
      refine aestronglyMeasurable_of_tendsto_ae atTop hGk_m
        (ae_restrict_of_forall_mem hSpos_meas fun t ht => ?_)
      have hst : 0 < s - t := sub_pos.mpr (mem_Iio.mp ht.2)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - t))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hle : 1 / ((k : ℝ) + 1) ≤ s - t := by
        have hk1 : 1 / (s - t) < (k : ℝ) + 1 := by
          have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith only [hN, hk']
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hst).mp hk1
        linarith only [this]
      dsimp only [Gk, out]
      rw [max_eq_right hle]
      simp [FiveModeData.splitKernel, hst]
    -- On `Sneg` (`s - t < 0`): explicit 3-term sum of continuous functions of `(t, src t)`
    have hneg_m : AEStronglyMeasurable out (volume.restrict Sneg) := by
      have hsrc_neg : AEStronglyMeasurable src (volume.restrict Sneg) :=
        hsrc_m.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      have hterm : ∀ j : ModeIdx, AEStronglyMeasurable
          (fun t : ℝ => ((Real.exp (S.eig j * (s - t)) : ℝ) : ℂ) •
            (S.PsiAug j (src t, 0) • S.PhiAug j)) (volume.restrict Sneg) := fun j => by
        have hc1 : AEStronglyMeasurable (fun t : ℝ => ((Real.exp (S.eig j * (s - t)) : ℝ) : ℂ))
            (volume.restrict Sneg) :=
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
        have hc2 : AEStronglyMeasurable (fun t : ℝ => S.PsiAug j (src t, 0) • S.PhiAug j)
            (volume.restrict Sneg) :=
          ((S.PsiAug j).continuous.comp_aestronglyMeasurable
            (hsrc_neg.prodMk aestronglyMeasurable_const)).smul aestronglyMeasurable_const
        exact hc1.smul hc2
      have hsum_m : AEStronglyMeasurable (fun t : ℝ =>
          -(∑ j ∈ unstableModes, ((Real.exp (S.eig j * (s - t)) : ℝ) : ℂ) •
            (S.PsiAug j (src t, 0) • S.PhiAug j))) (volume.restrict Sneg) := by
        have hsum_eq : (fun t : ℝ => -(∑ j ∈ unstableModes,
              ((Real.exp (S.eig j * (s - t)) : ℝ) : ℂ) • (S.PsiAug j (src t, 0) • S.PhiAug j))) =
            fun t : ℝ => -(((Real.exp (S.eig .frame1 * (s - t)) : ℝ) : ℂ) • (S.PsiAug .frame1 (src t, 0) • S.PhiAug .frame1) +
              (((Real.exp (S.eig .frame2 * (s - t)) : ℝ) : ℂ) • (S.PsiAug .frame2 (src t, 0) • S.PhiAug .frame2) +
              ((Real.exp (S.eig .fast * (s - t)) : ℝ) : ℂ) • (S.PsiAug .fast (src t, 0) • S.PhiAug .fast))) := by
          funext t
          have h1 : unstableModes = ({.frame1, .frame2, .fast} : Finset ModeIdx) := rfl
          rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [hsum_eq]
        exact ((hterm .frame1).add ((hterm .frame2).add (hterm .fast))).neg
      refine hsum_m.congr (ae_restrict_of_forall_mem hSneg_meas fun t ht => ?_)
      have hst : s - t < 0 := sub_neg.mpr (mem_Ioi.mp ht.2)
      have hns : ¬ (0 < s - t) := not_lt.mpr hst.le
      simp only [out, FiveModeData.splitKernel, hst, hns, ↓reduceIte]
    have hu : AEStronglyMeasurable out (volume.restrict (Spos ∪ Sneg)) := by
      rw [Measure.restrict_union hdisj hSneg_meas]
      exact aestronglyMeasurable_add_measure_iff.mpr ⟨hpos_m, hneg_m⟩
    have hae : (Spos ∪ Sneg : Set ℝ) =ᵐ[volume] Icc s₀ s₁ := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null (fun t ht => ?_) measure_empty
        exfalso; apply ht.2
        rcases ht.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      · refine measure_mono_null (fun t ht => ?_) (measure_singleton s)
        by_contra hne
        apply ht.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨ht.1, hlt⟩
        · exact Or.inr ⟨ht.1, hgt⟩
    rwa [Measure.restrict_congr_set hae] at hu
  refine ⟨?_, (continuous_fst.comp_aestronglyMeasurable hout_m).norm⟩
  -- Step 2: `S.augYNorm M (out t) = R10.stripSup + a^{-1/4} ‖SE out.1.1‖ + ‖out.2‖ + ‖P * ell out.1‖`
  -- Express `R10.stripSup` as a countable `iSup` of `intervalAvgCLM` norms over rational intervals!
  let QIdx : Type :=
    {pq : ℚ × ℚ // (0 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (pq.2 : ℝ) ∧
      Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ R10.obsStrip P M}
  have hstrip_eq_iSup : ∀ (U : H2Space a), R10.pairFormDomain D.ha U →
      ENNReal.ofReal (R10.stripSup D.ha P M U) =
        ⨆ pq : QIdx, ENNReal.ofReal
          (max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.1‖
               ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.2‖) := by
    intro U hU
    have hstrip_Icc : R10.obsStrip P M =
        Icc (max 0 (xof P innerC0 (-(M * Real.log P)))) (xof P innerC0 (M * Real.log P)) :=
      R10.obsStrip_eq_Icc hP0
    have hxlo_nn : 0 ≤ max 0 (xof P innerC0 (-(M * Real.log P))) := le_max_left _ _
    have hxlo_lt : max 0 (xof P innerC0 (-(M * Real.log P))) < xof P innerC0 (M * Real.log P) := by
      have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
      unfold xof
      refine max_lt ?_ ?_
      · have hnum : 0 < P + M * Real.log P - innerC0 := by linarith only [hci]
        have hrew : 1 + (M * Real.log P - innerC0) / P = (P + M * Real.log P - innerC0) / P := by
          field_simp [hP0.ne']; ring
        rw [hrew]; exact div_pos hnum hP0
      · have hlt : -(M * Real.log P) - innerC0 < M * Real.log P - innerC0 := by
          have : 0 < M * Real.log P := mul_pos hM hlogP_pos
          linarith only [this]
        linarith only [div_lt_div_of_pos_right hlt hP0]
    have hle_strip : ∀ pq : QIdx,
        max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.1‖
            ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.2‖ ≤
          R10.stripSup D.ha P M U := fun pq =>
      max_le
        (ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_le_stripSup_fst D.ha hP0 pq.2.1 pq.2.2.1 pq.2.2.2 hU)
        (ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_le_stripSup_snd D.ha hP0 pq.2.1 pq.2.2.1 pq.2.2.2 hU)
    apply le_antisymm
    · -- `≤`: for every `x₀ ∈ obsStrip P M` and `ε > 0`, approximate by a rational subinterval `pq : QIdx`!
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun pq => ENNReal.ofReal_le_ofReal (hle_strip pq)))]
      refine ENNReal.ofReal_le_ofReal ?_
      set S_sup : ℝ := (⨆ pq : QIdx, ENNReal.ofReal
        (max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.1‖
             ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.2‖)).toReal
      have hpq_le : ∀ pq : QIdx,
          max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.1‖
              ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 U.2‖ ≤ S_sup := by
        intro pq
        have htop : (⨆ pq' : QIdx, ENNReal.ofReal
            (max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq'.1.1 : ℝ) (pq'.1.2 : ℝ) pq'.2.1 pq'.2.2.1 U.1‖
                 ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq'.1.1 : ℝ) (pq'.1.2 : ℝ) pq'.2.1 pq'.2.2.1 U.2‖)) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun pq' => ENNReal.ofReal_le_ofReal (hle_strip pq'))
        have hle := le_iSup (fun pq' : QIdx => ENNReal.ofReal
          (max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq'.1.1 : ℝ) (pq'.1.2 : ℝ) pq'.2.1 pq'.2.2.1 U.1‖
               ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq'.1.1 : ℝ) (pq'.1.2 : ℝ) pq'.2.1 pq'.2.2.1 U.2‖)) pq
        have htr := ENNReal.toReal_mono htop hle
        rwa [ENNReal.toReal_ofReal (le_trans (norm_nonneg _) (le_max_left _ _))] at htr
      unfold R10.stripSup
      refine csSup_le ?_ ?_
      · rw [hstrip_Icc]
        exact ⟨_, ⟨max 0 (xof P innerC0 (-(M * Real.log P))), ⟨le_rfl, hxlo_lt.le⟩, rfl⟩⟩
      · rintro _ ⟨x₀, hx₀, rfl⟩
        rw [hstrip_Icc] at hx₀
        refine le_of_forall_pos_le_add fun ε hε => max_le ?_ ?_
        · have hc1 := (ouRep_spec D.ha hU.1).1 x₀ (hxlo_nn.trans hx₀.1)
          obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc1 ε hε
          obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := ThermoBlowup.Dyn.VIIB.exists_subIoo_near hxlo_lt hx₀ hδ
          obtain ⟨rp, hrp1, hrp2⟩ := exists_rat_btwn (show p < (p + q) / 2 by linarith only [hpq])
          obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (show (p + q) / 2 < q by linarith only [hpq])
          have hrp0 : (0 : ℝ) ≤ (rp : ℝ) := hxlo_nn.trans (hap.trans hrp1.le)
          have hrpq : (rp : ℝ) < (rq : ℝ) := hrp2.trans hrq1
          have hsub : Ioo (rp : ℝ) (rq : ℝ) ⊆ R10.obsStrip P M := by
            rw [hstrip_Icc]; intro x hx
            exact ⟨hap.trans (hrp1.le.trans hx.1.le), (hx.2.le.trans hrq2.le).trans hqb⟩
          have hclose := ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_sub_ouRep_le D.ha hrp0 hrpq hU.1 hε.le
            fun x hx => by
              rw [← dist_eq_norm]
              have hmem : x ∈ Ioo p q := ⟨hrp1.trans hx.1, hx.2.trans hrq2⟩
              exact (hnear (hrp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hmem)).le
          have hbd := (le_max_left _ _).trans (hpq_le ⟨(rp, rq), hrp0, hrpq, hsub⟩)
          calc ‖ouRep D.ha U.1 x₀‖
              = ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.1 -
                  (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.1 - ouRep D.ha U.1 x₀)‖ := by ring_nf
            _ ≤ ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.1‖ +
                  ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.1 - ouRep D.ha U.1 x₀‖ := norm_sub_le _ _
            _ ≤ S_sup + ε := add_le_add hbd hclose
        · have hc2 := (ouRep_spec D.ha hU.2).1 x₀ (hxlo_nn.trans hx₀.1)
          obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hc2 ε hε
          obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := ThermoBlowup.Dyn.VIIB.exists_subIoo_near hxlo_lt hx₀ hδ
          obtain ⟨rp, hrp1, hrp2⟩ := exists_rat_btwn (show p < (p + q) / 2 by linarith only [hpq])
          obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (show (p + q) / 2 < q by linarith only [hpq])
          have hrp0 : (0 : ℝ) ≤ (rp : ℝ) := hxlo_nn.trans (hap.trans hrp1.le)
          have hrpq : (rp : ℝ) < (rq : ℝ) := hrp2.trans hrq1
          have hsub : Ioo (rp : ℝ) (rq : ℝ) ⊆ R10.obsStrip P M := by
            rw [hstrip_Icc]; intro x hx
            exact ⟨hap.trans (hrp1.le.trans hx.1.le), (hx.2.le.trans hrq2.le).trans hqb⟩
          have hclose := ThermoBlowup.Dyn.VIIB.norm_intervalAvgCLM_sub_ouRep_le D.ha hrp0 hrpq hU.2 hε.le
            fun x hx => by
              rw [← dist_eq_norm]
              have hmem : x ∈ Ioo p q := ⟨hrp1.trans hx.1, hx.2.trans hrq2⟩
              exact (hnear (hrp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hmem)).le
          have hbd := (le_max_right _ _).trans (hpq_le ⟨(rp, rq), hrp0, hrpq, hsub⟩)
          calc ‖ouRep D.ha U.2 x₀‖
              = ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.2 -
                  (ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.2 - ouRep D.ha U.2 x₀)‖ := by ring_nf
            _ ≤ ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.2‖ +
                  ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a rp rq hrp0 hrpq U.2 - ouRep D.ha U.2 x₀‖ := norm_sub_le _ _
            _ ≤ S_sup + ε := add_le_add hbd hclose
    · -- `≥`: every interval average is `≤ R10.stripSup`
      exact iSup_le fun pq => ENNReal.ofReal_le_ofReal (hle_strip pq)
  have hstrip_m : AEStronglyMeasurable (fun t : ℝ => R10.stripSup D.ha P M (out t).1)
      (volume.restrict (Icc s₀ s₁)) := by
    have hiSup_m : AEMeasurable (fun t : ℝ => ⨆ pq : QIdx, ENNReal.ofReal
        (max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 (out t).1.1‖
             ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 (out t).1.2‖))
        (volume.restrict (Icc s₀ s₁)) := by
      refine AEMeasurable.iSup fun pq => ENNReal.continuous_ofReal.measurable.comp_aemeasurable ?_
      have h1 : AEStronglyMeasurable (fun t : ℝ =>
          ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 (out t).1.1‖)
          (volume.restrict (Icc s₀ s₁)) :=
        (((ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1).continuous.comp
          (continuous_fst.comp continuous_fst)).norm).comp_aestronglyMeasurable hout_m
      have h2 : AEStronglyMeasurable (fun t : ℝ =>
          ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 (out t).1.2‖)
          (volume.restrict (Icc s₀ s₁)) :=
        (((ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1).continuous.comp
          (continuous_snd.comp continuous_fst)).norm).comp_aestronglyMeasurable hout_m
      exact (h1.sup h2).aemeasurable
    have htoReal_m : AEStronglyMeasurable (fun t : ℝ => (⨆ pq : QIdx, ENNReal.ofReal
        (max ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 (out t).1.1‖
             ‖ThermoBlowup.Dyn.VIIB.intervalAvgCLM a (pq.1.1 : ℝ) (pq.1.2 : ℝ) pq.2.1 pq.2.2.1 (out t).1.2‖)).toReal)
        (volume.restrict (Icc s₀ s₁)) :=
      hiSup_m.ennreal_toReal.aestronglyMeasurable
    refine htoReal_m.congr ?_
    have hne : ∀ᵐ t ∂(volume.restrict (Icc s₀ s₁)), t ≠ s :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hne] with t ht
    have hdom := R10.pairFormDomain.of_ouDomain
      (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom S (sub_ne_zero.mpr ht.symm) (src t))
    rw [← hstrip_eq_iSup (out t).1 hdom, ENNReal.toReal_ofReal (R10.stripSup_nonneg D.ha P M (out t).1)]
  have hSE_m : AEStronglyMeasurable (fun t : ℝ =>
      a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (out t).1.1‖)
      (volume.restrict (Icc s₀ s₁)) :=
    aestronglyMeasurable_const.mul
      (((D.prof.SE.op.continuous.comp (continuous_fst.comp continuous_fst)).norm).comp_aestronglyMeasurable hout_m)
  have hk_m : AEStronglyMeasurable (fun t : ℝ => ‖(out t).2‖) (volume.restrict (Icc s₀ s₁)) :=
    (continuous_snd.norm).comp_aestronglyMeasurable hout_m
  have hv_m : AEStronglyMeasurable (fun t : ℝ => ‖(P : ℂ) * S.ellCLM (out t).1‖)
      (volume.restrict (Icc s₀ s₁)) :=
    ((continuous_const.mul (S.ellCLM.continuous.comp continuous_fst)).norm).comp_aestronglyMeasurable hout_m
  exact ((hstrip_m.add hSE_m).add hk_m).add hv_m

end SharpFaAndMeasurability

/-! ### Section 3: Reusable `Actual.* ↔ canonPF` Fourier Bridge & `DynV4.Need.allpairv4_burning_kernel` -/

section DynV4Discharge

set_option maxHeartbeats 1600000 in
/-- Reusable alignment package between `Actual.*` canonical multipliers/profiles and `canonPF`,
factored once so `DynV4`, `DynVIIA3`, `DynVIIA5`, and `DynVI_5` kernel discharges share it cleanly. -/
theorem actual_fourier_bridge_of_canonPF {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (C : CutsData) :
    let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
    ∃ β_br : ℝ, β₁ ≤ β_br ∧
      ∀ β (hβ : β₁ ≤ β), β_br ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        1 ≤ a ∧ 1 < P ∧ 2 * a ≤ P ∧
        innerC0 < P + C.M * Real.log P ∧
        0 < cutPoint C.Kout P ∧ cutPoint C.Kout P ≤ 2 ∧ 5 ^ C.Jsp ≤ P ^ C.H ∧
        (Actual.prof canonK canonK' ν β).E = D.prof.E ∧
        S.ellCLM (refColAt ν β a) = 1 ∧
        (∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig S.augLinOp) ∧
        (∀ ξ : ℝ, (ξ : ℂ) * I ∈ nonEig D.linOp) ∧
        (∀ (ξ : ℝ) (g : H2Space a),
          Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g) ∧
        (∀ (ξ : ℝ) (g : H2Space a),
          let z : ℂ := (ξ : ℂ) * I
          ∃ hU : R10.pairFormDomain D.ha (S.artResCLM z g),
            Actual.UobsArt canonK canonK' ν β C.M z g =
              Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (S.artResCLM z g) hU) ∧
        (∀ {U : H2Space a} (hU : R10.pairFormDomain D.ha U),
          Actual.pinY0 canonK canonK' ν β C.M wPin
            (Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos U hU) = S.ellCLM U) ∧
        (Actual.FaY0 canonK canonK' ν β C.M =
          Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) S.hP_pos (refColAt ν β a)
            (R10.pairFormDomain.of_ouDomain S.hFa_dom)) ∧
        (∀ g : H2Space a,
          Actual.IsInvFourierCont (fun ξ : ℝ => S.resB ((ξ : ℂ) * I) (g, 0))
            (fun t : ℝ => S.splitKernel t (g, 0)) ∧
          Actual.IsInvFourierCont
            (fun ξ : ℝ => D.res ((ξ : ℂ) * I) (S.projComp g) +
              ((ξ : ℂ) * I + (a : ℂ))⁻¹ • S.projCentral g)
            (fun t : ℝ => S.fieldKernelA t g)) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hspec := ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved PF
  obtain ⟨βlap, _, hlap⟩ := ThermoBlowup.Dyn.VIIB.uc8_laplace_of PF hspec
  obtain ⟨βaug, _, haug⟩ := ThermoBlowup.Dyn.VIIA.fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨βFa, _, hFa_ell_all⟩ := ThermoBlowup.Dyn.VIIA.refColAt_ouRep_and_ell_eq_one hwPin
  obtain ⟨Ω₁, βloc, hΩ₁, _, hloc⟩ := canonPF_frozenallv4_eig_loc hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  obtain ⟨β_Plg, hβ_Plg⟩ := eventually_mul_refA_le_refP hν1 hν2
    (C_big := max (max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp)) (2 / Ω₁ + 100))
    (by positivity)
  obtain ⟨_, _, _, β5, _, _, _, hfive5⟩ := canonPF_frozenallv4_five hL1 hL2 hwPin hβ₁ hpin
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨A_w, hA_w⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (max (512 / (1 - ν)) (16 * Real.exp 7)) (1 / 2) 3 (by norm_num))
  obtain ⟨βAw, hβAw⟩ := refA_eventually_ge hν1 hν2.le (max A_w 300)
  let β_br : ℝ := max (max (max β₁ βlap) (max βaug βFa))
    (max (max βloc βB) (max (max β_Plg β5) (max β_cf βAw)))
  refine ⟨β_br,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβlap' : βlap ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβs)
  have hβaug' : βaug ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβFa' : βFa ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have hβloc' : βloc ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)
  have hβB' : βB ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)
  have hβPlg' : β_Plg ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  have hβ5' : β5 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  have hβ_cf' : β_cf ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  have hβAw' : βAw ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs))
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hLap_β := hlap β hβ hβlap'
  obtain ⟨_, _, _, _, _, himagB, _, _, _⟩ := haug β hβ hβaug'
  have hFa_ell : S.ellCLM (refColAt ν β a) = 1 := (hFa_ell_all S hβFa').2.2.2
  obtain ⟨_, _, h1_lo, _, h2_lo, _, hfast_lo, _⟩ := hloc β hβ hβloc'
  obtain ⟨_, hS_ge, _, hA_pos, hA_le, _, _, _, _, _, _, _, _⟩ := hfive5 β hβ hβ5'
  have hCF := hcf β hβ_cf' ν hν
  have hμ0 : 0 < refMu ν β := hCF.hmu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, hlogP_le, _, _, _, _, _, _, _⟩ :=
    hB β hβB' ν hν
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha300 : 300 ≤ a := le_trans (le_max_right _ _) (hβAw β hβAw')
  have haAw : A_w ≤ a := le_trans (le_max_left _ _) (hβAw β hβAw')
  have hexp_le : Real.exp (1 / 2 * a) ≤ P := by
    rw [show (1 / 2 : ℝ) * a = a / 2 by ring]; exact hCF.hexpP
  have hμ_le1 : refMu ν β ≤ 1 := by
    have h1 := hCF.hmuP
    have hβ_rpow : β ^ (1 - 1 / ν) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hCF.hβ.le ?_
      have hinv : 1 ≤ 1 / ν := (one_le_div (by linarith only [hν1])).mpr hν2.le
      linarith only [hinv]
    have hdom_mu : 16 * Real.exp 7 * a ^ 3 ≤ P := by
      have h1 : 16 * Real.exp 7 * a ^ 3 ≤ max (512 / (1 - ν)) (16 * Real.exp 7) * (a + 1) ^ 3 :=
        mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ ha0.le (by linarith only) 3)
          (pow_nonneg ha0.le 3) (le_trans (by positivity) (le_max_right _ _))
      exact h1.trans ((hA_w a haAw).trans hexp_le)
    have hprod : refMu ν β * P ≤ P := by
      calc refMu ν β * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := h1
        _ ≤ 16 * Real.exp 7 * a ^ 3 * 1 := mul_le_mul_of_nonneg_left hβ_rpow (by positivity)
        _ = 16 * Real.exp 7 * a ^ 3 := mul_one _
        _ ≤ P := hdom_mu
    nlinarith only [hprod, hP0]
  have hP1 : 1 < P := by linarith only [hP8]
  have h2aP : 2 * a ≤ P := by
    have h1 := hβ_Plg β hβPlg'
    have h2 : 2 ≤ max (max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp)) (2 / Ω₁ + 100) := by
      have hΩpos : 0 ≤ 2 / Ω₁ := by positivity
      exact (show (2 : ℝ) ≤ 2 / Ω₁ + 100 by linarith only [hΩpos]).trans (le_max_right _ _)
    nlinarith only [h1, h2, ha0]
  have hPr_ex : ∃ Pr : CoupledProfile,
      Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν) ∧
      Pr.μ = mMu canonK ν (Actual.famA canonK canonK' ν β) (mZero canonK canonK' β ν).2.2.1 ∧
      ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) :=
    ⟨D.prof, D.hE_eq, D.hμ_eq, congrFun D.hF_eq⟩
  obtain ⟨hActE, _, _⟩ := Actual.prof_spec hPr_ex
  have hE_eq : (Actual.prof canonK canonK' ν β).E = D.prof.E := hActE.trans D.hE_eq.symm
  obtain ⟨_, hNonEig_eq, hRes_eq⟩ := Actual.res_eq_of_isResolventOn
    (K := canonK) (K' := canonK') (ν := ν) (β := β) ha0 hν1 hν2.le D.hE_eq D.hμ_eq (congrFun D.hF_eq) D.hres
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
  have hS_lt64 : |S.eig .weak| < a / 64 := by
    have h1mν : 0 < 1 - ν := by linarith only [hν2]
    have hdom : (512 / (1 - ν)) * a ^ 3 ≤ P := by
      have h1 : (512 / (1 - ν)) * a ^ 3 ≤ max (512 / (1 - ν)) (16 * Real.exp 7) * (a + 1) ^ 3 :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ ha0.le (by linarith only) 3)
          (pow_nonneg ha0.le 3) (le_trans (by positivity) (le_max_left _ _))
      exact h1.trans ((hA_w a haAw).trans hexp_le)
    have h1 : 2 * a ^ 4 / ((1 - ν) * P) ≤ a / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 256)]
      have h1' : 512 * a ^ 3 ≤ (1 - ν) * P := by
        have := (div_mul_eq_mul_div 512 (1 - ν) (a ^ 3)).symm ▸ hdom
        have h2' := (div_le_iff₀ h1mν).mp this
        linarith only [h2']
      nlinarith only [h1', ha1]
    rw [abs_of_neg S.heig_weak_neg]; linarith only [hS_ge, h1, ha0]
  have hA_lt64 : |S.eig .amp| < a / 64 := by
    have hνinv_le2 : ν⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith only [hν1])).mpr (by linarith only [hν1])
    have hA_le4 : S.eig .amp ≤ 4 := by
      nlinarith only [hνinv_le2, hμ_le1, hμ0, hA_le]
    rw [abs_of_pos hA_pos]; linarith only [hA_le4, ha300]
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
    rw [hr]; congr 1
    exact circleIntegral.integral_congr (div_nonneg ha0.le (by norm_num)) fun z hz => by
      dsimp only; rw [(hRes_eq z (hNonEig_eq ▸ hSph32_D hz)).symm]; rfl
  have hP64_eq : rieszP (Actual.res canonK canonK' ν β) 0 (a / 64) = Actual.PiCen canonK canonK' ν β := by
    have h1 : rieszP (Actual.res canonK canonK' ν β) 0 (a / 64) = rieszP D.res 0 (a / 64) := by
      unfold rieszP cInt; congr 1
      exact circleIntegral.integral_congr (div_nonneg ha0.le (by norm_num)) fun z hz => by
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
        | frame1 => rw [Complex.norm_real, Real.norm_eq_abs] at hd; linarith only [hd, h1_lo, ha0, le_abs_self (S.eig .frame1)]
        | frame2 => rw [Complex.norm_real, Real.norm_eq_abs] at hd; linarith only [hd, h2_lo, ha0, le_abs_self (S.eig .frame2)]
        | fast => rw [Complex.norm_real, Real.norm_eq_abs] at hd; linarith only [hd, hfast_gt64, ha0, le_abs_self (S.eig .fast)]).symm
  have hz₀_D : (((3600 * P ^ 2 : ℝ) : ℂ) * I) ∈ nonEig D.linOp := himagL (3600 * P ^ 2)
  obtain ⟨C_r0, hCr0, hR0_sup_D⟩ := stripSup_res_bound_at (D := D) (P := P) (M := C.M) hP0 hz₀_D
  have hR0_sup_Act : ∀ g : H2Space a,
      R10.stripSup ha0 P C.M (Actual.res canonK canonK' ν β (((3600 * P ^ 2 : ℝ) : ℂ) * I) g) ≤ C_r0 * ‖g‖ := by
    intro g; rw [← hRes_eq _ (hNonEig_eq ▸ hz₀_D)]; exact hR0_sup_D g
  obtain ⟨hUobs_strip, _, _, hPiCenY0_spec, _⟩ :=
    Actual.Uobs_PiCenY0_strip (K := canonK) (K' := canonK') (ν := ν) (β := β) (M := C.M)
      ha0 hν1 hν2 hP0 (hNonEig_eq ▸ hSph32_D) (hNonEig_eq ▸ hSph64_D) hP64_eq
      (fun z hre hnorm => hNonEig_eq ▸ hU_out_D z hre hnorm)
      (by obtain ⟨lS, lA, hs⟩ := hspec_strip_D; exact ⟨lS, lA, fun z hre hnot => hs z hre (hNonEig_eq ▸ hnot)⟩)
      (hNonEig_eq ▸ hz₀_D) hCr0 hR0_sup_Act
  have hRart_eq : ∀ (ξ : ℝ) (g : H2Space a),
      Actual.Rart canonK canonK' ν β ((ξ : ℂ) * I) g = S.artResCLM ((ξ : ℂ) * I) g := by
    intro ξ g
    have hz_Act : (ξ : ℂ) * I ∈ nonEig (Actual.lin canonK canonK' ν β ha0 hν1 hν2.le) :=
      hNonEig_eq ▸ himagL ξ
    have hRQ_act : Actual.RQ canonK canonK' ν β ((ξ : ℂ) * I) =
        Actual.res canonK canonK' ν β ((ξ : ℂ) * I) * Actual.QCen canonK canonK' ν β :=
      SpecChain.reducedRes_eq_mul_Q (Actual.res_spec canonK canonK' ν β ha0 hν1 hν2.le).1
        (div_pos ha0 (by norm_num)) (hNonEig_eq ▸ hSph32_D)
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
          Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) hP0 (S.artResCLM z g) hU := by
    intro ξ g z
    have hz_strip : z ∈ ({w : ℂ | |w.re| < a / 64} : Set ℂ) := by
      show |((ξ : ℂ) * I).re| < a / 64; simp; linarith only [ha0]
    obtain ⟨h1, hU1⟩ := hUobs_strip z hz_strip g
    obtain ⟨h2, hU2⟩ := hPiCenY0_spec g
    have hsum_dom : R10.pairFormDomain D.ha (Actual.Rart canonK canonK' ν β z g) := h1.add (h2.smul _)
    refine ⟨hRart_eq ξ g ▸ hsum_dom, ?_⟩
    change Actual.Uobs canonK canonK' ν β C.M z g +
        ((z + (a : ℂ))⁻¹ • Actual.PiCenY0 canonK canonK' ν β C.M g) = _
    rw [hU1, hU2]
    have ha_add := Actual.toY0_add (M := C.M) (Pr := Actual.prof canonK canonK' ν β) (hP0 := hP0)
      h1 (h2.smul (z + (a : ℂ))⁻¹)
    have ha_smul := Actual.toY0_smul (M := C.M) (Pr := Actual.prof canonK canonK' ν β) (hP0 := hP0)
      (z + (a : ℂ))⁻¹ h2
    have hsum : Actual.toY0 (M := C.M) ha0 (Actual.prof canonK canonK' ν β) hP0
        (Actual.Rart canonK canonK' ν β z g) hsum_dom =
      Actual.toY0 (M := C.M) ha0 (Actual.prof canonK canonK' ν β) hP0 (Actual.RQ canonK canonK' ν β z g) h1 +
        (z + (a : ℂ))⁻¹ • Actual.toY0 (M := C.M) ha0 (Actual.prof canonK canonK' ν β) hP0
          (Actual.PiCen canonK canonK' ν β g) h2 :=
      (Actual.toY0_congr_vec
        (rfl : Actual.Rart canonK canonK' ν β z g =
          Actual.RQ canonK canonK' ν β z g + (z + (a : ℂ))⁻¹ • Actual.PiCen canonK canonK' ν β g)
        _ _).trans (ha_add.trans (congrArg _ ha_smul))
    exact hsum.symm.trans (Actual.toY0_congr_vec (hRart_eq ξ g) _ _)
  have hci : innerC0 < P + C.M * Real.log P := by
    have h1 : (C.M + 2 * C.Kout + |innerC0| + 10) * a ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) ha0.le)
        (hβ_Plg β hβPlg')
    have h2 : innerC0 ≤ |innerC0| := le_abs_self _
    have h3 : 0 ≤ C.M * Real.log P := mul_nonneg C.hM_pos.le (Real.log_nonneg hP1.le)
    nlinarith only [h1, h2, h3, ha1, C.hM_pos, hKout_nn, abs_nonneg innerC0]
  have hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P C.M := by
    intro x hx
    have h1 : 1 ≤ C.M * Real.log P := by
      have hCM1 : 1 ≤ C.M := by linarith [C.hM_gt_Kin, C.hKin_gt_prof, C.hH]
      have hlog1 : 1 ≤ Real.log P := by
        have he : Real.exp 1 ≤ P := by have := Real.exp_one_lt_d9; linarith only [this, hP8]
        exact (Real.le_log_iff_exp_le hP0).mpr he
      nlinarith only [hCM1, hlog1]
    have hx0 : 0 ≤ x := by
      have hlo := (abs_le.mp hx).1
      have hPl : |innerC0| + 1 < P := by have := abs_innerC0_le_two; linarith only [this, hP8]
      have hci2 : innerC0 ≤ |innerC0| := le_abs_self _
      nlinarith only [hlo, hPl, hci2, hP0]
    exact ⟨hx0, hx.trans h1⟩
  have hpinY0_eq : ∀ {U : H2Space a} (hU : R10.pairFormDomain D.ha U),
      Actual.pinY0 canonK canonK' ν β C.M wPin
        (Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) hP0 U hU) = S.ellCLM U := by
    intro U hU
    rw [Actual.pinY0_toY0_eq_pinX ha0 hP0 hwPin.1.continuous hwPin.2.1 hpin_in hU]
    change R10.pinX D.ha wPin P (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) U = S.ellCLM U
    rw [← pinX_profW'_eq_asmW'_refP D.ha]
    exact R10.pinX_eq_pinCLM hP0 hwPin.1.continuous hwPin.2.1 hU.2
  have hFa_eq : Actual.Fa canonK canonK' ν β = refColAt ν β a := (refColAt_eq_canonFa ν β).symm
  have hFaY0_eq : Actual.FaY0 canonK canonK' ν β C.M =
      Actual.toY0 (M := C.M) D.ha (Actual.prof canonK canonK' ν β) hP0 (refColAt ν β a)
        (R10.pairFormDomain.of_ouDomain S.hFa_dom) := by
    rw [Actual.FaY0_eq ha0 hP0 (hFa_eq ▸ R10.pairFormDomain.of_ouDomain S.hFa_dom)]
    exact Actual.toY0_congr_vec hFa_eq _ _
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
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) ha0.le)
        (hβ_Plg β hβPlg')
    have h2 : C.Kout * Real.log P - innerC0 ≤ P := by
      have h3 : -innerC0 ≤ |innerC0| := neg_le_abs _
      have h4 : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
      nlinarith only [h1, h3, h4, ha1, C.hM_pos, hKout_nn, abs_nonneg innerC0]
    linarith only [(div_le_one hP0).mpr h2]
  have h5J : 5 ^ C.Jsp ≤ P ^ C.H := by
    have h1 : 5 ^ C.Jsp ≤ P := by
      have h := hβ_Plg β hβPlg'
      have hle : 5 ^ C.Jsp ≤ max (max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp)) (2 / Ω₁ + 100) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      nlinarith only [h, hle, ha1, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) C.Jsp]
    calc 5 ^ C.Jsp ≤ P := h1
      _ = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ P ^ C.H := Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith [C.hH])
  exact ⟨ha1, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
    hRart_eq, hUobsArt_eq, @hpinY0_eq, hFaY0_eq,
    fun g => splitKernel_and_fieldKernelA_fourier S hLap_β himagB himagL g⟩

set_option maxHeartbeats 1600000 in
/-- **Literal discharge of `DynV4.Need.allpairv4_burning_kernel`** for `canonPF_of_framePin_ne_zero`
(combining `ActualK2.artificialv4_fullkernel_actual`, `ActualK4.ordinarykernelv4_theorem_actual`,
`DynPF5.splitKernel_obs_eq_actual_of_fourier`, and `aestronglyMeasurable_augYNorm_splitKernel`). -/
theorem canonPF_allpairv4_burning_kernel {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_all : ℝ) (_ : 0 < ε_all) (hε_le : ε_all ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_all)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        ThermoBlowup.Dyn.V.Need.allpairv4_burning_kernel
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) C := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  obtain ⟨ε_act, hε_act, hact_all⟩ :=
    Actual.artificialv4_fullkernel_actual canonColdFamily (M := C.M) (H := C.H) (J := C.Jsp)
      (Kg := C.Kout) (c₁ := 1) (c₂ := 1) C.hM_pos C.hH hJsp_nn hKout_nn
      one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨ε_ord, hε_ord, hord_all⟩ :=
    Actual.ordinarykernelv4_theorem_actual canonColdFamily (M := C.M) (c₁ := 1) (c₂ := 1)
      C.hM_pos one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  let ε_all : ℝ := min (min ε_act ε_ord) canonEpsStar
  have hε_pos : 0 < ε_all := lt_min (lt_min hε_act hε_ord) canonEpsStar_pos
  have hε_le : ε_all ≤ canonEpsStar := min_le_right _ _
  refine ⟨ε_all, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin => ?_⟩
  have hL2c : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)
  have hL2a : ν⁻¹ < 1 + ε_act := lt_of_lt_of_le hL2 (add_le_add le_rfl ((min_le_left _ _).trans (min_le_left _ _)))
  have hL2o : ν⁻¹ < 1 + ε_ord := lt_of_lt_of_le hL2 (add_le_add le_rfl ((min_le_left _ _).trans (min_le_right _ _)))
  let PF := canonPF_of_framePin_ne_zero hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨hν1, hν2, b_a, c_a, _, C_mom_a, D_N_a, β_act, hc_a, hcb_a, _, _, hCm_a, hact_fam⟩ :=
    hact_all hL1 hL2a
  obtain ⟨b_o, hb_o, _, hord_c⟩ := hord_all hL1 hL2o
  let cKer : ℝ := min c_a (b_o / 2)
  have hcKer_pos : 0 < cKer := lt_min hc_a (by positivity)
  have hcKer_le_ca : cKer ≤ c_a := min_le_left _ _
  have hcKer_lt_bo : cKer < b_o := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hb_o])
  obtain ⟨KN_o, DN_o, _, C_mom_o, β_ord, hKNo1, _, hCm_o, hord_fam⟩ := hord_c hcKer_pos hcKer_lt_bo
  obtain ⟨β_br, hβbr_ge, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let Nburn : ℕ → PosPoly := fun q => PosPoly.oneAddPow (4 * C_mom_a q) (by have := hCm_a q; positivity) D_N_a
  let Nord : ℕ → PosPoly := fun q => PosPoly.oneAddPow (4 * C_mom_o q * KN_o) (by have := hCm_o q; positivity) DN_o
  let βKer : ℝ := max (max β₁ β_br) (max β_act β_ord)
  refine ⟨cKer, βKer, Nburn, Nord, hcKer_pos,
    le_trans (le_max_left _ _) (le_max_left _ _), fun βs hβKer hβs => ?_⟩
  have hβbr' : β_br ≤ βs := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβKer)
  have hβact' : β_act ≤ βs := le_trans (le_max_left _ _) ((le_max_right _ _).trans hβKer)
  have hβord' : β_ord ≤ βs := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβKer)
  let as := refA ν βs
  let Ps := refP ν βs
  let Es := profEvalE ν βs
  let Ds := PF.coupled βs hβs
  let Ss := PF.five βs hβs
  have ha0 : 0 < as := Ds.ha
  have hP0 : 0 < Ps := Ss.hP_pos
  obtain ⟨ha1, hP1, h2aP, hci, _, _, _, hE_eq, hFa_ell, himagB, himagL, _,
    hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr βs hβs hβbr'
  obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam βs hβact'
  obtain ⟨_, hKburn_ifc, _, hK_mom_a⟩ := hϖ_a Ps h2aP
    (show 1 * Actual.famP canonK canonK' ν βs ≤ Ps by rw [one_mul]; rfl)
    (show Ps ≤ 1 * Actual.famP canonK canonK' ν βs by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_o⟩ := hord_fam βs hβord'
  obtain ⟨_, _, hKord_ifc, _, _, hK_mom_o⟩ := hϖ_o Ps h2aP
    (show 1 * Actual.famP canonK canonK' ν βs ≤ Ps by rw [one_mul]; rfl)
    (show Ps ≤ 1 * Actual.famP canonK canonK' ν βs by rw [one_mul]; rfl)
  let Kburn : ℝ → ℝ := fun T => 4 * ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖
  let Kord : ℝ → ℝ := fun T => 4 * ‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T‖
  -- Helper: `Ss.augYNorm C.M 0 = 0`
  have haugY_zero : Ss.augYNorm C.M (0 : AugSpace as) = 0 := by
    have h0dom : R10.pairFormDomain Ds.ha (0 : H2Space as) :=
      R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
    have hy00 : R10.y0Norm Ds.ha Ds.prof Ps C.M (0 : H2Space as) = 0 := by
      have h := Actual.y0Norm_le_two_mul_norm_toY0 (M := C.M) (Pr := Ds.prof) (hP0 := hP0) h0dom
      have hto0 : Actual.toY0 (M := C.M) Ds.ha Ds.prof hP0 (0 : H2Space as) h0dom = 0 := by
        simpa using Actual.toY0_smul (M := C.M) (Pr := Ds.prof) (hP0 := hP0) (0 : ℂ) h0dom
      rw [hto0, norm_zero, mul_zero] at h
      exact le_antisymm h (R10.y0Norm_nonneg (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) (0 : H2Space as))
    change R10.y0Norm Ds.ha Ds.prof Ps C.M (0 : H2Space as) + ‖(0 : ℂ)‖ +
      ‖(Ps : ℂ) * Ss.ellCLM (0 : H2Space as)‖ = 0
    rw [hy00, map_zero, mul_zero, norm_zero]; ring
  refine ⟨Kburn, Kord, fun T => ⟨by positivity, by positivity⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Burning operator bound
    intro T r hr_m hr_int src
    by_cases hT : T = 0
    · subst hT
      have h0 : Ss.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
      rw [h0, haugY_zero]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    · -- Express `src = R10.burnSource ν Ds.prof h` where `h = toLpOU ((√Es)⁻¹ * r)`
      have hE_pos : ∀ x : ℝ, 0 < Es x := fun x => Real.exp_pos _
      have hE_eq_prof : ∀ x ∈ Ioi (0 : ℝ), Ds.prof.E x = Es x := fun x hx => by
        rw [Ds.hE_eq]; unfold Es profEvalE profW profE
        rw [abs_of_pos (mem_Ioi.mp hx), max_eq_left (mem_Ioi.mp hx).le]
      have hh_asm : AEStronglyMeasurable (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) (ouMeasure as) := by
        have h1 : AEStronglyMeasurable (fun x : ℝ => (((√(Ds.prof.E x))⁻¹ * r x : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((Ds.prof.hE.sqrt.inv).aestronglyMeasurable.mul hr_m)
        have h2 : (fun x : ℝ => (((√(Ds.prof.E x))⁻¹ * r x : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
            (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) :=
          ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by dsimp only; rw [hE_eq_prof x hx]
        exact (h1.congr h2).mono_ac (withDensity_absolutelyContinuous _ _)
      have hh_mem : MemLp (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) 2 (ouMeasure as) := by
        rw [memLp_two_iff_integrable_sq_norm hh_asm, ouMeasure,
          integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine hr_int.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only
        have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
        rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      let h : HSpace as := R10.toLpOU as (fun x => (((√(Es x))⁻¹ * r x : ℝ) : ℂ))
      have hh_norm : ‖h‖ = xNorm as (fun x => (√(Es x))⁻¹ * r x) := by
        have hsq : ‖h‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ((√(Es x))⁻¹ * r x) ^ 2 * gw as x := by
          rw [norm_sq_eq_integral h, integral_ouMeasure as]
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
            (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hh_mem))] with x hx hxi
          have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
          rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        unfold xNorm
        rw [← hsq, Real.sqrt_sq (norm_nonneg h)]
      -- Prove `R10.burnSource ν Ds.prof h = src`!
      have hSE_h : ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h : ℝ → ℂ) =ᵐ[ouMeasure as]
          fun x => (r x : ℂ) := by
        filter_upwards [Mult.op_ae Ds.prof.SE h, R10.toLpOU_coeFn_of_memLp hh_mem,
          (ae_pos_ouMeasure as).mono fun x hx => hE_eq_prof x hx]
          with x h1 h2 h3
        rw [h1, h2]
        change ((√(Ds.prof.E x) : ℝ) : ℂ) * (((√(Es x))⁻¹ * r x : ℝ) : ℂ) = (r x : ℂ)
        rw [h3, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hE_pos x)).ne', one_mul]
      have hsrc1_mem : MemLp (fun x : ℝ => (-(r x) : ℂ)) 2 (ouMeasure as) := by
        have hmem := Lp.memLp (-((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h))
        refine hmem.ae_eq ?_
        filter_upwards [Lp.coeFn_neg ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h), hSE_h] with x h1 h2
        rw [h1, Pi.neg_apply, h2]
      have hsrc2_mem : MemLp (fun x : ℝ => (ν⁻¹ * r x : ℂ)) 2 (ouMeasure as) := by
        have hmem := Lp.memLp (((ν : ℂ)⁻¹) • ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h))
        refine hmem.ae_eq ?_
        filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h), hSE_h] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]; push_cast; rfl
      have hburn_eq : R10.burnSource ν Ds.prof h = src := by
        apply Prod.ext
        · apply Lp.ext
          filter_upwards [Lp.coeFn_neg ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h),
            hSE_h, R10.toLpOU_coeFn_of_memLp hsrc1_mem] with x h1 h2 h3
          rw [R10.burnSource_fst, h1, Pi.neg_apply, h2, h3]
        · apply Lp.ext
          filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h),
            hSE_h, R10.toLpOU_coeFn_of_memLp hsrc2_mem] with x h1 h2 h3
          rw [R10.burnSource_snd, h1, Pi.smul_apply, smul_eq_mul, h2, h3]; push_cast; rfl
      have hsrc_act : src = Actual.burnOp canonK canonK' ν βs h := by
        rw [← hburn_eq]
        change R10.burnSource ν Ds.prof h = R10.burnSource ν (Actual.prof canonK canonK' ν βs) h
        exact congrArg (fun op => op h) (Actual.prof_burnSource_eq hE_eq.symm)
      have hKY_b : Actual.IsInvFourierCont
          (fun ξ : ℝ => Actual.MburnArt canonK canonK' ν βs C.M wPin Ps ((ξ : ℂ) * I) h)
          (fun t : ℝ => Actual.KburnFull canonK canonK' ν βs C.M wPin Ps t h) :=
        Actual.isInvFourierCont_comp_clm
          (ContinuousLinearMap.apply ℂ (Actual.YSpace as Ps C.M) h) hKburn_ifc
      have hMb_eq : (fun ξ : ℝ =>
            Actual.MburnArt canonK canonK' ν βs C.M wPin Ps ((ξ : ℂ) * I) h) =
          fun ξ : ℝ => Actual.MordArt canonK canonK' ν βs C.M wPin Ps ((ξ : ℂ) * I) src := by
        funext ξ
        change Actual.MordArt canonK canonK' ν βs C.M wPin Ps ((ξ : ℂ) * I)
            (Actual.burnOp canonK canonK' ν βs h) = _
        rw [← hsrc_act]
      rw [hMb_eq] at hKY_b
      have hstep := splitKernel_obs_eq_actual_of_fourier Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (hfourier src).1 hKY_b T hT
      have hop : ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T h‖ ≤
          ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖ * ‖h‖ :=
        (Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T).le_opNorm h
      calc Ss.augYNorm C.M (Ss.splitKernel T (src, 0))
          ≤ 4 * ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T h‖ := hstep
        _ ≤ 4 * (‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left hop (by norm_num)
        _ = Kburn T * xNorm as (fun x => (√(Es x))⁻¹ * r x) := by rw [← hh_norm]; dsimp only [Kburn]; ring
  · -- (2) Ordinary `X²` operator bound via `ActualK4.ordinarykernelv4_theorem_actual`!
    intro T r hr_m hr_int src
    by_cases hT : T = 0
    · subst hT
      have h0 : Ss.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
      rw [h0, haugY_zero]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    · have hKY_o : Actual.IsInvFourierCont
          (fun ξ : ℝ => Actual.MordArt canonK canonK' ν βs C.M wPin Ps ((ξ : ℂ) * I) src)
          (fun t : ℝ => Actual.KordFull canonK canonK' ν βs C.M wPin Ps t src) :=
        Actual.isInvFourierCont_comp_clm
          (ContinuousLinearMap.apply ℂ (Actual.YSpace as Ps C.M) src) hKord_ifc
      have hstep := splitKernel_obs_eq_actual_of_fourier Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (hfourier src).1 hKY_o T hT
      have hop : ‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T src‖ ≤
          ‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T‖ * ‖src‖ :=
        (Actual.KordFull canonK canonK' ν βs C.M wPin Ps T).le_opNorm src
      -- Show `‖src‖ ≤ x2Norm as (fun x => -(r x)) (fun x => ν⁻¹ * r x)`
      have hsrc_norm : ‖src‖ ≤ x2Norm as (fun x => -(r x)) (fun x => ν⁻¹ * r x) := by
        have h1_asm : AEStronglyMeasurable (fun x : ℝ => (-(r x) : ℂ)) (ouMeasure as) := by
          have h : AEStronglyMeasurable (fun x : ℝ => (((-(r x) : ℝ) : ℂ))) (ouMeasure as) :=
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hr_m.neg).mono_ac
              (withDensity_absolutelyContinuous (volume.restrict (Ioi 0)) (fun x => ENNReal.ofReal (ouW as x)))
          simpa [Complex.ofReal_neg] using h
        have h2_asm : AEStronglyMeasurable (fun x : ℝ => (ν⁻¹ * r x : ℂ)) (ouMeasure as) := by
          have h : AEStronglyMeasurable (fun x : ℝ => (((ν⁻¹ * r x : ℝ) : ℂ))) (ouMeasure as) :=
            (Complex.continuous_ofReal.comp_aestronglyMeasurable (hr_m.const_mul ν⁻¹)).mono_ac
              (withDensity_absolutelyContinuous (volume.restrict (Ioi 0)) (fun x => ENNReal.ofReal (ouW as x)))
          simpa [Complex.ofReal_mul] using h
        have h1_mem : MemLp (fun x : ℝ => (-(r x) : ℂ)) 2 (ouMeasure as) := by
          rw [memLp_two_iff_integrable_sq_norm h1_asm, ouMeasure,
            integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine IntegrableOn.congr_fun hr_int (fun x _ => ?_) measurableSet_Ioi
          have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
          rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have h2_mem : MemLp (fun x : ℝ => (ν⁻¹ * r x : ℂ)) 2 (ouMeasure as) := by
          rw [memLp_two_iff_integrable_sq_norm h2_asm, ouMeasure,
            integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine IntegrableOn.congr_fun (hr_int.const_mul (ν⁻¹ ^ 2)) (fun x _ => ?_) measurableSet_Ioi
          have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
          rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]; ring
        have hsq1 : ‖src.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (-(r x)) ^ 2 * gw as x := by
          rw [norm_sq_eq_integral src.1, integral_ouMeasure as]
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
            (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp h1_mem))] with x hx hxi
          have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
          rw [smul_eq_mul, mul_comm, hx hxi, hgw, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
        have hsq2 : ‖src.2‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (ν⁻¹ * r x) ^ 2 * gw as x := by
          rw [norm_sq_eq_integral src.2, integral_ouMeasure as]
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
            (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp h2_mem))] with x hx hxi
          have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
          rw [smul_eq_mul, mul_comm, hx hxi, hgw, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]; ring
        have hi1 : IntegrableOn (fun x => (-(r x)) ^ 2 * gw as x) (Ioi 0) :=
          IntegrableOn.congr_fun hr_int (fun x _ => by ring) measurableSet_Ioi
        have hi2 : IntegrableOn (fun x => (ν⁻¹ * r x) ^ 2 * gw as x) (Ioi 0) :=
          IntegrableOn.congr_fun (hr_int.const_mul (ν⁻¹ ^ 2)) (fun x _ => by ring) measurableSet_Ioi
        have hsum_sq : ‖src.1‖ ^ 2 + ‖src.2‖ ^ 2 =
            ∫ x in Ioi (0 : ℝ), ((-(r x)) ^ 2 + (ν⁻¹ * r x) ^ 2) * gw as x := by
          rw [hsq1, hsq2, ← integral_add hi1 hi2]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
        unfold x2Norm
        rw [← hsum_sq]
        have hmax_sq : ‖src‖ ^ 2 ≤ ‖src.1‖ ^ 2 + ‖src.2‖ ^ 2 := by
          rw [Prod.norm_def]
          rcases max_cases ‖src.1‖ ‖src.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · linarith only [sq_nonneg ‖src.2‖]
          · linarith only [sq_nonneg ‖src.1‖]
        exact (Real.le_sqrt_of_sq_le hmax_sq)
      calc Ss.augYNorm C.M (Ss.splitKernel T (src, 0))
          ≤ 4 * ‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T src‖ := hstep
        _ ≤ 4 * (‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T‖ * ‖src‖) :=
            mul_le_mul_of_nonneg_left hop (by norm_num)
        _ ≤ 4 * (‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T‖ *
              x2Norm as (fun x => -(r x)) (fun x => ν⁻¹ * r x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc_norm (norm_nonneg _)) (by norm_num)
        _ = Kord T * x2Norm as (fun x => -(r x)) (fun x => ν⁻¹ * r x) := by dsimp only [Kord]; ring
  · -- (3) Burning `q`-th time moment
    intro q
    have hbm_int := (hK_mom_a q).2.2.1
    have hbm_le := (hK_mom_a q).2.2.2
    have hdom : Integrable (fun T : ℝ =>
        4 * (|T| ^ q * Real.exp (c_a * as * |T|) *
          ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖)) volume :=
      hbm_int.const_mul 4
    have haesm : AEStronglyMeasurable (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) volume := by
      have h1 := hbm_int.aestronglyMeasurable
      have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) =
          fun T : ℝ => (4 * Real.exp ((cKer - c_a) * as * |T|)) *
            (|T| ^ q * Real.exp (c_a * as * |T|) *
              ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖) := by
        funext T; dsimp only [Kburn]
        have he : Real.exp ((cKer - c_a) * as * |T|) * Real.exp (c_a * as * |T|) = Real.exp (cKer * as * |T|) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = 4 * (|T| ^ q * (Real.exp ((cKer - c_a) * as * |T|) * Real.exp (c_a * as * |T|)) *
              ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖) := by rw [he]; ring
          _ = _ := by ring
      rw [hrew]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).aestronglyMeasurable.mul h1
    have hint_q : Integrable (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) volume := by
      refine hdom.mono' haesm (Eventually.of_forall fun T => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Kburn]
      have hexp : Real.exp (cKer * as * |T|) ≤ Real.exp (c_a * as * |T|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcKer_le_ca ha0.le) (abs_nonneg T))
      have h1 := mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg T) q)
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T))
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h3]
    refine ⟨hint_q, ?_⟩
    have hle1 : (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ≤
        ∫ T : ℝ, 4 * (|T| ^ q * Real.exp (c_a * as * |T|) *
          ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖) := by
      refine integral_mono hint_q hdom fun T => ?_
      dsimp only [Kburn]
      have hexp : Real.exp (cKer * as * |T|) ≤ Real.exp (c_a * as * |T|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcKer_le_ca ha0.le) (abs_nonneg T))
      have h1 := mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg T) q)
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T))
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h3]
    rw [integral_const_mul] at hle1
    refine hle1.trans ?_
    dsimp only [Nburn]; rw [PosPoly.eval_oneAddPow, add_comm 1 as]
    calc 4 * (∫ T : ℝ, |T| ^ q * Real.exp (c_a * as * |T|) *
            ‖Actual.KburnFull canonK canonK' ν βs C.M wPin Ps T‖)
        ≤ 4 * (C_mom_a q * (as + 1) ^ D_N_a / as ^ q) :=
          mul_le_mul_of_nonneg_left hbm_le (by norm_num)
      _ = 4 * C_mom_a q * (as + 1) ^ D_N_a / as ^ q := by ring
  · -- (4) Ordinary `q`-th time moment
    intro q
    have hom_int := (hK_mom_o q).2.2.1
    have hom_le := (hK_mom_o q).2.2.2.2.2.2.1
    have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) =
        fun T : ℝ => 4 * (|T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T‖) := by
      funext T; dsimp only [Kord]; ring
    refine ⟨by rw [hrew]; exact hom_int.const_mul 4, ?_⟩
    rw [hrew, integral_const_mul]
    dsimp only [Nord]; rw [PosPoly.eval_oneAddPow, add_comm 1 as]
    calc 4 * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
            ‖Actual.KordFull canonK canonK' ν βs C.M wPin Ps T‖)
        ≤ 4 * (C_mom_o q * (KN_o * (as + 1) ^ DN_o) * Ps / as ^ q) :=
          mul_le_mul_of_nonneg_left hom_le (by norm_num)
      _ = 4 * C_mom_o q * KN_o * (as + 1) ^ DN_o * Ps / as ^ q := by ring
  · -- (5) Measurability of `t ↦ Ss.augYNorm C.M (Ss.splitKernel (s - t) (src t, 0))`
    intro s₀ s₁ s r _ _ hr_m hr_int
    have h1_m : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => -(r t x))) := by
      have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => -(r t x)) =
          fun p => -((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r) p) := by
        funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp [hp, Function.uncurry]
      rw [heq]; exact hr_m.neg
    have h2_m : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => ν⁻¹ * r t x)) := by
      have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => ν⁻¹ * r t x) =
          fun p => ν⁻¹ * ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r) p) := by
        funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp [hp, Function.uncurry]
      rw [heq]; exact hr_m.const_mul ν⁻¹
    have h1_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => (-(r t x)) ^ 2 * gw as x) (Ioi 0) :=
      fun t ht => IntegrableOn.congr_fun (hr_int t ht) (fun x _ => by ring) measurableSet_Ioi
    have h2_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => (ν⁻¹ * r t x) ^ 2 * gw as x) (Ioi 0) :=
      fun t ht => IntegrableOn.congr_fun ((hr_int t ht).const_mul (ν⁻¹ ^ 2)) (fun x _ => by ring) measurableSet_Ioi
    have hsrc1_m : AEStronglyMeasurable (fun t : ℝ => R10.toLpOU as (fun x => (-(r t x) : ℂ)))
        (volume.restrict (Icc s₀ s₁)) := by
      have h := aestronglyMeasurable_toLpOU_of_measurable ha0 h1_m h1_int
      have heq : (fun t : ℝ => R10.toLpOU as (fun x => (((-(r t x) : ℝ) : ℂ)))) =
          fun t : ℝ => R10.toLpOU as (fun x => (-(r t x) : ℂ)) := by
        funext t; apply congrArg (R10.toLpOU as); funext x; exact Complex.ofReal_neg (r t x)
      exact heq ▸ h
    have hsrc2_m : AEStronglyMeasurable (fun t : ℝ => R10.toLpOU as (fun x => (ν⁻¹ * r t x : ℂ)))
        (volume.restrict (Icc s₀ s₁)) := by
      have h := aestronglyMeasurable_toLpOU_of_measurable ha0 h2_m h2_int
      have heq : (fun t : ℝ => R10.toLpOU as (fun x => (((ν⁻¹ * r t x : ℝ) : ℂ)))) =
          fun t : ℝ => R10.toLpOU as (fun x => (ν⁻¹ * r t x : ℂ)) := by
        funext t; apply congrArg (R10.toLpOU as); funext x; exact Complex.ofReal_mul ν⁻¹ (r t x)
      exact heq ▸ h
    have hsrc_m : AEStronglyMeasurable (fun t : ℝ =>
        ((R10.toLpOU as (fun x => (-(r t x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r t x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ s₁)) := hsrc1_m.prodMk hsrc2_m
    exact (aestronglyMeasurable_augYNorm_splitKernel (D := Ds) Ss hP1 C.hM_pos hci hsrc_m).1

/-- Concrete zero-`Need.*` instantiation of `DynV4.reactbridgev5_convolution_gen_statement` (general `k ≥ 0`)
on `canonPF` (on the window `1 < ν⁻¹ < 1 + ε_all`). -/
theorem canonPF_reactbridgev5_convolution_gen {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_all : ℝ) (_ : 0 < ε_all) (hε_le : ε_all ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_all)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
        (ρ : ℕ),
        ThermoBlowup.Dyn.V.reactbridgev5_convolution_gen_statement
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) ρ C := by
  obtain ⟨ε_all, hε_pos, hε_le, hker⟩ := canonPF_allpairv4_burning_kernel hwPin C
  exact ⟨ε_all, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin ρ =>
    ThermoBlowup.Dyn.V.reactbridgev5_convolution_gen_of _ ρ C (hker hL1 hL2 hβ₁ hpin)⟩

/-- Concrete zero-`Need.*` instantiation of **#7 Corollary `reactbridgev5:convolution`** (`DynV4`)
on `canonPF` (on the window `1 < ν⁻¹ < 1 + ε_all`). -/
theorem canonPF_reactbridgev5_convolution {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ∃ (ε_all : ℝ) (_ : 0 < ε_all) (hε_le : ε_all ≤ canonEpsStar),
      ∀ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + ε_all)
        {β₁ : ℝ} (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β),
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          ((canonPF' hL1 (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin).five β
            (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
        (ρ : ℕ),
        ThermoBlowup.Dyn.V.reactbridgev5_convolution_statement''
          (canonPF_of_framePin_ne_zero hL1
            (lt_of_lt_of_le hL2 (add_le_add le_rfl hε_le)) hwPin hβ₁ hpin) ρ C := by
  obtain ⟨ε_all, hε_pos, hε_le, hker⟩ := canonPF_allpairv4_burning_kernel hwPin C
  exact ⟨ε_all, hε_pos, hε_le, fun {ν} hL1 hL2 {β₁} hβ₁ hpin ρ =>
    ThermoBlowup.Dyn.V.reactbridgev5_convolution_of _ ρ C (hker hL1 hL2 hβ₁ hpin)⟩

end DynV4Discharge

end ThermoBlowup.Dyn.PF

