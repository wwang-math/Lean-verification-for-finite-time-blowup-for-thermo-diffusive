/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 6): Uniform-Window Kernels for `Φ.PF` (Part 1)

Defines the single universal diffusivity window constant `kernelEpsStar > 0` (independent of
ALL cuts `C : CutsData` AND even independent of `wPin`), and proves the first four uniform-window
kernel discharges for `Φ.PF` (`Φ : FinalData ν wPin`, `ν⁻¹ < 1 + kernelEpsStar`):
1. `frozenallv4_kernel_final : Dyn.VIIB.Need.frozenallv4_kernel Φ.PF`
2. `artificialv4_fullkernel_VIIB_final : Dyn.VIIB.Need.artificialv4_fullkernel Φ.PF C`
3. `allpairv4_burning_kernel_final : Dyn.V.Need.allpairv4_burning_kernel Φ.PF C`
4. `artificialv4_opnorm_kernel_final : Dyn.VIIA.Need.artificialv4_opnorm_kernel Φ.PF C`
-/
import ThermoBlowup.FinK2
import ThermoBlowup.FinK3
import ThermoBlowup.FinK4
import ThermoBlowup.FinK5

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real NNReal ENNReal ContDiff ComplexConjugate InnerProductSpace
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

/-! ### Section 1: Universal cut-independent window constant `kernelEpsStar` -/

/-- Universal positive diffusivity window constant for `KernelWindow wPin kernelEpsStar`,
independent of all cuts `C : CutsData` and of `wPin`. -/
noncomputable def kernelEpsStar : ℝ :=
  min (min (unifEpsStar canonColdFamily) canonEpsStar)
      canonPF_frozenallv4_kernel.choose

lemma kernelEpsStar_pos : 0 < kernelEpsStar :=
  lt_min (lt_min (unifEpsStar_pos canonColdFamily) canonEpsStar_pos)
    canonPF_frozenallv4_kernel.choose_spec.1

lemma kernelEpsStar_le_unif : kernelEpsStar ≤ unifEpsStar canonColdFamily :=
  (min_le_left _ _).trans (min_le_left _ _)

lemma kernelEpsStar_le_canon : kernelEpsStar ≤ canonEpsStar :=
  (min_le_left _ _).trans (min_le_right _ _)

lemma kernelEpsStar_le_kern : kernelEpsStar ≤ canonPF_frozenallv4_kernel.choose :=
  min_le_right _ _

lemma lt_unif_of_kernelEpsStar {ν : ℝ} (hν : ν⁻¹ < 1 + kernelEpsStar) :
    ν⁻¹ < 1 + unifEpsStar canonColdFamily :=
  lt_of_lt_of_le hν (add_le_add le_rfl kernelEpsStar_le_unif)

lemma lt_kern_of_kernelEpsStar {ν : ℝ} (hν : ν⁻¹ < 1 + kernelEpsStar) :
    ν⁻¹ < 1 + canonPF_frozenallv4_kernel.choose :=
  lt_of_lt_of_le hν (add_le_add le_rfl kernelEpsStar_le_kern)

/-! ### Section 2: `frozenallv4_kernel_final` (`DynVIIB1.Need.frozenallv4_kernel`) -/

theorem frozenallv4_kernel_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) :
    ThermoBlowup.Dyn.VIIB.Need.frozenallv4_kernel Φ.PF := by
  refine flip_frozenallv4_kernel Φ.base Φ.σ Φ.hσ ?_
  exact canonPF_frozenallv4_kernel.choose_spec.2.2 Φ.hL1 (lt_kern_of_kernelEpsStar hν)
    Φ.hwPin Φ.hβ₁ Φ.hpin

/-! ### Section 3: `artificialv4_fullkernel_VIIB_final` (`DynVIIB1.Need.artificialv4_fullkernel`) -/

set_option maxHeartbeats 2400000 in
/-- Uniform-window `DynVIIB1.Need.artificialv4_fullkernel` for `Φ.base`. -/
private theorem base_artificialv4_fullkernel_VIIB {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ThermoBlowup.Dyn.VIIB.Need.artificialv4_fullkernel Φ.base C := by
  intro _ _
  have hKout_nn : 0 ≤ C.Kout := by
    have h1 := C.hKout_eq
    have h2 : 0 < C.Kin := lt_trans (lt_trans (by linarith [C.hKf]) C.hK0)
      (lt_trans C.hK01 C.hKin_gt_K1)
    have h3 : 0 ≤ |innerC0| := abs_nonneg _
    linarith only [h1, h2, h3]
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  have hL1 : 1 < ν⁻¹ := Φ.hL1
  have hL2c : ν⁻¹ < 1 + canonEpsStar := Φ.hL2
  have hL2u : ν⁻¹ < 1 + unifEpsStar canonColdFamily := lt_unif_of_kernelEpsStar hν
  have hwPin : IsPinWeight wPin := Φ.hwPin
  let β₁ := Φ.β₁
  have hβ₁ : canonBetaMin ν ≤ β₁ := Φ.hβ₁
  have hpin := Φ.hpin
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2c
  let PF := Φ.base
  obtain ⟨_, _, b, c, C_pt, C_mom, D_N, β_act, hc0, hcb, _, hCpt0, hCm0, hact_fam⟩ :=
    artificialv4_fullkernel_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos C.hH hJsp_nn hKout_nn zero_lt_one le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨_, _, _, _, KN_fb, DN_fb, β_fb, _, _, _, hKNfb, hfb_fam⟩ :=
    family_filtered_and_central_bounds_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos C.hH hJsp_nn hKout_nn hwPin.1.continuous hwPin.2.1 hwPin.2.2
  have hspec := ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved PF
  obtain ⟨βlap, _, hlap⟩ := ThermoBlowup.Dyn.VIIB.uc8_laplace_of PF hspec
  obtain ⟨βaug, _, haug⟩ := ThermoBlowup.Dyn.VIIA.fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨βFa, _, hFa_ell_all⟩ := ThermoBlowup.Dyn.VIIA.refColAt_ouRep_and_ell_eq_one hwPin
  obtain ⟨Ω₁, βloc, hΩ₁, _, hloc⟩ : ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc PF :=
    canonPF_frozenallv4_eig_loc hL1 hL2c hwPin hβ₁ hpin
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := max 10 (C.Kout + 2)) (le_max_left _ _)
  -- Threshold so `cutPoint C.Kout P ∈ (0, 2]`, `5 ^ C.Jsp ≤ P ^ C.H`, `innerC0 + C.M log P < P`,
  -- `|S.eig .weak| < a/64` and `|S.eig .amp| < a/64` (we ensure `a ≥ 300` so `4 < a/64`, and `2 a⁴/((1-ν)P) < a/128`)
  obtain ⟨β_Plg, hβ_Plg⟩ := eventually_mul_refA_le_refP hν1 hν2
    (C_big := max (max (C.M + 2 * C.Kout + |innerC0| + 10) (5 ^ C.Jsp)) (2 / Ω₁ + 100))
    (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  obtain ⟨_, _, _, β5, _, _, hβ5_ge, hfive5⟩ : ThermoBlowup.Dyn.VIIB.Need.frozenallv4_five PF :=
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


theorem artificialv4_fullkernel_VIIB_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ThermoBlowup.Dyn.VIIB.Need.artificialv4_fullkernel Φ.PF C :=
  flip_artificialv4_fullkernel_VIIB Φ.base Φ.σ Φ.hσ (base_artificialv4_fullkernel_VIIB Φ hν C)

/-! ### Section 4: `allpairv4_burning_kernel_final` (`DynV4.Need.allpairv4_burning_kernel`) -/

set_option maxHeartbeats 1600000 in
private theorem base_allpairv4_burning_kernel {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ThermoBlowup.Dyn.V.Need.allpairv4_burning_kernel Φ.base C := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  have hL1 : 1 < ν⁻¹ := Φ.hL1
  have hL2c : ν⁻¹ < 1 + canonEpsStar := Φ.hL2
  have hL2u : ν⁻¹ < 1 + unifEpsStar canonColdFamily := lt_unif_of_kernelEpsStar hν
  have hwPin : IsPinWeight wPin := Φ.hwPin
  let β₁ := Φ.β₁
  have hβ₁ : canonBetaMin ν ≤ β₁ := Φ.hβ₁
  have hpin := Φ.hpin
  let PF := Φ.base
  obtain ⟨hν1, hν2, b_a, c_a, _, C_mom_a, D_N_a, β_act, hc_a, hcb_a, _, _, hCm_a, hact_fam⟩ :=
    artificialv4_fullkernel_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      (M := C.M) (H := C.H) (J := C.Jsp) (Kg := C.Kout) (c₁ := 1) (c₂ := 1)
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨b_o, hb_o, _, hord_c⟩ :=
    ordinarykernelv4_theorem_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      (M := C.M) (c₁ := 1) (c₂ := 1) C.hM_pos one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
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


theorem allpairv4_burning_kernel_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ThermoBlowup.Dyn.V.Need.allpairv4_burning_kernel Φ.PF C :=
  flip_allpairv4_burning_kernel Φ.base Φ.σ Φ.hσ (base_allpairv4_burning_kernel Φ hν C)

/-! ### Section 5: `artificialv4_opnorm_kernel_final` (`DynVIIA5.Need.artificialv4_opnorm_kernel`) -/

set_option maxHeartbeats 2000000 in
private theorem base_artificialv4_opnorm_kernel {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel Φ.base C := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  have hL1 : 1 < ν⁻¹ := Φ.hL1
  have hL2c : ν⁻¹ < 1 + canonEpsStar := Φ.hL2
  have hL2u : ν⁻¹ < 1 + unifEpsStar canonColdFamily := lt_unif_of_kernelEpsStar hν
  have hwPin : IsPinWeight wPin := Φ.hwPin
  let β₁ := Φ.β₁
  have hβ₁ : canonBetaMin ν ≤ β₁ := Φ.hβ₁
  have hpin := Φ.hpin
  obtain ⟨N_Fa, β_Fa, _, hFa_bd⟩ := canon_norm_Fa_le_sqrtP
  let PF := Φ.base
  obtain ⟨hν1, hν2, _, c_a, _, C_mom_a, D_N_a, β_act, hc_a, _, _, _, hCm_a, hact_fam⟩ :=
    artificialv4_fullkernel_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      (M := C.M) (H := C.H) (J := C.Jsp) (Kg := C.Kout) (c₁ := 1) (c₂ := 1)
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨c_m, KN_m, DN_m, C_mom_m, β_amb, hc_m, hKNm1, hCm_m, hamb_fam⟩ :=
    ambientkernelv4_theorem_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      (M := C.M) (H := C.H) (J := C.Jsp) (Kg := C.Kout) (c₁ := 1) (c₂ := 1)
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_br, _, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let σ : ℝ := min c_a c_m
  have hσ_pos : 0 < σ := lt_min hc_a hc_m
  have hσ_le_ca : σ ≤ c_a := min_le_left _ _
  have hσ_le_cm : σ ≤ c_m := min_le_right _ _
  let C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  let NqFam : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      ((PosPoly.oneAddPow (C_mol * C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m).add
        ((PosPoly.oneAddPow (C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).mul N_Fa))
  let β₀ : ℝ := max (max β₁ β_br) (max (max β_act β_amb) β_Fa)
  refine ⟨σ, β₀, NqFam, hσ_pos, le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβ0 => ?_⟩
  have hβbr' : β_br ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβ0)
  have hβact' : β_act ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβamb' : β_amb ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβFa' : β_Fa ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβ0)
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨_, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
    hRart_eq, hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr β hβ hβbr'
  obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam β hβact'
  obtain ⟨hKprep_ifc, _, _, hK_mom_a⟩ := hϖ_a P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_m⟩ := hamb_fam β hβamb'
  obtain ⟨_, hUprep_ifc, _, _, _, _, _, hWprep_ifc, _, _, _, hK_mom_m⟩ := hϖ_m P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  have hW_norm := (WprepFull_eq_and_norm_le hUprep_ifc hKprep_ifc hWprep_ifc).2
  have hFa_le : ‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa.eval a * √P := hFa_bd β hβFa' ν hν
  let kY : ℝ → ℝ := fun τ => 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖
  let kX : ℝ → ℝ := fun τ => C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖
  refine ⟨kY, kX, fun τ => ⟨by positivity, by positivity⟩, ?_, ?_⟩
  · -- Weighted `q`-moments for `kY` (`≤ Nq / (P a^q)`) and `kX` (`≤ Nq / (√P a^q)`)
    intro q
    have hK_a_int := (hK_mom_a q).1
    have hK_a_le := (hK_mom_a q).2.1
    have hU_m_int := (hK_mom_m q).2.1
    have hU_m_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.1
    have hW_m_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
    obtain ⟨hK_σ_int, hK_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_ca q (fun _ => norm_nonneg _) hK_a_int
    obtain ⟨hU_σ_int, hU_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hU_m_int
    obtain ⟨hW_σ_int, _⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hW_m_int
    have hkY_rew : (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) =
        fun τ : ℝ => (4 * C_mol) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
          ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := by
      funext τ; dsimp only [kY]; ring
    have hkX_rew : (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) =
        fun τ : ℝ => C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
          ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := by
      funext τ; dsimp only [kX]; ring
    have hkY_int : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) volume := by
      rw [hkY_rew]; exact hK_σ_int.const_mul (4 * C_mol)
    have hkX_int : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) volume := by
      rw [hkX_rew]; exact hW_σ_int.const_mul C_mol
    have hNq_eval : (NqFam q).eval a =
        4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a +
        (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
          C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a) := by
      dsimp only [NqFam]
      rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul,
        PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
    have hNFa_nn : 0 ≤ N_Fa.eval a := N_Fa.eval_nonneg ha0.le
    have hCma_pos : 0 < C_mom_a q := hCm_a q
    have hCmm_pos : 0 < C_mom_m q := hCm_m q
    have hkY_bd : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) ≤ (NqFam q).eval a / (P * a ^ q) := by
      rw [hkY_rew, integral_const_mul, hNq_eval]
      have h1 : 4 * C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) ≤
          4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q) := by
        calc 4 * C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)
            ≤ 4 * C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_a * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) :=
              mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
          _ ≤ 4 * C_mol * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
              mul_le_mul_of_nonneg_left hK_a_le (by positivity)
          _ = 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q) := by rw [add_comm a 1]; ring
      exact h1.trans (div_le_div_of_nonneg_right (by
        have hpos2 : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
            C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
        linarith only [hpos2]) (by positivity))
    have hkX_bd : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) ≤ (NqFam q).eval a / (√P * a ^ q) := by
      -- Sharp pointwise bound: `kX τ ≤ C_mol * ‖UprepFull τ‖ + (C_mol * N_Fa(a) * √P) * ‖KprepFull τ‖`!
      have hdom_int : Integrable (fun τ : ℝ =>
          C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
          (C_mol * (N_Fa.eval a * √P)) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) volume :=
        (hU_σ_int.const_mul C_mol).add (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P)))
      have hpt_le : ∀ τ : ℝ,
          |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ ≤
            C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
            (C_mol * (N_Fa.eval a * √P)) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := fun τ => by
        dsimp only [kX]
        have h1 : ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖ ≤
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖ +
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖ * (N_Fa.eval a * √P) :=
          (hW_norm τ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFa_le (norm_nonneg _)))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |τ| ^ q * Real.exp (σ * a * |τ|) * C_mol by positivity)
        exact (by ring : |τ| ^ q * Real.exp (σ * a * |τ|) *
            (C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) =
            |τ| ^ q * Real.exp (σ * a * |τ|) * C_mol *
            ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖).trans_le
          (h2.trans_eq (by ring))
      have hint_le : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) ≤
          C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
          (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) := by
        calc (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ)
            ≤ ∫ τ : ℝ, (C_mol * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
              (C_mol * (N_Fa.eval a * √P)) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) :=
              integral_mono hkX_int hdom_int hpt_le
          _ = _ := by
              rw [integral_add (hU_σ_int.const_mul C_mol)
                (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P))),
                integral_const_mul, integral_const_mul]
      have hterm1 : C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) ≤
          C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q) := by
        calc C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖)
            ≤ C_mol * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_m * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) :=
              mul_le_mul_of_nonneg_left hU_σ_le hCmol_pos.le
          _ ≤ C_mol * (C_mom_m q * (KN_m * (a + 1) ^ DN_m) / (√P * a ^ q)) :=
              mul_le_mul_of_nonneg_left hU_m_le hCmol_pos.le
          _ = C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q) := by rw [add_comm a 1]; ring
      have hterm2 : (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
            ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) ≤
          C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q) := by
        have hsqP : √P * √P = P := Real.mul_self_sqrt hP0.le
        have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
        calc (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)
            ≤ (C_mol * (N_Fa.eval a * √P)) * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_a * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) :=
              mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
          _ ≤ (C_mol * (N_Fa.eval a * √P)) * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
              mul_le_mul_of_nonneg_left hK_a_le (by positivity)
          _ = C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q) := by
              rw [add_comm a 1]
              have hrat : √P / P = 1 / √P := by
                rw [div_eq_div_iff hP0.ne' hsqP0.ne', one_mul, hsqP]
              calc (C_mol * (N_Fa.eval a * √P)) * (C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q))
                  = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / a ^ q) * (√P / P) := by ring
                _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / a ^ q) * (1 / √P) := by rw [hrat]
                _ = C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q) := by ring
      rw [hNq_eval]
      have hsum_le := (hint_le.trans (add_le_add hterm1 hterm2))
      rw [← add_div] at hsum_le
      exact hsum_le.trans (div_le_div_of_nonneg_right (by
        have hpos1 : 0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by positivity
        linarith only [hpos1]) (by positivity))
    exact ⟨hkY_int, hkX_int, hkY_bd, hkX_bd⟩
  · -- Operator norm bounds for all measurable prepared inputs with `IsPrepFinite`
    intro τ g gu gv _ _ hfin hgu_ae hgv_ae
    exact splitKernel_prep_opnorm_bounds C S hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
      hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
      hKprep_ifc hWprep_ifc τ g gu gv hfin hgu_ae hgv_ae


theorem artificialv4_opnorm_kernel_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel Φ.PF C :=
  flip_artificialv4_opnorm_kernel Φ.base Φ.σ Φ.hσ (base_artificialv4_opnorm_kernel Φ hν C)

end ThermoBlowup.Dyn.Final.K
