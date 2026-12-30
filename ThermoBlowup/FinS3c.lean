/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 3c): Static Bounds of `Need.centralspacev4_Fa_rows` (N5)

Provides:
1. Literal split definitions `centralspacev4_Fa_rows_static` and `centralspacev4_Fa_rows_cont` of
   `Dyn.VIIA.Need.centralspacev4_Fa_rows`, plus the assembly lemma `centralspacev4_Fa_rows_of_parts`.
2. Full proof of `centralspacev4_Fa_rows_static_final` for `Φ.PF` in the exact cut-admissibility
   order (`ROUND12_OVERVIEW.md` §3: `∀ H ≥ 0, ∃ K₀, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin → ...`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynVIIA5
import ThermoBlowup.CentralPairs
import ThermoBlowup.CentralCore
import ThermoBlowup.PreparedFamily
import ThermoBlowup.FinS1c

open Real Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol ThermoBlowup.FastCol ThermoBlowup.FrameCol

/-! ### 1. Literal split definitions and assembly for `Dyn.VIIA.Need.centralspacev4_Fa_rows` (N5) -/

/-- Literal Track S static conjunct of `Dyn.VIIA.Need.centralspacev4_Fa_rows PF C`
(`DynVIIA5.lean:2312-2323`). -/
def centralspacev4_Fa_rows_static {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes,
        ‖S.psi i (refColAt ν β a)‖ ≤ N.eval a * μ * P ∧
        |S.pinCoeff i| ≤ N.eval a / P ∧
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => S.phiU i x / √P) (fun x => S.phiV i x / √P) ≤ N.eval a

/-- Literal Track M continuity conjunct of `Dyn.VIIA.Need.centralspacev4_Fa_rows PF C`
(`DynVIIA5.lean:2324-2330`). -/
def centralspacev4_Fa_rows_cont {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ i ∈ centralModes,
      ContinuousOn (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i (refFaU ν β') (refFaV ν β') else 0) (Ici β₀) ∧
      ∀ βs ≥ β₀,
        let as := refA ν βs
        ContinuousOn (fun β' => if h : βmin ≤ β' then
          ((R10.toLpOU as (fun x => ((PF.five β' h).phiU i x : ℂ)),
            R10.toLpOU as (fun x => ((PF.five β' h).phiV i x : ℂ))) : H2Space as) else 0) (Ici β₀)

/-- Assembly lemma: Track S static bounds + Track M continuity = full
`Dyn.VIIA.Need.centralspacev4_Fa_rows PF C`. -/
theorem centralspacev4_Fa_rows_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (hS : centralspacev4_Fa_rows_static PF C)
    (hM : centralspacev4_Fa_rows_cont PF) :
    Dyn.VIIA.Need.centralspacev4_Fa_rows PF C := by
  obtain ⟨N, β₁, hβ₁, h1⟩ := hS
  obtain ⟨β₂, _, h2⟩ := hM
  refine ⟨N, max β₁ β₂, hβ₁.trans (le_max_left _ _),
    fun β hβ hβ0 => h1 β hβ ((le_max_left _ _).trans hβ0),
    fun i hi => ⟨(h2 i hi).1.mono (Ici_subset_Ici.mpr (le_max_right _ _)),
      fun βs hβs => ((h2 i hi).2 βs ((le_max_right _ _).trans hβs)).mono
        (Ici_subset_Ici.mpr (le_max_right _ _))⟩⟩

/-! ### 2. Gaussian `X²` norm of `(S.phiU i, S.phiV i)` vs `‖(S.phi i : H2Space a)‖` -/

private lemma x2Norm_phiUV_le_two_norm {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    √(∫ x in Ioi (0 : ℝ), (S.phiU i x ^ 2 + S.phiV i x ^ 2) * gw a x) ≤
      2 * ‖(S.phi i : H2Space a)‖ := by
  have hfd1 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).1⟩
  have hfd2 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).2⟩
  have hsingle : ∀ (w : HSpace a) (hw : w ∈ formDomain D.ha),
      IntegrableOn (fun x => (ouRep D.ha w |x|).re ^ 2 * gw a x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), (ouRep D.ha w |x|).re ^ 2 * gw a x) ≤ ‖w‖ ^ 2 := by
    intro w hw
    have hw_sq : IntegrableOn (fun x => ouW a x * ‖ouRep D.ha w x‖ ^ 2) (Ioi 0) := by
      have hm := (Lp.memLp w).ae_eq (ouRep_spec D.ha hw).2.1
      exact integrableOn_ouW_mul D.ha ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    have hmeas : AEStronglyMeasurable (fun x => (ouRep D.ha w |x|).re ^ 2 * gw a x)
        (volume.restrict (Ioi 0)) := by
      have hc : ContinuousOn (fun x => (ouRep D.ha w x).re ^ 2 * gw a x) (Ioi 0) :=
        ((Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hw).1).pow 2).mono Ioi_subset_Ici_self |>.mul
          (continuous_gw a).continuousOn
      refine (hc.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [abs_of_pos hx]
    have hdom : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
        ‖(ouRep D.ha w |x|).re ^ 2 * gw a x‖ ≤ ouW a x * ‖ouRep D.ha w x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [abs_of_pos hx, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le),
        ouW_eq_gw, mul_comm (gw a x)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _))
        (gw_pos a x).le
    have hint : IntegrableOn (fun x => (ouRep D.ha w |x|).re ^ 2 * gw a x) (Ioi 0) :=
      hw_sq.mono' hmeas hdom
    have hle : (∫ x in Ioi (0 : ℝ), (ouRep D.ha w |x|).re ^ 2 * gw a x) ≤
        ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep D.ha w x‖ ^ 2 := by
      refine integral_mono_ae hint hw_sq ?_
      filter_upwards [hdom] with x hx
      exact (le_abs_self _).trans hx
    have hrep := rep_norm_sq D.ha hw
    rw [integral_ouMeasure_real] at hrep
    exact ⟨hint, hle.trans hrep.symm.le⟩
  obtain ⟨hi1, hle1⟩ := hsingle (S.phi i : H2Space a).1 hfd1
  obtain ⟨hi2, hle2⟩ := hsingle (S.phi i : H2Space a).2 hfd2
  have hadd : (∫ x in Ioi (0 : ℝ), (S.phiU i x ^ 2 + S.phiV i x ^ 2) * gw a x) =
      (∫ x in Ioi (0 : ℝ), (ouRep D.ha (S.phi i : H2Space a).1 |x|).re ^ 2 * gw a x) +
      (∫ x in Ioi (0 : ℝ), (ouRep D.ha (S.phi i : H2Space a).2 |x|).re ^ 2 * gw a x) := by
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    unfold FiveModeData.phiU FiveModeData.phiV; ring
  rw [hadd]
  have h1 : ‖(S.phi i : H2Space a).1‖ ^ 2 ≤ ‖(S.phi i : H2Space a)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
  have h2 : ‖(S.phi i : H2Space a).2‖ ^ 2 ≤ ‖(S.phi i : H2Space a)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
  have htot : (∫ x in Ioi (0 : ℝ), (ouRep D.ha (S.phi i : H2Space a).1 |x|).re ^ 2 * gw a x) +
      (∫ x in Ioi (0 : ℝ), (ouRep D.ha (S.phi i : H2Space a).2 |x|).re ^ 2 * gw a x) ≤
      (2 * ‖(S.phi i : H2Space a)‖) ^ 2 := by
    nlinarith only [hle1, hle2, h1, h2, sq_nonneg ‖(S.phi i : H2Space a)‖]
  exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity))

/-! ### 3. Main theorem: `centralspacev4_Fa_rows_static_final` (N5) -/

set_option maxHeartbeats 1200000 in
/-- **Static bounds of `Need.centralspacev4_Fa_rows Φ.PF C` (N5)** in exact cut order
(`ROUND12_OVERVIEW.md` §3: `∀ H ≥ 0, ∃ K₀, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin → ...`). -/
theorem centralspacev4_Fa_rows_static_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∀ H : ℝ, 0 ≤ H → ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin →
      centralspacev4_Fa_rows_static Φ.PF C := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  intro H hH
  obtain ⟨K₀, hK₀_lo, hcc_K⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central
      Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 hH
  refine ⟨K₀, fun C hCH hKin => ?_⟩
  obtain ⟨_, _, C_cc, n_cc, _, _, hC_cc1, β_cc, hcc⟩ := hcc_K C.Kin hKin
  obtain ⟨C_cr, n_cr, hC_cr1, β_cr, hcr⟩ :=
    CentralCol.central_rows_family hν1 hν2 Φ.isNamed.named.central
  obtain ⟨_, N_raw, _, hN_raw1, β_raw, hraw⟩ :=
    CentralCol.central_raw_family hν1 hν2 Φ.isNamed.named.central (H₁ := 1) (K₁ := 101) le_rfl le_rfl
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ x : ℝ, x = max (C_cr + 1) (2 * N_raw + 6 * C_cc + 1) := ⟨_, rfl⟩
  obtain ⟨D_tot, hD_tot_def⟩ : ∃ k : ℕ, k = max n_cr (max 35 n_cc) := ⟨_, rfl⟩
  have hC_tot_pos : 0 < C_tot := by
    rw [hC_tot_def]
    exact lt_of_lt_of_le (by linarith only [hC_cr1]) (le_max_left _ _)
  let N : PosPoly := (PosPoly.const C_tot hC_tot_pos).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow D_tot)
  let β₀ : ℝ := max (max Φ.β₁ β_cc) (max (max β_cr β_raw) β_cf)
  refine ⟨N, β₀, (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβ0 => ?_⟩
  have hβ_cc : β_cc ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_cr : β_cr ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_raw : β_raw ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_cf : β_cf ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ0
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hCF := hcf β hβ_cf ν hνI
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hA1 : 1 ≤ a + 1 := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hμ0 : 0 < μ := hCF.hmu
  have hsqrtP1 : 1 ≤ √P := by rw [Real.one_le_sqrt]; exact hP1
  have hsqrtP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hNeval : N.eval a = C_tot * (a + 1) ^ D_tot := by
    simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  have hpow_le : ∀ {k : ℕ}, k ≤ D_tot → a ^ k ≤ (a + 1) ^ D_tot := fun {k} hk =>
    (pow_le_pow_left₀ ha0.le (by linarith only [ha1]) k).trans (pow_le_pow_right₀ hA1 hk)
  have hA_pow_cr : a ^ n_cr ≤ (a + 1) ^ D_tot := hpow_le (by rw [hD_tot_def]; exact le_max_left _ _)
  have hA_pow_raw : a ^ 35 ≤ (a + 1) ^ D_tot :=
    hpow_le (by rw [hD_tot_def]; exact (le_max_left _ _).trans (le_max_right _ _))
  have hA_pow_cc : a ^ n_cc ≤ (a + 1) ^ D_tot :=
    hpow_le (by rw [hD_tot_def]; exact (le_max_right _ _).trans (le_max_right _ _))
  -- Central pair for `CentralCol.central_rows_family`
  have hS0_amp : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
    Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
  have hCP : CentralPair D (Φ.lam .weak β) (Φ.lam .amp β) (S.phi .weak) (S.phi .amp)
      (S.psi .weak) (S.psi .amp) := {
    eigS := by rw [← Φ.isNamed.eig_eq β hβ .weak]; exact S.hphi_eig .weak
    eigA := by rw [← Φ.isNamed.eig_eq β hβ .amp]; exact S.hphi_eig .amp
    normS := S.hnorm_weak
    normA := hS0_amp
    rowS := fun u => by rw [← Φ.isNamed.eig_eq β hβ .weak]; exact Modes.psi_linOp S .weak u
    rowA := fun u => by rw [← Φ.isNamed.eig_eq β hβ .amp]; exact Modes.psi_linOp S .amp u
    SS := by simpa using S.hbiorth .weak .weak
    AA := by simpa using S.hbiorth .amp .amp }
  obtain ⟨_, _, _, _, hFaS, hFaA⟩ := (hcr β hβ_cr D).2.2 _ _ _ _ hCP
  obtain ⟨xc_cc, _, xh_cc, _, _, hcc_D⟩ := hcc β hβ_cc
  have hraw_D := (hraw β hβ_raw D).2
  have hcut_pos : 0 ≤ cutPoint C.Kin P := by
    have hKin0 : 0 ≤ C.Kin := by linarith only [hK₀_lo, hKin, hH]
    have hlogP0 : 1 ≤ Real.log P := by
      have : Real.exp 1 ≤ P := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hP8
      exact (Real.le_log_iff_exp_le hP0).mpr this
    have hc0 : innerC0 ≤ 5 / 4 := by linarith only [innerC0_bounds.2]
    unfold cutPoint
    have hnum : -P ≤ C.Kin * Real.log P - innerC0 := by nlinarith only [hKin0, hlogP0, hc0, hP8]
    have : -1 ≤ (C.Kin * Real.log P - innerC0) / P := by rw [le_div_iff₀ hP0]; linarith only [hnum]
    linarith only [this]
  dsimp only
  intro i hi
  -- Extract `CentralBounds` and `‖(S.phi i : H2Space a)‖ ≤ N_raw * a^35` for mode `i ∈ centralModes`
  have hor_i : (S.eig i = Φ.lam .weak β ∧ ‖(S.phi i : H2Space a)‖ = 1) ∨
      (S.eig i = Φ.lam .amp β ∧ ouRep D.ha (S.phi i : H2Space a).1 0 = 1) := by
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩
    · exact Or.inr ⟨Φ.isNamed.eig_eq β hβ .amp, hS0_amp⟩
  have hCB : CentralBounds H C.Kin (C_cc * a ^ n_cc) a P ν μ (S.eig i) xc_cc xh_cc
      (R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a))
      (ouRep D.ha (S.phi i : H2Space a).1) (ouRepD D.ha (S.phi i : H2Space a).1)
      (ouRep D.ha (S.phi i : H2Space a).2)
      (fun x => ouRep D.ha (S.phi i : H2Space a).1 x -
        R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaU ν β x : ℂ))
      (fun x => ouRepD D.ha (S.phi i : H2Space a).1 x -
        R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaU1 ν β x : ℂ))
      (fun x => ouRep D.ha (S.phi i : H2Space a).2 x -
        R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaV ν β x : ℂ))
      (fun x => ouRepD D.ha (S.phi i : H2Space a).2 x -
        R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaV1 ν β x : ℂ)) :=
    (hcc_D D (S.eig i) (S.phi i) (S.hphi_eig i) hor_i _ rfl).2.2.2
  have hphi_norm : ‖(S.phi i : H2Space a)‖ ≤ N_raw * a ^ 35 :=
    (hraw_D (S.eig i) (S.phi i) (S.hphi_eig i) hor_i).1
  -- Bound 1: `‖S.psi i (refColAt ν β a)‖ ≤ N.eval a * μ * P`
  have h1 : ‖S.psi i (refColAt ν β a)‖ ≤ N.eval a * μ * P := by
    have hcr_i : ‖S.psi i (refColAt ν β a)‖ ≤ C_cr * a ^ n_cr * (μ * P) := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hFaS
      · exact hFaA
    have hCcr_le : C_cr * a ^ n_cr ≤ N.eval a := by
      rw [hNeval]
      have hC1 : C_cr ≤ C_tot := by
        rw [hC_tot_def]; exact le_trans (by linarith) (le_max_left _ _)
      exact mul_le_mul hC1 hA_pow_cr (pow_nonneg ha0.le _) hC_tot_pos.le
    calc ‖S.psi i (refColAt ν β a)‖ ≤ C_cr * a ^ n_cr * (μ * P) := hcr_i
      _ ≤ N.eval a * (μ * P) := mul_le_mul_of_nonneg_right hCcr_le (by positivity)
      _ = N.eval a * μ * P := by ring
  -- Bound 2: `|S.pinCoeff i| ≤ N.eval a / P`
  have h2 : |S.pinCoeff i| ≤ N.eval a / P := by
    rw [← norm_pinX_eq_abs_pinCoeff S i]
    have hCcc_le : C_cc * a ^ n_cc ≤ N.eval a := by
      rw [hNeval]
      have hC1 : C_cc ≤ C_tot := by
        rw [hC_tot_def]
        have : 0 ≤ N_raw := by linarith only [hN_raw1]
        exact le_trans (by linarith only [this, hC_cc1]) (le_max_right _ _)
      exact mul_le_mul hC1 hA_pow_cc (pow_nonneg ha0.le _) hC_tot_pos.le
    exact hCB.hc.trans (div_le_div_of_nonneg_right hCcc_le hP0.le)
  -- Bound 3: `prepFnNorm a P C.H C.Jsp C.Kin (S.phiU i / √P) (S.phiV i / √P) ≤ N.eval a`
  have h3 : prepFnNorm a P C.H C.Jsp C.Kin (fun x => S.phiU i x / √P) (fun x => S.phiV i x / √P) ≤
      N.eval a := by
    have hX : √(∫ x in Ioi (0 : ℝ), ((S.phiU i x / √P) ^ 2 + (S.phiV i x / √P) ^ 2) * gw a x) ≤
        2 * (N_raw * a ^ 35) / √P := by
      rw [sqrt_integral_div_sq hsqrtP0]
      refine div_le_div_of_nonneg_right ?_ hsqrtP0.le
      exact (x2Norm_phiUV_le_two_norm S i).trans (mul_le_mul_of_nonneg_left hphi_norm zero_le_two)
    have hS_bd : ∀ x ∈ Icc (0 : ℝ) 3, |S.phiU i x / √P| + |S.phiV i x / √P| ≤ 4 * (C_cc * a ^ n_cc) := by
      intro x hx
      obtain ⟨hu, hv⟩ := hCB.val x hx.1
      have h1x : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2]) (by norm_num)
          _ = √4 := (Real.sqrt_eq_rpow 4).symm
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hpu : |S.phiU i x| ≤ 2 * (C_cc * a ^ n_cc) := by
        have hre : |S.phiU i x| ≤ ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ := by
          unfold FiveModeData.phiU; rw [abs_of_nonneg hx.1]; exact Complex.abs_re_le_norm _
        exact hre.trans (hu.trans (by
          calc C_cc * a ^ n_cc * (1 + x) ^ (1 / 2 : ℝ) ≤ C_cc * a ^ n_cc * 2 :=
                mul_le_mul_of_nonneg_left h1x (by positivity)
            _ = 2 * (C_cc * a ^ n_cc) := by ring))
      have hpv : |S.phiV i x| ≤ 2 * (C_cc * a ^ n_cc) := by
        have hre : |S.phiV i x| ≤ ‖ouRep D.ha (S.phi i : H2Space a).2 x‖ := by
          unfold FiveModeData.phiV; rw [abs_of_nonneg hx.1]; exact Complex.abs_re_le_norm _
        exact hre.trans (hv.trans (by
          calc C_cc * a ^ n_cc * (1 + x) ^ (1 / 2 : ℝ) ≤ C_cc * a ^ n_cc * 2 :=
                mul_le_mul_of_nonneg_left h1x (by positivity)
            _ = 2 * (C_cc * a ^ n_cc) := by ring))
      rw [abs_div, abs_div, abs_of_pos hsqrtP0]
      have hdu : |S.phiU i x| / √P ≤ 2 * (C_cc * a ^ n_cc) :=
        (div_le_self (abs_nonneg _) hsqrtP1).trans hpu
      have hdv : |S.phiV i x| / √P ≤ 2 * (C_cc * a ^ n_cc) :=
        (div_le_self (abs_nonneg _) hsqrtP1).trans hpv
      linarith only [hdu, hdv]
    have hT_bd : ∀ x ≥ 1 + (C.Kin * Real.log P - innerC0) / P,
        (1 + x) ^ (-C.Jsp) * |S.phiU i x / √P| ≤ C_cc * a ^ n_cc * P ^ (-H) := by
      intro x hx
      have hx_cut : cutPoint C.Kin P ≤ x := hx
      have hx0 : 0 ≤ x := hcut_pos.trans hx_cut
      have hhot := (hCB.hotu x hx_cut).1
      have hre : |S.phiU i x| ≤ ‖ouRep D.ha (S.phi i : H2Space a).1 x‖ := by
        unfold FiveModeData.phiU; rw [abs_of_nonneg hx0]; exact Complex.abs_re_le_norm _
      have hpow_x : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 2 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0])
          (by linarith only [C.hJsp])
      have hpow_P : P ^ (-(H + 2)) ≤ P ^ (-H) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      rw [abs_div, abs_of_pos hsqrtP0]
      have hdiv : |S.phiU i x| / √P ≤ |S.phiU i x| := div_le_self (abs_nonneg _) hsqrtP1
      calc (1 + x) ^ (-C.Jsp) * (|S.phiU i x| / √P)
          ≤ (1 + x) ^ (-C.Jsp) * (C_cc * a ^ n_cc * P ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hdiv.trans (hre.trans hhot))
              (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = C_cc * a ^ n_cc * P ^ (-(H + 2)) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ C_cc * a ^ n_cc * P ^ (-(H + 2)) * 1 :=
            mul_le_mul_of_nonneg_left hpow_x (by positivity)
        _ = C_cc * a ^ n_cc * P ^ (-(H + 2)) := mul_one _
        _ ≤ C_cc * a ^ n_cc * P ^ (-H) :=
            mul_le_mul_of_nonneg_left hpow_P (by positivity)
    have hprep := prepNorm_le (H := C.H) (J := C.Jsp) (Kc := C.Kin) hP0.le hX hS_bd
      (fun x hx => by rw [← hCH] at hT_bd; exact hT_bd x hx)
    have hPcancel : P ^ C.H * (C_cc * a ^ n_cc * P ^ (-C.H)) = C_cc * a ^ n_cc := by
      have : P ^ C.H * P ^ (-C.H) = 1 := by
        rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
      calc P ^ C.H * (C_cc * a ^ n_cc * P ^ (-C.H))
          = C_cc * a ^ n_cc * (P ^ C.H * P ^ (-C.H)) := by ring
        _ = C_cc * a ^ n_cc := by rw [this, mul_one]
    have hsqrt_cancel : √P * (2 * (N_raw * a ^ 35) / √P) = 2 * (N_raw * a ^ 35) := by
      field_simp [hsqrtP0.ne']
    rw [hsqrt_cancel, hPcancel] at hprep
    refine hprep.trans ?_
    rw [hNeval]
    have hA_pow_tot : 2 * N_raw * a ^ 35 + 5 * C_cc * a ^ n_cc ≤
        (2 * N_raw + 6 * C_cc + 1) * (a + 1) ^ D_tot := by
      have hraw_le : 2 * N_raw * a ^ 35 ≤ 2 * N_raw * (a + 1) ^ D_tot :=
        mul_le_mul_of_nonneg_left hA_pow_raw (by linarith only [hN_raw1])
      have hcc_le : 5 * C_cc * a ^ n_cc ≤ 6 * C_cc * (a + 1) ^ D_tot := by
        have : C_cc * a ^ n_cc ≤ C_cc * (a + 1) ^ D_tot :=
          mul_le_mul_of_nonneg_left hA_pow_cc (by linarith only [hC_cc1])
        have hnn : 0 ≤ C_cc * (a + 1) ^ D_tot := by positivity
        linarith only [this, hnn]
      have h1_le : 0 ≤ (a + 1) ^ D_tot := by positivity
      linarith only [hraw_le, hcc_le, h1_le]
    have hCmax : 2 * N_raw + 6 * C_cc + 1 ≤ C_tot := by
      rw [hC_tot_def]; exact le_max_right _ _
    calc 2 * (N_raw * a ^ 35) + 4 * (C_cc * a ^ n_cc) + C_cc * a ^ n_cc
        = 2 * N_raw * a ^ 35 + 5 * C_cc * a ^ n_cc := by ring
      _ ≤ (2 * N_raw + 6 * C_cc + 1) * (a + 1) ^ D_tot := hA_pow_tot
      _ ≤ C_tot * (a + 1) ^ D_tot := mul_le_mul_of_nonneg_right hCmax (by positivity)
  exact ⟨h1, h2, h3⟩

end ThermoBlowup.Dyn.Final.S
