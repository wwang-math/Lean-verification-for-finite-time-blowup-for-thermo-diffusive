/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 1): Shared Profile, Smoothness, Monotonicity & S7 Operator/`Nice` Bridge

Provides the shared foundational infrastructure for Track F (F1 `rc9:negl` and F2 `rc9:admissible`):
1. Hot flattening (`flatEll_isHotFlattening`), monotonicity of `refA` and `refP` (`refA_refP_mono_final`),
   frame eigenvalue / `frameVarpi` / `profF ≥ 0` / smoothness of `refFa` and `S.chi`
   (`eig_frame2_ge_final`, `frameVarpi_frame1_le_final`, `profF_nonneg_final`,
   `refFa_contDiff_top`, `chi_contDiff_top_final`).
2. Base annulus & `y_h` bounds (`base_annulus_and_yh_bounds_final`):
   `C.Xc + 1 ≤ y₀.Xi ρ C.R`, `refP ν β₀ ≤ y₀.B ρ ≤ refP ν β₀ ^ 2`,
   `|y₀.yh ν x| ≤ 66 * refP ν β₀ * (1 + x)`, and the `[Ξ₀, 2 Ξ₀]` envelope.
3. S7 Exact Operator / `AgmonScalar.Nice` Bridge (`PolyC3Even`, `cenOp_toX2_real`,
   `nice_of_hasDerivAt_poly`, `artOp_res_pointwise_S7`, `profile_and_modes_polyC3_final`):
   identifies `(λ_* - 𝒜_β) ρ` pointwise everywhere on `ℝ` via `AgmonScalar.Nice.ouRep_eq`,
   yielding `MemLp`, `hdom`, `Measurable resU/V`, and `res =ᵐ ouRep` for both `u₀` and `Q u₀`.
4. Elementary `x2Norm` triangle/scaling/tail bounds and combined `IsPrepFinite` + `prepFnNorm` helper.
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.FinStmt1
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinS1a
import ThermoBlowup.FinS1b0
import ThermoBlowup.FinS5a
import ThermoBlowup.ExactEvolution
import ThermoBlowup.ExactFrozen
import ThermoBlowup.ExactProjected
import ThermoBlowup.AgmonScalar5
import ThermoBlowup.HotFlatTheorem
import ThermoBlowup.F0FixedSpace
import ThermoBlowup.HotProfileFamily

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes
open ThermoBlowup.Exact

/-! ### 1. Hot flattening, monotonicity, frame bounds, and `C^∞` smoothness -/

/-- `flatEll R` (`HotFlatTheorem.lean`) satisfies `Dyn.IsHotFlattening R`. -/
theorem flatEll_isHotFlattening {R : ℝ} (hR : 0 < R) : IsHotFlattening R (flatEll R) := by
  obtain ⟨_, C, _, _, hcd, _, hle, hge, hder, _⟩ :=
    hot_flat_theorem (ρ := 2) (R := R) (Fs := 0) (Cd := 0) (Cw := 0) le_rfl hR le_rfl le_rfl
  exact ⟨hcd, fun X hX => hle X hX.2, fun X hX => hge X hX,
    fun X _ => ⟨(hder X).1, (hder X).2.1⟩, C, fun X _ => (hder X).2.2⟩

/-- Monotonicity of `refA ν` and `refP ν` for large `β₀ ≤ β`. -/
theorem refA_refP_mono_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βmono : ℝ, Φ.β₁ ≤ βmono ∧
      ∀ β₀ β : ℝ, βmono ≤ β₀ → β₀ ≤ β → refA ν β₀ ≤ refA ν β ∧ refP ν β₀ ≤ refP ν β := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β₁, hA_c1, _, _, hA_pos, _, _⟩ := Reg.scalars_C1 hνI
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set βmono : ℝ := max Φ.β₁ (max (β₁ + 1) β_cf)
  refine ⟨βmono, le_max_left _ _, fun β₀ β hβ₀ hβ => ?_⟩
  have hsub : Ici βmono ⊆ Ioi β₁ := fun t ht => by
    show β₁ < t
    have h1 : β₁ + 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    linarith only [h1]
  have hA_mono : MonotoneOn (refA ν) (Ici βmono) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici βmono) (hA_c1.continuousOn.mono hsub) ?_ ?_
    · exact (hA_c1.differentiableOn one_ne_zero).mono (interior_subset.trans hsub)
    · intro x hx
      exact (hA_pos x (hsub (interior_subset hx))).le
  have ha_le : refA ν β₀ ≤ refA ν β := hA_mono hβ₀ (hβ₀.trans hβ) hβ
  have hβcf₀ : β_cf ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀
  have ha50 : (50000 : ℝ) ≤ refA ν β₀ := (hcf β₀ hβcf₀ ν hνI).ha
  have ha1 : 1 ≤ refA ν β₀ := by linarith only [ha50]
  exact ⟨ha_le, Dyn.V.Pstar_mono_Ici ha1 ha_le⟩

/-- Lower bound `a + μ ≤ S.eig .frame2` for `Φ : FinalData ν wPin`. -/
theorem eig_frame2_ge_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        refA ν β + refMu ν β ≤ (Φ.PF.five β hβ).eig .frame2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨_, _, _, _, β5, _, _, _, _, _, _, _, _, ht2, _⟩ :=
    PF.canonPF'_frozenall_five Φ.hL1 Φ.hL2 Φ.hwPin
  obtain ⟨β_e2, he2⟩ := Filter.eventually_atTop.mp
    (ht2.eventually (Metric.ball_mem_nhds (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max Φ.β₁ β5) (max (max β_e2 β_hp) β_cf),
    (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβs => ?_⟩
  have hβ_e2 : β_e2 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hβs)
  have hβ_hp : β_hp ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hβs)
  have hβ_cf : β_cf ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβs)
  have ha50 : (50000 : ℝ) ≤ refA ν β := (hcf β hβ_cf ν hνI).ha
  have ha0 : 0 < refA ν β := by linarith only [ha50]
  have hμa : refMu ν β / refA ν β ≤ 1 / 4 := (hhp β hβ_hp ν hνI).1
  have hμ : refMu ν β ≤ refA ν β / 4 := by
    have := (div_le_iff₀ ha0).mp hμa; linarith only [this]
  have hball := he2 β hβ_e2
  rw [Real.dist_eq, abs_lt] at hball
  have hlam : 3 / 2 * refA ν β ≤ (Φ.PF.five β hβ).eig .frame2 := by
    have heq : (Φ.PF.five β hβ).eig .frame2 = Canon.lam2 canonK canonK' ν β := Φ.eig_eq β hβ .frame2
    rw [heq]
    have h1 : (3 / 2 : ℝ) < Canon.lam2 canonK canonK' ν β / refA ν β := by linarith only [hball.1]
    have h2 := (lt_div_iff₀ ha0).mp h1
    linarith only [h2]
  linarith only [hμ, hlam, ha0]

/-- `frameVarpi ν β (S.eig .frame1) Np ≤ P ^ (omega0 ρ / 2)` for `Φ : FinalData ν wPin`. -/
theorem frameVarpi_frame1_le_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (Np : PosPoly) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        frameVarpi ν β ((Φ.PF.five β hβ).eig .frame1) Np ≤ refP ν β ^ (omega0 ρ / 2) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hε : 0 < ν * (omega0 ρ / 4) := by positivity
  obtain ⟨_, _, _, _, β5, _, _, _, _, _, _, _, ht1, _, _⟩ :=
    PF.canonPF'_frozenall_five Φ.hL1 Φ.hL2 Φ.hwPin
  obtain ⟨β_lam, hβ_lam⟩ := Filter.eventually_atTop.mp
    (ht1.eventually (Metric.ball_mem_nhds 1 (by positivity : (0 : ℝ) < ν * (omega0 ρ / 16))))
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨A_mu, hA_mu⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (16 * Real.exp 7 / (ν * (omega0 ρ / 16))) (1 / 2) 3 (by norm_num))
  obtain ⟨A_Np, hA_Np⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (∑ k ∈ Finset.range (Np.deg + 1), Np.coeff k) (1 / 2) Np.deg (by norm_num))
  obtain ⟨β_A, hβ_A⟩ := PF.refA_eventually_ge hν1 hν2.le (max (max A_mu A_Np) 100)
  set β_log : ℝ := Real.exp (2 / (ν * (omega0 ρ / 16)))
  set βstar : ℝ := max (max Φ.β₁ β5) (max (max β_lam β_cf) (max β_A (max β_log 4)))
  refine ⟨βstar, (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβs => ?_⟩
  have hβ_lam' : β_lam ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβs
  have hβ_cf' : β_cf ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβs
  have hβ_A' : β_A ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs
  have hβ_log' : β_log ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβs
  have hβ4 : 4 ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβs
  have hCF := hcf β hβ_cf' ν ⟨hν1, hν2.le⟩
  set a := refA ν β
  set P := refP ν β
  have ha_ge : max (max A_mu A_Np) 100 ≤ a := hβ_A β hβ_A'
  have ha1 : 1 ≤ a := by linarith only [(le_max_right _ _).trans ha_ge]
  have ha0 : 0 < a := by linarith only [ha1]
  have hPβ : β ≤ P := hCF.hPβ
  have hP1 : 1 < P := by linarith only [hβ4, hPβ]
  have hP0 : 0 < P := by linarith only [hP1]
  have hexp_le : Real.exp (1 / 2 * a) ≤ P := by
    rw [show (1 / 2 : ℝ) * a = a / 2 by ring]; exact hCF.hexpP
  have hNp_le_P : Np.eval a ≤ P := by
    have h1 := DynCold.posPoly_eval_le Np ha1
    have h2 : a ^ Np.deg ≤ (a + 1) ^ Np.deg := pow_le_pow_left₀ ha0.le (by linarith only) Np.deg
    have h3 := hA_Np a ((le_max_right _ _).trans ((le_max_left _ _).trans ha_ge))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (DynCold.posPoly_sum_nonneg Np))).trans (h3.trans hexp_le)
  have hmu_div : refMu ν β / a ≤ ν * (omega0 ρ / 16) := by
    have hβr : β ^ (1 - 1 / ν) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ4]) ?_
      have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le
      linarith only [this]
    have hmuP : refMu ν β * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := hCF.hmuP
    have hmu_le : refMu ν β * P ≤ 16 * Real.exp 7 * a ^ 3 :=
      hmuP.trans (by
        have h := mul_le_mul_of_nonneg_left hβr (by positivity : (0 : ℝ) ≤ 16 * Real.exp 7 * a ^ 3)
        simpa only [mul_one] using h)
    have hAmu := hA_mu a ((le_max_left _ _).trans ((le_max_left _ _).trans ha_ge))
    have h3 : 16 * Real.exp 7 / (ν * (omega0 ρ / 16)) * a ^ 3 ≤ P :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only) 3) (by positivity)).trans
        (hAmu.trans hexp_le)
    have h4 : 16 * Real.exp 7 * a ^ 3 ≤ (ν * (omega0 ρ / 16)) * P := by
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ν * (omega0 ρ / 16))
      rwa [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at h5
    have hmu_small : refMu ν β ≤ ν * (omega0 ρ / 16) := by nlinarith only [hmu_le, h4, hP0]
    exact (div_le_self hCF.hmu.le ha1).trans hmu_small
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have h2_logP : 2 / Real.log P ≤ ν * (omega0 ρ / 16) := by
    have hl := Real.log_le_log (Real.exp_pos _) (hβ_log'.trans hPβ)
    rw [Real.log_exp] at hl
    rw [div_le_iff₀ hlogP_pos]
    have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ ν * (omega0 ρ / 16))
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  have heig : (Φ.PF.five β hβ).eig .frame1 = Canon.lam1 canonK canonK' ν β := by
    rw [Φ.eig_eq β hβ .frame1]; rfl
  have hball := hβ_lam β hβ_lam'
  rw [Real.dist_eq, abs_lt] at hball
  have hfd_le : frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) ≤ ν * (omega0 ρ / 4) := by
    unfold frameDelta
    rw [heig]
    have hsub : 1 - (Canon.lam1 canonK canonK' ν β - refMu ν β) / a =
        (1 - Canon.lam1 canonK canonK' ν β / a) + refMu ν β / a := by
      field_simp [ha0.ne']; ring
    rw [hsub]
    have hmax : max 0 ((1 - Canon.lam1 canonK canonK' ν β / a) + refMu ν β / a) ≤
        ν * (omega0 ρ / 16) + ν * (omega0 ρ / 16) :=
      max_le (by positivity) (by linarith only [hball.1, hmu_div])
    linarith only [hmax, h2_logP, hε]
  have hfd_nn : 0 ≤ frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) := by
    unfold frameDelta
    exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) hlogP_pos.le)
  have hexp_bound : ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) ≤ omega0 ρ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hfd_le (inv_nonneg.mpr hν0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at h1
  have hNp_pos : 0 < Np.eval a := Np.eval_pos ha0.le
  unfold frameVarpi
  have hbase : Np.eval a * P ≤ P ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]; exact mul_le_mul_of_nonneg_right hNp_le_P hP0.le
  calc (Np.eval a * P) ^ (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1))
      ≤ (P ^ (2 : ℝ)) ^ (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1)) :=
        Real.rpow_le_rpow (mul_pos hNp_pos hP0).le hbase (mul_nonneg (inv_nonneg.mpr hν0.le) hfd_nn)
    _ = P ^ (2 * (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1))) := by
        rw [← Real.rpow_mul hP0.le]
    _ ≤ P ^ (omega0 ρ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith only [hexp_bound])

/-- Positivity `0 < profF ν β x` (hence `0 ≤ profF ν β x`) for all `x ≥ 0` and large `β`. -/
theorem profF_nonneg_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β : ℝ, βstar ≤ β → ∀ x ≥ 0, 0 ≤ profF ν β x := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β₀, hF0⟩ := F0_pointwise_bounds canonColdFamily
  refine ⟨max Φ.β₁ β₀, le_max_left _ _, fun β hβ x hx => ?_⟩
  have h1 := ((hF0 β ((le_max_right _ _).trans hβ) ν hνI).2 x hx).1
  unfold profF
  rw [abs_of_nonneg hx]
  exact h1.le

/-- Global `C^∞` smoothness of `refFaU ν β` and `refFaV ν β` on `ℝ` for large `β`. -/
theorem refFa_contDiff_top :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) := by
  obtain ⟨β₁, hβ₁, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  refine ⟨β₁, hβ₁, fun ν hν β hβ => ?_⟩
  obtain ⟨hode, hF_sm, hW_sm⟩ := hsm ν hν β hβ
  have hF'_eq : profF' ν β = deriv (profF ν β) := funext fun x => (hode x).1.deriv.symm
  have hW'_eq : profW' ν β = deriv (profW ν β) := funext fun x => (hode x).2.2.1.deriv.symm
  have hF'_sm : ContDiff ℝ ∞ (profF' ν β) := by
    rw [hF'_eq]; exact (contDiff_infty_iff_deriv.mp hF_sm).2
  have hW'_sm : ContDiff ℝ ∞ (profW' ν β) := by
    rw [hW'_eq]; exact (contDiff_infty_iff_deriv.mp hW_sm).2
  exact ⟨(contDiff_id.mul hF'_sm).neg, ((contDiff_id.mul hW'_sm).neg).sub contDiff_const⟩

/-- Global `C^∞` smoothness of all five pinned columns `(S.chiU i, S.chiV i)` for `Φ : FinalData ν wPin`. -/
theorem chi_contDiff_top_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        ∀ i : ModeIdx, ContDiff ℝ ∞ ((Φ.PF.five β hβ).chiU i) ∧
          ContDiff ℝ ∞ ((Φ.PF.five β hβ).chiV i) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β_phi, hβ_phi_min, hphi⟩ := phi_contDiff_top_final Φ
  obtain ⟨β_fa, _, hfa⟩ := refFa_contDiff_top
  refine ⟨max β_phi β_fa, hβ_phi_min.trans (le_max_left _ _), fun β hβ hβs i => ?_⟩
  obtain ⟨hu, hv⟩ := hphi β hβ ((le_max_left _ _).trans hβs) i
  obtain ⟨hfu, hfv⟩ := hfa ν hνI β ((le_max_right _ _).trans hβs)
  exact ⟨hu.sub (contDiff_const.mul hfu), hv.sub (contDiff_const.mul hfv)⟩

/-! ### 2. Base annulus `[Ξ₀, 2 Ξ₀]`, `B₀` scale, and `y_h` bounds -/

/-- For large `β₀`, every `K₀ ∈ [C.Kminus, C.Kplus]`, and every `|h₀| ≤ 1`,
`y₀ := ⟨β₀, K₀, h₀, 0, 0⟩` satisfies:
- `C.Xc + 1 ≤ y₀.Xi ρ C.R` (hence `y₀.Xi ρ C.R > 6`),
- `refP ν β₀ ≤ y₀.B ρ` and `y₀.B ρ ≤ refP ν β₀ ^ 2`,
- `∀ x ≥ 0, |y₀.yh ν x| ≤ 66 * refP ν β₀ * (1 + x)`,
- `∀ x ∈ [Ξ₀, 2Ξ₀], |profF ν β₀ x| + |ρ * y₀.B ρ + y₀.yh ν x| ≤ (ρ + 70) * (y₀.B ρ + 1) * (1 + x)`. -/
theorem base_annulus_and_yh_bounds_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) (C : CutsData) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β₀ : ℝ, βstar ≤ β₀ →
        ∀ K₀ ∈ Icc C.Kminus C.Kplus, ∀ h₀ : ℝ, |h₀| ≤ 1 →
          let y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
          C.Xc + 1 ≤ y₀.Xi ρ C.R ∧
          refP ν β₀ ≤ y₀.B ρ ∧
          y₀.B ρ ≤ refP ν β₀ ^ 2 ∧
          (∀ x ≥ 0, |y₀.yh ν x| ≤ 66 * refP ν β₀ * (1 + x)) ∧
          (∀ x ∈ Icc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
            |profF ν β₀ x| + |(ρ : ℝ) * y₀.B ρ + y₀.yh ν x| ≤
              ((ρ : ℝ) + 70) * (y₀.B ρ + 1) * (1 + x)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp2 : pExp ρ ≤ 2 := by
    have hL : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    linarith only [hp, hL]
  have hR0 : 0 < C.R := C.hR_pos
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le hKm0 C.hKmp
  obtain ⟨β_yh, _, hyh⟩ := canon_profW_sub_calW_bound
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨β_f0, hf0⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_R, hR_rel⟩ := rel_facts canonColdFamily
  -- Since `pExp ρ > 1`, `β₀^(pExp ρ - 1) → ∞`, so `((ρ * Kplus)^pExp ρ) * (10 * log β₀ + M_const) ≤ β₀^(pExp ρ - 1)`
  have hδp : 0 < pExp ρ - 1 := by linarith only [hp1]
  set M_c : ℝ := ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (20 + 2 * |Real.log ((C.Xc + 1) / C.R)|) with hMc_def
  have hlim : Tendsto (fun t : ℝ => (6 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * Real.log t + M_c) /
      t ^ (pExp ρ - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t ^ (pExp ρ - 1)) atTop (𝓝 0) := by
      have hhalf : 0 < (pExp ρ - 1) / 2 := by positivity
      have hdom : Tendsto (fun t : ℝ => (2 / (pExp ρ - 1)) * t ^ (-((pExp ρ - 1) / 2))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hhalf).const_mul (2 / (pExp ρ - 1))
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact div_nonneg (Real.log_nonneg ht) (Real.rpow_nonneg (by linarith only [ht]) _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := by linarith only [ht]
        have htd_pos : 0 < t ^ (pExp ρ - 1) := Real.rpow_pos_of_pos ht0 _
        have hlog_eq : Real.log t = Real.log (t ^ (pExp ρ - 1)) / (pExp ρ - 1) := by
          rw [Real.log_rpow ht0]; field_simp [hδp.ne']
        have hlog_le : Real.log (t ^ (pExp ρ - 1)) ≤ 2 * √(t ^ (pExp ρ - 1)) := log_le_two_sqrt htd_pos
        have hsqrt_eq : √(t ^ (pExp ρ - 1)) = t ^ ((pExp ρ - 1) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; ring
        rw [hlog_eq, div_div, div_le_iff₀ (mul_pos hδp htd_pos)]
        have hpow_mul : t ^ (-((pExp ρ - 1) / 2)) * t ^ (pExp ρ - 1) = t ^ ((pExp ρ - 1) / 2) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc Real.log (t ^ (pExp ρ - 1))
            ≤ 2 * t ^ ((pExp ρ - 1) / 2) := by rwa [← hsqrt_eq]
          _ = 2 * (t ^ (-((pExp ρ - 1) / 2)) * t ^ (pExp ρ - 1)) := by rw [hpow_mul]
          _ = 2 / (pExp ρ - 1) * t ^ (-((pExp ρ - 1) / 2)) * ((pExp ρ - 1) * t ^ (pExp ρ - 1)) := by
              field_simp [hδp.ne']
    have h2 : Tendsto (fun t : ℝ => M_c / t ^ (pExp ρ - 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := M_c)).div_atTop (tendsto_rpow_atTop hδp)
    have h3 := (h1.const_mul (6 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ)).add h2
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' (Eventually.of_forall fun t => ?_)
    ring
  obtain ⟨β_big, hβ_big⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos))
  -- Also ensure `1 ≤ (ρ * Kminus)` or `((ρ * Kminus) ^ pExp ρ)⁻¹ * β₀^(pExp ρ) ≤ β₀^2`
  -- Since `β₀^p / (ρ K₀)^p ≤ β₀^2 / (ρ Kminus)^p`: wait, if `ρ Kminus < 1`, we still have
  -- `pExp ρ < 3/2` (from `Φ.two_thirds_lt`)! So `β₀^(2 - pExp ρ) ≥ (ρ * Kminus)^(-pExp ρ)` for large `β₀`!
  have hp_lt_2 : pExp ρ < 2 := by
    have h32 : ν⁻¹ < 3 / 2 := by
      have := Φ.two_thirds_lt
      have h1 := (inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num; exact this)
      exact h1
    linarith only [hp, h32]
  have h2mp : 0 < 2 - pExp ρ := by linarith only [hp_lt_2]
  obtain ⟨β_B2, hβ_B2⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop h2mp).eventually_ge_atTop (((ρ : ℝ) * C.Kminus) ^ (-pExp ρ)))
  set βstar : ℝ := max (max (max Φ.β₁ β_yh) (max β_cf β_hp))
    (max (max β_f0 (max β_Z β_R)) (max (max β_big β_B2) (max (2 * (ρ : ℝ) * C.Kplus) 100)))
  refine ⟨βstar, ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β₀ hβ₀ K₀ hK₀ h₀ hh₀ => ?_⟩
  have hβ_yh' : β_yh ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ₀
  have hβ_cf' : β_cf ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ₀
  have hβ_hp' : β_hp ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ₀
  have hβ_f0' : β_f0 ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ₀
  have hβ_Z' : β_Z ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hβ₀
  have hβ_R' : β_R ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hβ₀
  have hβ_big' : β_big ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ₀
  have hβ_B2' : β_B2 ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ₀
  have hβ_100 : 100 ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ₀
  have hβ0_pos : 0 < β₀ := by linarith only [hβ_100]
  have hβ0_gt1 : 1 < β₀ := by linarith only [hβ_100]
  have hCF := hcf β₀ hβ_cf' ν hνI
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  have ha50 : (50000 : ℝ) ≤ a₀ := hCF.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have ha0 : 0 < a₀ := by linarith only [ha50]
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le hKm0 hK₀.1
  have hρK0_pos : 0 < (ρ : ℝ) * K₀ := mul_pos hρ0 hK0_pos
  have hρK0_le : (ρ : ℝ) * K₀ ≤ (ρ : ℝ) * C.Kplus := mul_le_mul_of_nonneg_left hK₀.2 hρ0.le
  have hρK0_ge : (ρ : ℝ) * C.Kminus ≤ (ρ : ℝ) * K₀ := mul_le_mul_of_nonneg_left hK₀.1 hρ0.le
  let y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
  -- Lower bound on `y₀.B ρ = (β₀ / (ρ K₀))^p`
  have hB_ge : (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ y₀.B ρ := by
    show (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hβ0_pos.le hρK0_pos hρK0_le) (by linarith only [hp1])
  have hdiv_lt1 : (6 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * Real.log β₀ + M_c) / β₀ ^ (pExp ρ - 1) < 1 :=
    hβ_big β₀ hβ_big'
  have hβp_pos : 0 < β₀ ^ (pExp ρ - 1) := Real.rpow_pos_of_pos hβ0_pos _
  have hnum_le : 6 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * Real.log β₀ + M_c ≤ β₀ ^ (pExp ρ - 1) :=
    ((div_lt_one hβp_pos).mp hdiv_lt1).le
  have hKp_p_pos : 0 < ((ρ : ℝ) * C.Kplus) ^ pExp ρ := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  have hB_lower : 6 * β₀ * Real.log β₀ + (20 + 2 * |Real.log ((C.Xc + 1) / C.R)|) * β₀ ≤ y₀.B ρ := by
    have hmul := mul_le_mul_of_nonneg_left hnum_le hβ0_pos.le
    have h1 : β₀ * β₀ ^ (pExp ρ - 1) = β₀ ^ pExp ρ := by
      rw [← Real.rpow_one_add' hβ0_pos.le (by linarith only [hp1])]; congr 1; ring
    rw [h1] at hmul
    have hdiv := (le_div_iff₀ hKp_p_pos).mpr (by
      calc (6 * β₀ * Real.log β₀ + (20 + 2 * |Real.log ((C.Xc + 1) / C.R)|) * β₀) *
              ((ρ : ℝ) * C.Kplus) ^ pExp ρ
          = β₀ * (6 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * Real.log β₀ + M_c) := by rw [hMc_def]; ring
        _ ≤ β₀ ^ pExp ρ := hmul)
    rw [← Real.div_rpow hβ0_pos.le (mul_pos hρ0 hKp0).le] at hdiv
    exact hdiv.trans hB_ge
  -- 1. `P₀ ≤ y₀.B ρ`
  have hP_le_B : P₀ ≤ y₀.B ρ := by
    have h1 : P₀ ≤ 2 * β₀ * a₀ := hCF.hPβa
    have h2 : a₀ ≤ 3 * Real.log β₀ := hCF.halog
    have h3 : P₀ ≤ 6 * β₀ * Real.log β₀ := by nlinarith only [h1, h2, hβ0_pos]
    have h4 : 0 ≤ (20 + 2 * |Real.log ((C.Xc + 1) / C.R)|) * β₀ := by positivity
    linarith only [h3, h4, hB_lower]
  -- 2. `y₀.B ρ ≤ P₀ ^ 2`
  have hB_le_P2 : y₀.B ρ ≤ P₀ ^ 2 := by
    have h1 : y₀.B ρ ≤ (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ := by
      show (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ ≤ (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0_pos.le (mul_pos hρ0 hKm0) hρK0_ge) (by linarith only [hp1])
    have h2 : (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ ≤ β₀ ^ 2 := by
      rw [Real.div_rpow hβ0_pos.le (mul_pos hρ0 hKm0).le, div_eq_mul_inv,
        ← Real.rpow_neg (mul_pos hρ0 hKm0).le]
      have h3 : ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ) ≤ β₀ ^ (2 - pExp ρ) := hβ_B2 β₀ hβ_B2'
      calc β₀ ^ pExp ρ * ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ)
          ≤ β₀ ^ pExp ρ * β₀ ^ (2 - pExp ρ) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hβ0_pos _).le
        _ = β₀ ^ (pExp ρ + (2 - pExp ρ)) := (Real.rpow_add hβ0_pos _ _).symm
        _ = β₀ ^ (2 : ℝ) := by congr 1; ring
        _ = β₀ ^ 2 := Real.rpow_two β₀
    exact (h1.trans h2).trans (pow_le_pow_left₀ hβ0_pos.le hCF.hPβ 2)
  -- 3. `C.Xc + 1 ≤ y₀.Xi ρ C.R`
  have hXi_ge : C.Xc + 1 ≤ y₀.Xi ρ C.R := by
    have hlogβ_pos : 0 < Real.log β₀ := Real.log_pos hβ0_gt1
    have hloglog : Real.log (Real.log β₀) ≤ Real.log β₀ := by
      have := Real.log_le_sub_one_of_pos hlogβ_pos; linarith only [this]
    have hcalW : calW β₀ ≤ 4 * Real.log β₀ := by unfold calW; linarith only [hloglog]
    have hXc1_pos : 0 < C.Xc + 1 := by linarith only [C.hXc_pos]
    have hexp_le : y₀.lam ρ ≤ C.R / (C.Xc + 1) := by
      unfold ChartState.lam
      show Real.exp ((calW β₀ - y₀.B ρ) / 2 + h₀) ≤ C.R / (C.Xc + 1)
      have hle_exp : (calW β₀ - y₀.B ρ) / 2 + h₀ ≤ -Real.log ((C.Xc + 1) / C.R) := by
        have hh1 : h₀ ≤ 1 := (abs_le.mp hh₀).2
        have habs : Real.log ((C.Xc + 1) / C.R) ≤ |Real.log ((C.Xc + 1) / C.R)| := le_abs_self _
        have hβ1 : (1 : ℝ) ≤ β₀ := by linarith only [hβ_100]
        have hmul_abs : (20 + 2 * |Real.log ((C.Xc + 1) / C.R)|) * 1 ≤
            (20 + 2 * |Real.log ((C.Xc + 1) / C.R)|) * β₀ :=
          mul_le_mul_of_nonneg_left hβ1 (by positivity)
        have hlog_mul : 6 * 1 * Real.log β₀ ≤ 6 * β₀ * Real.log β₀ := by
          nlinarith only [hβ1, hlogβ_pos]
        linarith only [hcalW, hB_lower, hh1, habs, hmul_abs, hlog_mul, hlogβ_pos]
      calc Real.exp ((calW β₀ - y₀.B ρ) / 2 + h₀)
          ≤ Real.exp (-Real.log ((C.Xc + 1) / C.R)) := Real.exp_le_exp.mpr hle_exp
        _ = ((C.Xc + 1) / C.R)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hXc1_pos hR0)]
        _ = C.R / (C.Xc + 1) := inv_div _ _
    show C.Xc + 1 ≤ C.R / y₀.lam ρ
    have hlam0 : 0 < y₀.lam ρ := Real.exp_pos _
    rw [le_div_iff₀ hlam0]
    have h1 := mul_le_mul_of_nonneg_left hexp_le hXc1_pos.le
    rw [mul_div_cancel₀ _ hXc1_pos.ne'] at h1
    linarith only [h1]
  -- 4. `|y₀.yh ν x| ≤ 66 * P₀ * (1 + x)`
  have hyh_bd : ∀ x ≥ 0, |y₀.yh ν x| ≤ 66 * P₀ * (1 + x) := by
    intro x hx
    exact (hyh β₀ hβ_yh' ν hνI h₀ hh₀).2 x hx
  -- 5. Base annulus envelope on `[Ξ₀, 2Ξ₀]`
  refine ⟨hXi_ge, hP_le_B, hB_le_P2, hyh_bd, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith only [C.hXc_pos, hXi_ge, hx.1]
  have hB0 : 0 < y₀.B ρ := lt_of_lt_of_le hP0 hP_le_B
  -- Bound `|profF ν β₀ x| ≤ 1 + x` via `hot_profile_family` (since `Ξ₀ ≥ C.Xc + 1 > 6 > aR + 20 log P / P`)
  have hf_le : |profF ν β₀ x| ≤ 1 + x := by
    obtain ⟨hyZ, hyZ0⟩ := hZ β₀ hβ_Z' ν hνI
    obtain ⟨F_rel, _⟩ := hR_rel β₀ hβ_R' ν hνI _ hyZ hyZ0
    obtain ⟨hμa, hhot⟩ := hhp β₀ hβ_hp' ν hνI
    have hR_le : aR β₀ (mZero canonK canonK' β₀ ν) ≤ 2 := F_rel.hR2.le
    have hlog_le : 20 * 1 * Real.log P₀ / P₀ ≤ 1 := by
      have h1 : Real.log P₀ ≤ 2 * √P₀ := log_le_two_sqrt hP0
      have h2 : (10 : ℝ) ^ 4 ≤ √P₀ := by
        have hsq : ((10 : ℝ) ^ 4) ^ 2 ≤ P₀ := by linarith only [hP8]
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      rw [div_le_one hP0]
      nlinarith only [h1, h2, Real.mul_self_sqrt hP0.le]
    have hx_ge : aR β₀ (mZero canonK canonK' β₀ ν) + 20 * 1 * Real.log P₀ / P₀ ≤ x := by
      have h5 : 5 < C.Xc := C.five_lt_Xc
      linarith only [hR_le, hlog_le, h5, hXi_ge, hx.1]
    have hf_pos : 0 ≤ profF ν β₀ x := by
      have h1 := ((hf0 β₀ hβ_f0' ν hνI).2 x hx0).1
      unfold profF; rw [abs_of_nonneg hx0]; exact h1.le
    rw [abs_of_nonneg hf_pos]
    have hfp := (hhot x hx_ge).1
    have hpeq : profF ν β₀ x = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
      unfold profF; rw [abs_of_nonneg hx0]
    rw [hpeq]
    have hPinv : P₀ ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hP1
    have h1x : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β₀ ν).2.2.2.1
        (mZero canonK canonK' β₀ ν).2.2.1 / (mZero canonK canonK' β₀ ν).2.2.2.1) ≤ 1 + x := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x)
        (hμa.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
      rwa [Real.rpow_one] at h1
    calc asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x
        ≤ P₀ ^ (-(1 : ℝ)) * (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β₀ ν).2.2.2.1
            (mZero canonK canonK' β₀ ν).2.2.1 / (mZero canonK canonK' β₀ ν).2.2.2.1) := hfp
      _ ≤ 1 * (1 + x) := mul_le_mul hPinv h1x (by positivity) zero_le_one
      _ = 1 + x := one_mul _
  have htri : |(ρ : ℝ) * y₀.B ρ + y₀.yh ν x| ≤ (ρ : ℝ) * y₀.B ρ + 66 * P₀ * (1 + x) := by
    have hyx := hyh_bd x hx0
    calc |(ρ : ℝ) * y₀.B ρ + y₀.yh ν x|
        ≤ |(ρ : ℝ) * y₀.B ρ| + |y₀.yh ν x| := abs_add_le _ _
      _ = (ρ : ℝ) * y₀.B ρ + |y₀.yh ν x| := by rw [abs_of_pos (mul_pos hρ0 hB0)]
      _ ≤ (ρ : ℝ) * y₀.B ρ + 66 * P₀ * (1 + x) := by linarith only [hyx]
  have hρB_le : (ρ : ℝ) * y₀.B ρ ≤ (ρ : ℝ) * y₀.B ρ * (1 + x) :=
    le_mul_of_one_le_right (mul_nonneg hρ0.le hB0.le) (by linarith only [hx0])
  have hP_mul : 66 * P₀ * (1 + x) ≤ 66 * y₀.B ρ * (1 + x) := by
    have := mul_le_mul_of_nonneg_right hP_le_B (by linarith only [hx0] : 0 ≤ 1 + x)
    linarith only [this]
  nlinarith only [hf_le, htri, hρB_le, hP_mul, hx0, hB0, hρ0]

/-! ### 3. S7 Exact Operator / `AgmonScalar.Nice` Bridge -/

/-- A globally `C³` function `ℝ → ℝ` with homogeneous Neumann boundary condition `u'(0) = 0`
whose derivatives of orders `0, 1, 2, 3` have polynomial growth on `[0, ∞)`. -/
structure PolyC3Neumann (u : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 u
  neumann : deriv u 0 = 0
  poly0 : ∃ C k, ∀ x ≥ 0, |u x| ≤ C * (1 + x) ^ k
  poly1 : ∃ C k, ∀ x ≥ 0, |deriv u x| ≤ C * (1 + x) ^ k
  poly2 : ∃ C k, ∀ x ≥ 0, |deriv (deriv u) x| ≤ C * (1 + x) ^ k
  poly3 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (deriv u)) x| ≤ C * (1 + x) ^ k

lemma poly_add {f g : ℝ → ℝ}
    (hf : ∃ C k, ∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ k)
    (hg : ∃ C k, ∀ x ≥ 0, |g x| ≤ C * (1 + x) ^ k) :
    ∃ C k, ∀ x ≥ 0, |f x + g x| ≤ C * (1 + x) ^ k := by
  obtain ⟨Cf, kf, hCf⟩ := hf
  obtain ⟨Cg, kg, hCg⟩ := hg
  have hCf0 : 0 ≤ Cf := by
    have := (abs_nonneg (f 0)).trans (hCf 0 le_rfl); simpa using this
  have hCg0 : 0 ≤ Cg := by
    have := (abs_nonneg (g 0)).trans (hCg 0 le_rfl); simpa using this
  refine ⟨Cf + Cg, max kf kg, fun x hx => ?_⟩
  have h1 : 1 ≤ 1 + x := by linarith only [hx]
  have hf' : |f x| ≤ Cf * (1 + x) ^ max kf kg :=
    (hCf x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hCf0)
  have hg' : |g x| ≤ Cg * (1 + x) ^ max kf kg :=
    (hCg x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hCg0)
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Cf * (1 + x) ^ max kf kg + Cg * (1 + x) ^ max kf kg := add_le_add hf' hg'
    _ = (Cf + Cg) * (1 + x) ^ max kf kg := by ring

lemma poly_neg {f : ℝ → ℝ} (hf : ∃ C k, ∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ k) :
    ∃ C k, ∀ x ≥ 0, |-f x| ≤ C * (1 + x) ^ k := by
  obtain ⟨C, k, hC⟩ := hf; exact ⟨C, k, fun x hx => by rw [abs_neg]; exact hC x hx⟩

lemma poly_sub {f g : ℝ → ℝ}
    (hf : ∃ C k, ∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ k)
    (hg : ∃ C k, ∀ x ≥ 0, |g x| ≤ C * (1 + x) ^ k) :
    ∃ C k, ∀ x ≥ 0, |f x - g x| ≤ C * (1 + x) ^ k := by
  simpa only [sub_eq_add_neg] using poly_add hf (poly_neg hg)

lemma poly_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ∃ C k, ∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ k) :
    ∃ C k, ∀ x ≥ 0, |c * f x| ≤ C * (1 + x) ^ k := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨|c| * C, k, fun x hx => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg c)

lemma poly_mul {f g : ℝ → ℝ}
    (hf : ∃ C k, ∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ k)
    (hg : ∃ C k, ∀ x ≥ 0, |g x| ≤ C * (1 + x) ^ k) :
    ∃ C k, ∀ x ≥ 0, |f x * g x| ≤ C * (1 + x) ^ k := by
  obtain ⟨Cf, kf, hCf⟩ := hf
  obtain ⟨Cg, kg, hCg⟩ := hg
  refine ⟨Cf * Cg, kf + kg, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  have h1 := mul_le_mul (hCf x hx) (hCg x hx) (abs_nonneg _)
    (le_trans (abs_nonneg _) (hCf x hx))
  linarith only [h1]

lemma poly_id : ∃ C k, ∀ x ≥ (0 : ℝ), |x| ≤ C * (1 + x) ^ k :=
  ⟨1, 1, fun x hx => by rw [abs_of_nonneg hx, one_mul, pow_one]; linarith only [hx]⟩

lemma poly_const (c : ℝ) : ∃ C k, ∀ x ≥ (0 : ℝ), |c| ≤ C * (1 + x) ^ k :=
  ⟨|c|, 0, fun x _ => by simp⟩

lemma poly_of_bdd_tail {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) {X₀ C : ℝ} {k : ℕ}
    (_hX₀ : 0 ≤ X₀) (htail : ∀ x ≥ X₀, |f x| ≤ C * (1 + x) ^ k) :
    ∃ C' k', ∀ x ≥ 0, |f x| ≤ C' * (1 + x) ^ k' := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X₀)).exists_bound_of_continuousOn
    (hc.mono fun x hx => hx.1)
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg (f (max X₀ 0))).trans (htail (max X₀ 0) (le_max_left _ _))
    exact nonneg_of_mul_nonneg_left this (pow_pos (by linarith only [le_max_right X₀ 0]) k)
  refine ⟨max M 0 + C, k, fun x hx => ?_⟩
  have h1 : 1 ≤ (1 + x) ^ k := one_le_pow₀ (by linarith only [hx])
  rcases le_or_gt x X₀ with hle | hgt
  · have hm := hM x ⟨hx, hle⟩
    rw [Real.norm_eq_abs] at hm
    have h1' : max M 0 ≤ (max M 0 + C) * (1 + x) ^ k := by
      have : max M 0 ≤ max M 0 + C := by linarith only [hC0]
      exact this.trans (le_mul_of_one_le_right (by linarith only [le_max_right M 0, hC0]) h1)
    exact (hm.trans (le_max_left M 0)).trans h1'
  · have ht := htail x hgt.le
    have : C * (1 + x) ^ k ≤ (max M 0 + C) * (1 + x) ^ k :=
      mul_le_mul_of_nonneg_right (by linarith only [le_max_right M 0]) (by positivity)
    exact ht.trans this

lemma PolyC3Neumann.contDiff1 {u : ℝ → ℝ} (hu : PolyC3Neumann u) : ContDiff ℝ 1 (deriv u) := by
  have h3 : ContDiff ℝ ((2 : ℕ) + 1) u := by exact_mod_cast hu.contDiff
  have h2 := (contDiff_succ_iff_deriv.mp h3).2.2
  exact h2.of_le (by norm_num)

lemma PolyC3Neumann.contDiff2 {u : ℝ → ℝ} (hu : PolyC3Neumann u) : ContDiff ℝ 2 (deriv u) := by
  have h3 : ContDiff ℝ ((2 : ℕ) + 1) u := by exact_mod_cast hu.contDiff
  exact (contDiff_succ_iff_deriv.mp h3).2.2

lemma PolyC3Neumann.contDiff_deriv2 {u : ℝ → ℝ} (hu : PolyC3Neumann u) :
    ContDiff ℝ 1 (deriv (deriv u)) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (deriv u) := by exact_mod_cast hu.contDiff2
  exact (contDiff_succ_iff_deriv.mp h2).2.2

lemma PolyC3Neumann.add {u v : ℝ → ℝ} (hu : PolyC3Neumann u) (hv : PolyC3Neumann v) :
    PolyC3Neumann (fun x => u x + v x) := by
  have hd1 : deriv (fun x => u x + v x) = fun x => deriv u x + deriv v x := by
    funext x
    exact deriv_add (hu.contDiff.differentiable (by norm_num) x)
      (hv.contDiff.differentiable (by norm_num) x)
  have hd2 : deriv (deriv (fun x => u x + v x)) = fun x => deriv (deriv u) x + deriv (deriv v) x := by
    rw [hd1]; funext x
    exact deriv_add (hu.contDiff1.differentiable one_ne_zero x)
      (hv.contDiff1.differentiable one_ne_zero x)
  have hd3 : deriv (deriv (deriv (fun x => u x + v x))) =
      fun x => deriv (deriv (deriv u)) x + deriv (deriv (deriv v)) x := by
    rw [hd2]; funext x
    exact deriv_add (hu.contDiff_deriv2.differentiable one_ne_zero x)
      (hv.contDiff_deriv2.differentiable one_ne_zero x)
  refine ⟨hu.contDiff.add hv.contDiff, by rw [hd1]; simp [hu.neumann, hv.neumann],
    poly_add hu.poly0 hv.poly0, ?_, ?_, ?_⟩
  · rw [hd1]; exact poly_add hu.poly1 hv.poly1
  · rw [hd2]; exact poly_add hu.poly2 hv.poly2
  · rw [hd3]; exact poly_add hu.poly3 hv.poly3

lemma PolyC3Neumann.const_mul (c : ℝ) {u : ℝ → ℝ} (hu : PolyC3Neumann u) :
    PolyC3Neumann (fun x => c * u x) := by
  have hd1 : deriv (fun x => c * u x) = fun x => c * deriv u x := by
    funext x; exact deriv_const_mul c (hu.contDiff.differentiable (by norm_num) x)
  have hd2 : deriv (deriv (fun x => c * u x)) = fun x => c * deriv (deriv u) x := by
    rw [hd1]; funext x; exact deriv_const_mul c (hu.contDiff1.differentiable one_ne_zero x)
  have hd3 : deriv (deriv (deriv (fun x => c * u x))) = fun x => c * deriv (deriv (deriv u)) x := by
    rw [hd2]; funext x; exact deriv_const_mul c (hu.contDiff_deriv2.differentiable one_ne_zero x)
  refine ⟨contDiff_const.mul hu.contDiff, by rw [hd1]; simp [hu.neumann],
    poly_const_mul c hu.poly0, ?_, ?_, ?_⟩
  · rw [hd1]; exact poly_const_mul c hu.poly1
  · rw [hd2]; exact poly_const_mul c hu.poly2
  · rw [hd3]; exact poly_const_mul c hu.poly3

lemma PolyC3Neumann.sub {u v : ℝ → ℝ} (hu : PolyC3Neumann u) (hv : PolyC3Neumann v) :
    PolyC3Neumann (fun x => u x - v x) := by
  have h := hu.add (hv.const_mul (-1))
  convert h using 1; funext x; ring

/-- Any globally `C³` function with `deriv u 0 = 0` vanishing past some `X₀ ≥ 0` is `PolyC3Neumann`. -/
lemma polyC3Neumann_of_support {u : ℝ → ℝ} (hcd : ContDiff ℝ 3 u) (hneu : deriv u 0 = 0)
    {X₀ : ℝ} (hX₀ : 0 ≤ X₀) (hzero : ∀ x, X₀ < x → u x = 0) : PolyC3Neumann u := by
  have hcd1 : ContDiff ℝ 2 (deriv u) := by
    have h3 : ContDiff ℝ ((2 : ℕ) + 1) u := by exact_mod_cast hcd
    exact (contDiff_succ_iff_deriv.mp h3).2.2
  have hcd2 : ContDiff ℝ 1 (deriv (deriv u)) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) (deriv u) := by exact_mod_cast hcd1
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hz1 : ∀ x, X₀ < x → deriv u x = 0 := fun x hx => by
    have hev : u =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hx] with z hz using hzero z hz
    rw [hev.deriv_eq, deriv_const]
  have hz2 : ∀ x, X₀ < x → deriv (deriv u) x = 0 := fun x hx => by
    have hev : deriv u =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hx] with z hz using hz1 z hz
    rw [hev.deriv_eq, deriv_const]
  have hz3 : ∀ x, X₀ < x → deriv (deriv (deriv u)) x = 0 := fun x hx => by
    have hev : deriv (deriv u) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hx] with z hz using hz2 z hz
    rw [hev.deriv_eq, deriv_const]
  refine ⟨hcd, hneu, ?_, ?_, ?_, ?_⟩
  · exact poly_of_bdd_tail hcd.continuous.continuousOn (by linarith : 0 ≤ X₀ + 1)
      (C := 0) (k := 0) fun x hx => by rw [hzero x (by linarith), abs_zero]; simp
  · exact poly_of_bdd_tail hcd1.continuous.continuousOn (by linarith : 0 ≤ X₀ + 1)
      (C := 0) (k := 0) fun x hx => by rw [hz1 x (by linarith), abs_zero]; simp
  · exact poly_of_bdd_tail hcd2.continuous.continuousOn (by linarith : 0 ≤ X₀ + 1)
      (C := 0) (k := 0) fun x hx => by rw [hz2 x (by linarith), abs_zero]; simp
  · exact poly_of_bdd_tail (hcd2.continuous_deriv le_rfl).continuousOn (by linarith : 0 ≤ X₀ + 1)
      (C := 0) (k := 0) fun x hx => by rw [hz3 x (by linarith), abs_zero]; simp

/-- A globally `C³` function vanishing on `(-ε, ε)` has `deriv u 0 = 0`. -/
lemma deriv_zero_of_zero_near_zero {u : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ x, |x| < ε → u x = 0) : deriv u 0 = 0 := by
  have hev : u =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact h0 x hx
  rw [hev.deriv_eq, deriv_const]

/-- Product of a compactly supported `C³` weight and a `C³` function is `PolyC3Neumann`. -/
lemma PolyC3Neumann.mul_of_support_left {w u : ℝ → ℝ}
    (hw : ContDiff ℝ 3 w) {X₀ : ℝ} (hX₀ : 0 ≤ X₀) (hw0 : ∀ x, X₀ < x → w x = 0)
    (hneu : deriv (fun x => w x * u x) 0 = 0) (hu : ContDiff ℝ 3 u) :
    PolyC3Neumann (fun x => w x * u x) :=
  polyC3Neumann_of_support (hw.mul hu) hneu hX₀ fun x hx => by rw [hw0 x hx, zero_mul]

/-- Integrability against `ouMeasure a` from weighted `Ioi 0` integrability. -/
lemma integrable_ouMeasure_of_ouW {a : ℝ} {h : ℝ → ℝ}
    (hi : IntegrableOn (fun x => ouW a x * h x) (Ioi 0)) : Integrable h (ouMeasure a) := by
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]; ring

/-- Every continuous real function on `[0, ∞)` of polynomial growth lies in `L²(ouMeasure a)`. -/
lemma memLp_poly_of_contOn {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hpoly : ∃ C k, ∀ x ≥ 0, |g x| ≤ C * (1 + x) ^ k) :
    MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := by
  obtain ⟨C, k, hC⟩ := hpoly
  have hmeas : AEStronglyMeasurable (fun x => (g x : ℂ)) (ouMeasure a) := by
    have h1 : AEStronglyMeasurable (fun x => (g x : ℂ)) (volume.restrict (Ioi 0)) :=
      (Complex.continuous_ofReal.comp_continuousOn (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    exact h1.mono_ac (ouMeasure_ac' a)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint_poly : IntegrableOn (fun x : ℝ => ouW a x * (C ^ 2 * (1 + x) ^ (2 * k))) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => C ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw a x)) (Ioi 0) :=
      (integrableOn_poly_gw' (r := ((2 * k : ℕ) : ℝ)) (b := a) (by positivity) ha).const_mul (C ^ 2)
    refine h0.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
    rw [hgw, Real.rpow_natCast]; ring
  have hint_ou : Integrable (fun x : ℝ => C ^ 2 * (1 + x) ^ (2 * k)) (ouMeasure a) :=
    integrable_ouMeasure_of_ouW hint_poly
  refine hint_ou.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [PF.ae_pos_ouMeasure a] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  have h1 := hC x hx.le
  have h2 : |g x| ^ 2 ≤ (C * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_pow, ← pow_mul, mul_comm k 2] at h2
  exact h2

/-- A `C¹` real function on `[0, ∞)` whose value and derivative have polynomial growth satisfies
`AgmonScalar.Nice a` and has `ouRep ha (R10.toLpOU a g) x = (g x : ℂ)` for EVERY `x ≥ 0`. -/
lemma nice_and_ouRep_eq_of_poly {a : ℝ} (ha : 0 < a) {g g' : ℝ → ℝ}
    (hc0 : ContinuousOn g (Ici 0)) (hc1 : ContinuousOn g' (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hp0 : ∃ C k, ∀ x ≥ 0, |g x| ≤ C * (1 + x) ^ k)
    (hp1 : ∃ C k, ∀ x ≥ 0, |g' x| ≤ C * (1 + x) ^ k) :
    AgmonScalar.Nice a (fun x => (g x : ℂ)) (fun x => (g' x : ℂ)) ∧
    ∀ x ≥ 0, ouRep ha (R10.toLpOU a (fun x => (g x : ℂ))) x = (g x : ℂ) := by
  have hm0 := memLp_poly_of_contOn ha hc0 hp0
  have hm1 := memLp_poly_of_contOn ha hc1 hp1
  have hmX : MemLp (fun x : ℝ => (x : ℂ) * (g x : ℂ)) 2 (ouMeasure a) := by
    have h1 := memLp_poly_of_contOn ha (continuousOn_id.mul hc0) (poly_mul poly_id hp0)
    exact h1.ae_eq (Eventually.of_forall fun x => by simp [Complex.ofReal_mul])
  have hnice : AgmonScalar.Nice a (fun x => (g x : ℂ)) (fun x => (g' x : ℂ)) :=
    ⟨Complex.continuous_ofReal.comp_continuousOn hc0,
     Complex.continuous_ofReal.comp_continuousOn hc1,
     fun x hx => (hd x hx).ofReal_comp, hm0, hm1, hmX⟩
  refine ⟨hnice, fun x hx => ?_⟩
  rw [R10.toLpOU_eq_of_memLp hm0]
  exact hnice.ouRep_eq ha hx

/-- Every `PolyC3Neumann` function is a `ClassicalNeumann` function. -/
lemma PolyC3Neumann.classicalNeumann {u : ℝ → ℝ} (hu : PolyC3Neumann u) :
    ClassicalNeumann u (deriv u) (deriv (deriv u)) := by
  obtain ⟨C0, k0, h0⟩ := hu.poly0
  obtain ⟨C1, k1, h1⟩ := hu.poly1
  obtain ⟨C2, k2, h2⟩ := hu.poly2
  have hC0 : 0 ≤ C0 := by have := (abs_nonneg (u 0)).trans (h0 0 le_rfl); simpa using this
  have hC1 : 0 ≤ C1 := by have := (abs_nonneg (deriv u 0)).trans (h1 0 le_rfl); simpa using this
  have hC2 : 0 ≤ C2 := by have := (abs_nonneg (deriv (deriv u) 0)).trans (h2 0 le_rfl); simpa using this
  refine ⟨fun x _ => (hu.contDiff.differentiable (by norm_num) x).hasDerivAt,
    fun x _ => (hu.contDiff1.differentiable one_ne_zero x).hasDerivAt,
    hu.contDiff.continuous.continuousOn,
    hu.contDiff1.continuous.continuousOn,
    hu.contDiff_deriv2.continuous.continuousOn,
    hu.neumann,
    ⟨C0 + C1 + C2, max (max k0 k1) k2, fun x hx => ?_⟩⟩
  have h1x : 1 ≤ 1 + x := by linarith only [hx]
  have hp : 0 ≤ (1 + x) ^ max (max k0 k1) k2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc |u x| ≤ C0 * (1 + x) ^ k0 := h0 x hx.le
      _ ≤ C0 * (1 + x) ^ max (max k0 k1) k2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x ((le_max_left _ _).trans (le_max_left _ _))) hC0
      _ ≤ (C0 + C1 + C2) * (1 + x) ^ max (max k0 k1) k2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hC1, hC2]) hp
  · calc |deriv u x| ≤ C1 * (1 + x) ^ k1 := h1 x hx.le
      _ ≤ C1 * (1 + x) ^ max (max k0 k1) k2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x ((le_max_right _ _).trans (le_max_left _ _))) hC1
      _ ≤ (C0 + C1 + C2) * (1 + x) ^ max (max k0 k1) k2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hC0, hC2]) hp
  · calc |deriv (deriv u) x| ≤ C2 * (1 + x) ^ k2 := h2 x hx.le
      _ ≤ C2 * (1 + x) ^ max (max k0 k1) k2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (le_max_right _ _)) hC2
      _ ≤ (C0 + C1 + C2) * (1 + x) ^ max (max k0 k1) k2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hC0, hC1]) hp

/-- Exact real representation of `Exact.cenOp S (CentralCol.toX2 a u v)`. -/
lemma cenOp_toX2_real {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (u v : ℝ → ℝ) :
    Exact.cenOp S (CentralCol.toX2 a u v) =
      CentralCol.toX2 a
        (fun x => (S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak x +
          (S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp x)
        (fun x => (S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak x +
          (S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp x) := by
  have hphi_eq : ∀ i : ModeIdx, (S.phi i : H2Space a) = CentralCol.toX2 a (S.phiU i) (S.phiV i) := by
    intro i
    have hdom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
      R10.pairFormDomain.of_ouDomain (S.phi i).2
    refine Prod.ext ?_ ?_
    · have hae : (fun x => (S.phiU i x : ℂ)) =ᵐ[ouMeasure a] (S.phi i : H2Space a).1 := by
        filter_upwards [(ouRep_spec D.ha hdom.1).2.1, PF.ae_pos_ouMeasure a] with x hrep hxpos
        unfold FiveModeData.phiU
        rw [abs_of_pos hxpos, hrep]
        exact Complex.ext (by simp) (S.hphi_real i x hxpos.le).1.symm
      have hm : MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) :=
        (Lp.memLp (S.phi i : H2Space a).1).ae_eq hae.symm
      exact (Lp.ext ((R10.toLpOU_coeFn_of_memLp hm).trans hae)).symm
    · have hae : (fun x => (S.phiV i x : ℂ)) =ᵐ[ouMeasure a] (S.phi i : H2Space a).2 := by
        filter_upwards [(ouRep_spec D.ha hdom.2).2.1, PF.ae_pos_ouMeasure a] with x hrep hxpos
        unfold FiveModeData.phiV
        rw [abs_of_pos hxpos, hrep]
        exact Complex.ext (by simp) (S.hphi_real i x hxpos.le).2.symm
      have hm : MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) :=
        (Lp.memLp (S.phi i : H2Space a).2).ae_eq hae.symm
      exact (Lp.ext ((R10.toLpOU_coeFn_of_memLp hm).trans hae)).symm
  have hphi_memLp : ∀ i : ModeIdx,
      MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) := by
    intro i
    have hdom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
      R10.pairFormDomain.of_ouDomain (S.phi i).2
    constructor
    · have hae : (fun x => (S.phiU i x : ℂ)) =ᵐ[ouMeasure a] (S.phi i : H2Space a).1 := by
        filter_upwards [(ouRep_spec D.ha hdom.1).2.1, PF.ae_pos_ouMeasure a] with x hrep hxpos
        unfold FiveModeData.phiU; rw [abs_of_pos hxpos, hrep]
        exact Complex.ext (by simp) (S.hphi_real i x hxpos.le).1.symm
      exact (Lp.memLp (S.phi i : H2Space a).1).ae_eq hae.symm
    · have hae : (fun x => (S.phiV i x : ℂ)) =ᵐ[ouMeasure a] (S.phi i : H2Space a).2 := by
        filter_upwards [(ouRep_spec D.ha hdom.2).2.1, PF.ae_pos_ouMeasure a] with x hrep hxpos
        unfold FiveModeData.phiV; rw [abs_of_pos hxpos, hrep]
        exact Complex.ext (by simp) (S.hphi_real i x hxpos.le).2.symm
      exact (Lp.memLp (S.phi i : H2Space a).2).ae_eq hae.symm
  set cw : ℂ := ((S.psiFn .weak u v : ℝ) : ℂ)
  set ca : ℂ := ((S.psiFn .amp u v : ℝ) : ℂ)
  have hpw : S.psi .weak (CentralCol.toX2 a u v) = cw :=
    Dyn.VIIA.fiveMode_psi_ofReal_eq S .weak u v
  have hpa : S.psi .amp (CentralCol.toX2 a u v) = ca :=
    Dyn.VIIA.fiveMode_psi_ofReal_eq S .amp u v
  have hPeq : S.projCentral (CentralCol.toX2 a u v) =
      cw • (S.phi .weak : H2Space a) + ca • (S.phi .amp : H2Space a) := by
    show rieszP D.res 0 S.centralRad (CentralCol.toX2 a u v) = _
    rw [S.hcentral_split, add_apply, S.hpsi_riesz .weak, S.hpsi_riesz .amp, hpw, hpa]
  have hsub : (⟨S.projCentral (CentralCol.toX2 a u v), Exact.projCentral_mem S _⟩ :
        (ouDomain D.ha).prod (ouDomain D.ha)) =
      cw • S.phi .weak + ca • S.phi .amp := Subtype.ext hPeq
  have hlin : Exact.cenOp S (CentralCol.toX2 a u v) =
      (((S.eig .weak + a : ℝ) * S.psiFn .weak u v : ℝ) : ℂ) • (S.phi .weak : H2Space a) +
      (((S.eig .amp + a : ℝ) * S.psiFn .amp u v : ℝ) : ℂ) • (S.phi .amp : H2Space a) := by
    unfold Exact.cenOp
    rw [hsub, map_add, map_smul, map_smul, S.hphi_eig .weak, S.hphi_eig .amp, hPeq]
    rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
    have h1 : cw * (S.eig .weak : ℂ) + (a : ℂ) * cw =
        (((S.eig .weak + a : ℝ) * S.psiFn .weak u v : ℝ) : ℂ) := by
      simp only [cw]; push_cast; ring
    have h2 : ca * (S.eig .amp : ℂ) + (a : ℂ) * ca =
        (((S.eig .amp + a : ℝ) * S.psiFn .amp u v : ℝ) : ℂ) := by
      simp only [ca]; push_cast; ring
    calc (cw * (S.eig .weak : ℂ)) • (S.phi .weak : H2Space a) +
            (ca * (S.eig .amp : ℂ)) • (S.phi .amp : H2Space a) +
            (((a : ℂ) * cw) • (S.phi .weak : H2Space a) +
              ((a : ℂ) * ca) • (S.phi .amp : H2Space a))
        = (cw * (S.eig .weak : ℂ) + (a : ℂ) * cw) • (S.phi .weak : H2Space a) +
            (ca * (S.eig .amp : ℂ) + (a : ℂ) * ca) • (S.phi .amp : H2Space a) := by
          rw [add_smul, add_smul]; abel
      _ = _ := by rw [h1, h2]
  rw [hlin, hphi_eq .weak, hphi_eq .amp]
  set aw : ℝ := (S.eig .weak + a) * S.psiFn .weak u v
  set aa : ℝ := (S.eig .amp + a) * S.psiFn .amp u v
  have hmu : MemLp (fun x => ((aw * S.phiU .weak x + aa * S.phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (((hphi_memLp .weak).1.const_mul (aw : ℂ)).add ((hphi_memLp .amp).1.const_mul (aa : ℂ))).ae_eq
      (Eventually.of_forall fun x => by simp [Complex.ofReal_add, Complex.ofReal_mul])
  have hmv : MemLp (fun x => ((aw * S.phiV .weak x + aa * S.phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (((hphi_memLp .weak).2.const_mul (aw : ℂ)).add ((hphi_memLp .amp).2.const_mul (aa : ℂ))).ae_eq
      (Eventually.of_forall fun x => by simp [Complex.ofReal_add, Complex.ofReal_mul])
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, CentralCol.toX2]
    apply Lp.ext
    set fu1 : HSpace a := R10.toLpOU a (fun x => (S.phiU .weak x : ℂ))
    set fu2 : HSpace a := R10.toLpOU a (fun x => (S.phiU .amp x : ℂ))
    filter_upwards [Lp.coeFn_add ((aw : ℂ) • fu1) ((aa : ℂ) • fu2),
      Lp.coeFn_smul (aw : ℂ) fu1, Lp.coeFn_smul (aa : ℂ) fu2,
      R10.toLpOU_coeFn_of_memLp (hphi_memLp .weak).1,
      R10.toLpOU_coeFn_of_memLp (hphi_memLp .amp).1,
      R10.toLpOU_coeFn_of_memLp hmu] with x hadd hs1 hs2 h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2 ⊢
    rw [hadd, hs1, hs2, h1, h2, h3]; push_cast; ring
  · simp only [Prod.snd_add, Prod.smul_snd, CentralCol.toX2]
    apply Lp.ext
    set fv1 : HSpace a := R10.toLpOU a (fun x => (S.phiV .weak x : ℂ))
    set fv2 : HSpace a := R10.toLpOU a (fun x => (S.phiV .amp x : ℂ))
    filter_upwards [Lp.coeFn_add ((aw : ℂ) • fv1) ((aa : ℂ) • fv2),
      Lp.coeFn_smul (aw : ℂ) fv1, Lp.coeFn_smul (aa : ℂ) fv2,
      R10.toLpOU_coeFn_of_memLp (hphi_memLp .weak).2,
      R10.toLpOU_coeFn_of_memLp (hphi_memLp .amp).2,
      R10.toLpOU_coeFn_of_memLp hmv] with x hadd hs1 hs2 h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2 ⊢
    rw [hadd, hs1, hs2, h1, h2, h3]; push_cast; ring

/-- Pointwise differential + central residual `(λ_* - 𝒜_β) (u, v)` (fuel component). -/
noncomputable def artResPtU {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (lamStar : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  lamStar * u x - linOpPtU ν β u v x +
    (S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak x +
    (S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp x

/-- Pointwise differential + central residual `(λ_* - 𝒜_β) (u, v)` (temperature component). -/
noncomputable def artResPtV {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (lamStar : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  lamStar * v x - linOpPtV ν β u v x +
    (S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak x +
    (S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp x

/-- Profile & central-mode `C¹` polynomial growth hypothesis needed to apply `AgmonScalar.Nice`
to `artResPtU/V`. -/
structure ProfileModesC1Poly {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D) : Prop where
  hE_cd : ContDiff ℝ 1 (profEvalE ν β)
  hf_cd : ContDiff ℝ 1 (profF ν β)
  hE0 : ∃ C k, ∀ x ≥ 0, |profEvalE ν β x| ≤ C * (1 + x) ^ k
  hE1 : ∃ C k, ∀ x ≥ 0, |deriv (profEvalE ν β) x| ≤ C * (1 + x) ^ k
  hf0 : ∃ C k, ∀ x ≥ 0, |profF ν β x| ≤ C * (1 + x) ^ k
  hf1 : ∃ C k, ∀ x ≥ 0, |deriv (profF ν β) x| ≤ C * (1 + x) ^ k
  hphi_cd : ∀ i ∈ centralModes, ContDiff ℝ 1 (S.phiU i) ∧ ContDiff ℝ 1 (S.phiV i)
  hphi0 : ∀ i ∈ centralModes,
    (∃ C k, ∀ x ≥ 0, |S.phiU i x| ≤ C * (1 + x) ^ k) ∧
    (∃ C k, ∀ x ≥ 0, |S.phiV i x| ≤ C * (1 + x) ^ k)
  hphi1 : ∀ i ∈ centralModes,
    (∃ C k, ∀ x ≥ 0, |deriv (S.phiU i) x| ≤ C * (1 + x) ^ k) ∧
    (∃ C k, ∀ x ≥ 0, |deriv (S.phiV i) x| ≤ C * (1 + x) ^ k)

/-- **Master S7 Operator / `Nice` Bridge**: for any `PolyC3Even` pair `(u, v)` and any profile
satisfying `ProfileModesC1Poly S`, `(u, v)` lies in `L²(ouMeasure a)` and `ouDomain²`, and for
every `lamStar : ℝ`, the operator residual `res = (lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩` has:
- `resU x = artResPtU S lamStar u v |x|` and `resV x = artResPtV S lamStar u v |x|` for ALL `x : ℝ`,
- `Measurable resU`, `Measurable resV`,
- `(res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ))`,
- `(res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ))`. -/
theorem artOp_res_pointwise_S7 {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (hPM : ProfileModesC1Poly S) {u v : ℝ → ℝ} (hu : PolyC3Neumann u) (hv : PolyC3Neumann v) :
    let a := refA ν β
    let ρX : H2Space a := (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) ∧
    ∃ hdom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      ∀ lamStar : ℝ,
        let res := (lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩
        let resU := fun x => (ouRep D.ha res.1 |x|).re
        let resV := fun x => (ouRep D.ha res.2 |x|).re
        (∀ x : ℝ, resU x = artResPtU S lamStar u v |x|) ∧
        (∀ x : ℝ, resV x = artResPtV S lamStar u v |x|) ∧
        Measurable resU ∧ Measurable resV ∧
        (res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ)) ∧
        (res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ)) := by
  have ha : 0 < refA ν β := D.ha
  have hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_poly_of_contOn ha hu.contDiff.continuous.continuousOn hu.poly0
  have hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_poly_of_contOn ha hv.contDiff.continuous.continuousOn hv.poly0
  obtain ⟨hmLU, hmLV, hdom, hlin⟩ :=
    Exact.linOp_classical D hu.classicalNeumann hv.classicalNeumann
  refine ⟨hmu, hmv, hdom, fun lamStar => ?_⟩
  let a := refA ν β
  let ρX : H2Space a := CentralCol.toX2 a u v
  let gu : ℝ → ℝ := artResPtU S lamStar u v
  let gv : ℝ → ℝ := artResPtV S lamStar u v
  have hhw : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have hha : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hu_cd1 : ContDiff ℝ 1 u := hu.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hv_cd1 : ContDiff ℝ 1 v := hv.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- `gu` and `gv` are `ContDiff ℝ 1` with polynomial growth of value and derivative
  have hgu_cd : ContDiff ℝ 1 gu := by
    unfold gu artResPtU linOpPtU
    have h1 : ContDiff ℝ 1 (fun x => lamStar * u x) := contDiff_const.mul hu_cd1
    have h2 : ContDiff ℝ 1 (fun x => ν * deriv (deriv u) x - refA ν β * x * deriv u x + refMu ν β * u x) :=
      ((contDiff_const.mul hu.contDiff_deriv2).sub
        ((contDiff_const.mul contDiff_id).mul hu.contDiff1)).add (contDiff_const.mul hu_cd1)
    have h3 : ContDiff ℝ 1 (fun x => profEvalE ν β x * (u x + profF ν β x * v x)) :=
      hPM.hE_cd.mul (hu_cd1.add (hPM.hf_cd.mul hv_cd1))
    have h4 : ContDiff ℝ 1 (fun x => (S.eig .weak + refA ν β) * S.psiFn .weak u v * S.phiU .weak x) :=
      contDiff_const.mul (hPM.hphi_cd .weak hhw).1
    have h5 : ContDiff ℝ 1 (fun x => (S.eig .amp + refA ν β) * S.psiFn .amp u v * S.phiU .amp x) :=
      contDiff_const.mul (hPM.hphi_cd .amp hha).1
    exact (((h1.sub (h2.sub h3)).add h4).add h5)
  have hgv_cd : ContDiff ℝ 1 gv := by
    unfold gv artResPtV linOpPtV
    have h1 : ContDiff ℝ 1 (fun x => lamStar * v x) := contDiff_const.mul hv_cd1
    have h2 : ContDiff ℝ 1 (fun x => deriv (deriv v) x - refA ν β * x * deriv v x +
        ν⁻¹ * profEvalE ν β x * (u x + profF ν β x * v x)) :=
      (hv.contDiff_deriv2.sub ((contDiff_const.mul contDiff_id).mul hv.contDiff1)).add
        ((contDiff_const.mul hPM.hE_cd).mul (hu_cd1.add (hPM.hf_cd.mul hv_cd1)))
    have h4 : ContDiff ℝ 1 (fun x => (S.eig .weak + refA ν β) * S.psiFn .weak u v * S.phiV .weak x) :=
      contDiff_const.mul (hPM.hphi_cd .weak hhw).2
    have h5 : ContDiff ℝ 1 (fun x => (S.eig .amp + refA ν β) * S.psiFn .amp u v * S.phiV .amp x) :=
      contDiff_const.mul (hPM.hphi_cd .amp hha).2
    exact (((h1.sub h2).add h4).add h5)
  have hgu_p0 : ∃ C k, ∀ x ≥ 0, |gu x| ≤ C * (1 + x) ^ k := by
    unfold gu artResPtU linOpPtU
    exact poly_add (poly_add
      (poly_sub (poly_const_mul _ hu.poly0)
        (poly_sub (poly_add (poly_sub (poly_const_mul _ hu.poly2)
          (poly_mul (poly_const_mul _ poly_id) hu.poly1)) (poly_const_mul _ hu.poly0))
          (poly_mul hPM.hE0 (poly_add hu.poly0 (poly_mul hPM.hf0 hv.poly0)))))
      (poly_const_mul _ (hPM.hphi0 .weak hhw).1))
      (poly_const_mul _ (hPM.hphi0 .amp hha).1)
  have hgv_p0 : ∃ C k, ∀ x ≥ 0, |gv x| ≤ C * (1 + x) ^ k := by
    unfold gv artResPtV linOpPtV
    exact poly_add (poly_add
      (poly_sub (poly_const_mul _ hv.poly0)
        (poly_add (poly_sub hv.poly2 (poly_mul (poly_const_mul _ poly_id) hv.poly1))
          (poly_mul (poly_const_mul _ hPM.hE0) (poly_add hu.poly0 (poly_mul hPM.hf0 hv.poly0)))))
      (poly_const_mul _ (hPM.hphi0 .weak hhw).2))
      (poly_const_mul _ (hPM.hphi0 .amp hha).2)
  have hdu_diff : ∀ x, DifferentiableAt ℝ u x := fun x => hu.contDiff.differentiable (by norm_num) x
  have hdv_diff : ∀ x, DifferentiableAt ℝ v x := fun x => hv.contDiff.differentiable (by norm_num) x
  have hdu1_diff : ∀ x, DifferentiableAt ℝ (deriv u) x := fun x => hu.contDiff1.differentiable one_ne_zero x
  have hdv1_diff : ∀ x, DifferentiableAt ℝ (deriv v) x := fun x => hv.contDiff1.differentiable one_ne_zero x
  have hdu2_diff : ∀ x, DifferentiableAt ℝ (deriv (deriv u)) x := fun x => hu.contDiff_deriv2.differentiable one_ne_zero x
  have hdv2_diff : ∀ x, DifferentiableAt ℝ (deriv (deriv v)) x := fun x => hv.contDiff_deriv2.differentiable one_ne_zero x
  have hdE_diff : ∀ x, DifferentiableAt ℝ (profEvalE ν β) x := fun x => hPM.hE_cd.differentiable one_ne_zero x
  have hdf_diff : ∀ x, DifferentiableAt ℝ (profF ν β) x := fun x => hPM.hf_cd.differentiable one_ne_zero x
  have hdpw_u : ∀ x, DifferentiableAt ℝ (S.phiU .weak) x := fun x => (hPM.hphi_cd .weak hhw).1.differentiable one_ne_zero x
  have hdpa_u : ∀ x, DifferentiableAt ℝ (S.phiU .amp) x := fun x => (hPM.hphi_cd .amp hha).1.differentiable one_ne_zero x
  have hdpw_v : ∀ x, DifferentiableAt ℝ (S.phiV .weak) x := fun x => (hPM.hphi_cd .weak hhw).2.differentiable one_ne_zero x
  have hdpa_v : ∀ x, DifferentiableAt ℝ (S.phiV .amp) x := fun x => (hPM.hphi_cd .amp hha).2.differentiable one_ne_zero x
  -- Explicit derivative formula for `gu` and `gv` to establish polynomial growth of `deriv gu`, `deriv gv`
  have hgu_d_eq : ∀ x, deriv gu x =
      lamStar * deriv u x -
        (ν * deriv (deriv (deriv u)) x - (a * deriv u x + a * x * deriv (deriv u) x) +
          refMu ν β * deriv u x -
          (deriv (profEvalE ν β) x * (u x + profF ν β x * v x) +
            profEvalE ν β x * (deriv u x + (deriv (profF ν β) x * v x + profF ν β x * deriv v x)))) +
        (S.eig .weak + a) * S.psiFn .weak u v * deriv (S.phiU .weak) x +
        (S.eig .amp + a) * S.psiFn .amp u v * deriv (S.phiU .amp) x := by
    intro x
    have h1 : HasDerivAt (fun t => lamStar * u t) (lamStar * deriv u x) x :=
      (hdu_diff x).hasDerivAt.const_mul _
    have h2 : HasDerivAt (fun t => ν * deriv (deriv u) t - a * t * deriv u t + refMu ν β * u t)
        (ν * deriv (deriv (deriv u)) x - (a * 1 * deriv u x + a * x * deriv (deriv u) x) +
          refMu ν β * deriv u x) x :=
      (((hdu2_diff x).hasDerivAt.const_mul ν).fun_sub
        (((hasDerivAt_id' x).const_mul a).fun_mul (hdu1_diff x).hasDerivAt)).fun_add
        ((hdu_diff x).hasDerivAt.const_mul _)
    have h3 : HasDerivAt (fun t => profEvalE ν β t * (u t + profF ν β t * v t))
        (deriv (profEvalE ν β) x * (u x + profF ν β x * v x) +
          profEvalE ν β x * (deriv u x + (deriv (profF ν β) x * v x + profF ν β x * deriv v x))) x :=
      (hdE_diff x).hasDerivAt.fun_mul ((hdu_diff x).hasDerivAt.fun_add
        ((hdf_diff x).hasDerivAt.fun_mul (hdv_diff x).hasDerivAt))
    have h4 : HasDerivAt (fun t => (S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak t)
        ((S.eig .weak + a) * S.psiFn .weak u v * deriv (S.phiU .weak) x) x :=
      (hdpw_u x).hasDerivAt.const_mul _
    have h5 : HasDerivAt (fun t => (S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp t)
        ((S.eig .amp + a) * S.psiFn .amp u v * deriv (S.phiU .amp) x) x :=
      (hdpa_u x).hasDerivAt.const_mul _
    have htot := ((h1.fun_sub (h2.fun_sub h3)).fun_add h4).fun_add h5
    have heq := htot.deriv
    unfold gu artResPtU linOpPtU
    simpa only [mul_one] using heq
  have hgv_d_eq : ∀ x, deriv gv x =
      lamStar * deriv v x -
        (deriv (deriv (deriv v)) x - (a * deriv v x + a * x * deriv (deriv v) x) +
          (ν⁻¹ * deriv (profEvalE ν β) x * (u x + profF ν β x * v x) +
            ν⁻¹ * profEvalE ν β x * (deriv u x + (deriv (profF ν β) x * v x + profF ν β x * deriv v x)))) +
        (S.eig .weak + a) * S.psiFn .weak u v * deriv (S.phiV .weak) x +
        (S.eig .amp + a) * S.psiFn .amp u v * deriv (S.phiV .amp) x := by
    intro x
    have h1 : HasDerivAt (fun t => lamStar * v t) (lamStar * deriv v x) x :=
      (hdv_diff x).hasDerivAt.const_mul _
    have h2 : HasDerivAt (fun t => deriv (deriv v) t - a * t * deriv v t)
        (deriv (deriv (deriv v)) x - (a * 1 * deriv v x + a * x * deriv (deriv v) x)) x :=
      (hdv2_diff x).hasDerivAt.fun_sub (((hasDerivAt_id' x).const_mul a).fun_mul (hdv1_diff x).hasDerivAt)
    have h3 : HasDerivAt (fun t => ν⁻¹ * profEvalE ν β t * (u t + profF ν β t * v t))
        (ν⁻¹ * deriv (profEvalE ν β) x * (u x + profF ν β x * v x) +
          ν⁻¹ * profEvalE ν β x * (deriv u x + (deriv (profF ν β) x * v x + profF ν β x * deriv v x))) x :=
      ((hdE_diff x).hasDerivAt.const_mul ν⁻¹).fun_mul ((hdu_diff x).hasDerivAt.fun_add
        ((hdf_diff x).hasDerivAt.fun_mul (hdv_diff x).hasDerivAt))
    have h4 : HasDerivAt (fun t => (S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak t)
        ((S.eig .weak + a) * S.psiFn .weak u v * deriv (S.phiV .weak) x) x :=
      (hdpw_v x).hasDerivAt.const_mul _
    have h5 : HasDerivAt (fun t => (S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp t)
        ((S.eig .amp + a) * S.psiFn .amp u v * deriv (S.phiV .amp) x) x :=
      (hdpa_v x).hasDerivAt.const_mul _
    have htot := ((h1.fun_sub (h2.fun_add h3)).fun_add h4).fun_add h5
    have heq := htot.deriv
    unfold gv artResPtV linOpPtV
    simpa only [mul_one] using heq
  have hgu_p1 : ∃ C k, ∀ x ≥ 0, |deriv gu x| ≤ C * (1 + x) ^ k := by
    simp_rw [hgu_d_eq]
    exact poly_add (poly_add
      (poly_sub (poly_const_mul _ hu.poly1)
        (poly_sub (poly_add (poly_sub (poly_const_mul _ hu.poly3)
          (poly_add (poly_const_mul _ hu.poly1) (poly_mul (poly_const_mul _ poly_id) hu.poly2)))
          (poly_const_mul _ hu.poly1))
          (poly_add (poly_mul hPM.hE1 (poly_add hu.poly0 (poly_mul hPM.hf0 hv.poly0)))
            (poly_mul hPM.hE0 (poly_add hu.poly1 (poly_add (poly_mul hPM.hf1 hv.poly0)
              (poly_mul hPM.hf0 hv.poly1)))))))
      (poly_const_mul _ (hPM.hphi1 .weak hhw).1))
      (poly_const_mul _ (hPM.hphi1 .amp hha).1)
  have hgv_p1 : ∃ C k, ∀ x ≥ 0, |deriv gv x| ≤ C * (1 + x) ^ k := by
    simp_rw [hgv_d_eq]
    exact poly_add (poly_add
      (poly_sub (poly_const_mul _ hv.poly1)
        (poly_add (poly_sub hv.poly3
          (poly_add (poly_const_mul _ hv.poly1) (poly_mul (poly_const_mul _ poly_id) hv.poly2)))
          (poly_add (poly_mul (poly_const_mul _ hPM.hE1) (poly_add hu.poly0 (poly_mul hPM.hf0 hv.poly0)))
            (poly_mul (poly_const_mul _ hPM.hE0) (poly_add hu.poly1 (poly_add (poly_mul hPM.hf1 hv.poly0)
              (poly_mul hPM.hf0 hv.poly1)))))))
      (poly_const_mul _ (hPM.hphi1 .weak hhw).2))
      (poly_const_mul _ (hPM.hphi1 .amp hha).2)
  -- Identify `res = toX2 a gu gv`
  have hmgU : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) :=
    memLp_poly_of_contOn ha hgu_cd.continuous.continuousOn hgu_p0
  have hmgV : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) :=
    memLp_poly_of_contOn ha hgv_cd.continuous.continuousOn hgv_p0
  have hmcU : MemLp (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak x +
      (S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    memLp_poly_of_contOn ha
      ((continuousOn_const.mul (hPM.hphi_cd .weak hhw).1.continuous.continuousOn).add
        (continuousOn_const.mul (hPM.hphi_cd .amp hha).1.continuous.continuousOn))
      (poly_add (poly_const_mul _ (hPM.hphi0 .weak hhw).1) (poly_const_mul _ (hPM.hphi0 .amp hha).1))
  have hmcV : MemLp (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak x +
      (S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    memLp_poly_of_contOn ha
      ((continuousOn_const.mul (hPM.hphi_cd .weak hhw).2.continuous.continuousOn).add
        (continuousOn_const.mul (hPM.hphi_cd .amp hha).2.continuous.continuousOn))
      (poly_add (poly_const_mul _ (hPM.hphi0 .weak hhw).2) (poly_const_mul _ (hPM.hphi0 .amp hha).2))
  have hres_eq : (lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩ = CentralCol.toX2 a gu gv := by
    rw [Exact.artOp_eq S ⟨ρX, hdom⟩, sub_sub_eq_add_sub, add_sub_right_comm]
    change (lamStar : ℂ) • ρX - D.linOp ⟨CentralCol.toX2 (refA ν β) u v, hdom⟩ +
        Exact.cenOp S (CentralCol.toX2 (refA ν β) u v) = CentralCol.toX2 a gu gv
    rw [hlin, cenOp_toX2_real S u v]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, ρX, CentralCol.toX2]
      apply Lp.ext
      set f1 : HSpace a := R10.toLpOU a (fun x => (u x : ℂ))
      set f2 : HSpace a := R10.toLpOU a (fun x => (linOpPtU ν β u v x : ℂ))
      set f3 : HSpace a := R10.toLpOU a (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak x +
        (S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp x : ℝ) : ℂ))
      filter_upwards [Lp.coeFn_add ((lamStar : ℂ) • f1 - f2) f3,
        Lp.coeFn_sub ((lamStar : ℂ) • f1) f2, Lp.coeFn_smul (lamStar : ℂ) f1,
        R10.toLpOU_coeFn_of_memLp hmu, R10.toLpOU_coeFn_of_memLp hmLU,
        R10.toLpOU_coeFn_of_memLp hmcU, R10.toLpOU_coeFn_of_memLp hmgU] with x ha1 hs1 hsm h1 h2 h3 h4
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 hs1 hsm ⊢
      rw [ha1, hs1, hsm, h1, h2, h3, h4]
      unfold gu artResPtU; push_cast; ring
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, ρX, CentralCol.toX2]
      apply Lp.ext
      set f1 : HSpace a := R10.toLpOU a (fun x => (v x : ℂ))
      set f2 : HSpace a := R10.toLpOU a (fun x => (linOpPtV ν β u v x : ℂ))
      set f3 : HSpace a := R10.toLpOU a (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak x +
        (S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp x : ℝ) : ℂ))
      filter_upwards [Lp.coeFn_add ((lamStar : ℂ) • f1 - f2) f3,
        Lp.coeFn_sub ((lamStar : ℂ) • f1) f2, Lp.coeFn_smul (lamStar : ℂ) f1,
        R10.toLpOU_coeFn_of_memLp hmv, R10.toLpOU_coeFn_of_memLp hmLV,
        R10.toLpOU_coeFn_of_memLp hmcV, R10.toLpOU_coeFn_of_memLp hmgV] with x ha1 hs1 hsm h1 h2 h3 h4
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 hs1 hsm ⊢
      rw [ha1, hs1, hsm, h1, h2, h3, h4]
      unfold gv artResPtV; push_cast; ring
  -- Apply `AgmonScalar.Nice.ouRep_eq`!
  have hrepU := (nice_and_ouRep_eq_of_poly ha hgu_cd.continuous.continuousOn
    (hgu_cd.continuous_deriv le_rfl).continuousOn
    (fun x _ => (hgu_cd.differentiable one_ne_zero x).hasDerivAt) hgu_p0 hgu_p1).2
  have hrepV := (nice_and_ouRep_eq_of_poly ha hgv_cd.continuous.continuousOn
    (hgv_cd.continuous_deriv le_rfl).continuousOn
    (fun x _ => (hgv_cd.differentiable one_ne_zero x).hasDerivAt) hgv_p0 hgv_p1).2
  have hptU : ∀ x : ℝ, (ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).1) |x|).re = gu |x| := by
    intro x
    rw [hres_eq]
    show (ouRep D.ha (R10.toLpOU a (fun t => (gu t : ℂ))) |x|).re = gu |x|
    rw [hrepU |x| (abs_nonneg x)]; rfl
  have hptV : ∀ x : ℝ, (ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).2) |x|).re = gv |x| := by
    intro x
    rw [hres_eq]
    show (ouRep D.ha (R10.toLpOU a (fun t => (gv t : ℂ))) |x|).re = gv |x|
    rw [hrepV |x| (abs_nonneg x)]; rfl
  refine ⟨hptU, hptV, ?_, ?_, ?_, ?_⟩
  · have heq : (fun x => (ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).1) |x|).re) =
        fun x => gu |x| := funext hptU
    change Measurable (fun x => (ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).1) |x|).re)
    rw [heq]; exact (hgu_cd.continuous.comp continuous_abs).measurable
  · have heq : (fun x => (ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).2) |x|).re) =
        fun x => gv |x| := funext hptV
    change Measurable (fun x => (ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).2) |x|).re)
    rw [heq]; exact (hgv_cd.continuous.comp continuous_abs).measurable
  · change (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).1) |x|).re : ℂ)
    rw [hres_eq]
    filter_upwards [R10.toLpOU_coeFn_of_memLp hmgU, PF.ae_pos_ouMeasure a] with x hx hxpos
    dsimp only [CentralCol.toX2]
    rw [hx, hrepU |x| (abs_nonneg x), abs_of_pos hxpos]; rfl
  · change (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ouRep D.ha (((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩).2) |x|).re : ℂ)
    rw [hres_eq]
    filter_upwards [R10.toLpOU_coeFn_of_memLp hmgV, PF.ae_pos_ouMeasure a] with x hx hxpos
    dsimp only [CentralCol.toX2]
    rw [hx, hrepV |x| (abs_nonneg x), abs_of_pos hxpos]; rfl

set_option maxHeartbeats 1600000 in
/-- For `Φ : FinalData ν wPin`, for all sufficiently large `β`:
`ProfileModesC1Poly (Φ.PF.five β hβ)`, `PolyC3Even (refFaU/V ν β)`,
and `PolyC3Even (S.phiU/V i)` for all five modes `i : ModeIdx`! -/
theorem profile_and_modes_polyC3_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        let S := Φ.PF.five β hβ
        ProfileModesC1Poly S ∧
        PolyC3Neumann (refFaU ν β) ∧ PolyC3Neumann (refFaV ν β) ∧
        (∀ i : ModeIdx, PolyC3Neumann (S.phiU i) ∧ PolyC3Neumann (S.phiV i)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_sm, _, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_phi, hβ_phi_min, hphi_sm⟩ := phi_contDiff_top_final Φ
  obtain ⟨β_fa, _, hfa_sm⟩ := refFa_contDiff_top
  obtain ⟨β_f0, hf0⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_R, hR_rel⟩ := rel_facts canonColdFamily
  obtain ⟨Cmb, nmb, β_mb, _, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  set βstar : ℝ := max (max (max β_phi β_sm) (max β_fa β_f0))
    (max (max β_hp (max β_Z β_R)) (max β_mb β_cl))
  refine ⟨βstar, hβ_phi_min.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβ_phi' : β_phi ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_sm' : β_sm ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fa' : β_fa ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_f0' : β_f0 ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_hp' : β_hp ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβs
  have hβ_Z' : β_Z ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβs
  have hβ_R' : β_R ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβs
  have hβ_mb' : β_mb ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs
  have hβ_cl' : β_cl ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs
  set D := Φ.PF.coupled β hβ
  set S := Φ.PF.five β hβ
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  obtain ⟨hode, hF_sm, hW_sm⟩ := hsm ν hνI β hβ_sm'
  obtain ⟨hyZ, hyZ0⟩ := hZ β hβ_Z' ν hνI
  obtain ⟨F_rel, _⟩ := hR_rel β hβ_R' ν hνI _ hyZ hyZ0
  obtain ⟨_, hhot⟩ := hhp β hβ_hp' ν hνI
  have hP0 : 0 < P := F_rel.Pb_pos
  -- Derivatives of `profF`, `profW`, `profEvalE`
  have hF_d1 : ∀ x, deriv (profF ν β) x = profF' ν β x := fun x => (hode x).1.deriv
  have hW_d1 : ∀ x, deriv (profW ν β) x = profW' ν β x := fun x => (hode x).2.2.1.deriv
  have hF_d2 : ∀ x, deriv (profF' ν β) x =
      (a * x * profF' ν β x - (μ - profEvalE ν β x) * profF ν β x) / ν := fun x => (hode x).2.1.deriv
  have hW_d2 : ∀ x, deriv (profW' ν β) x =
      a * x * profW' ν β x - 1 / ν * profEvalE ν β x * profF ν β x + 2 * a := fun x => (hode x).2.2.2.deriv
  have hE_sm : ContDiff ℝ ∞ (profEvalE ν β) := Real.contDiff_exp.comp hW_sm
  have hE_d1 : ∀ x, deriv (profEvalE ν β) x = profW' ν β x * profEvalE ν β x := fun x => by
    unfold profEvalE
    have h1 := ((Real.hasDerivAt_exp (profW ν β x)).comp x (hode x).2.2.1).deriv
    change deriv (Real.exp ∘ profW ν β) x = _
    rw [h1]; ring
  -- Hot threshold `xh ≥ 1`
  set xh : ℝ := max (aR β (mZero canonK canonK' β ν) + 20 * 1 * Real.log P / P) 1
  have hxh0 : 0 ≤ xh := le_trans zero_le_one (le_max_right _ _)
  have hxh1 : 1 ≤ xh := le_max_right _ _
  -- Polynomial bounds for `profF`, `profEvalE`, `profF'`, `profW'`
  have hpf0 : ∃ C k, ∀ x ≥ 0, |profF ν β x| ≤ C * (1 + x) ^ k := by
    refine ⟨4 * P, 2, fun x hx => ?_⟩
    have h1 := (hf0 β hβ_f0' ν hνI).2 x hx
    unfold profF; rw [abs_of_nonneg hx, abs_of_pos h1.1]; exact h1.2.1
  have hpE0 : ∃ C k, ∀ x ≥ 0, |profEvalE ν β x| ≤ C * (1 + x) ^ k := by
    refine poly_of_bdd_tail hE_sm.continuous.continuousOn hxh0 (C := 6 * P ^ 2) (k := 0) fun x hx => ?_
    have hx1 : 1 ≤ x := hxh1.trans hx
    have h4 := (hhot x ((le_max_left _ _).trans hx)).2.2.2
    unfold profEvalE profW
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith only [hx1]), pow_zero, mul_one]
    exact h4.trans (div_le_self (by positivity) (by nlinarith only [hx1]))
  have hpf1 : ∃ C k, ∀ x ≥ 0, |profF' ν β x| ≤ C * (1 + x) ^ k := by
    have hc : ContinuousOn (profF' ν β) (Ici 0) :=
      ((contDiff_infty_iff_deriv.mp hF_sm).2.continuous.congr hF_d1).continuousOn
    refine poly_of_bdd_tail hc hxh0 (C := 20 * P ^ 2) (k := 2) fun x hx => ?_
    have hx1 : 1 ≤ x := hxh1.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have h2 := (hhot x ((le_max_left _ _).trans hx)).2.1
    have h1 := (hf0 β hβ_f0' ν hνI).2 x hx0
    have hpeq : profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF'; simp only [hx0, ↓reduceIte]
    rw [hpeq]
    have hxabs : |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
        |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
      rw [abs_mul, abs_of_nonneg hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
    calc |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x|
        ≤ 5 * P * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := hxabs.trans h2
      _ ≤ 5 * P * (4 * P * (1 + x) ^ 2) := mul_le_mul_of_nonneg_left h1.2.1 (by positivity)
      _ = 20 * P ^ 2 * (1 + x) ^ 2 := by ring
  have hpw1 : ∃ C k, ∀ x ≥ 0, |profW' ν β x| ≤ C * (1 + x) ^ k := by
    have hc : ContinuousOn (profW' ν β) (Ici 0) :=
      ((contDiff_infty_iff_deriv.mp hW_sm).2.continuous.congr hW_d1).continuousOn
    refine poly_of_bdd_tail hc hxh0 (C := 3) (k := 0) fun x hx => ?_
    have hx1 : 1 ≤ x := hxh1.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have h3 := (hhot x ((le_max_left _ _).trans hx)).2.2.1
    have hpeq : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profW'; simp only [hx0, ↓reduceIte]
    rw [hpeq, pow_zero, mul_one]
    have hxabs : |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
        |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
      rw [abs_mul, abs_of_nonneg hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
    exact hxabs.trans h3
  have hpE1 : ∃ C k, ∀ x ≥ 0, |deriv (profEvalE ν β) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hE_d1]; exact poly_mul hpw1 hpE0
  have hpf1' : ∃ C k, ∀ x ≥ 0, |deriv (profF ν β) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hF_d1]; exact hpf1
  -- Higher derivatives of `profF`, `profW` via `PhysODE`
  have hpf2 : ∃ C k, ∀ x ≥ 0, |deriv (profF' ν β) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hF_d2, div_eq_inv_mul]
    exact poly_const_mul _ (poly_sub (poly_mul (poly_const_mul _ poly_id) hpf1)
      (poly_mul (poly_sub (poly_const _) hpE0) hpf0))
  have hpw2 : ∃ C k, ∀ x ≥ 0, |deriv (profW' ν β) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hW_d2]
    exact poly_add (poly_sub (poly_mul (poly_const_mul _ poly_id) hpw1)
      (poly_mul (poly_const_mul _ hpE0) hpf0)) (poly_const _)
  have hF'_sm : ContDiff ℝ ∞ (profF' ν β) := by
    have h : profF' ν β = deriv (profF ν β) := funext fun x => (hF_d1 x).symm
    rw [h]; exact (contDiff_infty_iff_deriv.mp hF_sm).2
  have hW'_sm : ContDiff ℝ ∞ (profW' ν β) := by
    have h : profW' ν β = deriv (profW ν β) := funext fun x => (hW_d1 x).symm
    rw [h]; exact (contDiff_infty_iff_deriv.mp hW_sm).2
  have hF_d3_eq : ∀ x, deriv (deriv (profF' ν β)) x =
      ν⁻¹ * (a * profF' ν β x + a * x * deriv (profF' ν β) x -
        ((-deriv (profEvalE ν β) x) * profF ν β x + (μ - profEvalE ν β x) * profF' ν β x)) := by
    intro x
    have hfun : deriv (profF' ν β) =
        fun t => ν⁻¹ * (a * t * profF' ν β t - (μ - profEvalE ν β t) * profF ν β t) := by
      funext t; rw [hF_d2 t, div_eq_inv_mul]
    conv_lhs => rw [hfun]
    have hd1 : HasDerivAt (fun t => a * t * profF' ν β t)
        (a * 1 * profF' ν β x + a * x * deriv (profF' ν β) x) x :=
      ((hasDerivAt_id' x).const_mul a).fun_mul (hF'_sm.differentiable (by simp) x).hasDerivAt
    have hd2 : HasDerivAt (fun t => (μ - profEvalE ν β t) * profF ν β t)
        ((-deriv (profEvalE ν β) x) * profF ν β x + (μ - profEvalE ν β x) * profF' ν β x) x :=
      ((hE_sm.differentiable (by simp) x).hasDerivAt.const_sub μ).fun_mul (hode x).1
    have htot := (hd1.fun_sub hd2).const_mul ν⁻¹
    simpa only [mul_one] using htot.deriv
  have hW_d3_eq : ∀ x, deriv (deriv (profW' ν β)) x =
      a * profW' ν β x + a * x * deriv (profW' ν β) x -
        (ν⁻¹ * deriv (profEvalE ν β) x * profF ν β x + ν⁻¹ * profEvalE ν β x * profF' ν β x) := by
    intro x
    have hfun : deriv (profW' ν β) =
        fun t => a * t * profW' ν β t - ν⁻¹ * profEvalE ν β t * profF ν β t + 2 * a := by
      funext t; rw [hW_d2 t]; ring
    conv_lhs => rw [hfun]
    have hd1 : HasDerivAt (fun t => a * t * profW' ν β t)
        (a * 1 * profW' ν β x + a * x * deriv (profW' ν β) x) x :=
      ((hasDerivAt_id' x).const_mul a).fun_mul (hW'_sm.differentiable (by simp) x).hasDerivAt
    have hd2 : HasDerivAt (fun t => ν⁻¹ * profEvalE ν β t * profF ν β t)
        (ν⁻¹ * deriv (profEvalE ν β) x * profF ν β x + ν⁻¹ * profEvalE ν β x * profF' ν β x) x :=
      ((hE_sm.differentiable (by simp) x).hasDerivAt.const_mul ν⁻¹).fun_mul (hode x).1
    have htot := (hd1.fun_sub hd2).add_const (2 * a)
    simpa only [mul_one] using htot.deriv
  have hpf3 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (profF' ν β)) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hF_d3_eq]
    exact poly_const_mul _ (poly_sub (poly_add (poly_const_mul _ hpf1) (poly_mul (poly_const_mul _ poly_id) hpf2))
      (poly_add (poly_mul (poly_neg hpE1) hpf0) (poly_mul (poly_sub (poly_const _) hpE0) hpf1)))
  have hpw3 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (profW' ν β)) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hW_d3_eq]
    exact poly_sub (poly_add (poly_const_mul _ hpw1) (poly_mul (poly_const_mul _ poly_id) hpw2))
      (poly_add (poly_mul (poly_const_mul _ hpE1) hpf0) (poly_mul (poly_const_mul _ hpE0) hpf1))
  -- 4th derivatives of `profF`, `profW` (needed for 3rd derivative of `refFaU = -x f'`, `refFaV = -x w' - 2`)
  have hE_d2_eq : ∀ x, deriv (deriv (profEvalE ν β)) x =
      deriv (profW' ν β) x * profEvalE ν β x + profW' ν β x * deriv (profEvalE ν β) x := by
    intro x
    have hfun : deriv (profEvalE ν β) = fun t => profW' ν β t * profEvalE ν β t := funext hE_d1
    conv_lhs => rw [hfun]
    exact ((hW'_sm.differentiable (by simp) x).hasDerivAt.fun_mul
      (hE_sm.differentiable (by simp) x).hasDerivAt).deriv
  have hpE2 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (profEvalE ν β)) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hE_d2_eq]; exact poly_add (poly_mul hpw2 hpE0) (poly_mul hpw1 hpE1)
  have hF_d4_eq : ∀ x, deriv (deriv (deriv (profF' ν β))) x =
      ν⁻¹ * (a * deriv (profF' ν β) x + (a * deriv (profF' ν β) x + a * x * deriv (deriv (profF' ν β)) x) -
        ((-deriv (deriv (profEvalE ν β)) x) * profF ν β x + (-deriv (profEvalE ν β) x) * profF' ν β x +
          ((-deriv (profEvalE ν β) x) * profF' ν β x + (μ - profEvalE ν β x) * deriv (profF' ν β) x))) := by
    intro x
    have hfun : deriv (deriv (profF' ν β)) = fun t =>
        ν⁻¹ * (a * profF' ν β t + a * t * deriv (profF' ν β) t -
          ((-deriv (profEvalE ν β) t) * profF ν β t + (μ - profEvalE ν β t) * profF' ν β t)) := funext hF_d3_eq
    conv_lhs => rw [hfun]
    have hF''_sm : ContDiff ℝ ∞ (deriv (profF' ν β)) := (contDiff_infty_iff_deriv.mp hF'_sm).2
    have hE'_sm : ContDiff ℝ ∞ (deriv (profEvalE ν β)) := (contDiff_infty_iff_deriv.mp hE_sm).2
    have hd1 := (hF'_sm.differentiable (by simp) x).hasDerivAt.const_mul a
    have hd2 := ((hasDerivAt_id' x).const_mul a).fun_mul (hF''_sm.differentiable (by simp) x).hasDerivAt
    have hd3 := ((hE'_sm.differentiable (by simp) x).hasDerivAt.fun_neg).fun_mul (hode x).1
    have hd4 := ((hE_sm.differentiable (by simp) x).hasDerivAt.const_sub μ).fun_mul
      (hF'_sm.differentiable (by simp) x).hasDerivAt
    simpa only [mul_one] using (((hd1.fun_add hd2).fun_sub (hd3.fun_add hd4)).const_mul ν⁻¹).deriv
  have hW_d4_eq : ∀ x, deriv (deriv (deriv (profW' ν β))) x =
      a * deriv (profW' ν β) x + (a * deriv (profW' ν β) x + a * x * deriv (deriv (profW' ν β)) x) -
        (ν⁻¹ * deriv (deriv (profEvalE ν β)) x * profF ν β x + ν⁻¹ * deriv (profEvalE ν β) x * profF' ν β x +
          (ν⁻¹ * deriv (profEvalE ν β) x * profF' ν β x + ν⁻¹ * profEvalE ν β x * deriv (profF' ν β) x)) := by
    intro x
    have hfun : deriv (deriv (profW' ν β)) = fun t =>
        a * profW' ν β t + a * t * deriv (profW' ν β) t -
          (ν⁻¹ * deriv (profEvalE ν β) t * profF ν β t + ν⁻¹ * profEvalE ν β t * profF' ν β t) := funext hW_d3_eq
    conv_lhs => rw [hfun]
    have hW''_sm : ContDiff ℝ ∞ (deriv (profW' ν β)) := (contDiff_infty_iff_deriv.mp hW'_sm).2
    have hE'_sm : ContDiff ℝ ∞ (deriv (profEvalE ν β)) := (contDiff_infty_iff_deriv.mp hE_sm).2
    have hd1 := (hW'_sm.differentiable (by simp) x).hasDerivAt.const_mul a
    have hd2 := ((hasDerivAt_id' x).const_mul a).fun_mul (hW''_sm.differentiable (by simp) x).hasDerivAt
    have hd3 := ((hE'_sm.differentiable (by simp) x).hasDerivAt.const_mul ν⁻¹).fun_mul (hode x).1
    have hd4 := ((hE_sm.differentiable (by simp) x).hasDerivAt.const_mul ν⁻¹).fun_mul
      (hF'_sm.differentiable (by simp) x).hasDerivAt
    simpa only [mul_one] using ((hd1.fun_add hd2).fun_sub (hd3.fun_add hd4)).deriv
  have hpf4 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (deriv (profF' ν β))) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hF_d4_eq]
    exact poly_const_mul _ (poly_sub
      (poly_add (poly_const_mul _ hpf2) (poly_add (poly_const_mul _ hpf2) (poly_mul (poly_const_mul _ poly_id) hpf3)))
      (poly_add (poly_add (poly_mul (poly_neg hpE2) hpf0) (poly_mul (poly_neg hpE1) hpf1))
        (poly_add (poly_mul (poly_neg hpE1) hpf1) (poly_mul (poly_sub (poly_const _) hpE0) hpf2))))
  have hpw4 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (deriv (profW' ν β))) x| ≤ C * (1 + x) ^ k := by
    simp_rw [hW_d4_eq]
    exact poly_sub
      (poly_add (poly_const_mul _ hpw2) (poly_add (poly_const_mul _ hpw2) (poly_mul (poly_const_mul _ poly_id) hpw3)))
      (poly_add (poly_add (poly_mul (poly_const_mul _ hpE2) hpf0) (poly_mul (poly_const_mul _ hpE1) hpf1))
        (poly_add (poly_mul (poly_const_mul _ hpE1) hpf1) (poly_mul (poly_const_mul _ hpE0) hpf2)))
  -- `PolyC3Even` for `refFaU` and `refFaV`
  have hFaU_poly : PolyC3Neumann (refFaU ν β) := by
    have hsm' := (hfa_sm ν hνI β hβ_fa').1
    have hF''_sm : ContDiff ℝ ∞ (deriv (profF' ν β)) := (contDiff_infty_iff_deriv.mp hF'_sm).2
    have hF'''_sm : ContDiff ℝ ∞ (deriv (deriv (profF' ν β))) := (contDiff_infty_iff_deriv.mp hF''_sm).2
    have hd1 : ∀ x, deriv (refFaU ν β) x = -(profF' ν β x + x * deriv (profF' ν β) x) := fun x => by
      have h := ((hasDerivAt_id' x).fun_mul (hF'_sm.differentiable (by simp) x).hasDerivAt).fun_neg
      change deriv (fun t => -(t * profF' ν β t)) x = _
      simpa only [one_mul] using h.deriv
    have hd2 : ∀ x, deriv (deriv (refFaU ν β)) x = -(2 * deriv (profF' ν β) x + x * deriv (deriv (profF' ν β)) x) := fun x => by
      conv_lhs => rw [show deriv (refFaU ν β) = _ from funext hd1]
      have h := ((hF'_sm.differentiable (by simp) x).hasDerivAt.fun_add
        ((hasDerivAt_id' x).fun_mul (hF''_sm.differentiable (by simp) x).hasDerivAt)).fun_neg
      have h' := h.deriv; linarith only [h']
    have hd3 : ∀ x, deriv (deriv (deriv (refFaU ν β))) x =
        -(3 * deriv (deriv (profF' ν β)) x + x * deriv (deriv (deriv (profF' ν β))) x) := fun x => by
      conv_lhs => rw [show deriv (deriv (refFaU ν β)) = _ from funext hd2]
      have h := (((hF''_sm.differentiable (by simp) x).hasDerivAt.const_mul 2).fun_add
        ((hasDerivAt_id' x).fun_mul (hF'''_sm.differentiable (by simp) x).hasDerivAt)).fun_neg
      have h' := h.deriv; linarith only [h']
    have heven : ∀ x, refFaU ν β (-x) = refFaU ν β x := fun x => by
      unfold refFaU profF'
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx]; ring
      · simp
      · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]; ring
    refine ⟨hsm'.of_le (by simp), deriv_even_zero heven, ?_, ?_, ?_, ?_⟩
    · exact poly_neg (poly_mul poly_id hpf1)
    · simp_rw [hd1]; exact poly_neg (poly_add hpf1 (poly_mul poly_id hpf2))
    · simp_rw [hd2]; exact poly_neg (poly_add (poly_const_mul 2 hpf2) (poly_mul poly_id hpf3))
    · simp_rw [hd3]; exact poly_neg (poly_add (poly_const_mul 3 hpf3) (poly_mul poly_id hpf4))
  have hFaV_poly : PolyC3Neumann (refFaV ν β) := by
    have hsm' := (hfa_sm ν hνI β hβ_fa').2
    have hW''_sm : ContDiff ℝ ∞ (deriv (profW' ν β)) := (contDiff_infty_iff_deriv.mp hW'_sm).2
    have hW'''_sm : ContDiff ℝ ∞ (deriv (deriv (profW' ν β))) := (contDiff_infty_iff_deriv.mp hW''_sm).2
    have hd1 : ∀ x, deriv (refFaV ν β) x = -(profW' ν β x + x * deriv (profW' ν β) x) := fun x => by
      have h := (((hasDerivAt_id' x).fun_mul (hW'_sm.differentiable (by simp) x).hasDerivAt).fun_neg).sub_const 2
      change deriv (fun t => -(t * profW' ν β t) - 2) x = _
      simpa only [one_mul] using h.deriv
    have hd2 : ∀ x, deriv (deriv (refFaV ν β)) x = -(2 * deriv (profW' ν β) x + x * deriv (deriv (profW' ν β)) x) := fun x => by
      conv_lhs => rw [show deriv (refFaV ν β) = _ from funext hd1]
      have h := ((hW'_sm.differentiable (by simp) x).hasDerivAt.fun_add
        ((hasDerivAt_id' x).fun_mul (hW''_sm.differentiable (by simp) x).hasDerivAt)).fun_neg
      have h' := h.deriv; linarith only [h']
    have hd3 : ∀ x, deriv (deriv (deriv (refFaV ν β))) x =
        -(3 * deriv (deriv (profW' ν β)) x + x * deriv (deriv (deriv (profW' ν β))) x) := fun x => by
      conv_lhs => rw [show deriv (deriv (refFaV ν β)) = _ from funext hd2]
      have h := (((hW''_sm.differentiable (by simp) x).hasDerivAt.const_mul 2).fun_add
        ((hasDerivAt_id' x).fun_mul (hW'''_sm.differentiable (by simp) x).hasDerivAt)).fun_neg
      have h' := h.deriv; linarith only [h']
    have heven : ∀ x, refFaV ν β (-x) = refFaV ν β x := fun x => by
      unfold refFaV profW'
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx]; ring
      · simp
      · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]; ring
    refine ⟨hsm'.of_le (by simp), deriv_even_zero heven, ?_, ?_, ?_, ?_⟩
    · exact poly_sub (poly_neg (poly_mul poly_id hpw1)) (poly_const 2)
    · simp_rw [hd1]; exact poly_neg (poly_add hpw1 (poly_mul poly_id hpw2))
    · simp_rw [hd2]; exact poly_neg (poly_add (poly_const_mul 2 hpw2) (poly_mul poly_id hpw3))
    · simp_rw [hd3]; exact poly_neg (poly_add (poly_const_mul 3 hpw3) (poly_mul poly_id hpw4))
  -- `PolyC3Neumann` for all five modes `S.phiU i`, `S.phiV i`
  have hphi_poly : ∀ i : ModeIdx, PolyC3Neumann (S.phiU i) ∧ PolyC3Neumann (S.phiV i) := by
    intro i
    obtain ⟨hsu, hsv⟩ := hphi_sm β hβ hβ_phi' i
    obtain ⟨hcnU, hcnV⟩ := hcl β hβ hβ_cl' i
    have hu_even : ∀ x, S.phiU i (-x) = S.phiU i x := fun x => by unfold FiveModeData.phiU; rw [abs_neg]
    have hv_even : ∀ x, S.phiV i (-x) = S.phiV i x := fun x => by unfold FiveModeData.phiV; rw [abs_neg]
    have hpU0 : ∃ C k, ∀ x ≥ 0, |S.phiU i x| ≤ C * (1 + x) ^ k :=
      ⟨Cmb * a ^ nmb * P, 1, fun x hx => by
        rw [pow_one]; have h1 := (hmb β hβ hβ_mb' i x hx).1; linarith only [h1, abs_nonneg (S.phiV i x)]⟩
    have hpV0 : ∃ C k, ∀ x ≥ 0, |S.phiV i x| ≤ C * (1 + x) ^ k :=
      ⟨Cmb * a ^ nmb * P, 1, fun x hx => by
        rw [pow_one]; have h1 := (hmb β hβ hβ_mb' i x hx).1; linarith only [h1, abs_nonneg (S.phiU i x)]⟩
    have hpU1 : ∃ C k, ∀ x ≥ 0, |deriv (S.phiU i) x| ≤ C * (1 + x) ^ k :=
      ⟨Cmb * a ^ nmb * P ^ 3, 1, fun x hx => by
        rw [pow_one]
        have h1 := (hmb β hβ hβ_mb' i x hx).2
        rcases eq_or_lt_of_le hx with rfl | hpos
        · rw [deriv_even_zero hu_even, abs_zero]
          linarith only [h1, abs_nonneg (phiU1 S i 0), abs_nonneg (phiV1 S i 0)]
        · rw [(hcnU.deriv1 x hpos).deriv]; linarith only [h1, abs_nonneg (phiV1 S i x)]⟩
    have hpV1 : ∃ C k, ∀ x ≥ 0, |deriv (S.phiV i) x| ≤ C * (1 + x) ^ k :=
      ⟨Cmb * a ^ nmb * P ^ 3, 1, fun x hx => by
        rw [pow_one]
        have h1 := (hmb β hβ hβ_mb' i x hx).2
        rcases eq_or_lt_of_le hx with rfl | hpos
        · rw [deriv_even_zero hv_even, abs_zero]
          linarith only [h1, abs_nonneg (phiU1 S i 0), abs_nonneg (phiV1 S i 0)]
        · rw [(hcnV.deriv1 x hpos).deriv]; linarith only [h1, abs_nonneg (phiU1 S i x)]⟩
    -- 2nd derivative identity on `(0, ∞)` from eigen-ODE (`phiU2`, `phiV2`)
    have hd2U_pos : ∀ x > 0, deriv (deriv (S.phiU i)) x =
        ν⁻¹ * (a * x * deriv (S.phiU i) x + (S.eig i - μ + profEvalE ν β x) * S.phiU i x +
          profEvalE ν β x * profF ν β x * S.phiV i x) := by
      intro x hx
      have hde := ClassicalNeumann.deriv_eq hcnU hx
      rw [hde.2, hde.1]
      have hpe := Exact.prof_eval (Φ.PF.coupled β hβ) hx
      unfold phiU2
      rw [hpe.1, hpe.2.1, hpe.2.2]
    have hd2V_pos : ∀ x > 0, deriv (deriv (S.phiV i)) x =
        a * x * deriv (S.phiV i) x + S.eig i * S.phiV i x -
          ν⁻¹ * profEvalE ν β x * S.phiU i x -
          ν⁻¹ * profEvalE ν β x * profF ν β x * S.phiV i x := by
      intro x hx
      have hde := ClassicalNeumann.deriv_eq hcnV hx
      rw [hde.2, hde.1]
      have hpe := Exact.prof_eval (Φ.PF.coupled β hβ) hx
      unfold phiV2
      rw [hpe.1, hpe.2.1]; ring
    -- Extend 2nd derivative identity to `x = 0` by continuity, and differentiate for 3rd derivative on `(0, ∞)`!
    have hsu1 : ContDiff ℝ ∞ (deriv (S.phiU i)) := (contDiff_infty_iff_deriv.mp hsu).2
    have hsv1 : ContDiff ℝ ∞ (deriv (S.phiV i)) := (contDiff_infty_iff_deriv.mp hsv).2
    have hsu2 : ContDiff ℝ ∞ (deriv (deriv (S.phiU i))) := (contDiff_infty_iff_deriv.mp hsu1).2
    have hsv2 : ContDiff ℝ ∞ (deriv (deriv (S.phiV i))) := (contDiff_infty_iff_deriv.mp hsv1).2
    have hd3U_pos : ∀ x > 0, deriv (deriv (deriv (S.phiU i))) x =
        ν⁻¹ * ((a * deriv (S.phiU i) x + a * x * deriv (deriv (S.phiU i)) x) +
          (deriv (profEvalE ν β) x * S.phiU i x + (S.eig i - μ + profEvalE ν β x) * deriv (S.phiU i) x) +
          ((deriv (profEvalE ν β) x * profF ν β x + profEvalE ν β x * deriv (profF ν β) x) * S.phiV i x +
            profEvalE ν β x * profF ν β x * deriv (S.phiV i) x)) := by
      intro x hx
      have hev : deriv (deriv (S.phiU i)) =ᶠ[𝓝 x] fun t =>
          ν⁻¹ * (a * t * deriv (S.phiU i) t + (S.eig i - μ + profEvalE ν β t) * S.phiU i t +
            profEvalE ν β t * profF ν β t * S.phiV i t) := by
        filter_upwards [lt_mem_nhds hx] with t ht using hd2U_pos t ht
      rw [hev.deriv_eq]
      have h1 := ((hasDerivAt_id' x).const_mul a).fun_mul (hsu1.differentiable (by simp) x).hasDerivAt
      have h2 := ((hE_sm.differentiable (by simp) x).hasDerivAt.const_add (S.eig i - μ)).fun_mul
        (hsu.differentiable (by simp) x).hasDerivAt
      have h3 := ((hE_sm.differentiable (by simp) x).hasDerivAt.fun_mul
        (hF_sm.differentiable (by simp) x).hasDerivAt).fun_mul (hsv.differentiable (by simp) x).hasDerivAt
      simpa only [mul_one] using (((h1.fun_add h2).fun_add h3).const_mul ν⁻¹).deriv
    have hd3V_pos : ∀ x > 0, deriv (deriv (deriv (S.phiV i))) x =
        (a * deriv (S.phiV i) x + a * x * deriv (deriv (S.phiV i)) x) +
          S.eig i * deriv (S.phiV i) x -
          (ν⁻¹ * deriv (profEvalE ν β) x * S.phiU i x + ν⁻¹ * profEvalE ν β x * deriv (S.phiU i) x) -
          ((ν⁻¹ * deriv (profEvalE ν β) x * profF ν β x + ν⁻¹ * profEvalE ν β x * deriv (profF ν β) x) * S.phiV i x +
            ν⁻¹ * profEvalE ν β x * profF ν β x * deriv (S.phiV i) x) := by
      intro x hx
      have hev : deriv (deriv (S.phiV i)) =ᶠ[𝓝 x] fun t =>
          a * t * deriv (S.phiV i) t + S.eig i * S.phiV i t -
            ν⁻¹ * profEvalE ν β t * S.phiU i t -
            ν⁻¹ * profEvalE ν β t * profF ν β t * S.phiV i t := by
        filter_upwards [lt_mem_nhds hx] with t ht using hd2V_pos t ht
      rw [hev.deriv_eq]
      have h1 := ((hasDerivAt_id' x).const_mul a).fun_mul (hsv1.differentiable (by simp) x).hasDerivAt
      have h2 := (hsv.differentiable (by simp) x).hasDerivAt.const_mul (S.eig i)
      have h3 := ((hE_sm.differentiable (by simp) x).hasDerivAt.const_mul ν⁻¹).fun_mul
        (hsu.differentiable (by simp) x).hasDerivAt
      have h4 := (((hE_sm.differentiable (by simp) x).hasDerivAt.const_mul ν⁻¹).fun_mul
        (hF_sm.differentiable (by simp) x).hasDerivAt).fun_mul (hsv.differentiable (by simp) x).hasDerivAt
      simpa only [mul_one] using (((h1.fun_add h2).fun_sub h3).fun_sub h4).deriv
    have hpU2 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (S.phiU i)) x| ≤ C * (1 + x) ^ k := by
      obtain ⟨C, k, hC⟩ := poly_const_mul ν⁻¹ (poly_add
        (poly_add (poly_mul (poly_const_mul a poly_id) hpU1)
          (poly_mul (poly_add (poly_const _) hpE0) hpU0))
        (poly_mul (poly_mul hpE0 hpf0) hpV0))
      refine poly_of_bdd_tail hsu2.continuous.continuousOn zero_le_one (C := C) (k := k) fun x hx => ?_
      rw [hd2U_pos x (by linarith only [hx])]; exact hC x (by linarith only [hx])
    have hpV2 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (S.phiV i)) x| ≤ C * (1 + x) ^ k := by
      obtain ⟨C, k, hC⟩ := poly_sub (poly_sub
        (poly_add (poly_mul (poly_const_mul a poly_id) hpV1) (poly_const_mul _ hpV0))
        (poly_mul (poly_const_mul _ hpE0) hpU0))
        (poly_mul (poly_mul (poly_const_mul _ hpE0) hpf0) hpV0)
      refine poly_of_bdd_tail hsv2.continuous.continuousOn zero_le_one (C := C) (k := k) fun x hx => ?_
      rw [hd2V_pos x (by linarith only [hx])]; exact hC x (by linarith only [hx])
    have hpU3 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (deriv (S.phiU i))) x| ≤ C * (1 + x) ^ k := by
      obtain ⟨C, k, hC⟩ := poly_const_mul ν⁻¹ (poly_add
        (poly_add (poly_add (poly_const_mul a hpU1) (poly_mul (poly_const_mul a poly_id) hpU2))
          (poly_add (poly_mul hpE1 hpU0) (poly_mul (poly_add (poly_const _) hpE0) hpU1)))
        (poly_add (poly_mul (poly_add (poly_mul hpE1 hpf0) (poly_mul hpE0 hpf1')) hpV0)
          (poly_mul (poly_mul hpE0 hpf0) hpV1)))
      refine poly_of_bdd_tail ((contDiff_infty_iff_deriv.mp hsu2).2.continuous.continuousOn) zero_le_one
        (C := C) (k := k) fun x hx => ?_
      rw [hd3U_pos x (by linarith only [hx])]; exact hC x (by linarith only [hx])
    have hpV3 : ∃ C k, ∀ x ≥ 0, |deriv (deriv (deriv (S.phiV i))) x| ≤ C * (1 + x) ^ k := by
      obtain ⟨C, k, hC⟩ := poly_sub (poly_sub
        (poly_add (poly_add (poly_const_mul a hpV1) (poly_mul (poly_const_mul a poly_id) hpV2))
          (poly_const_mul _ hpV1))
        (poly_add (poly_mul (poly_const_mul _ hpE1) hpU0) (poly_mul (poly_const_mul _ hpE0) hpU1)))
        (poly_add (poly_mul (poly_add (poly_mul (poly_const_mul _ hpE1) hpf0)
          (poly_mul (poly_const_mul _ hpE0) hpf1')) hpV0)
          (poly_mul (poly_mul (poly_const_mul _ hpE0) hpf0) hpV1))
      refine poly_of_bdd_tail ((contDiff_infty_iff_deriv.mp hsv2).2.continuous.continuousOn) zero_le_one
        (C := C) (k := k) fun x hx => ?_
      rw [hd3V_pos x (by linarith only [hx])]; exact hC x (by linarith only [hx])
    exact ⟨⟨hsu.of_le (by simp), deriv_even_zero hu_even, hpU0, hpU1, hpU2, hpU3⟩,
           ⟨hsv.of_le (by simp), deriv_even_zero hv_even, hpV0, hpV1, hpV2, hpV3⟩⟩
  refine ⟨?_, hFaU_poly, hFaV_poly, hphi_poly⟩
  exact ⟨hE_sm.of_le (by simp), hF_sm.of_le (by simp), hpE0, hpE1, hpf0, hpf1',
    fun i _ => ⟨(hphi_poly i).1.contDiff.of_le (by norm_num), (hphi_poly i).2.contDiff.of_le (by norm_num)⟩,
    fun i _ => ⟨(hphi_poly i).1.poly0, (hphi_poly i).2.poly0⟩,
    fun i _ => ⟨(hphi_poly i).1.poly1, (hphi_poly i).2.poly1⟩⟩

/-! ### 4. Elementary `x2Norm` and `prepFnNorm` / `IsPrepFinite` helpers -/

/-- Exact Minkowski triangle inequality for `x2Norm`. -/
lemma x2Norm_add_le {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) (Ioi 0))
    (h2 : IntegrableOn (fun x => (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) (Ioi 0))
    (hc : IntegrableOn (fun x => (u₁ x * u₂ x + v₁ x * v₂ x) * gw a x) (Ioi 0)) :
    x2Norm a (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      x2Norm a u₁ v₁ + x2Norm a u₂ v₂ := by
  unfold x2Norm
  set I₁ := ∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x
  set I₂ := ∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x
  set Ic := ∫ x in Ioi (0 : ℝ), (u₁ x * u₂ x + v₁ x * v₂ x) * gw a x
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (by positivity) (gw_pos a x).le
  have hI₂ : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (by positivity) (gw_pos a x).le
  -- Cauchy-Schwarz: `Ic ≤ √I₁ * √I₂` via `∀ t : ℝ, 0 ≤ t^2 * I₁ + 2 * t * Ic + I₂`
  have hCS : Ic ≤ √I₁ * √I₂ := by
    have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * I₁ + 2 * t * Ic + I₂ := by
      intro t
      have hcomb : IntegrableOn (fun x => ((t * u₁ x + u₂ x) ^ 2 + (t * v₁ x + v₂ x) ^ 2) * gw a x) (Ioi 0) := by
        have h : IntegrableOn (fun x => t ^ 2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
            2 * t * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x) +
            (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) (Ioi 0) :=
          ((h1.const_mul (t ^ 2)).add (hc.const_mul (2 * t))).add h2
        refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi; ring
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), ((t * u₁ x + u₂ x) ^ 2 + (t * v₁ x + v₂ x) ^ 2) * gw a x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le
      have h12 : Integrable (fun x => t ^ 2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
          2 * t * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x)) (volume.restrict (Ioi 0)) :=
        (h1.const_mul (t ^ 2)).add (hc.const_mul (2 * t))
      have heq : (∫ x in Ioi (0 : ℝ), ((t * u₁ x + u₂ x) ^ 2 + (t * v₁ x + v₂ x) ^ 2) * gw a x) =
          t ^ 2 * I₁ + 2 * t * Ic + I₂ := by
        calc _ = ∫ x in Ioi (0 : ℝ),
              ((t ^ 2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
                2 * t * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x)) +
                (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
          _ = (∫ x in Ioi (0 : ℝ), (t ^ 2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
                2 * t * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x))) + I₂ :=
              integral_add h12 h2
          _ = t ^ 2 * I₁ + 2 * t * Ic + I₂ := by
              rw [integral_add (h1.const_mul _) (hc.const_mul _),
                integral_const_mul, integral_const_mul]
      linarith only [hnn, heq]
    by_cases hI1_0 : I₁ = 0
    · rw [hI1_0, Real.sqrt_zero, zero_mul]
      by_contra hpos; push Not at hpos
      have := hq (-(I₂ + 1) / (2 * Ic))
      rw [hI1_0, mul_zero, zero_add] at this
      have h1 : 2 * (-(I₂ + 1) / (2 * Ic)) * Ic = -(I₂ + 1) := by field_simp [hpos.ne']
      linarith only [this, h1]
    · have hI1_pos : 0 < I₁ := lt_of_le_of_ne hI₁ (Ne.symm hI1_0)
      have hdisc := hq (-Ic / I₁)
      have hsimp : (-Ic / I₁) ^ 2 * I₁ + 2 * (-Ic / I₁) * Ic + I₂ = I₂ - Ic ^ 2 / I₁ := by
        field_simp [hI1_pos.ne']; ring
      rw [hsimp] at hdisc
      have hsq : Ic ^ 2 ≤ I₁ * I₂ := by
        have := mul_le_mul_of_nonneg_right hdisc hI1_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hI1_pos.ne'] at this; linarith only [this]
      calc Ic ≤ |Ic| := le_abs_self Ic
        _ = √(Ic ^ 2) := (Real.sqrt_sq_eq_abs Ic).symm
        _ ≤ √(I₁ * I₂) := Real.sqrt_le_sqrt hsq
        _ = √I₁ * √I₂ := Real.sqrt_mul hI₁ I₂
  have h1c : Integrable (fun x => (u₁ x ^ 2 + v₁ x ^ 2) * gw a x +
      2 * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x)) (volume.restrict (Ioi 0)) :=
    h1.add (hc.const_mul 2)
  have hexp : (∫ x in Ioi (0 : ℝ), ((u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2) * gw a x) =
      I₁ + 2 * Ic + I₂ := by
    calc _ = ∫ x in Ioi (0 : ℝ), (((u₁ x ^ 2 + v₁ x ^ 2) * gw a x +
            2 * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x)) + (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
      _ = (∫ x in Ioi (0 : ℝ), ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x +
            2 * ((u₁ x * u₂ x + v₁ x * v₂ x) * gw a x))) + I₂ :=
          integral_add h1c h2
      _ = I₁ + 2 * Ic + I₂ := by rw [integral_add h1 (hc.const_mul 2), integral_const_mul]
  rw [hexp, Real.sqrt_le_left (by positivity)]
  have hsq1 := Real.sq_sqrt hI₁
  have hsq2 := Real.sq_sqrt hI₂
  nlinarith only [hCS, hsq1, hsq2]

/-- Scaling identity for `x2Norm`. -/
lemma x2Norm_const_mul (a c : ℝ) (u v : ℝ → ℝ) :
    x2Norm a (fun x => c * u x) (fun x => c * v x) = |c| * x2Norm a u v := by
  unfold x2Norm
  have heq : (∫ x in Ioi (0 : ℝ), ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x) =
      c ^ 2 * ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Integrability of `(u² + v²) * gw a` and `(u₁ u₂ + v₁ v₂) * gw a` from `ContinuousOn` + polynomial growth. -/
lemma integrableOn_sq_gw_of_poly {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hpu : ∃ C k, ∀ x ≥ 0, |u x| ≤ C * (1 + x) ^ k)
    (hpv : ∃ C k, ∀ x ≥ 0, |v x| ≤ C * (1 + x) ^ k) :
    IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
  obtain ⟨C, k, hC⟩ := poly_add (poly_mul hpu hpu) (poly_mul hpv hpv)
  have hdom : IntegrableOn (fun x : ℝ => C * (1 + x) ^ k * gw a x) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => C * ((1 + x) ^ (k : ℝ) * gw a x)) (Ioi 0) :=
      (integrableOn_poly_gw' (r := (k : ℝ)) (b := a) (by positivity) ha).const_mul C
    refine h0.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast]; ring
  refine hdom.mono' (((hu.mono Ioi_subset_Ici_self).pow 2 |>.add
    ((hv.mono Ioi_subset_Ici_self).pow 2) |>.mul (continuous_gw a).continuousOn).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
  have h1 := hC x (mem_Ioi.mp hx).le
  rw [show u x * u x + v x * v x = u x ^ 2 + v x ^ 2 by ring, abs_of_nonneg (by positivity)] at h1
  exact mul_le_mul_of_nonneg_right h1 (gw_pos a x).le

lemma integrableOn_cross_gw_of_poly {a : ℝ} (ha : 0 < a) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Ici 0)) (hv₁ : ContinuousOn v₁ (Ici 0))
    (hu₂ : ContinuousOn u₂ (Ici 0)) (hv₂ : ContinuousOn v₂ (Ici 0))
    (hpu₁ : ∃ C k, ∀ x ≥ 0, |u₁ x| ≤ C * (1 + x) ^ k)
    (hpv₁ : ∃ C k, ∀ x ≥ 0, |v₁ x| ≤ C * (1 + x) ^ k)
    (hpu₂ : ∃ C k, ∀ x ≥ 0, |u₂ x| ≤ C * (1 + x) ^ k)
    (hpv₂ : ∃ C k, ∀ x ≥ 0, |v₂ x| ≤ C * (1 + x) ^ k) :
    IntegrableOn (fun x => (u₁ x * u₂ x + v₁ x * v₂ x) * gw a x) (Ioi 0) := by
  obtain ⟨C, k, hC⟩ := poly_add (poly_mul hpu₁ hpu₂) (poly_mul hpv₁ hpv₂)
  have hdom : IntegrableOn (fun x : ℝ => C * (1 + x) ^ k * gw a x) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => C * ((1 + x) ^ (k : ℝ) * gw a x)) (Ioi 0) :=
      (integrableOn_poly_gw' (r := (k : ℝ)) (b := a) (by positivity) ha).const_mul C
    refine h0.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast]; ring
  refine hdom.mono' ((((hu₁.mono Ioi_subset_Ici_self).mul (hu₂.mono Ioi_subset_Ici_self)).add
    ((hv₁.mono Ioi_subset_Ici_self).mul (hv₂.mono Ioi_subset_Ici_self)) |>.mul
    (continuous_gw a).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x)]
  exact mul_le_mul_of_nonneg_right (hC x (mem_Ioi.mp hx).le) (gw_pos a x).le

/-- General polynomial tail Gaussian `L²` bound: if `u, v` vanish on `(0, X₀)` and satisfy
`|u x| + |v x| ≤ M * (1 + x) ^ k` for `x ≥ X₀` (with `a ≥ 1`, `X₀ ≥ 0`), then
`x2Norm a u v ≤ M * (1 + X₀) ^ k * √(∫₀^∞ (1 + t)^(2k) gw 1 t dt) * √(gw a X₀)`. -/
lemma x2Norm_tail_poly_le {a X₀ M : ℝ} (k : ℕ) (ha : 1 ≤ a) (hX₀ : 0 ≤ X₀) (hM : 0 ≤ M)
    {u v : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hzero : ∀ x ∈ Ioo 0 X₀, u x = 0 ∧ v x = 0)
    (hbd : ∀ x ≥ X₀, |u x| + |v x| ≤ M * (1 + x) ^ k) :
    x2Norm a u v ≤ M * (1 + X₀) ^ k *
      √(∫ t in Ioi (0 : ℝ), (1 + t) ^ (2 * k) * gw 1 t) * √(gw a X₀) := by
  have ha0 : 0 < a := by linarith only [ha]
  set Ik : ℝ := ∫ t in Ioi (0 : ℝ), (1 + t) ^ (2 * k) * gw 1 t
  have hIk_int : IntegrableOn (fun t : ℝ => (1 + t) ^ (2 * k) * gw 1 t) (Ioi 0) :=
    integrableOn_one_add_pow_gw1 (2 * k)
  have hIk_nn : 0 ≤ Ik := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp ht]) _) (gw_pos 1 t).le
  -- Shift by `X₀`: for `x ≥ X₀`, `1 + x ≤ (1 + X₀) * (1 + (x - X₀))` and `gw a x ≤ gw a X₀ * gw 1 (x - X₀)`
  have hmp : MeasurePreserving (fun x : ℝ => x - X₀) volume volume :=
    measurePreserving_sub_right volume X₀
  have hpre : (fun x : ℝ => x - X₀) ⁻¹' Ioi (0 : ℝ) = Ioi X₀ := by ext x; simp
  have hcomp_int : IntegrableOn (fun x : ℝ => (1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀)) (Ioi X₀) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight X₀).measurableEmbedding).mpr hIk_int
  have hshift_int : IntegrableOn (fun x : ℝ => M ^ 2 * (1 + X₀) ^ (2 * k) * gw a X₀ *
      ((1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀))) (Ioi X₀) :=
    hcomp_int.const_mul _
  have hle_int : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) ≤
      M ^ 2 * (1 + X₀) ^ (2 * k) * Ik * gw a X₀ := by
    have hdom_zero : ∫ x in Ioo (0 : ℝ) X₀, (u x ^ 2 + v x ^ 2) * gw a x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [(hzero x hx).1, (hzero x hx).2]; simp
    have hpt_tail : ∀ x ∈ Ioi X₀,
        (u x ^ 2 + v x ^ 2) * gw a x ≤
          M ^ 2 * (1 + X₀) ^ (2 * k) * gw a X₀ * ((1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀)) := by
      intro x hx
      have hxX : X₀ ≤ x := (mem_Ioi.mp hx).le
      have hx0 : 0 ≤ x := hX₀.trans hxX
      have ht0 : 0 ≤ x - X₀ := sub_nonneg.mpr hxX
      have hsq : u x ^ 2 + v x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * k) := by
        have h1 := hbd x hxX
        have h2 : u x ^ 2 + v x ^ 2 ≤ (|u x| + |v x|) ^ 2 := by
          rw [add_sq, sq_abs, sq_abs]; nlinarith only [abs_nonneg (u x), abs_nonneg (v x)]
        have h3 : (|u x| + |v x|) ^ 2 ≤ (M * (1 + x) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, ← pow_mul, mul_comm k 2] at h3
        exact h2.trans h3
      have h1x : 1 + x ≤ (1 + X₀) * (1 + (x - X₀)) := by nlinarith only [hX₀, ht0]
      have h1xp : (1 + x) ^ (2 * k) ≤ (1 + X₀) ^ (2 * k) * (1 + (x - X₀)) ^ (2 * k) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hx0]) h1x _
      have hgw : gw a x ≤ gw a X₀ * gw 1 (x - X₀) := by
        unfold gw
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq' : x ^ 2 = X₀ ^ 2 + 2 * X₀ * (x - X₀) + (x - X₀) ^ 2 := by ring
        have h1 : 1 * (x - X₀) ^ 2 ≤ a * (x - X₀) ^ 2 :=
          mul_le_mul_of_nonneg_right ha (sq_nonneg (x - X₀))
        have h2 : 0 ≤ a * (2 * X₀ * (x - X₀)) := by positivity
        nlinarith only [hsq', h1, h2]
      calc (u x ^ 2 + v x ^ 2) * gw a x
          ≤ (M ^ 2 * (1 + x) ^ (2 * k)) * (gw a X₀ * gw 1 (x - X₀)) :=
            mul_le_mul hsq hgw (gw_pos a x).le (by positivity)
        _ ≤ (M ^ 2 * ((1 + X₀) ^ (2 * k) * (1 + (x - X₀)) ^ (2 * k))) *
              (gw a X₀ * gw 1 (x - X₀)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1xp (sq_nonneg M))
              (mul_nonneg (gw_pos a X₀).le (gw_pos 1 _).le)
        _ = M ^ 2 * (1 + X₀) ^ (2 * k) * gw a X₀ *
              ((1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀)) := by ring
    have hint_tail : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi X₀) := by
      refine hshift_int.mono' (((hu.mono fun x hx => hX₀.trans (mem_Ioi.mp hx).le).pow 2 |>.add
        ((hv.mono fun x hx => hX₀.trans (mem_Ioi.mp hx).le).pow 2) |>.mul
        (continuous_gw a).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
      exact hpt_tail x hx
    have hsplit : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x =
        ∫ x in Ioi X₀, (u x ^ 2 + v x ^ 2) * gw a x := by
      have hunion : Ioi (0 : ℝ) =ᵐ[volume] Ioo (0 : ℝ) X₀ ∪ Ioi X₀ := by
        have h1 : (Ioi (0 : ℝ) : Set ℝ) \ (Ioo (0 : ℝ) X₀ ∪ Ioi X₀) ⊆ {X₀} := by
          intro x hx
          simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
          have hle : x ≤ X₀ := hx.2.2
          have hge : X₀ ≤ x := hx.2.1 hx.1
          exact mem_singleton_iff.mpr (le_antisymm hle hge)
        have h2 : (Ioo (0 : ℝ) X₀ ∪ Ioi X₀) \ Ioi (0 : ℝ) = ∅ := by
          ext x
          simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
          rintro (⟨h, _⟩ | h)
          · exact h
          · exact lt_of_le_of_lt hX₀ h
        refine ae_eq_set.mpr ⟨measure_mono_null h1 (by simp), by rw [h2]; simp⟩
      have hint_oo : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioo 0 X₀) := by
        refine (integrableOn_zero (μ := volume) (s := Ioo 0 X₀)).congr_fun (fun x hx => ?_) measurableSet_Ioo
        rw [(hzero x hx).1, (hzero x hx).2]; simp
      have hdisj : Disjoint (Ioo (0 : ℝ) X₀) (Ioi X₀) :=
        disjoint_left.mpr fun x (hx1 : x ∈ Ioo 0 X₀) (hx2 : x ∈ Ioi X₀) => not_lt.mpr hx1.2.le hx2
      rw [setIntegral_congr_set hunion,
        setIntegral_union hdisj measurableSet_Ioi hint_oo hint_tail, hdom_zero, zero_add]
    have hshift_eq : ∫ x in Ioi X₀, (1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀) = Ik := by
      rw [← hpre]
      exact hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight X₀).measurableEmbedding
        (fun t => (1 + t) ^ (2 * k) * gw 1 t) (Ioi 0)
    rw [hsplit]
    calc ∫ x in Ioi X₀, (u x ^ 2 + v x ^ 2) * gw a x
        ≤ ∫ x in Ioi X₀, M ^ 2 * (1 + X₀) ^ (2 * k) * gw a X₀ *
            ((1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀)) :=
          setIntegral_mono_on hint_tail hshift_int measurableSet_Ioi hpt_tail
      _ = M ^ 2 * (1 + X₀) ^ (2 * k) * gw a X₀ *
            ∫ x in Ioi X₀, (1 + (x - X₀)) ^ (2 * k) * gw 1 (x - X₀) := integral_const_mul _ _
      _ = M ^ 2 * (1 + X₀) ^ (2 * k) * gw a X₀ * Ik := by rw [hshift_eq]
      _ = M ^ 2 * (1 + X₀) ^ (2 * k) * Ik * gw a X₀ := by ring
  unfold x2Norm
  calc √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
      ≤ √(M ^ 2 * (1 + X₀) ^ (2 * k) * Ik * gw a X₀) := Real.sqrt_le_sqrt hle_int
    _ = M * (1 + X₀) ^ k * √Ik * √(gw a X₀) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM,
          show (1 + X₀) ^ (2 * k) = ((1 + X₀) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
          Real.sqrt_sq (pow_nonneg (by linarith only [hX₀]) k)]

/-- Combined `IsPrepFinite` + `prepFnNorm` bound from the three seminorm pieces. -/
lemma isPrepFinite_and_prepFnNorm_le {a P H J Kc A S T : ℝ} {gu gv : ℝ → ℝ} (hP : 0 ≤ P)
    (hX : x2Norm a gu gv ≤ A)
    (hS : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ S)
    (hT : ∀ x ≥ cutPoint Kc P, (1 + x) ^ (-J) * |gu x| ≤ T) :
    IsPrepFinite P J Kc gu gv ∧ prepFnNorm a P H J Kc gu gv ≤ √P * A + S + P ^ H * T :=
  ⟨⟨⟨S, hS⟩, ⟨T, hT⟩⟩, prepNorm_le hP hX hS hT⟩

end ThermoBlowup.Dyn.Final.F
