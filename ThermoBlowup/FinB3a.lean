/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 3a): N4 Repaired Bundle & B2 Headline `uc8:fast` (`uc8_fast_final`)

Provides:
1. `defaultCutsData : CutsData` (concrete witness for extracting cut-free `KernelWindow.frozenKer`).
2. `isPrepFinite_zero` (2-line `IsPrepFinite` for `(0, 0)`).
3. `fasttransferv4_contour_boundedM_final PF M₀` and `fasttransferv4_contour_boundedM_final_proved`,
   combining Track S (`FinS2a.part1`, `FinS2a.part2_boundedM`, `FinS2b.part4`) with Track M
   (`FinM6.fasttransferv4_contour_part3_pack`, sup-norm repaired).
4. **B2 Headline `uc8:fast`**: `uc8_fast_final_of`, `uc8_fast_continuous_final_of`,
   `uc8_fast_final : uc8_fast_statement' Φ.PF C`, and `uc8_fast_continuous_final`, using
   `FinM6.uc8_fast_gamma_part_of_supNorm` (unconditional for every `Φ : FinalData ν wPin` and
   every `C : CutsData`, zero `KernelWindow` or cut conditions required).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.FinK5
import ThermoBlowup.FinM6
import ThermoBlowup.FinS2a
import ThermoBlowup.FinS2b
import ThermoBlowup.DynVIIB3b

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

/-! ### 1. Shared utilities (`defaultCutsData`, `isPrepFinite_zero`, `fasttransferv4_contour_boundedM_final`) -/

/-- Concrete `CutsData` witness (used only to extract cut-independent fields of `KernelWindow`). -/
noncomputable def defaultCutsData : CutsData where
  H := 6
  Jsp := 4
  H0 := 8
  Xc := 10
  Jf := 6
  Kf := 1
  kL := 5
  kR := 6
  K0 := 5
  K1 := 6
  Kh := 5
  Kg := 6
  Kc := 1
  Kin := 200
  M := 210
  Kout := 8 * (200 + |innerC0| + 1)
  K := 8 * (200 + |innerC0| + 1) + 1000
  R := 1
  Kminus := 1
  Kplus := 2
  hH := le_rfl
  hJsp := le_rfl
  hH0 := le_rfl
  hXc_pos := by norm_num
  hXc_sq := by norm_num
  hJf := le_rfl
  hKf := by norm_num
  hkL := by norm_num
  hkLR := by norm_num
  hK0 := by norm_num
  hK01 := by norm_num
  hKh := by norm_num
  hKhg := by norm_num
  hKc := by norm_num
  hKin_gt_K1 := by norm_num
  hKin_gt_Kg := by norm_num
  hKin_gt_kR := by norm_num
  hKin_gt_prof := by norm_num
  hM_pos := by norm_num
  hM_gt_Kin := by norm_num
  hM_gt_Kc := by norm_num
  hKout_eq := rfl
  hK_ge_out := by linarith
  hK_ge_M := by have := abs_nonneg innerC0; linarith
  hK_ge_Kf := by have := abs_nonneg innerC0; linarith
  hR_pos := by norm_num
  hKminus_pos := by norm_num
  hKmp := by norm_num

/-- Trivial `IsPrepFinite` for the zero pair `(0, 0)`. -/
lemma isPrepFinite_zero (P J K : ℝ) :
    IsPrepFinite P J K (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) :=
  ⟨⟨0, fun _ _ => by simp⟩, ⟨0, fun _ _ => by simp⟩⟩

/-- Combined SEAMS S12-repaired `Need.fasttransferv4_contour` at bounded strip width `M₀ > 0`,
joining Track S's bounded-`M` part (2) (`FinS2a`) and parts (1), (4) (`FinS2a`, `FinS2b`) with
Track M's sup-norm-repaired part (3) (`FinM6`). -/
def fasttransferv4_contour_boundedM_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (M₀ : ℝ) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cfast Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cfast ∧ 0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      let F0dot := fun x => refDot (fun β' => refF0U ν β' x) β
      (∀ ζ ∈ Metric.sphere (S.eig .fast : ℂ) (S.rad .fast), ‖D.res ζ‖ ≤ Cfast * P ^ (-2 : ℝ)) ∧
      (|refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, M ≤ M₀ → ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)) ∧
      ((∀ j ∈ unstableModes, ContDiff ℝ ∞ (S.phiU j) ∧ ContDiff ℝ ∞ (S.phiV j)) ∧
        ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β) ∧
        (∀ j ∈ unstableModes, ∀ u v : ℝ → ℝ,
          (S.psi j (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).im = 0) ∧
        (let LdotPhiF : H2Space a :=
          (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)),
           R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)))
         let nSqFn : ℝ → ℝ := fun β' =>
           if h : βmin ≤ β' then
             ‖((PF.five β' h).phi .fast : H2Space (refA ν β')).1‖ ^ 2 +
             ‖((PF.five β' h).phi .fast : H2Space (refA ν β')).2‖ ^ 2
           else 0
         ((‖(S.phi .fast : H2Space a).1‖ = 1 ∧
           2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re +
             modeGamma PF β .fast) =
             (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiU .fast x) ^ 2) ∨
          (‖(S.phi .fast : H2Space a).2‖ = 1 ∧
           2 * ((inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
             modeGamma PF β .fast) =
             (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiV .fast x) ^ 2)) ∧
         (DifferentiableAt ℝ nSqFn β ∧
          2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
                inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
               modeGamma PF β .fast * nSqFn β) =
            (refDot (refA ν) β / 2) *
              x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2 +
            refDot nSqFn β)) ∧
        (∀ j ∈ frameModes,
          S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
            (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) =
            (2 * a - S.eig j) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j F0dot (fun _ => 0)) ∧
        xNorm a F0dot + xNorm a (refFaDotU ν β) + xNorm a (refFaDotV ν β) ≤ Npar.eval a * P) ∧
      ((∀ i ∈ centralModes, ‖S.psi i‖ ≤ Npar.eval a ∧ |S.pinCoeff i| ≤ Npar.eval a / P ∧
          ∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖) ∧
        x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
          x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
          Npar.eval a * P ∧
        (∀ x ≥ 0, |refF0U ν β x| ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2) ∧
        D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
          ((2 * a : ℝ) : ℂ) • refColAt ν β a +
            ((2 * μ : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0))

/-- Unconditional assembly of `fasttransferv4_contour_boundedM_final Φ.PF M₀` for every
`Φ : FinalData ν wPin` and every `M₀ > 0`, from Tracks M & S. -/
theorem fasttransferv4_contour_boundedM_final_proved {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    fasttransferv4_contour_boundedM_final Φ.PF M₀ := by
  intro hν23 hν1
  obtain ⟨Cfast, β1, hCfast, hβ1, hp1⟩ := S.fasttransferv4_contour_part1_final Φ hν23 hν1
  obtain ⟨Cpar, N2, β2, hCpar, hβ2, hp2⟩ := S.fasttransferv4_contour_part2_boundedM_proved Φ hM₀ hν23 hν1
  obtain ⟨N3, β3, hβ3, hp3⟩ := M.fasttransferv4_contour_part3_pack (M.SmoothPack.ofFinal Φ)
  obtain ⟨N4, β4, hβ4, hp4⟩ := S.fasttransferv4_contour_part4_final Φ hν23 hν1
  obtain ⟨βsc, _, hsc⟩ := ref_profile_scales (by linarith only [hν23]) hν1
  let Npar : PosPoly := (N2.add N3).add N4
  let βstar : ℝ := max (max (max β1 β2) (max β3 β4)) βsc
  refine ⟨Cfast, Cpar, Npar, βstar, hCfast, hCpar,
    hβ1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β hβ hge => ?_⟩
  have hb1 : β1 ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hge
  have hb2 : β2 ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hge
  have hb3 : β3 ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hge
  have hb4 : β4 ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hge
  have hbsc : βsc ≤ β := (le_max_right _ _).trans hge
  have ha0 : 0 < refA ν β := by linarith only [(hsc β hbsc).1]
  have hP0 : 0 < refP ν β := by linarith only [(hsc β hbsc).2.2.2.2.1]
  have hP1 : 1 ≤ refP ν β := by linarith only [(hsc β hbsc).2.2.2.2.1]
  have hN2_le : N2.eval (refA ν β) ≤ Npar.eval (refA ν β) := by
    simp only [Npar, PosPoly.eval_add]; linarith only [N3.eval_nonneg ha0.le, N4.eval_nonneg ha0.le]
  have hN3_le : N3.eval (refA ν β) ≤ Npar.eval (refA ν β) := by
    simp only [Npar, PosPoly.eval_add]; linarith only [N2.eval_nonneg ha0.le, N4.eval_nonneg ha0.le]
  have hN4_le : N4.eval (refA ν β) ≤ Npar.eval (refA ν β) := by
    simp only [Npar, PosPoly.eval_add]; linarith only [N2.eval_nonneg ha0.le, N3.eval_nonneg ha0.le]
  obtain ⟨hμd, hmE, hmEf, hglob, hstrip, hcold, hhot⟩ := hp2 β hβ hb2
  obtain ⟨hsm, hFaU, hFaV, hF0U, hpsiIm, hgauge, hLdotFa, hFdot⟩ := hp3 β hβ hb3
  obtain ⟨hcen, hwt, hF0pt, hLFa⟩ := hp4 β hβ hb4
  have hE_nn : ∀ x : ℝ, 0 ≤ profEvalE ν β x := fun x => (Real.exp_pos _).le
  -- Even cleaner: directly use `hN2_le` on `hhot`: note `0 ≤ N2.eval a * P * (1 + x) * E x * f x` follows from `0 ≤ |Efdot x| ≤ ...`!
  refine ⟨hp1 β hβ hb1,
    ⟨hμd, hmE, hmEf,
      fun x hx => (hglob x hx).trans (mul_le_mul_of_nonneg_right hN2_le (sq_nonneg _)),
      fun M hM hMM x hx hη => ⟨(hstrip M hM hMM x hx hη).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2_le
            (add_nonneg zero_le_one (mul_nonneg hM.le (Real.log_nonneg hP1)))) (hE_nn x)),
        (hstrip M hM hMM x hx hη).2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2_le
            (add_nonneg zero_le_one (mul_nonneg hM.le (Real.log_nonneg hP1)))) (hE_nn x))⟩,
      fun K hK x hx => ⟨(hcold K hK x hx).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2_le hP0.le) (hE_nn x)),
        (hcold K hK x hx).2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2_le (sq_nonneg _)) (hE_nn x))⟩,
      fun x hx => ⟨(hhot x hx).1.trans (mul_le_mul_of_nonneg_right hN2_le (hE_nn x)),
        by
          have hh := (hhot x hx).2
          have hnn : 0 ≤ N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x :=
            (abs_nonneg _).trans hh
          have hN2p : 0 < N2.eval (refA ν β) := N2.eval_pos ha0.le
          have hfac : 0 ≤ refP ν β * (1 + x) * profEvalE ν β x * profF ν β x := by
            have h1 : 0 ≤ N2.eval (refA ν β) * (refP ν β * (1 + x) * profEvalE ν β x * profF ν β x) := by
              linarith only [hnn]
            exact nonneg_of_mul_nonneg_right h1 hN2p
          calc |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β|
              ≤ N2.eval (refA ν β) * (refP ν β * (1 + x) * profEvalE ν β x * profF ν β x) := by linarith only [hh]
            _ ≤ Npar.eval (refA ν β) * (refP ν β * (1 + x) * profEvalE ν β x * profF ν β x) :=
                mul_le_mul_of_nonneg_right hN2_le hfac
            _ = Npar.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x := by ring⟩⟩,
    ⟨hsm, hFaU, hFaV, hF0U, hpsiIm, hgauge, hLdotFa,
      hFdot.trans (mul_le_mul_of_nonneg_right hN3_le hP0.le)⟩,
    ⟨fun i hi => ⟨(hcen i hi).1.trans hN4_le,
        (hcen i hi).2.1.trans (div_le_div_of_nonneg_right hN4_le hP0.le),
        fun h => ((hcen i hi).2.2 h).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN4_le hP0.le) (norm_nonneg h))⟩,
      hwt.trans (mul_le_mul_of_nonneg_right hN4_le hP0.le),
      fun x hx => (hF0pt x hx).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN4_le (sq_nonneg _)) (sq_nonneg _)),
      hLFa⟩⟩

/-! ### 2. B2 Headline: `uc8:fast` (`uc8_fast_final` & `uc8_fast_continuous_final`) -/

section FastFinal

/-- Asymptotic `β`-threshold package for `uc8_fast_of`. -/
private lemma uc8_fast_thresholds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (C : CutsData)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (Np Nfive Npar : PosPoly)
    (Cf cf ηh Ω₁ βfive βfast βreg βsc : ℝ)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hΩ₁ : 0 < Ω₁)
    (hreg_all : ∀ β ≥ βreg, β ≤ refP ν β)
    (hsc_all : ∀ β ≥ βsc,
      50000 ≤ refA ν β ∧ Real.log β ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧
      Real.exp (refA ν β / 2) ≤ refP ν β ∧ Real.log (refP ν β) ≤ refA ν β) :
    ∃ β0 : ℝ, βmin ≤ β0 ∧ ∀ β ≥ β0,
      βfive ≤ β ∧ βfast ≤ β ∧ βreg ≤ β ∧ βsc ≤ β ∧
      10 ≤ Real.log (refP ν β) ∧
      Cf * (refP ν β) ^ (1 - C.K) ≤ 1 ∧
      ηh ≤ C.K * Real.log (refP ν β) ∧
      Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1 ∧
      Real.exp (-(cf * refP ν β)) ≤ min 1 (Ω₁ * (refP ν β) ^ 2 / 32) ∧
      4 * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β ∧
      refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2 ∧
      8 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2 ∧
      Nfive.eval (refA ν β) / refP ν β ≤ Ω₁ / 2 ∧
      4 * (|innerC0| + 1) ≤ refP ν β ∧
      4 * |∫ η, wPin η * deriv innerTheta η|⁻¹ * Np.eval (refA ν β) * (∫ η, |wPin η|) ≤ refP ν β ∧
      Np.eval (refA ν β) ≤ refP ν β ∧
      Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
        (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤ 1 / 4 ∧
      (7 * Real.log (refP ν β) - innerC0) ≤ (C.K * Real.log (refP ν β) - innerC0) ∧
      0 ≤ C.K * Real.log (refP ν β) - innerC0 := by
  have hCM10 : 10 ≤ C.M := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
  have hCK10 : 10 ≤ C.K := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
    linarith [abs_nonneg innerC0]
  set d0 := |∫ η, wPin η * deriv innerTheta η|
  set W1 := ∫ η, |wPin η|
  have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
  have hNfive1 : 0 < Nfive.eval 1 := Nfive.eval_pos zero_le_one
  have hlim_a : Tendsto (refA ν) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨βsc, fun β hβ => (hsc_all β hβ).2.1⟩) Real.tendsto_log_atTop
  have hlim_P : Tendsto (refP ν) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨βreg, hreg_all⟩) tendsto_id
  set D_dom : ℕ := max (2 * Np.deg + 4) (max (Nfive.deg + 4) (Npar.deg + 4))
  set M1_dom : ℝ := 4 * d0⁻¹ * Np.eval 1 * W1 + 4 * Np.eval 1 + 4 * Nfive.eval 1 / Ω₁ + 100
  set M2_dom : ℝ := 4 * (C.M + C.K + |innerC0| + |ηh| + 10) * (1 + Np.eval 1) * (1 + C.K) ^ Np.deg
  set M3_dom : ℝ := 4 * Cf * Real.exp (cf * |ηh|) + 64 / Ω₁ + 100
  set M_dom : ℝ := max (max M1_dom M2_dom) M3_dom
  have hM_dom_pos : 0 < M_dom :=
    lt_of_lt_of_le (show 0 < M3_dom by unfold M3_dom; positivity) (le_max_right _ _)
  obtain ⟨A0, _, hA0_all⟩ := exists_A0_dom (M := M_dom) hM_dom_pos D_dom (cf := min cf (1 / 4))
    (H := C.K + 4) (by positivity) (by linarith only [hCK10])
  have hP_large : ∀ R : ℝ, ∀ᶠ β in atTop, R ≤ refP ν β := fun R =>
    hlim_P.eventually (Filter.eventually_ge_atTop R)
  have ha_large : ∀ R : ℝ, ∀ᶠ β in atTop, R ≤ refA ν β := fun R =>
    hlim_a.eventually (Filter.eventually_ge_atTop R)
  have hlogP_large : ∀ R : ℝ, ∀ᶠ β in atTop, R ≤ Real.log (refP ν β) := fun R =>
    (Real.tendsto_log_atTop.comp hlim_P).eventually (Filter.eventually_ge_atTop R)
  have h1 : ∀ᶠ β in atTop, Cf * (refP ν β) ^ (1 - C.K) ≤ 1 := by
    have ht : Tendsto (fun P : ℝ => Cf * P ^ (1 - C.K)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show (0 : ℝ) < C.K - 1 by linarith only [hCK10])).const_mul Cf
          |>.congr (fun P => by congr 2; ring)
    exact (ht.comp hlim_P).eventually (Iic_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ β in atTop, Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ => Cf * Real.exp (-(cf * (C.K * x - ηh)))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => -(cf * (C.K * x - ηh))) atTop atBot := by
        have h1' : Tendsto (fun x : ℝ => C.K * x - ηh) atTop atTop :=
          (tendsto_id.const_mul_atTop (by linarith only [hCK10])).atTop_add tendsto_const_nhds
        exact tendsto_neg_atTop_atBot.comp (h1'.const_mul_atTop hcf)
      have hcomp : Tendsto (fun x : ℝ => Real.exp (-(cf * (C.K * x - ηh)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa only [mul_zero] using hcomp.const_mul Cf
    exact (ht.comp (Real.tendsto_log_atTop.comp hlim_P)).eventually (Iic_mem_nhds zero_lt_one)
  have h3 : ∀ᶠ β in atTop, Real.exp (-(cf * refP ν β)) ≤ min 1 (Ω₁ * (refP ν β) ^ 2 / 32) := by
    filter_upwards [hP_large (max 1 (√(32 / Ω₁))), hlogP_large 0] with β hP _
    have hP1 : 1 ≤ refP ν β := le_trans (le_max_left _ _) hP
    have hΩ : 1 ≤ Ω₁ * (refP ν β) ^ 2 / 32 := by
      have hs : √(32 / Ω₁) ≤ refP ν β := le_trans (le_max_right _ _) hP
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32), one_mul, ← div_le_iff₀' hΩ₁]; exact hsq
    rw [min_eq_left hΩ]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [hcf, hP1])
  have hev : ∀ᶠ β in atTop,
      βmin ≤ β ∧ βfive ≤ β ∧ βfast ≤ β ∧ βreg ≤ β ∧ βsc ≤ β ∧
      10 ≤ Real.log (refP ν β) ∧
      Cf * (refP ν β) ^ (1 - C.K) ≤ 1 ∧
      ηh ≤ C.K * Real.log (refP ν β) ∧
      Cf * Real.exp (-(cf * (C.K * Real.log (refP ν β) - ηh))) ≤ 1 ∧
      Real.exp (-(cf * refP ν β)) ≤ min 1 (Ω₁ * (refP ν β) ^ 2 / 32) ∧
      4 * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β ∧
      refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2 ∧
      8 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2 ∧
      Nfive.eval (refA ν β) / refP ν β ≤ Ω₁ / 2 ∧
      4 * (|innerC0| + 1) ≤ refP ν β ∧
      4 * d0⁻¹ * Np.eval (refA ν β) * W1 ≤ refP ν β ∧
      Np.eval (refA ν β) ≤ refP ν β ∧
      Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
        (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤ 1 / 4 ∧
      (7 * Real.log (refP ν β) - innerC0) ≤ (C.K * Real.log (refP ν β) - innerC0) ∧
      0 ≤ C.K * Real.log (refP ν β) - innerC0 := by
    filter_upwards [Filter.eventually_ge_atTop (max (max βmin βfive) (max βfast (max βreg βsc))),
      ha_large (max A0 50000), hlogP_large (max 10 (max (|ηh| + 1) (|innerC0| + 1))),
      h1, h2, h3, hP_large (max (4 * (|innerC0| + 1)) 10)] with β hβ_ge ha_ge hlogP_ge h1b h2b h3b hP_ge
    have hβmin' : βmin ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_ge
    have hβfive' : βfive ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_ge
    have hβfast' : βfast ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_ge
    have hβreg' : βreg ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ_ge
    have hβsc' : βsc ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ_ge
    have haA0 : A0 ≤ refA ν β := le_trans (le_max_left _ _) ha_ge
    have hsc := hsc_all β hβsc'
    have ha5 : 50000 ≤ refA ν β := hsc.1
    have ha1 : 1 ≤ refA ν β := by linarith only [ha5]
    have hP8 : 10 ^ 8 ≤ refP ν β := hsc.2.2.1
    have hP0 : 0 < refP ν β := by linarith only [hP8]
    have hPea2 : Real.exp (refA ν β / 2) ≤ refP ν β := hsc.2.2.2.1
    have hlogPa : Real.log (refP ν β) ≤ refA ν β := hsc.2.2.2.2
    have hlogP10 : 10 ≤ Real.log (refP ν β) := le_trans (le_max_left _ _) hlogP_ge
    have hlogP_η : |ηh| + 1 ≤ Real.log (refP ν β) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogP_ge
    have hlogP_c0 : |innerC0| + 1 ≤ Real.log (refP ν β) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogP_ge
    have hM_le_exp : M_dom * (refA ν β) ^ D_dom ≤ Real.exp (refA ν β / 12) := (hA0_all (refA ν β) haA0).1
    have hExp_le_P : Real.exp (refA ν β / 12) ≤ refP ν β :=
      (Real.exp_le_exp.mpr (by linarith only [ha5])).trans hPea2
    have hM1_le_P : M1_dom * (refA ν β) ^ D_dom ≤ refP ν β :=
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)).trans
        (hM_le_exp.trans hExp_le_P)
    have hM2_le_P : M2_dom * (refA ν β) ^ D_dom ≤ refP ν β :=
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)).trans
        (hM_le_exp.trans hExp_le_P)
    have hM3_le_P : (64 / Ω₁ + 100) * (refA ν β) ^ D_dom ≤ refP ν β :=
      (mul_le_mul_of_nonneg_right (le_trans (show 64 / Ω₁ + 100 ≤ M3_dom by unfold M3_dom; linarith [mul_nonneg hCf.le (Real.exp_pos (cf * |ηh|)).le]) (le_max_right _ _)) (by positivity)).trans
        (hM_le_exp.trans hExp_le_P)
    have ha_pow : ∀ k ≤ D_dom, (refA ν β) ^ k ≤ (refA ν β) ^ D_dom := fun k hk => pow_le_pow_right₀ ha1 hk
    have hNp_a : Np.eval (refA ν β) ≤ Np.eval 1 * (refA ν β) ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have hNfive_a : Nfive.eval (refA ν β) ≤ Nfive.eval 1 * (refA ν β) ^ Nfive.deg := PosPoly.eval_le_eval_one_mul_pow Nfive ha1
    refine ⟨hβmin', hβfive', hβfast', hβreg', hβsc', hlogP10, h1b, ?_, h2b, h3b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := le_abs_self ηh; nlinarith only [this, abs_nonneg ηh, hlogP_η, hCK10]
    · have h1' : C.M * Real.log (refP ν β) + |innerC0| ≤ (C.M + |innerC0|) * refA ν β := by
        nlinarith only [hlogPa, ha1, hCM10, abs_nonneg innerC0]
      have h2' : 4 * (C.M + |innerC0|) * refA ν β ≤ refP ν β := by
        have hp1 : refA ν β ≤ (refA ν β) ^ D_dom := by simpa only [pow_one] using ha_pow 1 (by omega)
        have hck : 1 ≤ (1 + C.K) ^ Np.deg := one_le_pow₀ (by linarith only [hCK10])
        have hc : 4 * (C.M + |innerC0|) ≤ M2_dom := by
          unfold M2_dom
          have h1'' : 1 ≤ (1 + Np.eval 1) * (1 + C.K) ^ Np.deg := by nlinarith only [hNp1, hck]
          nlinarith only [h1'', hCM10, hCK10, abs_nonneg innerC0, abs_nonneg ηh]
        exact (mul_le_mul hc hp1 (by linarith only [ha5]) (by positivity)).trans hM2_le_P
      linarith only [h1', h2']
    · have h1a' : C.M * Real.log (refP ν β) + |innerC0| ≤ (C.M + |innerC0|) * refA ν β := by
        nlinarith only [hlogPa, ha1, hCM10, abs_nonneg innerC0]
      have h1' : refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ (C.M + |innerC0|) * (refA ν β) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h1a' (by linarith only [ha5] : 0 ≤ refA ν β)
        linarith only [hm, show refA ν β * ((C.M + |innerC0|) * refA ν β) = (C.M + |innerC0|) * (refA ν β) ^ 2 by ring]
      have h2' : 2 * (C.M + |innerC0|) * (refA ν β) ^ 2 ≤ refP ν β := by
        have hp2 : (refA ν β) ^ 2 ≤ (refA ν β) ^ D_dom := ha_pow 2 (by omega)
        have hck : 1 ≤ (1 + C.K) ^ Np.deg := one_le_pow₀ (by linarith only [hCK10])
        have hc : 2 * (C.M + |innerC0|) ≤ M2_dom := by
          unfold M2_dom
          have h1'' : 1 ≤ (1 + Np.eval 1) * (1 + C.K) ^ Np.deg := by nlinarith only [hNp1, hck]
          nlinarith only [h1'', hCM10, hCK10, abs_nonneg innerC0, abs_nonneg ηh]
        exact (mul_le_mul hc hp2 (sq_nonneg _) (by positivity)).trans hM2_le_P
      linarith only [h1', h2']
    · have hp1 : refA ν β ≤ (refA ν β) ^ D_dom := by simpa only [pow_one] using ha_pow 1 (by omega)
      have hc : 8 / Ω₁ ≤ 64 / Ω₁ + 100 := by rw [div_eq_mul_inv, div_eq_mul_inv]; linarith [inv_pos.mpr hΩ₁]
      have h1' : (8 / Ω₁) * refA ν β ≤ refP ν β :=
        (mul_le_mul hc hp1 (by linarith only [ha5]) (by positivity)).trans hM3_le_P
      have h2' : 8 * refA ν β ≤ Ω₁ * refP ν β := by
        have := mul_le_mul_of_nonneg_left h1' hΩ₁.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hΩ₁.ne'] at this
      have hP_le_sq : refP ν β ≤ (refP ν β) ^ 2 := by nlinarith only [hP8]
      nlinarith only [h2', hΩ₁, hP_le_sq]
    · rw [div_le_iff₀ hP0]
      have hp : (refA ν β) ^ Nfive.deg ≤ (refA ν β) ^ D_dom := ha_pow Nfive.deg (by omega)
      have hc : 2 * Nfive.eval 1 / Ω₁ ≤ M1_dom := by
        unfold M1_dom
        have hW1 : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
        have hd0nn : 0 ≤ 4 * d0⁻¹ * Np.eval 1 * W1 := by positivity
        rw [div_eq_mul_inv, div_eq_mul_inv]
        nlinarith only [hd0nn, hNp1, hNfive1, inv_pos.mpr hΩ₁]
      have h1' : (2 * Nfive.eval 1 / Ω₁) * (refA ν β) ^ Nfive.deg ≤ refP ν β :=
        (mul_le_mul hc hp (by positivity) (by positivity)).trans hM1_le_P
      have h2' : 2 * (Nfive.eval 1 * (refA ν β) ^ Nfive.deg) ≤ Ω₁ * refP ν β := by
        have := mul_le_mul_of_nonneg_left h1' hΩ₁.le
        have hr : Ω₁ * (2 * Nfive.eval 1 / Ω₁ * (refA ν β) ^ Nfive.deg) = 2 * (Nfive.eval 1 * (refA ν β) ^ Nfive.deg) := by
          field_simp [hΩ₁.ne']
        linarith only [this, hr]
      linarith only [h2', hNfive_a]
    · exact le_trans (le_max_left _ _) hP_ge
    · have hW1 : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
      have hp : (refA ν β) ^ Np.deg ≤ (refA ν β) ^ D_dom := ha_pow Np.deg (by omega)
      have hc : 4 * d0⁻¹ * Np.eval 1 * W1 ≤ M1_dom := by
        unfold M1_dom; linarith [hNp1, show 0 < 4 * Nfive.eval 1 / Ω₁ by positivity]
      have h1' : (4 * d0⁻¹ * Np.eval 1 * W1) * (refA ν β) ^ Np.deg ≤ refP ν β :=
        (mul_le_mul hc hp (by positivity) (by positivity)).trans hM1_le_P
      have h2' : 4 * d0⁻¹ * Np.eval (refA ν β) * W1 ≤ 4 * d0⁻¹ * (Np.eval 1 * (refA ν β) ^ Np.deg) * W1 := by
        have := mul_le_mul_of_nonneg_left hNp_a (show 0 ≤ 4 * d0⁻¹ by positivity)
        exact mul_le_mul_of_nonneg_right this hW1
      linarith only [h1', h2', show 4 * d0⁻¹ * (Np.eval 1 * (refA ν β) ^ Np.deg) * W1 =
        (4 * d0⁻¹ * Np.eval 1 * W1) * (refA ν β) ^ Np.deg by ring]
    · have hp : (refA ν β) ^ Np.deg ≤ (refA ν β) ^ D_dom := ha_pow Np.deg (by omega)
      have hW1 : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
      have hc : Np.eval 1 ≤ M1_dom := by
        unfold M1_dom; linarith [hNp1, show 0 ≤ 4 * d0⁻¹ * Np.eval 1 * W1 by positivity,
          show 0 < 4 * Nfive.eval 1 / Ω₁ by positivity]
      have h1' : Np.eval 1 * (refA ν β) ^ Np.deg ≤ refP ν β :=
        (mul_le_mul hc hp (by positivity) (by positivity)).trans hM1_le_P
      exact hNp_a.trans h1'
    · have h1' : 1 + C.K * Real.log (refP ν β) ≤ (1 + C.K) * refA ν β := by nlinarith only [hlogPa, ha1, hCK10]
      have hpow1 : (1 + C.K * Real.log (refP ν β)) ^ Np.deg ≤ (1 + C.K) ^ Np.deg * (refA ν β) ^ Np.deg := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1' Np.deg
      have h2' : 10 + C.K * Real.log (refP ν β) + |innerC0| ≤ (10 + C.K + |innerC0|) * refA ν β := by
        nlinarith only [hlogPa, ha1, hCK10, abs_nonneg innerC0]
      have hp : (refA ν β) ^ (2 * Np.deg + 1) ≤ (refA ν β) ^ D_dom := ha_pow (2 * Np.deg + 1) (by omega)
      have h4_le : 4 * (Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
          (10 + C.K * Real.log (refP ν β) + |innerC0|)) ≤ refP ν β := by
        have hstep1 : Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
            (10 + C.K * Real.log (refP ν β) + |innerC0|) ≤
            ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * (refA ν β) ^ (2 * Np.deg + 1) := by
          have ha_p : (refA ν β) ^ Np.deg * (refA ν β) ^ Np.deg * refA ν β = (refA ν β) ^ (2 * Np.deg + 1) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          have hm1 := mul_le_mul hNp_a hpow1 (by positivity) (by positivity)
          have hm2 := mul_le_mul hm1 h2' (by positivity) (by positivity)
          calc Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
                (10 + C.K * Real.log (refP ν β) + |innerC0|)
              ≤ Np.eval 1 * (refA ν β) ^ Np.deg * ((1 + C.K) ^ Np.deg * (refA ν β) ^ Np.deg) *
                ((10 + C.K + |innerC0|) * refA ν β) := hm2
            _ = ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) *
                ((refA ν β) ^ Np.deg * (refA ν β) ^ Np.deg * refA ν β) := by ring
            _ = ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * (refA ν β) ^ (2 * Np.deg + 1) := by rw [ha_p]
        have hc : 4 * ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) ≤ M2_dom := by
          unfold M2_dom
          have hck : 0 ≤ (1 + C.K) ^ Np.deg := by positivity
          have h1'' : (10 + C.K + |innerC0|) * Np.eval 1 ≤ (C.M + C.K + |innerC0| + |ηh| + 10) * (1 + Np.eval 1) := by
            nlinarith only [hCM10, hCK10, hNp1, abs_nonneg innerC0, abs_nonneg ηh]
          nlinarith only [mul_le_mul_of_nonneg_right h1'' hck]
        calc 4 * (Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
              (10 + C.K * Real.log (refP ν β) + |innerC0|))
            ≤ (4 * ((10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg)) * (refA ν β) ^ (2 * Np.deg + 1) := by
              nlinarith only [hstep1]
          _ ≤ M2_dom * (refA ν β) ^ D_dom := mul_le_mul hc hp (by positivity) (by positivity)
          _ ≤ refP ν β := hM2_le_P
      rw [show Np.eval (refA ν β) * (refP ν β)⁻¹ * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
            (10 + C.K * Real.log (refP ν β) + |innerC0|) =
          (Np.eval (refA ν β) * (1 + C.K * Real.log (refP ν β)) ^ Np.deg *
            (10 + C.K * Real.log (refP ν β) + |innerC0|)) / refP ν β by ring, div_le_iff₀ hP0]
      linarith only [h4_le]
    · nlinarith only [hCK10, hlogP10]
    · nlinarith only [hCK10, hlogP_c0, le_abs_self innerC0, abs_nonneg innerC0]
  obtain ⟨β0, hβ0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max β0 βmin, le_max_right _ _, fun β hβ => (hβ0 β (le_trans (le_max_left _ _) hβ)).2⟩

/-- Fast augmented column norm bound (`uc8:fast`, conclusion 3) in terms of explicit constants. -/
private lemma uc8_fast_aug_part {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) (hβ : βmin ≤ β)
    {Np : PosPoly} {ch Cf cf ηh Ω₁ Cpin : ℝ}
    (hΩ₁ : 0 < Ω₁) (hCpin : 0 < Cpin)
    (hH : ProfileHypH1_H9 ν β C Np ch Cf cf ηh)
    (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hCM10 : 10 ≤ C.M) (hCM_le_CK : C.M ≤ C.K)
    (hlogP10 : 10 ≤ Real.log (refP ν β))
    (hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) (refP ν β)) (hcutMp_2 : cutPoint C.M (refP ν β) ≤ 2)
    (haM_half : refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2)
    (h4c0 : 4 * (|innerC0| + 1) ≤ refP ν β)
    (h4d0 : 4 * |∫ η, wPin η * deriv innerTheta η|⁻¹ * Np.eval (refA ν β) * (∫ η, |wPin η|) ≤ refP ν β)
    (hNp_P : Np.eval (refA ν β) ≤ refP ν β)
    (hlam_lo : (1 / 2) * Ω₁ * (refP ν β) ^ 2 ≤ (PF.five β hβ).eig .fast)
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2)
    (hf'c : ContinuousOn (profF' ν β) (Ici 0)) (hw'c : ContinuousOn (profW' ν β) (Ici 0))
    (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hpin_all : ∀ {β' P' a' Z' : ℝ},
      0 < a' → 0 < P' → 1 ≤ Z' →
      ContinuousOn (profW' ν β') (Ici 0) →
      4 * (|innerC0| + 1) ≤ P' →
      4 * |∫ η, wPin η * deriv innerTheta η|⁻¹ * Np.eval a' * (∫ η, |wPin η|) ≤ P' →
      (∀ x ≥ 0, |etaCoord P' x| ≤ Z' →
        |refFaU ν β' x / P' - (-(deriv innerTheta (etaCoord P' x)))| +
          |refFaV ν β' x / P' - deriv innerTheta (etaCoord P' x)| ≤ Np.eval a' / P') →
      1 / 2 ≤ R10.pinNormDenom wPin P' (profW' ν β') ∧
      ∀ (_u v : ℝ → ℝ) (S : ℝ),
        (∀ x ≥ 0, |etaCoord P' x| ≤ 1 → |v x| ≤ S) →
        |pinRaw wPin P' v / R10.pinNormDenom wPin P' (profW' ν β')| ≤ Cpin / P' * S)
    {φu1 φv1 : ℝ → ℝ}
    (hφu_d : ∀ x, HasDerivAt ((PF.five β hβ).phiU .fast) (φu1 x) x)
    (hφv_d : ∀ x, HasDerivAt ((PF.five β hβ).phiV .fast) (φv1 x) x)
    (hφu1_c : ContinuousOn φu1 (Ici 0)) (hφv1_c : ContinuousOn φv1 (Ici 0))
    (pφu : PolyGrowth ((PF.five β hβ).phiU .fast)) (pφv : PolyGrowth ((PF.five β hβ).phiV .fast))
    (pφu1 : PolyGrowth φu1) (pφv1 : PolyGrowth φv1)
    (hφ_x2 : x2Norm (refA ν β) ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) ≤ √2)
    (hφd_norm : x2Norm (refA ν β) φu1 φv1 ≤ 12 * refP ν β) :
    let a := refA ν β
    let P := refP ν β
    let S := PF.five β hβ
    S.augYNormWithDeriv C.M (S.PhiAug .fast) (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤
      (16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
        (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a)) * P := by
  set a := refA ν β
  set P := refP ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set E := profEvalE ν β
  set φu := S.phiU .fast
  set φv := S.phiV .fast
  set lam := S.eig .fast
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hlam_pos : 0 < lam := by nlinarith only [hlam_lo, hΩ₁, sq_pos_of_pos hP0]
  have hφu_c : ContinuousOn φu (Ici 0) := fun x _ => (hφu_d x).continuousAt.continuousWithinAt
  have hφv_c : ContinuousOn φv (Ici 0) := fun x _ => (hφv_d x).continuousAt.continuousWithinAt
  have hgw_eq := gw_strip_equiv ha0 hP0 (by linarith only [hCM10]) hlogP0.le (by linarith only [hcutM_lo]) hcutMp_2 haM_half
  have hH1_lo : (Np.eval a)⁻¹ ≤ P * gw a 1 := hH.1.1
  have hgw_inv : (gw a (cutPoint C.M P))⁻¹ ≤ 3 * Np.eval a * P := by
    have hNp_pos := Np.eval_pos ha0.le
    have h1 : (3 * Np.eval a * P)⁻¹ ≤ gw a (cutPoint C.M P) := by
      have h2 : (Np.eval a * P)⁻¹ ≤ gw a 1 := by
        calc (Np.eval a * P)⁻¹ = (Np.eval a)⁻¹ / P := by rw [mul_inv, div_eq_mul_inv]
          _ ≤ (P * gw a 1) / P := div_le_div_of_nonneg_right hH1_lo hP0.le
          _ = gw a 1 := mul_div_cancel_left₀ _ hP0.ne'
      have h3 : (3 * Np.eval a * P)⁻¹ ≤ gw a 1 / 3 := by
        rw [mul_assoc, mul_inv, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith only [h3, hgw_eq.2]
    rw [inv_le_comm₀ (gw_pos a _) (mul_pos (mul_pos (by norm_num) hNp_pos) hP0)]
    exact h1
  have hlen : 20 / P ≤ cutPoint C.M P - cutPoint (-C.M) P := by
    unfold cutPoint; rw [neg_mul]
    have heq : 1 + (C.M * Real.log P - innerC0) / P - (1 + (-(C.M * Real.log P) - innerC0) / P) =
        2 * C.M * Real.log P / P := by ring
    rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith only [hCM10, hlogP10]) hP0.le
  have hlen_pos : 0 < cutPoint C.M P - cutPoint (-C.M) P := lt_of_lt_of_le (by positivity) hlen
  have hsob_u := strip_sobolev_sq (xMm := cutPoint (-C.M) P) (xMp := cutPoint C.M P) ha0
    (by linarith only [hcutM_lo]) (by linarith only [hlen_pos])
    (fun x _ => hφu_d x) hφu1_c ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2))
    ((pφu1.pow 2).integrableOn ha0 (hφu1_c.pow 2))
  have hsob_v := strip_sobolev_sq (xMm := cutPoint (-C.M) P) (xMp := cutPoint C.M P) ha0
    (by linarith only [hcutM_lo]) (by linarith only [hlen_pos])
    (fun x _ => hφv_d x) hφv1_c ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))
    ((pφv1.pow 2).integrableOn ha0 (hφv1_c.pow 2))
  have hxNu : xNorm a φu ≤ √2 :=
    (xNorm_le_x2Norm_left ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)) ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))).trans hφ_x2
  have hxNv : xNorm a φv ≤ √2 :=
    (xNorm_le_x2Norm_right ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)) ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))).trans hφ_x2
  have hxNu1 : xNorm a φu1 ≤ 12 * P :=
    (xNorm_le_x2Norm_left ((pφu1.pow 2).integrableOn ha0 (hφu1_c.pow 2)) ((pφv1.pow 2).integrableOn ha0 (hφv1_c.pow 2))).trans hφd_norm
  have hxNv1 : xNorm a φv1 ≤ 12 * P :=
    (xNorm_le_x2Norm_right ((pφu1.pow 2).integrableOn ha0 (hφu1_c.pow 2)) ((pφv1.pow 2).integrableOn ha0 (hφv1_c.pow 2))).trans hφd_norm
  have hNpa : 0 < Np.eval a := Np.eval_pos ha0.le
  have hgwM_pos : 0 < gw a (cutPoint C.M P) := gw_pos a _
  have hstrip_φ_pt : ∀ x ∈ Icc (cutPoint (-C.M) P) (cutPoint C.M P),
      max |φu x| |φv x| ≤ 12 * (1 + Np.eval a) * P := fun x hx => by
    have hlen_inv : (cutPoint C.M P - cutPoint (-C.M) P)⁻¹ ≤ P / 20 := by
      rw [inv_le_comm₀ hlen_pos (by positivity), inv_div]; exact hlen
    have hterm1 : (1 / ((cutPoint C.M P - cutPoint (-C.M) P) * gw a (cutPoint C.M P))) * 2 ≤
        (3 / 10) * Np.eval a * P ^ 2 := by
      rw [one_div, mul_inv]
      have hm := mul_le_mul hlen_inv hgw_inv (inv_nonneg.mpr (gw_pos a _).le) (by positivity)
      nlinarith only [hm, Np.eval_pos ha0.le, sq_nonneg P]
    have hterm2 : (2 / gw a (cutPoint C.M P)) * √2 * (12 * P) ≤ 108 * Np.eval a * P ^ 2 := by
      rw [div_eq_mul_inv]
      have hsq2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hm1 : 2 * (gw a (cutPoint C.M P))⁻¹ ≤ 6 * Np.eval a * P := by linarith only [hgw_inv]
      have hm2 := mul_le_mul hm1 hsq2 (Real.sqrt_nonneg _) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ 12 * P by positivity)
      nlinarith only [hm3, Np.eval_pos ha0.le, sq_nonneg P]
    have h144 : (3 / 10) * Np.eval a * P ^ 2 + 108 * Np.eval a * P ^ 2 ≤ (12 * (1 + Np.eval a) * P) ^ 2 := by
      nlinarith only [Np.eval_pos ha0.le, sq_nonneg (Np.eval a), sq_nonneg P]
    have hbu : |φu x| ≤ 12 * (1 + Np.eval a) * P := by
      have hs := hsob_u x hx
      have h1 : xNorm a φu ^ 2 ≤ 2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hxNu 2).trans_eq (Real.sq_sqrt (by norm_num))
      have h2 : xNorm a φu * xNorm a φu1 ≤ √2 * (12 * P) := mul_le_mul hxNu hxNu1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h3 : φu x ^ 2 ≤ (12 * (1 + Np.eval a) * P) ^ 2 := by
        have ha' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / ((cutPoint C.M P - cutPoint (-C.M) P) * gw a (cutPoint C.M P)) by positivity)
        have hb' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / gw a (cutPoint C.M P) by positivity)
        linarith only [hs, ha', hb', hterm1, hterm2, h144,
          show 2 / gw a (cutPoint C.M P) * xNorm a φu * xNorm a φu1 =
            2 / gw a (cutPoint C.M P) * (xNorm a φu * xNorm a φu1) by ring,
          show 2 / gw a (cutPoint C.M P) * (√2 * (12 * P)) =
            2 / gw a (cutPoint C.M P) * √2 * (12 * P) by ring]
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
    have hbv : |φv x| ≤ 12 * (1 + Np.eval a) * P := by
      have hs := hsob_v x hx
      have h1 : xNorm a φv ^ 2 ≤ 2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hxNv 2).trans_eq (Real.sq_sqrt (by norm_num))
      have h2 : xNorm a φv * xNorm a φv1 ≤ √2 * (12 * P) := mul_le_mul hxNv hxNv1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h3 : φv x ^ 2 ≤ (12 * (1 + Np.eval a) * P) ^ 2 := by
        have ha' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / ((cutPoint C.M P - cutPoint (-C.M) P) * gw a (cutPoint C.M P)) by positivity)
        have hb' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / gw a (cutPoint C.M P) by positivity)
        linarith only [hs, ha', hb', hterm1, hterm2, h144,
          show 2 / gw a (cutPoint C.M P) * xNorm a φv * xNorm a φv1 =
            2 / gw a (cutPoint C.M P) * (xNorm a φv * xNorm a φv1) by ring,
          show 2 / gw a (cutPoint C.M P) * (√2 * (12 * P)) =
            2 / gw a (cutPoint C.M P) * √2 * (12 * P) by ring]
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
    exact max_le hbu hbv
  have hstrip_eq : stripSet P C.M = Icc (cutPoint (-C.M) P) (cutPoint C.M P) :=
    stripSet_eq_Icc hP0 (by linarith only [hcutM_lo])
  have hstrip_ne : (stripSet P C.M).Nonempty := by
    rw [hstrip_eq]; exact ⟨cutPoint (-C.M) P, left_mem_Icc.mpr (by linarith only [hlen_pos])⟩
  have hsup_φ : stripSupFn P C.M φu φv ≤ 12 * (1 + Np.eval a) * P := by
    unfold stripSupFn; apply csSup_le (hstrip_ne.image _)
    rintro _ ⟨x, hx, rfl⟩; exact hstrip_φ_pt x (hstrip_eq ▸ hx)
  have hi_Eφu : IntegrableOn (fun x => (√(E x) * φu x) ^ 2 * gw a x) (Ioi 0) :=
    (((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)).const_mul (6 * P ^ 2)).mono'
      ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hφu_c.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
          Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (φu x)) (gw_pos a x).le)
        simpa only [mul_assoc] using this))
  have hburn_φ : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * φu x) ≤ 4 * P := by
    have ha_rpow : a ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_zero _)
    have hxn : xNorm a (fun x => √(E x) * φu x) ≤ 4 * P := by
      have h1 : xNorm a (fun x => √(E x) * φu x) ≤ √6 * P * xNorm a φu := by
        unfold xNorm
        conv_rhs => rw [← Real.sqrt_sq (show 0 ≤ √6 * P by positivity)]
        rw [← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
        apply Real.sqrt_le_sqrt
        refine setIntegral_mono_on hi_Eφu (((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)).const_mul _) measurableSet_Ioi fun x hx => ?_
        change (√(E x) * φu x) ^ 2 * gw a x ≤ (√6 * P) ^ 2 * (φu x ^ 2 * gw a x)
        rw [mul_pow, Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le, mul_pow, Real.sq_sqrt (by norm_num)]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (φu x)) (gw_pos a x).le)
        linarith only [this, show 6 * P ^ 2 * (φu x ^ 2 * gw a x) = 6 * P ^ 2 * φu x ^ 2 * gw a x by ring]
      have hsq12 : √6 * √2 ≤ 4 := by rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num
      calc xNorm a (fun x => √(E x) * φu x) ≤ √6 * P * √2 := h1.trans (mul_le_mul_of_nonneg_left hxNu (by positivity))
        _ = (√6 * √2) * P := by ring
        _ ≤ 4 * P := mul_le_mul_of_nonneg_right hsq12 hP0.le
    exact (mul_le_mul ha_rpow hxn (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hy0_φ : y0FnNorm a P C.M E φu φv ≤ 16 * (1 + Np.eval a) * P := by
    unfold y0FnNorm; nlinarith only [hsup_φ, hburn_φ, hNpa, hP0]
  have hpin := hpin_all ha0 hP0 (by nlinarith only [hCM10, hCM_le_CK, hlogP10]) hw'c h4c0 h4d0 hH.2.2.2.2.1
  have hcf_bd : |S.pinCoeff .fast| ≤ 12 * Cpin * (1 + Np.eval a) := by
    rw [pinCoeff_eq_pinFnAt S .fast]
    have h1 := hpin.2 φu φv (12 * (1 + Np.eval a) * P) fun x hx hη => by
      have hmem : x ∈ stripSet P C.M := ⟨hx, hη.trans (by nlinarith only [hCM10, hlogP10])⟩
      exact (le_max_right _ _).trans (hstrip_φ_pt x (hstrip_eq ▸ hmem))
    calc |pinFnAt wPin ν β φu φv| ≤ Cpin / P * (12 * (1 + Np.eval a) * P) := h1
      _ = 12 * Cpin * (1 + Np.eval a) := by field_simp [hP0.ne']
  have hkf_bd : |S.kMode .fast| ≤ (24 * Cpin / Ω₁) * (1 + Np.eval a) / P := by
    change |P * S.pinCoeff .fast / (lam + P)| ≤ _
    have hlamP : 0 < lam + P := by linarith only [hlam_pos, hP0]
    rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hlamP]
    have hden : (1 / 2) * Ω₁ * P ^ 2 ≤ lam + P := by linarith only [hlam_lo, hP0]
    calc P * |S.pinCoeff .fast| / (lam + P)
        ≤ P * (12 * Cpin * (1 + Np.eval a)) / ((1 / 2) * Ω₁ * P ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcf_bd hP0.le) (by positivity) hden
      _ = (24 * Cpin / Ω₁) * (1 + Np.eval a) / P := by field_simp [hP0.ne', hΩ₁.ne']; ring
  have hlamkf_bd : |lam * S.kMode .fast| ≤ 12 * Cpin * (1 + Np.eval a) * P := by
    unfold FiveModeData.kMode
    rw [show lam * (P * S.pinCoeff .fast / (lam + P)) = (lam / (lam + P)) * (P * S.pinCoeff .fast) by ring,
      abs_mul, abs_mul, abs_of_pos (div_pos hlam_pos (by linarith only [hlam_pos, hP0])), abs_of_pos hP0]
    have hfrac : lam / (lam + P) ≤ 1 := (div_le_one (by linarith only [hlam_pos, hP0])).mpr (by linarith only [hP0])
    calc lam / (lam + P) * (P * |S.pinCoeff .fast|) ≤ 1 * (P * (12 * Cpin * (1 + Np.eval a))) :=
          mul_le_mul hfrac (mul_le_mul_of_nonneg_left hcf_bd hP0.le) (by positivity) zero_le_one
      _ = 12 * Cpin * (1 + Np.eval a) * P := by ring
  have hFa_u_c : ContinuousOn (refFaU ν β) (Ici 0) := (continuousOn_id.mul hf'c).neg
  have hFa_v_c : ContinuousOn (refFaV ν β) (Ici 0) := ((continuousOn_id.mul hw'c).neg).sub continuousOn_const
  have hFa_sup : stripSupFn P C.M (refFaU ν β) (refFaV ν β) ≤ 2 * P := by
    unfold stripSupFn; apply csSup_le (hstrip_ne.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hηZ : |etaCoord P x| ≤ C.K * Real.log P := hx.2.trans (mul_le_mul_of_nonneg_right hCM_le_CK hlogP0.le)
    have h5 := hH.2.2.2.2.1 x hx.1 hηZ
    have hdth : |deriv innerTheta (etaCoord P x)| ≤ 1 := by
      rw [(hasDerivAt_innerTheta _).deriv, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos _)))]
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (innerF_lt_one (by linarith [innerTheta_pos (etaCoord P x)])).le
    have hu5 : |refFaU ν β x| ≤ 2 * P := by
      have h1 : |refFaU ν β x / P| ≤ 1 + Np.eval a / P := by
        have := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h5
        have htri := abs_sub_abs_le_abs_sub (refFaU ν β x / P) (-(deriv innerTheta (etaCoord P x)))
        rw [abs_neg] at htri; linarith only [this, htri, hdth]
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0] at h1
      have hr : (1 + Np.eval a / P) * P = P + Np.eval a := by field_simp [hP0.ne']
      linarith only [h1, hr, hNp_P]
    have hv5 : |refFaV ν β x| ≤ 2 * P := by
      have h1 : |refFaV ν β x / P| ≤ 1 + Np.eval a / P := by
        have := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h5
        have htri := abs_sub_abs_le_abs_sub (refFaV ν β x / P) (deriv innerTheta (etaCoord P x))
        linarith only [this, htri, hdth]
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0] at h1
      have hr : (1 + Np.eval a / P) * P = P + Np.eval a := by field_simp [hP0.ne']
      linarith only [h1, hr, hNp_P]
    exact max_le hu5 hv5
  have hFa_x2_bd : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Np.eval a * P := by
    have h7 : x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
        x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Np.eval a * P := hH.2.2.2.2.2.2.1.1
    linarith only [h7, x2Norm_nonneg a (refF0U ν β) (refF0V ν β), x2Norm_nonneg a (refSdotU ν β) (refSdotV ν β)]
  have hFa_fd : R10.pairFormDomain D.ha (refColAt ν β a) := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hrep_Fa := ouRep_refColAt_eq S hf'c hw'c ⟨Np.eval a * P, hH.2.2.2.2.2.2.2.2.2⟩
  have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
    unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
  have hi_Fau : IntegrableOn (fun x => refFaU ν β x ^ 2 * gw a x) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (refColAt ν β a).1)
    have hcongr : Integrable (fun x => refFaU ν β x ^ 2) (ouMeasure a) :=
      hmem.congr (((ouRep_spec D.ha hFa_fd.1).2.1.and hae_pos).mono fun x ⟨h1, hpos⟩ => by
        change ‖((refColAt ν β a).1 : ℝ → ℂ) x‖ ^ 2 = refFaU ν β x ^ 2
        rw [h1, (hrep_Fa x hpos.le).1, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hcongr' := (integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hcongr
    exact IntegrableOn.congr_fun hcongr' (fun x _ => by rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]) measurableSet_Ioi
  have hi_Fav : IntegrableOn (fun x => refFaV ν β x ^ 2 * gw a x) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (refColAt ν β a).2)
    have hcongr : Integrable (fun x => refFaV ν β x ^ 2) (ouMeasure a) :=
      hmem.congr (((ouRep_spec D.ha hFa_fd.2).2.1.and hae_pos).mono fun x ⟨h1, hpos⟩ => by
        change ‖((refColAt ν β a).2 : ℝ → ℂ) x‖ ^ 2 = refFaV ν β x ^ 2
        rw [h1, (hrep_Fa x hpos.le).2, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hcongr' := (integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hcongr
    exact IntegrableOn.congr_fun hcongr' (fun x _ => by rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]) measurableSet_Ioi
  have hi_EFau : IntegrableOn (fun x => (√(E x) * refFaU ν β x) ^ 2 * gw a x) (Ioi 0) :=
    (hi_Fau.const_mul (6 * P ^ 2)).mono'
      ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hFa_u_c.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
          Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (refFaU ν β x)) (gw_pos a x).le)
        simpa only [mul_assoc] using this))
  have hFa_y0 : y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤ (2 + 3 * Np.eval a) * P ^ 2 := by
    have ha_rpow : a ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_zero _)
    have hxn : xNorm a (fun x => √(E x) * refFaU ν β x) ≤ 3 * Np.eval a * P ^ 2 := by
      have h1 : xNorm a (fun x => √(E x) * refFaU ν β x) ≤ √6 * P * xNorm a (refFaU ν β) := by
        unfold xNorm
        conv_rhs => rw [← Real.sqrt_sq (show 0 ≤ √6 * P by positivity)]
        rw [← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
        apply Real.sqrt_le_sqrt
        refine setIntegral_mono_on hi_EFau (hi_Fau.const_mul _) measurableSet_Ioi fun x hx => ?_
        change (√(E x) * refFaU ν β x) ^ 2 * gw a x ≤ (√6 * P) ^ 2 * (refFaU ν β x ^ 2 * gw a x)
        rw [mul_pow, Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le, mul_pow, Real.sq_sqrt (by norm_num)]
        have := mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le) (mul_nonneg (sq_nonneg (refFaU ν β x)) (gw_pos a x).le)
        simpa only [mul_assoc] using this
      have h2 : xNorm a (refFaU ν β) ≤ Np.eval a * P := (xNorm_le_x2Norm_left hi_Fau hi_Fav).trans hFa_x2_bd
      have hsq6 : √6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc xNorm a (fun x => √(E x) * refFaU ν β x) ≤ √6 * P * (Np.eval a * P) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ 3 * P * (Np.eval a * P) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq6 hP0.le) (by positivity)
        _ = 3 * Np.eval a * P ^ 2 := by ring
    unfold y0FnNorm
    have hb : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * refFaU ν β x) ≤ 3 * Np.eval a * P ^ 2 :=
      (mul_le_mul ha_rpow hxn (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    nlinarith only [hFa_sup, hb, hP1]
  have hφ_fd : R10.pairFormDomain D.ha (S.phi .fast : H2Space a) := R10.pairFormDomain.of_ouDomain (S.phi .fast).2
  have hrep_φ : ∀ x ≥ 0, ouRep D.ha (S.phi .fast : H2Space a).1 x = (φu x : ℂ) ∧
      ouRep D.ha (S.phi .fast : H2Space a).2 x = (φv x : ℂ) := fun x hx => by
    have hr := S.hphi_real .fast x hx
    refine ⟨Complex.ext (by simp [φu, FiveModeData.phiU, abs_of_nonneg hx]) (by simp [hr.1]),
      Complex.ext (by simp [φv, FiveModeData.phiV, abs_of_nonneg hx]) (by simp [hr.2])⟩
  have hy0_Phi : R10.y0Norm D.ha D.prof P C.M (S.PhiAug .fast).1 ≤
      y0FnNorm a P C.M E φu φv + |S.kMode .fast| * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) := by
    have hsub : (S.PhiAug .fast).1 = (S.phi .fast : H2Space a) + (-(S.kMode .fast : ℂ)) • refColAt ν β a := by
      change (S.phi .fast : H2Space a) - (S.kMode .fast : ℂ) • refColAt ν β a = _
      rw [neg_smul, sub_eq_add_neg]
    rw [hsub]
    have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := P) (M := C.M) hP0 hφ_fd (hFa_fd.smul (-(S.kMode .fast : ℂ)))
    have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP0 (-(S.kMode .fast : ℂ)) hFa_fd
    rw [y0Norm_eq_y0FnNorm_of_real hφ_fd (fun x hx => (hrep_φ x hx).1) (fun x hx => (hrep_φ x hx).2)] at h1
    rw [y0Norm_eq_y0FnNorm_of_real hFa_fd (fun x hx => (hrep_Fa x hx).1) (fun x hx => (hrep_Fa x hx).2),
      norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith only [h1, h2]
  have hprod_kf : |S.kMode .fast| * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤
      (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 * P := by
    have hm := mul_le_mul hkf_bd hFa_y0 (y0FnNorm_nonneg ha0 P C.M E _ _) (by positivity)
    have h1 : (24 * Cpin / Ω₁) * (1 + Np.eval a) / P * ((2 + 3 * Np.eval a) * P ^ 2) =
        (24 * Cpin / Ω₁) * (1 + Np.eval a) * (2 + 3 * Np.eval a) * P := by field_simp [hP0.ne']
    have h2 : 2 + 3 * Np.eval a ≤ 3 * (1 + Np.eval a) := by linarith only [hNpa]
    have h3 : (24 * Cpin / Ω₁) * (1 + Np.eval a) * (2 + 3 * Np.eval a) * P ≤
        (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 * P := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (24 * Cpin / Ω₁) * (1 + Np.eval a) by positivity)
      have := mul_le_mul_of_nonneg_right this hP0.le
      linarith only [this, show (24 * Cpin / Ω₁) * (1 + Np.eval a) * (3 * (1 + Np.eval a)) * P =
        (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 * P by ring]
    linarith only [hm, h1, h3]
  have hkf_P : |S.kMode .fast| ≤ (24 * Cpin / Ω₁) * (1 + Np.eval a) * P :=
    hkf_bd.trans (div_le_self (by positivity) hP1 |>.trans (le_mul_of_one_le_right (by positivity) hP1))
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
  change R10.y0Norm D.ha D.prof P C.M (S.PhiAug .fast).1 + ‖(S.kMode .fast : ℂ)‖ +
      ‖(((lam * S.kMode .fast : ℝ) : ℂ))‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  linarith only [hy0_Phi, hy0_φ, hprod_kf, hkf_P, hlamkf_bd]

/-- Fast row-derivative bound (`uc8:fast`, conclusion 5) in terms of explicit constants. -/
private lemma uc8_fast_row_part {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (hβ : βmin ≤ β)
    {Ω₁ cf Cfive Cfast Cpar Npar_val : ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hμ0 : 0 < refMu ν β) (hμa : refMu ν β ≤ refA ν β / 4)
    (hΩ₁ : 0 < Ω₁) (hcf : 0 < cf) (hCfive : 0 < Cfive) (hCfast : 0 < Cfast)
    (hCpar : 0 < Cpar) (hNpar_pos : 0 < Npar_val)
    (hlam_lo : (1 / 2) * Ω₁ * (refP ν β) ^ 2 ≤ (PF.five β hβ).eig .fast)
    (h8a : 8 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2)
    (hexp_P : Real.exp (-(cf * refP ν β)) ≤ Ω₁ * (refP ν β) ^ 2 / 32)
    (hfc : ContinuousOn (profF ν β) (Ici 0)) (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hprofE_c : Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF_c : Continuous (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2)
    (hE_hot2 : ∀ x ≥ 2, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2 / x ^ 2)
    (hEf_glob : ∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * (refP ν β) ^ 2)
    (hEf_hot2 : ∀ x ≥ 2, profEvalE ν β x * profF ν β x ≤ Real.exp (-(cf * refP ν β)) * (1 + x)⁻¹)
    (hadot_bd : |refDot (refA ν) β| ≤ 3)
    (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * (refP ν β) ^ 2)
    (hpsi_f : ‖(PF.five β hβ).psi .fast‖ ≤ Cfive)
    (hSf_fast : ‖(PF.five β hβ).reducedRes .fast‖ ≤ Cfast * (refP ν β) ^ (-2 : ℝ))
    (hphi_sm : ContDiff ℝ ∞ ((PF.five β hβ).phiU .fast) ∧ ContDiff ℝ ∞ ((PF.five β hβ).phiV .fast))
    (hpsi_real : ∀ u v : ℝ → ℝ,
      ((PF.five β hβ).psi .fast (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
        R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)
    (pφu : PolyGrowth ((PF.five β hβ).phiU .fast)) (pφv : PolyGrowth ((PF.five β hβ).phiV .fast))
    (hφ_x_norm : x2Norm (refA ν β) (fun x => x * (PF.five β hβ).phiU .fast x)
      (fun x => x * (PF.five β hβ).phiV .fast x) ≤ 60 * √(Ω₁⁻¹))
    {Ru Rv : ℝ → ℝ} (hRu : Continuous Ru) (hRv : Continuous Rv)
    (pRu : PolyGrowth Ru) (pRv : PolyGrowth Rv)
    (hQ_inst : ∀ (Y : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) (α : ℝ),
      (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0,
        |Ru x - α * (PF.five β hβ).phiU .fast x| + |Rv x - α * (PF.five β hβ).phiV .fast x| ≤ Cg * (1 + x) ^ kg) →
      ((PF.five β hβ).eig .fast : ℂ) • (Y : H2Space (refA ν β)) - (PF.coupled β hβ).linOp Y =
        (R10.toLpOU (refA ν β) (fun x => ((Ru x - α * (PF.five β hβ).phiU .fast x : ℝ) : ℂ)),
         R10.toLpOU (refA ν β) (fun x => ((Rv x - α * (PF.five β hβ).phiV .fast x : ℝ) : ℂ))) →
      ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
        ‖ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 x‖ +
        ‖ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 x‖ +
        ‖deriv (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1) x‖ +
        ‖deriv (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2) x‖ ≤ CY * (1 + x) ^ kY) :
    let a := refA ν β
    |modeLdotSjR PF β hβ .fast Ru Rv| ≤
      Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
        (4 * Cpar * a + 10 * Npar_val) * Cfast) *
      x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := by
  set a := refA ν β
  set P := refP ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set φu := S.phiU .fast
  set φv := S.phiV .fast
  set lam := S.eig .fast
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlam_pos : 0 < lam := by
    have hlo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam := hlam_lo
    nlinarith only [hlo, hΩ₁, sq_pos_of_pos hP0]
  have hlam_ge_a8 : a / 8 ≤ lam := by
    have hlo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam := hlam_lo
    have h8 : 8 * a ≤ Ω₁ * P ^ 2 := h8a
    linarith only [hlo, h8, ha0]
  have hφu_c : ContinuousOn φu (Ici 0) := hphi_sm.1.continuous.continuousOn
  have hφv_c : ContinuousOn φv (Ici 0) := hphi_sm.2.continuous.continuousOn
  have hRu_c : ContinuousOn Ru (Ici 0) := hRu.continuousOn
  have hRv_c : ContinuousOn Rv (Ici 0) := hRv.continuousOn
  set RX : H2Space a := (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
  set NR := x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x)
  have hNR_nn : 0 ≤ NR := Real.sqrt_nonneg _
  have hRX_norm : ‖RX‖ ≤ NR := by
    have h1 := norm_pair_toLpOU_le_x2Norm
      (memLp_of_polyGrowth ha0 hRu_c pRu).1 (memLp_of_polyGrowth ha0 hRv_c pRv).1
    have h2 : x2Norm a Ru Rv ≤ NR := by
      unfold NR x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on (((pRu.pow 2).add (pRv.pow 2)).integrableOn ha0 ((hRu_c.pow 2).add (hRv_c.pow 2)))
        ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).pow 2).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
          ((((continuousOn_const.add continuousOn_id).mul hRu_c).pow 2).add
            (((continuousOn_const.add continuousOn_id).mul hRv_c).pow 2)))
        measurableSet_Ioi fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have h1x : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      nlinarith only [h1x, sq_nonneg (Ru x), sq_nonneg (Rv x)]
    exact h1.trans h2
  set αf : ℝ := (S.psi .fast RX).re
  have hψR_eq : S.psi .fast RX = (αf : ℂ) := Complex.ext rfl (hpsi_real Ru Rv)
  have hαf_bd : |αf| ≤ Cfive * NR :=
    (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hpsi_f hRX_norm (norm_nonneg _) hCfive.le))
  obtain ⟨hYdom, hYeq⟩ := reducedRes_dom_and_eq S .fast RX
  set Y : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨S.reducedRes .fast RX, hYdom⟩
  set gu : ℝ → ℝ := fun x => Ru x - αf * φu x
  set gv : ℝ → ℝ := fun x => Rv x - αf * φv x
  have hgu_c : Continuous gu := hRu.sub (continuous_const.mul hphi_sm.1.continuous)
  have hgv_c : Continuous gv := hRv.sub (continuous_const.mul hphi_sm.2.continuous)
  have pgu : PolyGrowth gu := pRu.sub (pφu.const_mul αf)
  have pgv : PolyGrowth gv := pRv.sub (pφv.const_mul αf)
  have hguv_poly : ∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg := by
    obtain ⟨C1, k1, hC1⟩ := pgu; obtain ⟨C2, k2, hC2⟩ := pgv
    refine ⟨max C1 0 + max C2 0, max k1 k2, fun x hx => ?_⟩
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h1 : |gu x| ≤ max C1 0 * (1 + x) ^ max k1 k2 :=
      (hC1 x hx).trans (mul_le_mul (le_max_left C1 0) (pow_le_pow_right₀ h1x (le_max_left k1 k2)) (by positivity) (le_max_right C1 0))
    have h2 : |gv x| ≤ max C2 0 * (1 + x) ^ max k1 k2 :=
      (hC2 x hx).trans (mul_le_mul (le_max_left C2 0) (pow_le_pow_right₀ h1x (le_max_right k1 k2)) (by positivity) (le_max_right C2 0))
    linarith only [h1, h2]
  have hgu_mem := (memLp_of_polyGrowth ha0 hgu_c.continuousOn pgu).1
  have hgv_mem := (memLp_of_polyGrowth ha0 hgv_c.continuousOn pgv).1
  have hφ_toLp : (S.phi .fast : H2Space a) =
      (R10.toLpOU a (fun x => (φu x : ℂ)), R10.toLpOU a (fun x => (φv x : ℂ))) :=
    pair_eq_toLpOU_of_real D.ha
      ⟨mem_formDomain_of_ouDomain D.ha ⟨(S.phi .fast : H2Space a).1, (Submodule.mem_prod.mp (S.phi .fast).2).1⟩,
       mem_formDomain_of_ouDomain D.ha ⟨(S.phi .fast : H2Space a).2, (Submodule.mem_prod.mp (S.phi .fast).2).2⟩⟩
      (S.hphi_real .fast)
  have hYeq_g : (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) := by
    rw [hYeq, hψR_eq, hφ_toLp]
    have hRu_m := (memLp_of_polyGrowth ha0 hRu_c pRu).1
    have hRv_m := (memLp_of_polyGrowth ha0 hRv_c pRv).1
    have hφu_m := (memLp_of_polyGrowth ha0 hφu_c pφu).1
    have hφv_m := (memLp_of_polyGrowth ha0 hφv_c pφv).1
    apply Prod.ext
    · change R10.toLpOU a (fun x => (Ru x : ℂ)) - (αf : ℂ) • R10.toLpOU a (fun x => (φu x : ℂ)) =
        R10.toLpOU a (fun x => (gu x : ℂ))
      rw [R10.toLpOU_eq_of_memLp hRu_m, R10.toLpOU_eq_of_memLp hφu_m, R10.toLpOU_eq_of_memLp hgu_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (hRu_m.toLp _) ((αf : ℂ) • hφu_m.toLp _),
        Lp.coeFn_smul (αf : ℂ) (hφu_m.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hRu_m, MeasureTheory.MemLp.coeFn_toLp hφu_m,
        MeasureTheory.MemLp.coeFn_toLp hgu_mem] with x c1 c2 c3 c4 c5
      rw [c1, Pi.sub_apply, c2, Pi.smul_apply, smul_eq_mul, c3, c4, c5]
      simp [gu, Complex.ofReal_sub, Complex.ofReal_mul]
    · change R10.toLpOU a (fun x => (Rv x : ℂ)) - (αf : ℂ) • R10.toLpOU a (fun x => (φv x : ℂ)) =
        R10.toLpOU a (fun x => (gv x : ℂ))
      rw [R10.toLpOU_eq_of_memLp hRv_m, R10.toLpOU_eq_of_memLp hφv_m, R10.toLpOU_eq_of_memLp hgv_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (hRv_m.toLp _) ((αf : ℂ) • hφv_m.toLp _),
        Lp.coeFn_smul (αf : ℂ) (hφv_m.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hRv_m, MeasureTheory.MemLp.coeFn_toLp hφv_m,
        MeasureTheory.MemLp.coeFn_toLp hgv_mem] with x c1 c2 c3 c4 c5
      rw [c1, Pi.sub_apply, c2, Pi.smul_apply, smul_eq_mul, c3, c4, c5]
      simp [gv, Complex.ofReal_sub, Complex.ofReal_mul]
  obtain ⟨Yu1, Yu2, Yv1, Yv2, hYu_d, hYu1_d, hYv_d, hYv1_d, hYu2_c, hYv2_c, hYu10, hYv10, hYre_d, hYode⟩ :=
    coupled_inhom_classical hfc hEc hprofE_c hprofF_c lam Y gu gv
      hgu_c.continuousOn hgv_c.continuousOn hgu_mem hgv_mem hYeq_g
  obtain ⟨pYu, pYu1, pYu2, pYv, pYv1, pYv2⟩ := polyGrowth_of_ouRep_bound D hν0 ha0 hP0 lam Y gu gv
    (hQ_inst Y αf hguv_poly hYeq_g) hguv_poly hEf_pos hE_glob hEf_glob hYu2_c hYv2_c hYu10 hYv10 hYre_d hYode
  set Yu : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
  set Yv : ℝ → ℝ := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
  have hYu_c : ContinuousOn Yu (Ici 0) := fun x _ => (hYu_d x).continuousAt.continuousWithinAt
  have hYv_c : ContinuousOn Yv (Ici 0) := fun x _ => (hYv_d x).continuousAt.continuousWithinAt
  have hYu1_c : ContinuousOn Yu1 (Ici 0) := fun x hx => (hYu1_d x hx).continuousAt.continuousWithinAt
  have hYv1_c : ContinuousOn Yv1 (Ici 0) := fun x hx => (hYv1_d x hx).continuousAt.continuousWithinAt
  have ⟨_, hY_en2⟩ := fast_weighted_energy hν23 hν1 ha5 hP8 hμ0 hμa hΩ₁ hcf hlam_lo h8a hexp_P
    hEc hfc hEf_pos hE_glob hE_hot2 hEf_glob hEf_hot2
    (fun x _ => hYu_d x) hYu1_d (fun x _ => hYv_d x) hYv1_d hYu2_c hYv2_c
    pYu pYu1 pYu2 pYv pYv1 pYv2 hYu10 hYv10 (fun x hx => (hYode x hx).1) (fun x hx => (hYode x hx).2)
  have hY_x2 : x2Norm a Yu Yv ≤ √2 * Cfast * P ^ (-2 : ℝ) * NR := by
    have h1 := x2Norm_ouRep_re_le (D := D) Y
    have h2 : ‖(Y : H2Space a)‖ ≤ Cfast * P ^ (-2 : ℝ) * NR :=
      (ContinuousLinearMap.le_opNorm (S.reducedRes .fast) RX).trans
        (mul_le_mul hSf_fast hRX_norm (norm_nonneg _) (by positivity))
    calc x2Norm a Yu Yv ≤ √2 * ‖(Y : H2Space a)‖ := h1
      _ ≤ √2 * (Cfast * P ^ (-2 : ℝ) * NR) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = √2 * Cfast * P ^ (-2 : ℝ) * NR := by ring
  have hxg_bd : x2Norm a (fun x => x * gu x) (fun x => x * gv x) ≤ (1 + 60 * Cfive * √(Ω₁⁻¹)) * NR := by
    have htri := x2Norm_add_le (a := a) (u1 := fun x => x * Ru x) (u2 := fun x => (-αf) * (x * φu x))
      (v1 := fun x => x * Rv x) (v2 := fun x => (-αf) * (x * φv x))
      (continuous_id.mul hRu).measurable
      (continuous_const.mul (continuous_id.mul hphi_sm.1.continuous)).measurable
      (continuous_id.mul hRv).measurable
      (continuous_const.mul (continuous_id.mul hphi_sm.2.continuous)).measurable
      ((((PolyGrowth.id'.mul pRu).pow 2).add ((PolyGrowth.id'.mul pRv).pow 2)).integrableOn ha0
        (((continuousOn_id.mul hRu_c).pow 2).add ((continuousOn_id.mul hRv_c).pow 2)))
      ((((((PolyGrowth.id'.mul pφu).const_mul (-αf)).pow 2).add
        (((PolyGrowth.id'.mul pφv).const_mul (-αf)).pow 2)).integrableOn ha0
        (((continuousOn_const.mul (continuousOn_id.mul hφu_c)).pow 2).add
          ((continuousOn_const.mul (continuousOn_id.mul hφv_c)).pow 2))))
    have heq_g : (fun x => x * gu x) = (fun x => x * Ru x + (-αf) * (x * φu x)) ∧
        (fun x => x * gv x) = (fun x => x * Rv x + (-αf) * (x * φv x)) :=
      ⟨funext fun x => by unfold gu; ring, funext fun x => by unfold gv; ring⟩
    rw [heq_g.1, heq_g.2]
    rw [x2Norm_const_mul, abs_neg] at htri
    have hxR : x2Norm a (fun x => x * Ru x) (fun x => x * Rv x) ≤ NR := by
      unfold NR x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on ((((PolyGrowth.id'.mul pRu).pow 2).add ((PolyGrowth.id'.mul pRv).pow 2)).integrableOn ha0
          (((continuousOn_id.mul hRu_c).pow 2).add ((continuousOn_id.mul hRv_c).pow 2)))
        ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).pow 2).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
          ((((continuousOn_const.add continuousOn_id).mul hRu_c).pow 2).add
            (((continuousOn_const.add continuousOn_id).mul hRv_c).pow 2)))
        measurableSet_Ioi fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have h1 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      nlinarith only [h1, sq_nonneg (Ru x), sq_nonneg (Rv x)]
    have h2 : |αf| * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ≤ 60 * Cfive * √(Ω₁⁻¹) * NR := by
      have hm := mul_le_mul hαf_bd hφ_x_norm (Real.sqrt_nonneg _) (by positivity)
      linarith only [hm, show Cfive * NR * (60 * √(Ω₁⁻¹)) = 60 * Cfive * √(Ω₁⁻¹) * NR by ring]
    linarith only [htri, hxR, h2]
  have hY_xd : x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ≤
      (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR := by
    have hamgm : x2Norm a (fun x => x * gu x) (fun x => x * gv x) *
          x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ≤
        (lam / 4) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ^ 2 +
          lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2 := by
      have hsq := sq_nonneg (√(lam / 4) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) -
          √(lam⁻¹) * x2Norm a (fun x => x * gu x) (fun x => x * gv x))
      have hrt : √(lam / 4) * √(lam⁻¹) = 1 / 2 := by
        rw [← Real.sqrt_mul (by positivity), show lam / 4 * lam⁻¹ = (1 / 2) ^ 2 by field_simp [hlam_pos.ne']; ring,
          Real.sqrt_sq (by norm_num)]
      have hsq1 : (√(lam / 4)) ^ 2 = lam / 4 := Real.sq_sqrt (by positivity)
      have hsq2 : (√(lam⁻¹)) ^ 2 = lam⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hlam_pos.le)
      have hexp : (√(lam / 4) * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) -
            √(lam⁻¹) * x2Norm a (fun x => x * gu x) (fun x => x * gv x)) ^ 2 =
          (√(lam / 4)) ^ 2 * x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ^ 2 -
          2 * (√(lam / 4) * √(lam⁻¹)) * (x2Norm a (fun x => x * gu x) (fun x => x * gv x) *
            x2Norm a (fun x => x * Yu x) (fun x => x * Yv x)) +
          (√(lam⁻¹)) ^ 2 * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2 := by ring
      rw [hsq1, hsq2, hrt] at hexp
      linarith only [hsq, hexp]
    have hνY : (2 / 3) * x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ^ 2 ≤
        lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2 +
          (1 + 200 * P ^ 2) * x2Norm a Yu Yv ^ 2 := by
      have ha' := mul_le_mul_of_nonneg_right hν23 (sq_nonneg (x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x)))
      linarith only [ha', hY_en2, hamgm]
    have hlam_inv : lam⁻¹ ≤ 2 * Ω₁⁻¹ * P ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hP0.le, show P ^ (2 : ℝ) = P ^ 2 by norm_cast,
        show 2 * Ω₁⁻¹ * (P ^ 2)⁻¹ = ((1 / 2) * Ω₁ * P ^ 2)⁻¹ by field_simp [hΩ₁.ne', hP0.ne']]
      exact inv_anti₀ (by positivity) hlam_lo
    have hPinv2 : P ^ (-2 : ℝ) = (P⁻¹) ^ 2 := by
      rw [Real.rpow_neg hP0.le, show P ^ (2 : ℝ) = P ^ 2 by norm_cast, inv_pow]
    have hterm1 : (3 / 2) * (lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2) ≤
        (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR) ^ 2 := by
      have h1 := pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hxg_bd 2
      have h2 := mul_le_mul hlam_inv h1 (sq_nonneg _) (by positivity)
      rw [hPinv2] at h2
      have h3 : (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR) ^ 2 =
          4 * (Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΩ₁.le)]; ring
      have h4 : 0 ≤ Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2 := by positivity
      have h2' : (3 / 2) * (lam⁻¹ * x2Norm a (fun x => x * gu x) (fun x => x * gv x) ^ 2) ≤
          3 * (Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2) := by
        linarith only [h2, show 2 * Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2 =
          2 * (Ω₁⁻¹ * (P⁻¹) ^ 2 * ((1 + 60 * Cfive * √(Ω₁⁻¹)) * NR) ^ 2) by ring]
      rw [h3]; linarith only [h2', h4]
    have hterm2 : (3 / 2) * ((1 + 200 * P ^ 2) * x2Norm a Yu Yv ^ 2) ≤ (25 * Cfast * P⁻¹ * NR) ^ 2 := by
      have h1 := pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hY_x2 2
      have h2 : (√2 * Cfast * P ^ (-2 : ℝ) * NR) ^ 2 = 2 * Cfast ^ 2 * (P⁻¹) ^ 4 * NR ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hPinv2, ← pow_mul]
      rw [h2] at h1
      have h3 : (1 + 200 * P ^ 2) * (2 * Cfast ^ 2 * (P⁻¹) ^ 4 * NR ^ 2) ≤ 402 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 := by
        have hP24 : P ^ 2 * (P⁻¹) ^ 4 = (P⁻¹) ^ 2 := by field_simp [hP0.ne']
        have hP14 : (P⁻¹) ^ 4 ≤ (P⁻¹) ^ 2 := by
          have : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
          have : (P⁻¹) ^ 2 ≤ 1 := by nlinarith only [this, inv_pos.mpr hP0]
          nlinarith only [this, sq_nonneg (P⁻¹ ^ 2)]
        have h4 : (1 + 200 * P ^ 2) * (P⁻¹) ^ 4 ≤ 201 * (P⁻¹) ^ 2 := by
          have e : (1 + 200 * P ^ 2) * (P⁻¹) ^ 4 = (P⁻¹) ^ 4 + 200 * (P ^ 2 * (P⁻¹) ^ 4) := by ring
          rw [e, hP24]; linarith only [hP14]
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * Cfast ^ 2 * NR ^ 2 by positivity)
        linarith only [h5, show (1 + 200 * P ^ 2) * (2 * Cfast ^ 2 * (P⁻¹) ^ 4 * NR ^ 2) =
          2 * Cfast ^ 2 * NR ^ 2 * ((1 + 200 * P ^ 2) * (P⁻¹) ^ 4) by ring,
          show 2 * Cfast ^ 2 * NR ^ 2 * (201 * (P⁻¹) ^ 2) = 402 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 by ring]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 200 * P ^ 2 by positivity)
      have h5 : (3 / 2) * ((1 + 200 * P ^ 2) * x2Norm a Yu Yv ^ 2) ≤ 603 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 := by
        linarith only [h3, h4]
      have h6 : (25 * Cfast * P⁻¹ * NR) ^ 2 = 625 * Cfast ^ 2 * (P⁻¹) ^ 2 * NR ^ 2 := by ring
      rw [h6]; nlinarith only [h5, sq_nonneg Cfast, sq_nonneg P⁻¹, sq_nonneg NR]
    have hsq_all : x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ^ 2 ≤
        ((2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR) ^ 2 := by
      have hA : 0 ≤ 2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR := by positivity
      have hB : 0 ≤ 25 * Cfast * P⁻¹ * NR := by positivity
      have hcomb : (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR) ^ 2 + (25 * Cfast * P⁻¹ * NR) ^ 2 ≤
          ((2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR) ^ 2 := by
        have e : (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR =
            2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) * P⁻¹ * NR + 25 * Cfast * P⁻¹ * NR := by ring
        rw [e]; nlinarith only [mul_nonneg hA hB]
      linarith only [hνY, hterm1, hterm2, hcomb]
    calc x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x)
        = √(x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ √(((2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR) ^ 2) := Real.sqrt_le_sqrt hsq_all
      _ = (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * P⁻¹ * NR := Real.sqrt_sq (by positivity)
  have hLdot_Y := linOpDotPt_norm_le hν23 ha0 hP0 hCpar hNpar_pos hμa hadot_bd hμdot_bd
    hEdot_m hEfdot_m hEdot_glob (fun x _ => ⟨hYu_d x, hYv_d x⟩) hYu_c hYv_c hYu1_c hYv1_c
    pYu pYv pYu1 pYv1
  unfold modeLdotSjR FiveModeData.psiFn
  have h1 : |(S.psi .fast (R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)),
        R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ)))).re| ≤
      Cfive * ‖((R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)),
        R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ))) : H2Space a)‖ :=
    (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hpsi_f (norm_nonneg _)))
  have hPinv1 : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hP2_inv : P ^ (-2 : ℝ) * P ^ 2 = 1 := by
    rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
  have hP2_1 : P ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hP0.le, show P ^ (2 : ℝ) = P ^ 2 by norm_cast]
    exact inv_le_one_of_one_le₀ (by nlinarith only [hP1])
  have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ht1 : 3 * x2Norm a (fun x => x * Yu1 x) (fun x => x * Yv1 x) ≤
      3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * NR := by
    have hm := mul_le_mul_of_nonneg_left hY_xd (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPinv1
      (show 0 ≤ 3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) by positivity)) hNR_nn
    linarith only [hm, h2, mul_one (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast))]
  have ht2 : (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a Yu Yv ≤
      (4 * Cpar * a + 10 * Npar_val) * Cfast * NR := by
    have h2 : x2Norm a Yu Yv ≤ 2 * Cfast * P ^ (-2 : ℝ) * NR := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hCfast.le)
        (mul_nonneg (Real.rpow_nonneg hP0.le (-2 : ℝ)) hNR_nn)
      linarith only [hY_x2, this]
    have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Cpar * a + 5 * Npar_val * P ^ 2 by positivity)
    have hA : 2 * Cpar * a * (2 * Cfast * P ^ (-2 : ℝ) * NR) ≤ 4 * Cpar * a * Cfast * NR := by
      have := mul_le_mul_of_nonneg_left hP2_1 (show 0 ≤ 4 * Cpar * a * Cfast * NR by positivity)
      linarith only [this]
    have hB : 5 * Npar_val * P ^ 2 * (2 * Cfast * P ^ (-2 : ℝ) * NR) = 10 * Npar_val * Cfast * NR := by
      have e : 5 * Npar_val * P ^ 2 * (2 * Cfast * P ^ (-2 : ℝ) * NR) =
          (10 * Npar_val * Cfast * NR) * (P ^ (-2 : ℝ) * P ^ 2) := by ring
      rw [e, hP2_inv, mul_one]
    linarith only [hm, hA, hB]
  have hcomb := h1.trans (mul_le_mul_of_nonneg_left (hLdot_Y.trans (add_le_add ht1 ht2)) hCfive.le)
  linarith only [hcomb, show Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) * NR +
      (4 * Cpar * a + 10 * Npar_val) * Cfast * NR) =
      Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
        (4 * Cpar * a + 10 * Npar_val) * Cfast) * NR by ring]


set_option maxHeartbeats 600000 in
/-- Polynomial dominance helper bundling the 3 `N.eval a` bounds in `uc8_fast_of`. -/
private lemma uc8_fast_poly_dom {a Cfive Cfast Cpin Cpar Ω₁ : ℝ} {Np Npar : PosPoly}
    (ha1 : 1 ≤ a) (hCfive : 0 < Cfive) (hCfast : 0 < Cfast) (hCpin : 0 < Cpin)
    (hCpar : 0 < Cpar) (hΩ₁ : 0 < Ω₁) :
    let C0 : ℝ := max Cfive Cfast + 1
    let Dmax : ℕ := max (2 * Np.deg + 2) (Npar.deg + 2)
    let K_coef : ℝ :=
      (1 + C0) ^ 2 * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) *
        (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) * 5000
    have hK_pos : 0 < K_coef := by
      have _hC0 : 0 < C0 := by positivity
      have _hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
      have _hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
      positivity
    let N : PosPoly := polyDom K_coef hK_pos Dmax
    (16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
      (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a)) ≤ N.eval a ∧
    2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar.eval a) + 2700 * Ω₁⁻¹ ≤ N.eval a ∧
    Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
      (4 * Cpar * a + 10 * Npar.eval a) * Cfast) ≤ N.eval a := by
  intro C0 Dmax K_coef hK_pos N
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hC0 : 0 < C0 := by positivity
  have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
  have hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
  have hNpa : 0 < Np.eval a := Np.eval_pos ha0.le
  have hCfive_C0 : Cfive ≤ 1 + C0 := by linarith only [le_max_left Cfive Cfast]
  have hCfast_C0 : Cfast ≤ 1 + C0 := by linarith only [le_max_right Cfive Cfast]
  have hNp_dom : 1 + Np.eval a ≤ (1 + Np.eval 1) * a ^ Np.deg := by
    have h1 : Np.eval a ≤ Np.eval 1 * a ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h2 : (1 : ℝ) ≤ 1 * a ^ Np.deg := by rw [one_mul]; exact one_le_pow₀ ha1
    linarith only [h1, h2]
  have hNpar_dom : Npar.eval a ≤ Npar.eval 1 * a ^ Npar.deg := PosPoly.eval_le_eval_one_mul_pow Npar ha1
  have haD1 : a ≤ a ^ Dmax := by simpa only [pow_one] using pow_le_pow_right₀ ha1 (show 1 ≤ Dmax by omega)
  have haDp : a ^ Npar.deg ≤ a ^ Dmax := pow_le_pow_right₀ ha1 (by omega)
  have haD2p : a ^ (2 * Np.deg) ≤ a ^ Dmax := pow_le_pow_right₀ ha1 (by omega)
  have h1a : (1 : ℝ) ≤ a ^ Dmax := one_le_pow₀ ha1
  have hA : 1 ≤ 1 + C0 := by linarith only [hC0]
  have hB : 1 ≤ 1 + Cpin := by linarith only [hCpin]
  have hC : 1 ≤ 1 + Cpar := by linarith only [hCpar]
  have hD : 1 ≤ 1 + Ω₁⁻¹ := by linarith only [inv_pos.mpr hΩ₁]
  have hE : 1 ≤ 1 + √(Ω₁⁻¹) := by linarith only [Real.sqrt_nonneg (Ω₁⁻¹)]
  have hF : 1 ≤ (1 + Np.eval 1) ^ 2 := by nlinarith only [hNp1]
  have hG : 1 ≤ 1 + Npar.eval 1 := by linarith only [hNpar1]
  let P1 : ℝ := (1 + C0) ^ 2 * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) *
      (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)
  have hK_eq : K_coef = P1 * 5000 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hsq : (1 + Np.eval a) ^ 2 ≤ (1 + Np.eval 1) ^ 2 * a ^ (2 * Np.deg) := by
      calc (1 + Np.eval a) ^ 2 ≤ ((1 + Np.eval 1) * a ^ Np.deg) ^ 2 := pow_le_pow_left₀ (by positivity) hNp_dom 2
        _ = (1 + Np.eval 1) ^ 2 * a ^ (2 * Np.deg) := by rw [mul_pow, ← pow_mul, mul_comm Np.deg 2]
    have h1le : 1 + Np.eval a ≤ (1 + Np.eval a) ^ 2 := by nlinarith only [hNpa]
    have hcoef : (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval 1) ^ 2 ≤ K_coef := by
      have hc1 : 16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin ≤ 200 * (1 + Cpin) * (1 + Ω₁⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith only [hCpin, inv_pos.mpr hΩ₁]
      have hf1 : 1 ≤ (1 + C0) ^ 2 * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Npar.eval 1) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by nlinarith only [hA]) hC) hE) hG
      have hstep := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (1 + Np.eval 1))
      have hstep2 : 200 * (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 ≤ K_coef := by
        have h1' : (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * 200 ≤
            ((1 + C0) ^ 2 * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Npar.eval 1)) *
              ((1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * 5000) := by
          have hp : 0 ≤ (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 := by positivity
          nlinarith only [hf1, hp]
        linarith only [h1', show ((1 + C0) ^ 2 * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Npar.eval 1)) *
            ((1 + Cpin) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * 5000) = K_coef by unfold K_coef; ring]
      linarith only [hstep, hstep2]
    calc 16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
          (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a)
        ≤ (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval a) ^ 2 := by
          have hc : 0 ≤ Cpin / Ω₁ := by positivity
          have he : 16 * (1 + Np.eval a) + (72 * Cpin / Ω₁) * (1 + Np.eval a) ^ 2 +
              (24 * Cpin / Ω₁) * (1 + Np.eval a) + 12 * Cpin * (1 + Np.eval a) =
              (16 + 24 * (Cpin / Ω₁) + 12 * Cpin) * (1 + Np.eval a) +
              (72 * (Cpin / Ω₁)) * (1 + Np.eval a) ^ 2 := by ring
          have hf : (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval a) ^ 2 =
              (16 + 24 * (Cpin / Ω₁) + 12 * Cpin) * (1 + Np.eval a) ^ 2 +
              (72 * (Cpin / Ω₁)) * (1 + Np.eval a) ^ 2 := by ring
          rw [he, hf]
          have hm := mul_le_mul_of_nonneg_left h1le (show 0 ≤ 16 + 24 * (Cpin / Ω₁) + 12 * Cpin by positivity)
          linarith only [hm]
      _ ≤ (16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * ((1 + Np.eval 1) ^ 2 * a ^ (2 * Np.deg)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((16 + 72 * Cpin / Ω₁ + 24 * Cpin / Ω₁ + 12 * Cpin) * (1 + Np.eval 1) ^ 2) * a ^ (2 * Np.deg) := by ring
      _ ≤ K_coef * a ^ Dmax := mul_le_mul hcoef haD2p (by positivity) hK_pos.le
      _ ≤ N.eval a := polyDom_eval_ge hK_pos Dmax ha1
  · have h1 : 2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar.eval a) + 2700 * Ω₁⁻¹ ≤
        (150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹) * a ^ Dmax := by
      have ht1 : 150 * Cfast ≤ 150 * (1 + C0) * a ^ Dmax := by
        calc 150 * Cfast ≤ 150 * (1 + C0) := by linarith only [hCfast_C0]
          _ ≤ 150 * (1 + C0) * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht2 : 8 * Cfast * Cpar * a ≤ 8 * (1 + C0) * Cpar * a ^ Dmax := by
        calc 8 * Cfast * Cpar * a = 8 * Cpar * (Cfast * a) := by ring
          _ ≤ 8 * Cpar * ((1 + C0) * a ^ Dmax) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 haD1 ha0.le (by positivity)) (by positivity)
          _ = 8 * (1 + C0) * Cpar * a ^ Dmax := by ring
      have ht3 : 20 * Cfast * Npar.eval a ≤ 20 * (1 + C0) * Npar.eval 1 * a ^ Dmax := by
        have hNp_le : Npar.eval a ≤ Npar.eval 1 * a ^ Dmax :=
          hNpar_dom.trans (mul_le_mul_of_nonneg_left haDp hNpar1.le)
        calc 20 * Cfast * Npar.eval a = 20 * (Cfast * Npar.eval a) := by ring
          _ ≤ 20 * ((1 + C0) * (Npar.eval 1 * a ^ Dmax)) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 hNp_le (Npar.eval_pos ha0.le).le (by positivity)) (by norm_num)
          _ = 20 * (1 + C0) * Npar.eval 1 * a ^ Dmax := by ring
      have ht4 : 2700 * Ω₁⁻¹ ≤ 2700 * Ω₁⁻¹ * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      linarith only [ht1, ht2, ht3, ht4,
        show 2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar.eval a) + 2700 * Ω₁⁻¹ =
          150 * Cfast + 8 * Cfast * Cpar * a + 20 * Cfast * Npar.eval a + 2700 * Ω₁⁻¹ by ring,
        show (150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹) * a ^ Dmax =
          150 * (1 + C0) * a ^ Dmax + 8 * (1 + C0) * Cpar * a ^ Dmax +
          20 * (1 + C0) * Npar.eval 1 * a ^ Dmax + 2700 * Ω₁⁻¹ * a ^ Dmax by ring]
    have h2 : 150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹ ≤ K_coef := by
      have h1' : 1 ≤ (1 + C0) * (1 + Cpin) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hB) hE) hF
      have hBCD : 1 ≤ (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hD) hG
      have hCD : 1 ≤ (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := one_le_mul_of_one_le_of_one_le hD hG
      have hAB : 1 + C0 ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        rw [mul_assoc, mul_assoc]; exact le_mul_of_one_le_right (by linarith only [hA]) (by rwa [← mul_assoc])
      have hAC : (1 + C0) * Cpar ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        calc (1 + C0) * Cpar ≤ (1 + C0) * (1 + Cpar) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hA])
          _ ≤ (1 + C0) * (1 + Cpar) * ((1 + Ω₁⁻¹) * (1 + Npar.eval 1)) := le_mul_of_one_le_right (by positivity) hCD
          _ = _ := by ring
      have hAD : (1 + C0) * Npar.eval 1 ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        have hBC : 1 ≤ (1 + Cpar) * (1 + Ω₁⁻¹) := one_le_mul_of_one_le_of_one_le hC hD
        calc (1 + C0) * Npar.eval 1 ≤ (1 + C0) * (1 + Npar.eval 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hA])
          _ ≤ (1 + C0) * (1 + Npar.eval 1) * ((1 + Cpar) * (1 + Ω₁⁻¹)) := le_mul_of_one_le_right (by positivity) hBC
          _ = _ := by ring
      have hAE : Ω₁⁻¹ ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by
        have hABD : 1 ≤ (1 + C0) * (1 + Cpar) * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hC) hG
        calc Ω₁⁻¹ ≤ 1 + Ω₁⁻¹ := by linarith
          _ ≤ (1 + Ω₁⁻¹) * ((1 + C0) * (1 + Cpar) * (1 + Npar.eval 1)) := le_mul_of_one_le_right (by linarith only [hD]) hABD
          _ = _ := by ring
      have h2' : 150 * (1 + C0) + 8 * (1 + C0) * Cpar + 20 * (1 + C0) * Npar.eval 1 + 2700 * Ω₁⁻¹ ≤
          (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000 := by
        have hnn : 0 ≤ (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) := by positivity
        linarith only [hAB, hAC, hAD, hAE, hnn,
          show 8 * (1 + C0) * Cpar = 8 * ((1 + C0) * Cpar) by ring,
          show 20 * (1 + C0) * Npar.eval 1 = 20 * ((1 + C0) * Npar.eval 1) by ring]
      have h3' : (1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000 ≤
          ((1 + C0) * (1 + Cpin) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2) *
            ((1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000) :=
        le_mul_of_one_le_left (by positivity) h1'
      linarith only [h2', h3', show ((1 + C0) * (1 + Cpin) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2) *
          ((1 + C0) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Npar.eval 1) * 5000) = K_coef by unfold K_coef; ring]
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans (polyDom_eval_ge hK_pos Dmax ha1)
  · have hsqrt_sq : √(Ω₁⁻¹) * √(Ω₁⁻¹) = Ω₁⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hΩ₁.le)
    have hNpara : 0 ≤ Npar.eval a := (Npar.eval_pos ha0.le).le
    have hbr : 3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
        (4 * Cpar * a + 10 * Npar.eval a) * Cfast ≤
        (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
          10 * Npar.eval 1 * (1 + C0)) * a ^ Dmax := by
      have h1 : 3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) =
          6 * √(Ω₁⁻¹) + 360 * Cfive * (√(Ω₁⁻¹) * √(Ω₁⁻¹)) + 75 * Cfast := by ring
      rw [h1, hsqrt_sq]
      have ht1 : 6 * √(Ω₁⁻¹) ≤ 6 * √(Ω₁⁻¹) * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht2 : 360 * Cfive * Ω₁⁻¹ ≤ 360 * (1 + C0) * Ω₁⁻¹ * a ^ Dmax := by
        calc 360 * Cfive * Ω₁⁻¹ ≤ 360 * (1 + C0) * Ω₁⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith only [hCfive_C0]) (inv_nonneg.mpr hΩ₁.le)
          _ ≤ 360 * (1 + C0) * Ω₁⁻¹ * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht3 : 75 * Cfast ≤ 75 * (1 + C0) * a ^ Dmax := by
        calc 75 * Cfast ≤ 75 * (1 + C0) := by linarith only [hCfast_C0]
          _ ≤ 75 * (1 + C0) * a ^ Dmax := le_mul_of_one_le_right (by positivity) h1a
      have ht4 : 4 * Cpar * a * Cfast ≤ 4 * Cpar * (1 + C0) * a ^ Dmax := by
        calc 4 * Cpar * a * Cfast = 4 * Cpar * (Cfast * a) := by ring
          _ ≤ 4 * Cpar * ((1 + C0) * a ^ Dmax) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 haD1 ha0.le (by positivity)) (by positivity)
          _ = 4 * Cpar * (1 + C0) * a ^ Dmax := by ring
      have ht5 : 10 * Npar.eval a * Cfast ≤ 10 * Npar.eval 1 * (1 + C0) * a ^ Dmax := by
        have hNp_le : Npar.eval a ≤ Npar.eval 1 * a ^ Dmax :=
          hNpar_dom.trans (mul_le_mul_of_nonneg_left haDp hNpar1.le)
        calc 10 * Npar.eval a * Cfast = 10 * (Cfast * Npar.eval a) := by ring
          _ ≤ 10 * ((1 + C0) * (Npar.eval 1 * a ^ Dmax)) := mul_le_mul_of_nonneg_left
                (mul_le_mul hCfast_C0 hNp_le hNpara (by positivity)) (by norm_num)
          _ = 10 * Npar.eval 1 * (1 + C0) * a ^ Dmax := by ring
      linarith only [ht1, ht2, ht3, ht4, ht5,
        show (4 * Cpar * a + 10 * Npar.eval a) * Cfast = 4 * Cpar * a * Cfast + 10 * Npar.eval a * Cfast by ring,
        show (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
          10 * Npar.eval 1 * (1 + C0)) * a ^ Dmax =
          6 * √(Ω₁⁻¹) * a ^ Dmax + 360 * (1 + C0) * Ω₁⁻¹ * a ^ Dmax + 75 * (1 + C0) * a ^ Dmax +
          4 * Cpar * (1 + C0) * a ^ Dmax + 10 * Npar.eval 1 * (1 + C0) * a ^ Dmax by ring]
    have hbr2 : (1 + C0) * (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
        10 * Npar.eval 1 * (1 + C0)) ≤ K_coef := by
      have hrest : 1 ≤ (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hB hC) hD) hE) hF) hG
      have h1 : (1 + C0) * √(Ω₁⁻¹) ≤ P1 := by
        have h1' : 1 ≤ (1 + C0) * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hA hB) hC) hD) hF) hG
        calc (1 + C0) * √(Ω₁⁻¹) ≤ (1 + C0) * (1 + √(Ω₁⁻¹)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hA])
          _ ≤ (1 + C0) * (1 + √(Ω₁⁻¹)) * ((1 + C0) * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (by positivity) h1'
          _ = P1 := by ring
      have h2 : (1 + C0) ^ 2 * Ω₁⁻¹ ≤ P1 := by
        have h2' : 1 ≤ (1 + Cpin) * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC) hE) hF) hG
        calc (1 + C0) ^ 2 * Ω₁⁻¹ ≤ (1 + C0) ^ 2 * (1 + Ω₁⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (1 + C0) ^ 2 * (1 + Ω₁⁻¹) * ((1 + Cpin) * (1 + Cpar) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (by positivity) h2'
          _ = P1 := by ring
      have h3 : (1 + C0) ^ 2 ≤ P1 := by
        calc (1 + C0) ^ 2 ≤ (1 + C0) ^ 2 * ((1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (sq_nonneg _) hrest
          _ = P1 := by ring
      have h4 : (1 + C0) ^ 2 * Cpar ≤ P1 := by
        have h4' : 1 ≤ (1 + Cpin) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hD) hE) hF) hG
        calc (1 + C0) ^ 2 * Cpar ≤ (1 + C0) ^ 2 * (1 + Cpar) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (1 + C0) ^ 2 * (1 + Cpar) * ((1 + Cpin) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1)) :=
              le_mul_of_one_le_right (by positivity) h4'
          _ = P1 := by ring
      have h5 : (1 + C0) ^ 2 * Npar.eval 1 ≤ P1 := by
        have h5' : 1 ≤ (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC) hD) hE) hF
        calc (1 + C0) ^ 2 * Npar.eval 1 ≤ (1 + C0) ^ 2 * (1 + Npar.eval 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (1 + C0) ^ 2 * (1 + Npar.eval 1) * ((1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) * (1 + Np.eval 1) ^ 2) :=
              le_mul_of_one_le_right (by positivity) h5'
          _ = P1 := by ring
      have hexp : (1 + C0) * (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
          10 * Npar.eval 1 * (1 + C0)) =
          6 * ((1 + C0) * √(Ω₁⁻¹)) + 360 * ((1 + C0) ^ 2 * Ω₁⁻¹) + 75 * ((1 + C0) ^ 2) +
          4 * ((1 + C0) ^ 2 * Cpar) + 10 * ((1 + C0) ^ 2 * Npar.eval 1) := by ring
      have hP1_nn : 0 ≤ P1 := by positivity
      rw [hexp, hK_eq]; linarith only [h1, h2, h3, h4, h5, hP1_nn]
    have hmul := mul_le_mul hCfive_C0 hbr (by positivity) (by positivity)
    calc Cfive * (3 * (2 * √(Ω₁⁻¹) * (1 + 60 * Cfive * √(Ω₁⁻¹)) + 25 * Cfast) +
            (4 * Cpar * a + 10 * Npar.eval a) * Cfast)
        ≤ (1 + C0) * ((6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
            10 * Npar.eval 1 * (1 + C0)) * a ^ Dmax) := hmul
      _ = ((1 + C0) * (6 * √(Ω₁⁻¹) + 360 * (1 + C0) * Ω₁⁻¹ + 75 * (1 + C0) + 4 * Cpar * (1 + C0) +
            10 * Npar.eval 1 * (1 + C0))) * a ^ Dmax := by ring
      _ ≤ K_coef * a ^ Dmax := mul_le_mul_of_nonneg_right hbr2 (by positivity)
      _ ≤ N.eval a := polyDom_eval_ge hK_pos Dmax ha1

private lemma uc8_fast_final_of_core {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hfive : Need.frozenallv4_five PF)
    (hfast : fasttransferv4_contour_boundedM_final PF 1)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh : ℝ) (_hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        QualHypQ' D →
        ‖S.psi .fast‖ ≤ C0 ∧
        ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        |modeGamma PF β .fast| ≤ N.eval a ∧
        ∀ (Ru Rv : ℝ → ℝ),
          Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
          (∀ (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (α : ℝ),
            (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0,
              |Ru x - α * S.phiU .fast x| + |Rv x - α * S.phiV .fast x| ≤ Cg * (1 + x) ^ kg) →
            (S.eig .fast : ℂ) • (Y : H2Space a) - D.linOp Y =
              (R10.toLpOU a (fun x => ((Ru x - α * S.phiU .fast x : ℝ) : ℂ)),
               R10.toLpOU a (fun x => ((Rv x - α * S.phiV .fast x : ℝ) : ℂ))) →
            ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
              ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
              ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
                CY * (1 + x) ^ kY) →
          |modeLdotSjR PF β hβ .fast Ru Rv| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨Ω₁, Cfive, Nfive, βfive, hΩ₁, hCfive, _, hfive_all⟩ := hfive
  obtain ⟨Cfast, Cpar, Npar, βfast, hCfast, hCpar, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨Cpin, hCpin, hpin_all⟩ := pin_bounds_of_H5 PF.hwPin Np
  have hCM10 : 10 ≤ C.M := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
  have hCM_le_CK : C.M ≤ C.K := by
    have := C.hK_ge_M; linarith [abs_nonneg innerC0, hCM10]
  let C0 : ℝ := max Cfive Cfast + 1
  have hC0_pos : 0 < C0 := by positivity
  let Dmax : ℕ := max (2 * Np.deg + 2) (Npar.deg + 2)
  let K_coef : ℝ :=
    (1 + C0) ^ 2 * (1 + Cpin) * (1 + Cpar) * (1 + Ω₁⁻¹) * (1 + √(Ω₁⁻¹)) *
      (1 + Np.eval 1) ^ 2 * (1 + Npar.eval 1) * 5000
  have hK_pos : 0 < K_coef := by
    have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
    have hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
    positivity
  let N : PosPoly := polyDom K_coef hK_pos Dmax
  obtain ⟨β0, hβ0_min, hβ0⟩ := uc8_fast_thresholds (wPin := wPin) (βmin := βmin) C hν23 hν1
    Np Nfive Npar Cf cf ηh Ω₁ βfive βfast βreg βsc hCf hcf hΩ₁
    (fun β hβ => (hreg_all β hβ).2.2.1)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨C0, N, β0, hC0_pos, hβ0_min, fun β hβ hβs hH hQ' => ?_⟩
  obtain ⟨hβfive, hβfast, hβreg, hβsc, hlogP10, hCfK, hηh_Z, hCf_hot, hexp_min,
    h4M, haM_half, h8a, hNfive_Ω, h4c0, h4d0, hNp_P, hH2_sm, hcut7K, hCK_c0⟩ := hβ0 β hβs
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  let E := profEvalE ν β
  let f := profF ν β
  let φu := S.phiU .fast
  let φv := S.phiV .fast
  let lam := S.eig .fast
  have hfive_b := hfive_all β hβ hβfive
  have hfast_b := hfast_all β hβ hβfast
  obtain ⟨ha5, hP8, _, _, _, _, hμ0, hμa, hEf_pos, hfc, hf'c, hwc, hw'c, hEc, hprofE_c, hprofF_c, hhot_reg⟩ :=
    hreg_all β hβreg
  have hsc_b := hsc_all β hβsc
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  obtain ⟨a', ha'd, ha'_lo, ha'_hi, -⟩ := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadot_bd : |refDot (refA ν) β| ≤ 3 := by
    unfold refDot; rw [ha'd.deriv, abs_le]; constructor <;> linarith only [ha'_lo, ha'_hi]
  have hlam_lo : (1 / 2) * Ω₁ * P ^ 2 ≤ lam := by
    have h1 := (abs_le.mp hfive_b.2.2.2.2.2.2.2.2.2.2.1).1
    have h2 : Ω₁ / 2 ≤ lam / P ^ 2 := by linarith only [h1, hNfive_Ω]
    linarith only [(le_div_iff₀ (sq_pos_of_pos hP0)).mp h2]
  have hlam_ge_a8 : a / 8 ≤ lam := by
    have h8 : 8 * a ≤ Ω₁ * P ^ 2 := h8a; linarith only [hlam_lo, h8, ha0]
  have hcut7_le_K : cutPoint 7 P ≤ cutPoint C.K P := by
    unfold cutPoint; linarith only [div_le_div_of_nonneg_right hcut7K hP0.le]
  have hcut1_le_K : 1 ≤ cutPoint C.K P := by
    unfold cutPoint; linarith only [div_nonneg hCK_c0 hP0.le]
  have ⟨hE_glob, hEf_glob⟩ := profile_E_Ef_global hν12 hν1 ha5 hP8 hCf hcf hH hEf_pos
    (fun x hx => (hhot_reg x hx).2.2) hCfK hH2_sm hcut7_le_K hcut1_le_K hηh_Z hCf_hot
    (le_trans hexp_min (min_le_left _ _))
  have hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) P := by
    unfold cutPoint; rw [neg_mul]
    have h1 : -(P / 4) ≤ -(C.M * Real.log P) - innerC0 := by
      have := le_abs_self innerC0; linarith only [h4M, this]
    have h2 : -(1 / 4 : ℝ) ≤ (-(C.M * Real.log P) - innerC0) / P :=
      (le_div_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcutMp_2 : cutPoint C.M P ≤ 2 := by
    unfold cutPoint
    have h1 : C.M * Real.log P - innerC0 ≤ P / 4 := by
      have := neg_le_abs innerC0; linarith only [h4M, this]
    have h2 : (C.M * Real.log P - innerC0) / P ≤ 1 / 4 :=
      (div_le_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcut7_2 : cutPoint 7 P ≤ 2 := by
    have h1 : cutPoint 7 P ≤ cutPoint C.M P := cutPoint_mono hP1 (by linarith only [hCM10])
    linarith only [h1, hcutMp_2]
  have hE_hot2 : ∀ x ≥ 2, E x ≤ 6 * P ^ 2 / x ^ 2 := fun x hx => (hhot_reg x (hcut7_2.trans hx)).2.2
  have hEf_hot2 : ∀ x ≥ 2, E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹ := fun x hx => (hH.2.2.1.2 x hx).2.2
  have hriesz_f : ‖rieszP D.res (lam : ℂ) (S.rad .fast)‖ ≤ Cfive := hfive_b.2.2.2.2.2.2.2.2.2.2.2.2
  have hpsi_f : ‖S.psi .fast‖ ≤ Cfive := by
    apply ContinuousLinearMap.opNorm_le_bound _ hCfive.le; intro U
    have h1 : ‖S.psi .fast U‖ = ‖rieszP D.res (lam : ℂ) (S.rad .fast) U‖ := by
      rw [S.hpsi_riesz .fast U, norm_smul, S.hnorm_fast, mul_one]
    rw [h1]; exact (ContinuousLinearMap.le_opNorm _ U).trans (mul_le_mul_of_nonneg_right hriesz_f (norm_nonneg U))
  have hpsi_f_C0 : ‖S.psi .fast‖ ≤ C0 := hpsi_f.trans (by linarith only [le_max_left Cfive Cfast])
  have hSf_fast : ‖S.reducedRes .fast‖ ≤ Cfast * P ^ (-2 : ℝ) := reducedRes_norm_le_of_sphere S .fast hfast_b.1
  have hSf_C0 : ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) :=
    hSf_fast.trans (mul_le_mul_of_nonneg_right (by linarith only [le_max_right Cfive Cfast]) (Real.rpow_nonneg hP0.le _))
  have hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * μ := hfast_b.2.1.1
  have hEdot_m := hfast_b.2.1.2.1
  have hEfdot_m := hfast_b.2.1.2.2.1
  have hEdot_glob := hfast_b.2.1.2.2.2.1
  obtain ⟨hphi_sm_all, _, _, _, hpsi_real_all, ⟨hgamma_sup, _⟩, _, _⟩ := hfast_b.2.2.1
  have hphi_sm := hphi_sm_all .fast (by simp [unstableModes])
  have hpsi_real := hpsi_real_all .fast (by simp [unstableModes])
  have hphi_eq : (lam : ℂ) • (S.phi .fast : H2Space a) - D.linOp (S.phi .fast) =
      (R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)), R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ))) := by
    rw [S.hphi_eig .fast, sub_self]
    have h0 : R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
      have hm : MemLp (fun _ : ℝ => (0 : ℂ)) 2 (ouMeasure a) := MemLp.zero
      rw [Complex.ofReal_zero, R10.toLpOU_eq_of_memLp hm]
      exact Lp.ext ((MeasureTheory.MemLp.coeFn_toLp hm).trans (Lp.coeFn_zero _ _ _).symm)
    rw [h0]; rfl
  have h0_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
    rw [show (fun _ : ℝ => ((0 : ℝ) : ℂ)) = (0 : ℝ → ℂ) from funext fun _ => Complex.ofReal_zero]
    exact MemLp.zero
  obtain ⟨φu1, φu2, φv1, φv2, hφu_d, hφu1_d, hφv_d, hφv1_d, hφu2_c, hφv2_c, hφu10, hφv10, hφre_d, hφode⟩ :=
    coupled_inhom_classical hfc hEc hprofE_c hprofF_c lam (S.phi .fast) (fun _ => 0) (fun _ => 0)
      continuousOn_const continuousOn_const h0_mem h0_mem hphi_eq
  obtain ⟨pφu, pφu1, pφu2, pφv, pφv1, pφv2⟩ := polyGrowth_of_qualHypQ' hν0 ha0 hP0 hQ' lam hlam_ge_a8
    (S.phi .fast) (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
    ⟨0, 0, fun _ _ => by simp⟩ hphi_eq hEf_pos hE_glob hEf_glob hφu2_c hφv2_c hφu10 hφv10 hφre_d hφode
  have ⟨hφ_en1, hφ_en2⟩ := fast_weighted_energy hν23 hν1 ha5 hP8 hμ0 hμa hΩ₁ hcf hlam_lo h8a
    (le_trans hexp_min (min_le_right _ _)) hEc hfc hEf_pos hE_glob hE_hot2 hEf_glob hEf_hot2
    (fun x _ => hφu_d x) hφu1_d (fun x _ => hφv_d x) hφv1_d hφu2_c hφv2_c
    pφu pφu1 pφu2 pφv pφv1 pφv2 hφu10 hφv10 (fun x hx => (hφode x hx).1) (fun x hx => (hφode x hx).2)
  have hφ_x2 : x2Norm a φu φv ≤ √2 := by
    have h1 := x2Norm_ouRep_re_le (D := D) (S.phi .fast)
    rwa [S.hnorm_fast, mul_one] at h1
  have hφ_x2_sq : x2Norm a φu φv ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (x2Norm_nonneg _ _ _) hφ_x2 2).trans_eq (Real.sq_sqrt (by norm_num))
  have h0_x2 : x2Norm a (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = 0 := by unfold x2Norm; simp
  have h0x_x2 : x2Norm a (fun x => x * (0 : ℝ)) (fun x => x * (0 : ℝ)) = 0 := by unfold x2Norm; simp
  rw [h0_x2, zero_mul, zero_add] at hφ_en1
  rw [h0x_x2, zero_mul, zero_add] at hφ_en2
  change ν * x2Norm a φu1 φv1 ^ 2 ≤ 40 * P ^ 2 * x2Norm a φu φv ^ 2 at hφ_en1
  change lam / 4 * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 +
      ν * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 ≤
    (1 + 200 * P ^ 2) * x2Norm a φu φv ^ 2 at hφ_en2
  have hφd_norm : x2Norm a φu1 φv1 ≤ 12 * P := by
    have ha' := mul_le_mul_of_nonneg_right hν23 (sq_nonneg (x2Norm a φu1 φv1))
    have h1 : (2 / 3) * x2Norm a φu1 φv1 ^ 2 ≤ 80 * P ^ 2 := by nlinarith only [ha', hφ_en1, hφ_x2_sq, sq_nonneg P]
    have h2 : x2Norm a φu1 φv1 ^ 2 ≤ (12 * P) ^ 2 := by nlinarith only [h1, sq_nonneg P]
    calc x2Norm a φu1 φv1 = √(x2Norm a φu1 φv1 ^ 2) := (Real.sqrt_sq (x2Norm_nonneg _ _ _)).symm
      _ ≤ √((12 * P) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 12 * P := Real.sqrt_sq (by positivity)
  have hφ_x_norm : x2Norm a (fun x => x * φu x) (fun x => x * φv x) ≤ 60 * √(Ω₁⁻¹) := by
    have h1 : (lam / 4) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 402 * P ^ 2 := by
      have hnn : 0 ≤ ν * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 := by positivity
      have h12 : (1 + 200 * P ^ 2) * x2Norm a φu φv ^ 2 ≤ 402 * P ^ 2 := by nlinarith only [hφ_x2_sq, hP8]
      linarith only [hφ_en2, hnn, h12]
    have h2 : ((1 / 8) * Ω₁ * P ^ 2) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 402 * P ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (1 / 8) * Ω₁ * P ^ 2 ≤ lam / 4 by linarith only [hlam_lo])
        (sq_nonneg (x2Norm a (fun x => x * φu x) (fun x => x * φv x)))
      linarith only [this, h1]
    have h3 : x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ (60 * √(Ω₁⁻¹)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΩ₁.le)]
      have h4 : (1 / 8) * Ω₁ * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 402 := by
        nlinarith only [h2, sq_pos_of_pos hP0]
      have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hΩ₁.le)
      have h6 : Ω₁⁻¹ * (1 / 8 * Ω₁ * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2) =
          (1 / 8) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 := by field_simp [hΩ₁.ne']
      linarith only [h5, h6, inv_pos.mpr hΩ₁]
    calc x2Norm a (fun x => x * φu x) (fun x => x * φv x)
        = √(x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2) := (Real.sqrt_sq (x2Norm_nonneg _ _ _)).symm
      _ ≤ √((60 * √(Ω₁⁻¹)) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 60 * √(Ω₁⁻¹) := Real.sqrt_sq (by positivity)
  have hφ_xd_norm : x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ≤ 25 * P := by
    have hnn : 0 ≤ (lam / 4) * x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 := by
      have hlam_pos : 0 < lam := by nlinarith only [hlam_lo, hΩ₁, sq_pos_of_pos hP0]
      positivity
    have ha' := mul_le_mul_of_nonneg_right hν23 (sq_nonneg (x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x)))
    have h12 : (1 + 200 * P ^ 2) * x2Norm a φu φv ^ 2 ≤ 402 * P ^ 2 := by nlinarith only [hφ_x2_sq, hP8]
    have h1 : (2 / 3) * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 ≤ 402 * P ^ 2 := by
      linarith only [hφ_en2, hnn, ha', h12]
    have h2 : x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2 ≤ (25 * P) ^ 2 := by nlinarith only [h1, sq_nonneg P]
    calc x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x)
        = √(x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ^ 2) := (Real.sqrt_sq (x2Norm_nonneg _ _ _)).symm
      _ ≤ √((25 * P) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 25 * P := Real.sqrt_sq (by positivity)
  have hφu1_c : ContinuousOn φu1 (Ici 0) := fun x hx => (hφu1_d x hx).continuousAt.continuousWithinAt
  have hφv1_c : ContinuousOn φv1 (Ici 0) := fun x hx => (hφv1_d x hx).continuousAt.continuousWithinAt
  obtain ⟨hdom3, hdom4, hdom5⟩ := uc8_fast_poly_dom (Np := Np) (Npar := Npar) ha1 hCfive hCfast hCpin hCpar hΩ₁
  have h3_aug : S.augYNormWithDeriv C.M (S.PhiAug .fast) (((lam * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P :=
    (uc8_fast_aug_part PF C hβ hΩ₁ hCpin hH ha5 hP8 hCM10 hCM_le_CK hlogP10
      hcutM_lo hcutMp_2 haM_half h4c0 h4d0 hNp_P hlam_lo hEf_pos hE_glob hf'c hw'c hEc
      (fun {_ _ _ _} => hpin_all) hφu_d hφv_d hφu1_c hφv1_c pφu pφv pφu1 pφv1 hφ_x2 hφd_norm).trans
      (mul_le_mul_of_nonneg_right hdom3 hP0.le)
  have h4_gamma : |modeGamma PF β .fast| ≤ N.eval a :=
    (M.uc8_fast_gamma_part_of_supNorm PF β hβ hν23 ha0 hP1 hμa hΩ₁ hCfast hCpar (Npar.eval_pos ha0.le)
      hadot_bd hμdot_bd hEdot_m hEfdot_m hEdot_glob hSf_fast hφu_d hφv_d hφu1_c hφv1_c
      pφu pφv pφu1 pφv1 hφ_x2 hφ_x_norm hφ_xd_norm hgamma_sup).trans hdom4
  refine ⟨hpsi_f_C0, hSf_C0, h3_aug, h4_gamma, fun Ru Rv hRu hRv pRu pRv hQ_inst => ?_⟩
  exact (uc8_fast_row_part PF hβ hν23 hν1 ha5 hP8 hμ0 hμa hΩ₁ hcf hCfive hCfast hCpar
    (Npar.eval_pos ha0.le) hlam_lo h8a (le_trans hexp_min (min_le_right _ _))
    hfc hEc hprofE_c hprofF_c hEf_pos hE_glob hE_hot2 hEf_glob hEf_hot2
    hadot_bd hμdot_bd hEdot_m hEfdot_m hEdot_glob hpsi_f hSf_fast hphi_sm hpsi_real
    pφu pφv hφ_x_norm hRu hRv pRu pRv hQ_inst).trans
    (mul_le_mul_of_nonneg_right hdom5 (x2Norm_nonneg _ _ _))

/-- **Proof of Lemma `uc8:fast` (`DynStmtR5.uc8_fast_statement'`)** from
`Need.frozenallv4_five PF` and `Need.fasttransferv4_contour PF`. -/
theorem uc8_fast_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hfive : Need.frozenallv4_five PF)
    (hfast : fasttransferv4_contour_boundedM_final PF 1) :
    uc8_fast_statement' PF C := by
  intro hν23 hν1 Np ch Cf cf ηh _hch hCf hcf
  obtain ⟨C0, N, βstar, hC0, hβmin, hcore⟩ := uc8_fast_final_of_core PF C hfive hfast hν23 hν1 Np ch Cf cf ηh _hch hCf hcf
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large (by linarith only [hν23]) hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales (by linarith only [hν23]) hν1
  obtain ⟨βt, hβt_min, hβt⟩ := uc8_fast_thresholds (wPin := wPin) (βmin := βmin) C hν23 hν1
    Np Nfive (PosPoly.const 1 one_pos) Cf cf ηh Ω₁ βfive βfast βreg βsc hCf hcf hΩ₁
    (fun β hβ => (hreg_all β hβ).2.2.1)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨C0, N, max βstar βt, hC0, le_trans hβmin (le_max_left _ _), fun β hβ hβs hH hQ' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcore β hβ (le_trans (le_max_left _ _) hβs) hH hQ'
  have hbt := hβt β (le_trans (le_max_right _ _) hβs)
  have hfive_b := hfive_all β hβ hbt.1
  have hfast_b := hfast_all β hβ hbt.2.1
  have hreg_b := hreg_all β hbt.2.2.1
  have hP0 : 0 < refP ν β := by linarith only [hreg_b.2.1]
  have ha0 : 0 < refA ν β := by linarith only [hreg_b.1]
  have hlam_ge : refA ν β / 8 ≤ (PF.five β hβ).eig .fast := by
    have h1' := (abs_le.mp hfive_b.2.2.2.2.2.2.2.2.2.2.1).1
    have h2' : Ω₁ / 2 ≤ (PF.five β hβ).eig .fast / (refP ν β) ^ 2 := by linarith only [h1', hbt.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h3' := (le_div_iff₀ (sq_pos_of_pos hP0)).mp h2'
    linarith only [h3', hbt.2.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hphi_sm := hfast_b.2.2.1.1 .fast (by simp [unstableModes])
  refine ⟨h1, h2, h3, h4, fun Ru Rv hRu hRv hRpoly => ?_⟩
  obtain ⟨CR, kR, hCR⟩ := hRpoly
  have pRu : PolyGrowth Ru := ⟨CR, kR, fun x hx => le_trans (by linarith [abs_nonneg (Rv x), abs_nonneg (deriv Ru x), abs_nonneg (deriv Rv x)]) (hCR x hx)⟩
  have pRv : PolyGrowth Rv := ⟨CR, kR, fun x hx => le_trans (by linarith [abs_nonneg (Ru x), abs_nonneg (deriv Ru x), abs_nonneg (deriv Rv x)]) (hCR x hx)⟩
  exact h5 Ru Rv hRu.continuous hRv.continuous pRu pRv fun Y α hg heq =>
    hQ' _ Y _ _ hlam_ge (hRu.sub (contDiff_const.mul hphi_sm.1)) (hRv.sub (contDiff_const.mul hphi_sm.2)) hg heq

/-- Continuous-input version of `uc8_fast_of` (requiring only `Continuous Ru, Continuous Rv` and
`QualHypQ'_cont`, for classical solutions with `ContDiff ℝ 1` initial data). -/
theorem uc8_fast_continuous_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hfive : Need.frozenallv4_five PF)
    (hfast : fasttransferv4_contour_boundedM_final PF 1)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh : ℝ) (_hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        QualHypQ'_cont D →
        ‖S.psi .fast‖ ≤ C0 ∧
        ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        |modeGamma PF β .fast| ≤ N.eval a ∧
        ∀ (Ru Rv : ℝ → ℝ),
          Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
          |modeLdotSjR PF β hβ .fast Ru Rv| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := by
  obtain ⟨C0, N, βstar, hC0, hβmin, hcore⟩ := uc8_fast_final_of_core PF C hfive hfast hν23 hν1 Np ch Cf cf ηh _hch hCf hcf
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large (by linarith only [hν23]) hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales (by linarith only [hν23]) hν1
  obtain ⟨βt, hβt_min, hβt⟩ := uc8_fast_thresholds (wPin := wPin) (βmin := βmin) C hν23 hν1
    Np Nfive (PosPoly.const 1 one_pos) Cf cf ηh Ω₁ βfive βfast βreg βsc hCf hcf hΩ₁
    (fun β hβ => (hreg_all β hβ).2.2.1)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨C0, N, max βstar βt, hC0, le_trans hβmin (le_max_left _ _), fun β hβ hβs hH hQc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcore β hβ (le_trans (le_max_left _ _) hβs) hH hQc.toQualHypQ'
  have hbt := hβt β (le_trans (le_max_right _ _) hβs)
  have hfive_b := hfive_all β hβ hbt.1
  have hfast_b := hfast_all β hβ hbt.2.1
  have hreg_b := hreg_all β hbt.2.2.1
  have hP0 : 0 < refP ν β := by linarith only [hreg_b.2.1]
  have ha0 : 0 < refA ν β := by linarith only [hreg_b.1]
  have hlam_ge : refA ν β / 8 ≤ (PF.five β hβ).eig .fast := by
    have h1' := (abs_le.mp hfive_b.2.2.2.2.2.2.2.2.2.2.1).1
    have h2' : Ω₁ / 2 ≤ (PF.five β hβ).eig .fast / (refP ν β) ^ 2 := by linarith only [h1', hbt.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h3' := (le_div_iff₀ (sq_pos_of_pos hP0)).mp h2'
    linarith only [h3', hbt.2.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hphi_sm := hfast_b.2.2.1.1 .fast (by simp [unstableModes])
  refine ⟨h1, h2, h3, h4, fun Ru Rv hRu hRv pRu pRv =>
    h5 Ru Rv hRu hRv pRu pRv fun Y α hg heq =>
      hQc _ Y _ _ hlam_ge (hRu.sub (continuous_const.mul hphi_sm.1.continuous))
        (hRv.sub (continuous_const.mul hphi_sm.2.continuous)) hg heq⟩


/-- **B2 Headline: Lemma `uc8:fast` (`uc8_fast_statement' Φ.PF C`, paper line 27532)**,
unconditional for every `Φ : FinalData ν wPin` and every `C : CutsData`. -/
theorem uc8_fast_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    uc8_fast_statement' Φ.PF C :=
  uc8_fast_final_of Φ.PF C
    (K.frozenallv4_five_final Φ)
    (fasttransferv4_contour_boundedM_final_proved Φ one_pos)

/-- Continuous-input version of `uc8_fast_final` for `Φ.PF` (used by `uc8:forcing` and `uc8:outgoing`). -/
theorem uc8_fast_continuous_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh : ℝ) (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := Φ.PF.coupled β hβ
        let S := Φ.PF.five β hβ
        QualHypQ'_cont D →
        ‖S.psi .fast‖ ≤ C0 ∧
        ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        |modeGamma Φ.PF β .fast| ≤ N.eval a ∧
        ∀ (Ru Rv : ℝ → ℝ),
          Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
          |modeLdotSjR Φ.PF β hβ .fast Ru Rv| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) :=
  uc8_fast_continuous_final_of Φ.PF C
    (K.frozenallv4_five_final Φ)
    (fasttransferv4_contour_boundedM_final_proved Φ one_pos)
    hν23 hν1 Np ch Cf cf ηh hch hCf hcf

end FastFinal

end ThermoBlowup.Dyn.Final.B
