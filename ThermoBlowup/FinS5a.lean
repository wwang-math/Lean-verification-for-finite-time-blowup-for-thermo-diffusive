/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 5a): Smoothness of `φ_i`, Row Operator Norms on `canonEpsStar`, and `Ṡ`/`Ḟ_a` Continuity

Shared static building blocks for Track S Items S-e (`FinS5b.lean`) and S-f (`FinS6.lean`):
1. `phi_contDiff_top_final`: `ContDiff ℝ ∞ (S.phiU i) ∧ ContDiff ℝ ∞ (S.phiV i)` for all 5 modes
   `i : ModeIdx` (even/odd reflection of `IsNamed.columns_classical` + ODE `C^∞` bootstrap from
   `DynV1.prof_physODE_and_smooth`).
2. `psi_opNorm_bounds_final`: on the full `canonEpsStar` window of `FinalData Φ`,
   - `‖S.psi k‖ ≤ N.eval a` for all `k : ModeIdx`,
   - `‖S.psi j‖ ≤ N.eval a / √P` for `j ∈ frameModes` (via `DynPF2.canonPF'_frozenall_five` +
     `FrameCol.frame_core_family` `√P` lower bound on `‖S.phi j‖`),
   - `|S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a` for `j ∈ frameModes` (combining with
     `FinS1b0.canon_x2Norm_refFa_le_sqrtP`).
3. `refSdot_refFaDot_continuous`: global continuity (hence measurability) of `refSdotU`, `refSdotV`,
   `refFaDotU`, `refFaDotV` on `ℝ` via `DynV3.refProfile_joint_continuous` and
   `ProfileC1.cutv3_global_C1`.
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynPF2
import ThermoBlowup.DynV1
import ThermoBlowup.DynV3
import ThermoBlowup.FrameCore
import ThermoBlowup.CentralPairs
import ThermoBlowup.FinS1b0
import ThermoBlowup.FinS1c
import ThermoBlowup.FinS3b0

open Real Set Filter Topology MeasureTheory Metric BoundedContinuousFunction
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.FastCol
open ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.Dyn.V ThermoBlowup.Dyn.PF

/-! ### 1. Global `C^∞` smoothness of `(S.phiU i, S.phiV i)` on `ℝ` -/

private lemma hasDerivAt_even_zero_aux {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hright : HasDerivWithinAt f 0 (Ici 0) 0) : HasDerivAt f 0 0 := by
  have hleft : HasDerivWithinAt f 0 (Iic 0) 0 := by
    have hcomp := hright.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
      (fun x (hx : x ≤ 0) => show 0 ≤ -x by linarith)
    have hfun : f ∘ Neg.neg = f := funext heven
    rw [hfun] at hcomp
    simpa using hcomp
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivAt_odd_zero_aux {g : ℝ → ℝ} {d : ℝ} (hodd : ∀ x, g (-x) = -g x)
    (hright : HasDerivWithinAt g d (Ici 0) 0) : HasDerivAt g d 0 := by
  have hleft : HasDerivWithinAt g d (Iic 0) 0 := by
    have hcomp := (hright.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
      (fun x (hx : x ≤ 0) => show 0 ≤ -x by linarith)).neg
    have hfun : (fun x => -(g (-x))) = g := funext fun x => by rw [hodd, neg_neg]
    have hcomp' : HasDerivWithinAt (fun x => -(g (-x))) (-(d * (-1))) (Iic 0) 0 := hcomp
    rw [hfun] at hcomp'
    simpa using hcomp'
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivWithinAt_Ici_zero_of_cont {g g₁ : ℝ → ℝ}
    (hc0 : ContinuousOn g (Ici 0)) (hc1 : ContinuousOn g₁ (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt g (g₁ x) x) :
    HasDerivWithinAt g (g₁ 0) (Ici 0) 0 := by
  have hftc : ∀ x ≥ (0 : ℝ), g x = g 0 + ∫ t in (0 : ℝ)..x, g₁ t := by
    intro x hx
    have hsub : Icc 0 x ⊆ Ici 0 := fun _ ht => ht.1
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (hc0.mono hsub)
      (fun t ht => hd t ht.1) (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hx]; exact hc1.mono hsub)
    linarith only [h1]
  have hI : HasDerivWithinAt (fun x => ∫ t in (0 : ℝ)..x, g₁ t) (g₁ 0) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc0' := Metric.continuousWithinAt_iff.mp (hc1 0 self_mem_Ici) (ε / 2) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := hc0'
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    have hx_pos : 0 < x := by
      rcases hx with ⟨hx0, hne⟩
      exact lt_of_le_of_ne hx0 (Ne.symm (by simpa using hne))
    have hx_lt : x < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist; exact hdist
    have hsub : Icc 0 x ⊆ Ici 0 := fun _ ht => ht.1
    have hint1 : IntervalIntegrable g₁ volume 0 x :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx_pos.le]; exact hc1.mono hsub)
    have hslope : slope (fun y => ∫ t in (0 : ℝ)..y, g₁ t) 0 x - g₁ 0 =
        x⁻¹ * ∫ t in (0 : ℝ)..x, (g₁ t - g₁ 0) := by
      rw [slope_def_field, intervalIntegral.integral_same, sub_zero,
        intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [hx_pos.ne']
    rw [Real.dist_eq, hslope, abs_mul, abs_inv, abs_of_pos hx_pos]
    have hbound : |∫ t in (0 : ℝ)..x, (g₁ t - g₁ 0)| ≤ (ε / 2) * x := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
        (f := fun t => g₁ t - g₁ 0) (C := ε / 2) (fun t ht => by
          rw [uIoc_of_le hx_pos.le] at ht
          have htd : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_le_of_lt ht.2 hx_lt
          have h := hball ht.1.le htd
          rw [Real.dist_eq] at h; rw [Real.norm_eq_abs]; exact h.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos] at h1
      exact h1
    have h2 : x⁻¹ * |∫ t in (0 : ℝ)..x, (g₁ t - g₁ 0)| ≤ ε / 2 := by
      calc x⁻¹ * |∫ t in (0 : ℝ)..x, (g₁ t - g₁ 0)| ≤ x⁻¹ * ((ε / 2) * x) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hx_pos.le)
        _ = ε / 2 := by field_simp [hx_pos.ne']
    linarith only [h2, hε]
  have hadd := (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (g 0)).add hI
  rw [zero_add] at hadd
  exact hadd.congr (fun x hx => hftc x hx) (hftc 0 le_rfl)

/-- If `(u, u', v, v')` solves the linear eigen-ODE on all of `ℝ` with smooth coefficients
`f, w ∈ C^∞(ℝ)`, then `u, v ∈ C^∞(ℝ)`. -/
private lemma contDiff_top_of_eigenODE {a μ ν lam : ℝ} {f w u u' v v' : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (hu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu' : ∀ x : ℝ, HasDerivAt u'
      (ν⁻¹ * (a * x * u' x + (lam - μ + Real.exp (w x)) * u x + Real.exp (w x) * f x * v x)) x)
    (hv : ∀ x : ℝ, HasDerivAt v (v' x) x)
    (hv' : ∀ x : ℝ, HasDerivAt v'
      (a * x * v' x + lam * v x - ν⁻¹ * Real.exp (w x) * u x - ν⁻¹ * Real.exp (w x) * f x * v x) x) :
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v := by
  have hdu : deriv u = u' := funext fun x => (hu x).deriv
  have hdu' : deriv u' = fun x =>
      ν⁻¹ * (a * x * u' x + (lam - μ + Real.exp (w x)) * u x + Real.exp (w x) * f x * v x) :=
    funext fun x => (hu' x).deriv
  have hdv : deriv v = v' := funext fun x => (hv x).deriv
  have hdv' : deriv v' = fun x =>
      a * x * v' x + lam * v x - ν⁻¹ * Real.exp (w x) * u x - ν⁻¹ * Real.exp (w x) * f x * v x :=
    funext fun x => (hv' x).deriv
  have hdiff_u : Differentiable ℝ u := fun x => (hu x).differentiableAt
  have hdiff_u' : Differentiable ℝ u' := fun x => (hu' x).differentiableAt
  have hdiff_v : Differentiable ℝ v := fun x => (hv x).differentiableAt
  have hdiff_v' : Differentiable ℝ v' := fun x => (hv' x).differentiableAt
  have hE : ContDiff ℝ ∞ (fun x => Real.exp (w x)) := hw.exp
  have hEF : ContDiff ℝ ∞ (fun x => Real.exp (w x) * f x) := hE.mul hf
  have hnat : ∀ n : ℕ, ContDiff ℝ n u ∧ ContDiff ℝ n v ∧ ContDiff ℝ n u' ∧ ContDiff ℝ n v' := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, contDiff_zero]
      exact ⟨hdiff_u.continuous, hdiff_v.continuous, hdiff_u'.continuous, hdiff_v'.continuous⟩
    | succ n ih =>
      obtain ⟨hu_n, hv_n, hu'_n, hv'_n⟩ := ih
      have hEn : ContDiff ℝ n (fun x => Real.exp (w x)) := hE.of_le (by simp)
      have hEFn : ContDiff ℝ n (fun x => Real.exp (w x) * f x) := hEF.of_le (by simp)
      have hun1 : ContDiff ℝ (n + 1 : ℕ) u := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨hdiff_u, fun h => by simp at h, by rw [hdu]; exact hu'_n⟩
      have hvn1 : ContDiff ℝ (n + 1 : ℕ) v := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨hdiff_v, fun h => by simp at h, by rw [hdv]; exact hv'_n⟩
      have hu'n1 : ContDiff ℝ (n + 1 : ℕ) u' := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hdiff_u', fun h => by simp at h, ?_⟩
        rw [hdu']
        exact contDiff_const.mul
          ((((contDiff_const.mul contDiff_id).mul hu'_n).add
            ((contDiff_const.add hEn).mul hu_n)).add (hEFn.mul hv_n))
      have hv'n1 : ContDiff ℝ (n + 1 : ℕ) v' := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hdiff_v', fun h => by simp at h, ?_⟩
        rw [hdv']
        exact ((((contDiff_const.mul contDiff_id).mul hv'_n).add
          (contDiff_const.mul hv_n)).sub ((contDiff_const.mul hEn).mul hu_n)).sub
          (((contDiff_const.mul hEn).mul (hf.of_le (by simp))).mul hv_n)
      exact ⟨hun1, hvn1, hu'n1, hv'n1⟩
  exact ⟨contDiff_infty.mpr fun n => (hnat n).1, contDiff_infty.mpr fun n => (hnat n).2.1⟩

/-- **Global `C^∞` smoothness on `ℝ` of all five eigenfunctions `(S.phiU i, S.phiV i)`** for `Φ.PF`. -/
theorem phi_contDiff_top_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₀ : ℝ, Φ.β₁ ≤ β₀ ∧ ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
      ∀ i : ModeIdx, ContDiff ℝ ∞ ((Φ.PF.five β hβ).phiU i) ∧ ContDiff ℝ ∞ ((Φ.PF.five β hβ).phiV i) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β_sm, _, hsm⟩ := prof_physODE_and_smooth
  refine ⟨max (max Φ.β₁ β_cl) β_sm, (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβ0 i => ?_⟩
  have hβ_cl : β_cl ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_sm : β_sm ≤ β := (le_max_right _ _).trans hβ0
  obtain ⟨_, hprofF_sm, hprofW_sm⟩ := hsm ν hνI β hβ_sm
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hcnU : ClassicalNeumann (S.phiU i) (phiU1 S i) (phiU2 S i) := (hcl β hβ hβ_cl i).1
  have hcnV : ClassicalNeumann (S.phiV i) (phiV1 S i) (phiV2 S i) := (hcl β hβ hβ_cl i).2
  let a := refA ν β
  let μ := refMu ν β
  let u := S.phiU i
  let v := S.phiV i
  let u' : ℝ → ℝ := fun x => if 0 ≤ x then phiU1 S i x else -phiU1 S i (-x)
  let v' : ℝ → ℝ := fun x => if 0 ≤ x then phiV1 S i x else -phiV1 S i (-x)
  have hu_even : ∀ x, u (-x) = u x := fun x => by unfold u FiveModeData.phiU; rw [abs_neg]
  have hv_even : ∀ x, v (-x) = v x := fun x => by unfold v FiveModeData.phiV; rw [abs_neg]
  have hu'_odd : ∀ x, u' (-x) = -u' x := fun x => by
    dsimp only [u']
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx, neg_neg]
    · simp only [neg_zero, le_rfl, ↓reduceIte]
      have h0 : phiU1 S i 0 = 0 := hcnU.neumann
      rw [h0, neg_zero]
    · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]
  have hv'_odd : ∀ x, v' (-x) = -v' x := fun x => by
    dsimp only [v']
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx, neg_neg]
    · simp only [neg_zero, le_rfl, ↓reduceIte]
      have h0 : phiV1 S i 0 = 0 := hcnV.neumann
      rw [h0, neg_zero]
    · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]
  have hE_eq : ∀ x ≥ (0 : ℝ), D.prof.E x = Real.exp (profW ν β x) := fun x hx => by
    rw [D.hE_eq, ← profEvalE_eq_profE hx]; rfl
  have hF_eq : ∀ x ≥ (0 : ℝ), D.prof.F x = Real.exp (profW ν β x) * profF ν β x := fun x hx => by
    rw [D.hF_eq]; dsimp only
    rw [← profEvalE_eq_profE hx, max_eq_left hx]
    unfold profEvalE profF; rw [abs_of_nonneg hx]
  have hμ_eq : D.prof.μ = μ := D.hμ_eq
  have hphiU2_eq : ∀ x ≥ (0 : ℝ), phiU2 S i x =
      ν⁻¹ * (a * x * u' x + (S.eig i - μ + Real.exp (profW ν β x)) * u x +
        Real.exp (profW ν β x) * profF ν β x * v x) := fun x hx => by
    unfold phiU2
    have h1 : D.prof.E x = Real.exp (profW ν β x) := hE_eq x hx
    have h2 : D.prof.F x = Real.exp (profW ν β x) * profF ν β x := hF_eq x hx
    have h3 : D.prof.μ = μ := hμ_eq
    change ν⁻¹ * (a * x * phiU1 S i x + (S.eig i - D.prof.μ + D.prof.E x) * u x +
      D.prof.F x * v x) = _
    rw [h1, h2, h3]; simp only [u', hx, ↓reduceIte]
  have hphiV2_eq : ∀ x ≥ (0 : ℝ), phiV2 S i x =
      a * x * v' x + S.eig i * v x - ν⁻¹ * Real.exp (profW ν β x) * u x -
        ν⁻¹ * Real.exp (profW ν β x) * profF ν β x * v x := fun x hx => by
    unfold phiV2
    have h1 : D.prof.E x = Real.exp (profW ν β x) := hE_eq x hx
    have h2 : D.prof.F x = Real.exp (profW ν β x) * profF ν β x := hF_eq x hx
    change a * x * phiV1 S i x + S.eig i * v x - ν⁻¹ * D.prof.E x * u x -
      ν⁻¹ * D.prof.F x * v x = _
    rw [h1, h2]; simp only [v', hx, ↓reduceIte]; ring
  have hdu_all : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have hd := (hcnU.deriv1 (-x) hpos).comp x (hasDerivAt_neg x)
      have hfun : S.phiU i ∘ Neg.neg = u := funext hu_even
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      simp only [u', not_le.mpr hx, ↓reduceIte]; ring
    · have hr := hasDerivWithinAt_Ici_zero_of_cont hcnU.cont0 hcnU.cont1 hcnU.deriv1
      rw [hcnU.neumann] at hr
      have h0 : u' 0 = 0 := by
        simp only [u', le_rfl, ↓reduceIte]; exact hcnU.neumann
      rw [h0]; exact hasDerivAt_even_zero_aux hu_even hr
    · have hd := hcnU.deriv1 x hx
      refine hd.congr_deriv ?_
      simp only [u', hx.le, ↓reduceIte]
  have hdv_all : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have hd := (hcnV.deriv1 (-x) hpos).comp x (hasDerivAt_neg x)
      have hfun : S.phiV i ∘ Neg.neg = v := funext hv_even
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      simp only [v', not_le.mpr hx, ↓reduceIte]; ring
    · have hr := hasDerivWithinAt_Ici_zero_of_cont hcnV.cont0 hcnV.cont1 hcnV.deriv1
      rw [hcnV.neumann] at hr
      have h0 : v' 0 = 0 := by
        simp only [v', le_rfl, ↓reduceIte]; exact hcnV.neumann
      rw [h0]; exact hasDerivAt_even_zero_aux hv_even hr
    · have hd := hcnV.deriv1 x hx
      refine hd.congr_deriv ?_
      simp only [v', hx.le, ↓reduceIte]
  have hdu'_all : ∀ x : ℝ, HasDerivAt u'
      (ν⁻¹ * (a * x * u' x + (S.eig i - μ + Real.exp (profW ν β x)) * u x +
        Real.exp (profW ν β x) * profF ν β x * v x)) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have hd := ((hcnU.deriv2 (-x) hpos).comp x (hasDerivAt_neg x)).neg
      have hev : (fun t => -phiU1 S i (-t)) =ᶠ[𝓝 x] u' := by
        filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hx)] with t ht
        have ht0 : t < 0 := ht
        simp only [u', not_le.mpr ht0, ↓reduceIte]
      refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [hphiU2_eq (-x) hpos.le, hu'_odd x, hu_even x, hv_even x,
        profW_even ν β x, profF_even ν β x]
      ring
    · have hr : HasDerivWithinAt u' (phiU2 S i 0) (Ici 0) 0 := by
        have h0 := hasDerivWithinAt_Ici_zero_of_cont hcnU.cont1 hcnU.cont2 hcnU.deriv2
        exact h0.congr (fun t (ht : 0 ≤ t) => by simp only [u', ht, ↓reduceIte])
          (by simp only [u', le_rfl, ↓reduceIte])
      rw [hphiU2_eq 0 le_rfl] at hr
      exact hasDerivAt_odd_zero_aux hu'_odd hr
    · have hd := hcnU.deriv2 x hx
      have hev : phiU1 S i =ᶠ[𝓝 x] u' := by
        filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with t ht
        have ht0 : 0 < t := ht
        simp only [u', ht0.le, ↓reduceIte]
      exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv (hphiU2_eq x hx.le)
  have hdv'_all : ∀ x : ℝ, HasDerivAt v'
      (a * x * v' x + S.eig i * v x - ν⁻¹ * Real.exp (profW ν β x) * u x -
        ν⁻¹ * Real.exp (profW ν β x) * profF ν β x * v x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have hd := ((hcnV.deriv2 (-x) hpos).comp x (hasDerivAt_neg x)).neg
      have hev : (fun t => -phiV1 S i (-t)) =ᶠ[𝓝 x] v' := by
        filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hx)] with t ht
        have ht0 : t < 0 := ht
        simp only [v', not_le.mpr ht0, ↓reduceIte]
      refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [hphiV2_eq (-x) hpos.le, hv'_odd x, hu_even x, hv_even x,
        profW_even ν β x, profF_even ν β x]
      ring
    · have hr : HasDerivWithinAt v' (phiV2 S i 0) (Ici 0) 0 := by
        have h0 := hasDerivWithinAt_Ici_zero_of_cont hcnV.cont1 hcnV.cont2 hcnV.deriv2
        exact h0.congr (fun t (ht : 0 ≤ t) => by simp only [v', ht, ↓reduceIte])
          (by simp only [v', le_rfl, ↓reduceIte])
      rw [hphiV2_eq 0 le_rfl] at hr
      exact hasDerivAt_odd_zero_aux hv'_odd hr
    · have hd := hcnV.deriv2 x hx
      have hev : phiV1 S i =ᶠ[𝓝 x] v' := by
        filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with t ht
        have ht0 : 0 < t := ht
        simp only [v', ht0.le, ↓reduceIte]
      exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv (hphiV2_eq x hx.le)
  exact contDiff_top_of_eigenODE hprofF_sm hprofW_sm hdu_all hdu'_all hdv_all hdv'_all

/-! ### 2. All-mode row operator norms and frame `F_a` pairing on the full `canonEpsStar` window -/

set_option maxHeartbeats 1600000 in
/-- **Uniform row operator norms and frame `F_a` pairing on `Φ.PF`**:
on the full `canonEpsStar` window (no new existential `ε_star`),
- `‖S.psi k‖ ≤ N.eval a` for all `k : ModeIdx`,
- `‖S.psi j‖ ≤ N.eval a / √P` for `j ∈ frameModes`,
- `|S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a` for `j ∈ frameModes`. -/
theorem psi_opNorm_bounds_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := Φ.PF.five β hβ
        (∀ k : ModeIdx, ‖S.psi k‖ ≤ N.eval a) ∧
        (∀ j ∈ frameModes, ‖S.psi j‖ ≤ N.eval a / √P) ∧
        (∀ j ∈ frameModes, |S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  -- Upstream bounds on the EXACT `canonEpsStar` window
  obtain ⟨C_f, _, KN, DN, β_five, _, hCf, _, hKN1, _, _, _, ht1, ht2, hfive⟩ :=
    canonPF'_frozenall_five Φ.hL1 Φ.hL2 Φ.hwPin
  obtain ⟨C_cr, n_cr, hCcr1, β_cr, hcr⟩ :=
    CentralCol.central_rows_family hν1 hν2 Φ.isNamed.named.central
  obtain ⟨_, _, _, h₁_fr, _, _, _, hh₁_pos, β_fr, hfr⟩ :=
    FrameCol.frame_core_family hω hωs hd₀ (H := 0) le_rfl (K := 2600) (by norm_num)
  obtain ⟨N_Fa, β_Fa, _, hFa⟩ := canon_x2Norm_refFa_le_sqrtP
  obtain ⟨β_st, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Frame eigenvalue window `9/10 * a ≤ λ_1, λ_2 ≤ 3 * a` from `ht1`, `ht2`
  obtain ⟨β_e1, he1⟩ := Filter.eventually_atTop.mp (ht1.eventually
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)))
  obtain ⟨β_e2, he2⟩ := Filter.eventually_atTop.mp (ht2.eventually
    (Metric.ball_mem_nhds (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)))
  obtain ⟨C_tot, hCtot_eq⟩ : ∃ x : ℝ, x =
      max (KN + C_f + C_cr + 1) (2 * KN / h₁_fr + 1) := ⟨_, rfl⟩
  obtain ⟨D_tot, hDtot_eq⟩ : ∃ k : ℕ, k = max (DN + 2) n_cr := ⟨_, rfl⟩
  have hCtot_pos : 0 < C_tot := by
    rw [hCtot_eq]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let N_base : PosPoly := (PosPoly.const C_tot hCtot_pos).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow D_tot)
  let N : PosPoly := N_base.add (N_Fa.mul N_base)
  let β₀ : ℝ := max (max (max Φ.β₁ β_five) (max β_cr β_fr))
    (max (max (max β_Fa β_st) β_cf) (max β_e1 β_e2))
  refine ⟨N, β₀,
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β hβ hβ0 => ?_⟩
  simp only [β₀, max_le_iff] at hβ0
  obtain ⟨⟨⟨_, hβ_five⟩, hβ_cr, hβ_fr⟩, ⟨⟨hβ_Fa, hβ_st⟩, hβ_cf⟩, hβ_e1, hβ_e2⟩ := hβ0
  have hβ_min : canonBetaMin ν ≤ β := Φ.hβ₁.trans hβ
  have hCF := hcf β hβ_cf ν hνI
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hA1 : 1 ≤ a + 1 := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hNbase_eval : N_base.eval a = C_tot * (a + 1) ^ D_tot := by
    simp only [N_base, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  have hNbase_le : N_base.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add, PosPoly.eval_mul]
    have h1 := mul_nonneg (N_Fa.eval_nonneg ha0.le) (N_base.eval_nonneg ha0.le)
    linarith only [h1]
  have hNFa_mul_le : N_Fa.eval a * N_base.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add, PosPoly.eval_mul]
    have h1 := N_base.eval_nonneg ha0.le
    linarith only [h1]
  -- Riesz projection norms on `Φ.PF` (= `canonPF'` projections!)
  have hfiveβ := hfive β hβ_min hβ_five
  have hR_sum : ‖rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)‖ +
      ‖rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)‖ +
      ‖rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)‖ +
      ‖rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)‖ ≤ KN * (a + 1) ^ DN := by
    exact hfiveβ.2.2.2.2.2.2.2.1
  have hR_fast : ‖rieszP D.res (S.eig .fast : ℂ) (S.rad .fast)‖ ≤ C_f :=
    hfiveβ.2.2.2.2.2.2.2.2
  -- Helper: `‖S.psi k‖ ≤ ‖rieszP k‖ / ‖S.phi k‖`
  have hpsi_le_div : ∀ k : ModeIdx, 0 < ‖(S.phi k : H2Space a)‖ →
      ‖S.psi k‖ ≤ ‖rieszP D.res (S.eig k : ℂ) (S.rad k)‖ / ‖(S.phi k : H2Space a)‖ := by
    intro k hφ0
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hφ0.le) fun U => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hφ0]
    calc ‖S.psi k U‖ * ‖(S.phi k : H2Space a)‖
        = ‖S.psi k U • (S.phi k : H2Space a)‖ := (norm_smul _ _).symm
      _ = ‖rieszP D.res (S.eig k : ℂ) (S.rad k) U‖ := by rw [S.hpsi_riesz]
      _ ≤ ‖rieszP D.res (S.eig k : ℂ) (S.rad k)‖ * ‖U‖ := ContinuousLinearMap.le_opNorm _ _
  -- Weak & fast row bounds (since `‖S.phi .weak‖ = ‖S.phi .fast‖ = 1`)
  have hpsi_weak : ‖S.psi .weak‖ ≤ KN * (a + 1) ^ DN := by
    have h1 := hpsi_le_div .weak (by rw [S.hnorm_weak]; exact zero_lt_one)
    rw [S.hnorm_weak, div_one] at h1
    refine h1.trans ?_
    linarith only [hR_sum, norm_nonneg (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)),
      norm_nonneg (rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)),
      norm_nonneg (rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))]
  have hpsi_fast : ‖S.psi .fast‖ ≤ C_f := by
    have h1 := hpsi_le_div .fast (by rw [S.hnorm_fast]; exact zero_lt_one)
    rw [S.hnorm_fast, div_one] at h1
    exact h1.trans hR_fast
  -- Amplitude row bound from `CentralCol.central_rows_family`
  have hpsi_amp : ‖S.psi .amp‖ ≤ C_cr * a ^ n_cr := by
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
    exact ((hcr β hβ_cr D).2.2 _ _ _ _ hCP).2.2.2.1
  -- Frame lower bound `‖S.phi j‖ ≥ (h₁_fr / (2 * (a + 1)^2)) * √P` and `‖S.psi j‖ ≤ (2 * KN / h₁_fr) * (a + 1)^(DN + 2) / √P`
  obtain ⟨xc, s_fr, xh, Z_fr, F_fr, hfr₀⟩ := hfr β hβ_fr ν hν1 hν2
  have hpsi_frame : ∀ j ∈ frameModes,
      ‖S.psi j‖ ≤ (2 * KN / h₁_fr) * (a + 1) ^ (DN + 2) / √P := by
    intro j hj
    have hcases : j = .frame1 ∨ j = .frame2 := by simpa [frameModes] using hj
    have heig_rng : 9 / 10 * a ≤ S.eig j ∧ S.eig j ≤ 3 * a := by
      rcases hcases with rfl | rfl
      · have h1 := he1 β hβ_e1
        rw [Real.dist_eq] at h1
        have heq : S.eig .frame1 = Canon.lam1 canonK canonK' ν β := Φ.eig_eq β hβ .frame1
        rw [heq]; have := abs_lt.mp h1
        constructor
        · have := (lt_div_iff₀ ha0).mp (by linarith only [this.1] : (9 / 10 : ℝ) < Canon.lam1 canonK canonK' ν β / a)
          linarith only [this]
        · have := (div_lt_iff₀ ha0).mp (by linarith only [this.2] : Canon.lam1 canonK canonK' ν β / a < 3)
          linarith only [this]
      · have h2 := he2 β hβ_e2
        rw [Real.dist_eq] at h2
        have heq : S.eig .frame2 = Canon.lam2 canonK canonK' ν β := Φ.eig_eq β hβ .frame2
        rw [heq]; have := abs_lt.mp h2
        constructor
        · have := (lt_div_iff₀ ha0).mp (by linarith only [this.1] : (9 / 10 : ℝ) < Canon.lam2 canonK canonK' ν β / a)
          linarith only [this]
        · have := (div_lt_iff₀ ha0).mp (by linarith only [this.2] : Canon.lam2 canonK canonK' ν β / a < 3)
          linarith only [this]
    have hphi_ne : (S.phi j : H2Space a) ≠ 0 := by
      intro h0
      have := S.hbiorth j j; simp only [↓reduceIte, h0, map_zero] at this
      exact zero_ne_one this
    have hfb := hfr₀ D (S.phi j) (S.eig j) (S.hphi_eig j) hphi_ne heig_rng.1 heig_rng.2
    have hpin1 : ‖R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a)‖ = 1 := by
      rw [norm_pinX_eq_abs_pinCoeff S j]
      rcases hcases with rfl | rfl
      · unfold FiveModeData.pinCoeff; rw [S.hnorm_frame1, abs_one]
      · unfold FiveModeData.pinCoeff; rw [S.hnorm_frame2, abs_one]
    -- Lower bound `‖(S.phi j).2‖` by integrating `ouW a x * ‖v x‖^2` on `[xc - 1/a, xc]`
    have hphi_lo : h₁_fr / (2 * (a + 1) ^ 2) * √P ≤ ‖(S.phi j : H2Space a)‖ := by
      have hv_fd : (S.phi j : H2Space a).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi j).2).2⟩
      have hv_int : IntegrableOn (fun x => ouW a x * ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2) (Ioi 0) := by
        have hm := (Lp.memLp (S.phi j : H2Space a).2).ae_eq (ouRep_spec D.ha hv_fd).2.1
        exact integrableOn_ouW_mul D.ha ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      have hxc_le1 : xc ≤ 1 := F_fr.hxcK.trans F_fr.hK1
      have hlo_pos : 0 < xc - 1 / a := by
        have h1a : 1 / a ≤ 1 / 10 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith only [ha50]
        linarith only [F_fr.hxc1, h1a]
      have hsub : Icc (xc - 1 / a) xc ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hlo_pos hx.1
      have houW_lo : ∀ x ∈ Icc (xc - 1 / a) xc, 1 / (4 * (1 + a) ^ 2 * P) ≤ ouW a x := by
        intro x hx
        have hx1 : x ≤ 1 := hx.2.trans hxc_le1
        have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hlo_pos, hx.1, hx1]
        have he1 : Real.exp (-(a / 2)) ≤ ouW a x := by
          unfold ouW; apply Real.exp_le_exp.mpr; nlinarith only [ha0, hx2]
        have he2 : 1 / (4 * (1 + a) ^ 2 * P) ≤ Real.exp (-(a / 2)) := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (Real.exp_pos _)]
          have hexp := F_fr.hexpP
          have hsq4 : 1 ≤ (4 * (1 + a) ^ 2 : ℝ) := by nlinarith only [ha1]
          nlinarith only [hexp, hP0, hsq4]
        exact he2.trans he1
      have hpt_lo : ∀ x ∈ Icc (xc - 1 / a) xc,
          (h₁_fr * P) ^ 2 / (4 * (1 + a) ^ 2 * P) ≤
            ouW a x * ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 := by
        intro x hx
        have hvl : h₁_fr * P ≤ ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ := by
          have h1 := hfb.lower x hx
          change h₁_fr * P * ‖R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a)‖ ≤ _ at h1
          rwa [hpin1, mul_one] at h1
        have hv2 : (h₁_fr * P) ^ 2 ≤ ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hvl 2
        calc (h₁_fr * P) ^ 2 / (4 * (1 + a) ^ 2 * P)
            = 1 / (4 * (1 + a) ^ 2 * P) * (h₁_fr * P) ^ 2 := by ring
          _ ≤ ouW a x * ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 :=
              mul_le_mul (houW_lo x hx) hv2 (by positivity) (ouW_pos a x).le
      have hint_ge : (1 / a) * ((h₁_fr * P) ^ 2 / (4 * (1 + a) ^ 2 * P)) ≤
          ‖(S.phi j : H2Space a).2‖ ^ 2 := by
        have hrep := rep_norm_sq D.ha hv_fd
        rw [integral_ouMeasure_real] at hrep
        rw [hrep]
        have hmono1 : ∫ x in Icc (xc - 1 / a) xc, ((h₁_fr * P) ^ 2 / (4 * (1 + a) ^ 2 * P)) ≤
            ∫ x in Icc (xc - 1 / a) xc, ouW a x * ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp)) (hv_int.mono_set hsub) measurableSet_Icc hpt_lo
        have hmono2 : ∫ x in Icc (xc - 1 / a) xc, ouW a x * ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 ≤
            ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 :=
          setIntegral_mono_set hv_int
            (Eventually.of_forall fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
            (Eventually.of_forall hsub)
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (sub_le_self xc (by positivity)),
          sub_sub_cancel] at hmono1
        exact hmono1.trans hmono2
      have hsq_lo : (h₁_fr / (2 * (a + 1) ^ 2) * √P) ^ 2 ≤ ‖(S.phi j : H2Space a).2‖ ^ 2 := by
        have h1 : (h₁_fr / (2 * (a + 1) ^ 2) * √P) ^ 2 = h₁_fr ^ 2 * P / (4 * (a + 1) ^ 4) := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hP0.le]; ring
        have h2 : (1 / a) * ((h₁_fr * P) ^ 2 / (4 * (1 + a) ^ 2 * P)) =
            h₁_fr ^ 2 * P / (4 * a * (1 + a) ^ 2) := by field_simp [ha0.ne', hP0.ne']
        have h3 : 4 * a * (1 + a) ^ 2 ≤ 4 * (a + 1) ^ 4 := by
          have ha_le : a ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          nlinarith only [ha_le, sq_nonneg (a + 1)]
        have h4 : h₁_fr ^ 2 * P / (4 * (a + 1) ^ 4) ≤ h₁_fr ^ 2 * P / (4 * a * (1 + a) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h3
        rw [h1]; exact h4.trans (h2 ▸ hint_ge)
      have h2_le : h₁_fr / (2 * (a + 1) ^ 2) * √P ≤ ‖(S.phi j : H2Space a).2‖ := by
        have h := Real.sqrt_le_sqrt hsq_lo
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
      exact h2_le.trans (norm_snd_le (S.phi j : H2Space a))
    have hphi_pos : 0 < ‖(S.phi j : H2Space a)‖ := lt_of_lt_of_le (by positivity) hphi_lo
    have hR_j : ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ ≤ KN * (a + 1) ^ DN := by
      rcases hcases with rfl | rfl <;>
        linarith only [hR_sum, norm_nonneg (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)),
          norm_nonneg (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)),
          norm_nonneg (rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)),
          norm_nonneg (rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))]
    calc ‖S.psi j‖
        ≤ ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ / ‖(S.phi j : H2Space a)‖ := hpsi_le_div j hphi_pos
      _ ≤ (KN * (a + 1) ^ DN) / (h₁_fr / (2 * (a + 1) ^ 2) * √P) :=
          div_le_div₀ (by positivity) hR_j (by positivity) hphi_lo
      _ = (2 * KN / h₁_fr) * (a + 1) ^ (DN + 2) / √P := by
          rw [pow_add]; field_simp [hh₁_pos.ne', hsP0.ne']
  -- Combine into all three conclusions
  have hp_DN : (a + 1) ^ DN ≤ (a + 1) ^ D_tot :=
    pow_le_pow_right₀ hA1 (by rw [hDtot_eq]; exact (Nat.le_add_right DN 2).trans (le_max_left _ _))
  have hp_DN2 : (a + 1) ^ (DN + 2) ≤ (a + 1) ^ D_tot :=
    pow_le_pow_right₀ hA1 (by rw [hDtot_eq]; exact le_max_left _ _)
  have hp_cr : a ^ n_cr ≤ (a + 1) ^ D_tot :=
    (pow_le_pow_left₀ ha0.le (by linarith only [ha1]) n_cr).trans
      (pow_le_pow_right₀ hA1 (by rw [hDtot_eq]; exact le_max_right _ _))
  have h1_le_A : 1 ≤ (a + 1) ^ D_tot := one_le_pow₀ hA1
  have hC1 : KN + C_f + C_cr + 1 ≤ C_tot := by
    rw [hCtot_eq]; exact le_max_left _ _
  have hC2 : 2 * KN / h₁_fr + 1 ≤ C_tot := by
    rw [hCtot_eq]; exact le_max_right _ _
  have hfr_Nbase : ∀ j ∈ frameModes, ‖S.psi j‖ ≤ N_base.eval a / √P := fun j hj => by
    rw [hNbase_eval]
    calc ‖S.psi j‖ ≤ (2 * KN / h₁_fr) * (a + 1) ^ (DN + 2) / √P := hpsi_frame j hj
      _ ≤ C_tot * (a + 1) ^ D_tot / √P :=
          div_le_div_of_nonneg_right
            (mul_le_mul (by linarith only [hC2]) hp_DN2 (by positivity) hCtot_pos.le) hsP0.le
  have hfr_N : ∀ j ∈ frameModes, ‖S.psi j‖ ≤ N.eval a / √P := fun j hj =>
    (hfr_Nbase j hj).trans (div_le_div_of_nonneg_right hNbase_le hsP0.le)
  refine ⟨fun k => ?_, hfr_N, fun j hj => ?_⟩
  · refine le_trans ?_ hNbase_le
    rw [hNbase_eval]
    cases k with
    | weak =>
      exact hpsi_weak.trans (mul_le_mul (by linarith only [hC1, hCf, hCcr1]) hp_DN (by positivity) hCtot_pos.le)
    | amp =>
      exact hpsi_amp.trans (mul_le_mul (by linarith only [hC1, hCf, hKN1]) hp_cr (by positivity) hCtot_pos.le)
    | frame1 =>
      have h := hfr_Nbase .frame1 (by simp [frameModes])
      rw [hNbase_eval] at h
      exact h.trans (div_le_self (by positivity) hsP1)
    | frame2 =>
      have h := hfr_Nbase .frame2 (by simp [frameModes])
      rw [hNbase_eval] at h
      exact h.trans (div_le_self (by positivity) hsP1)
    | fast =>
      calc ‖S.psi .fast‖ ≤ C_f := hpsi_fast
        _ ≤ C_tot * 1 := by linarith only [hC1, hKN1, hCcr1]
        _ ≤ C_tot * (a + 1) ^ D_tot := mul_le_mul_of_nonneg_left h1_le_A hCtot_pos.le
  · have hFa_x2 := hFa β hβ_Fa ν hνI
    have hSt := hst β hβ_st ν hνI
    have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := PF.ae_pos_ouMeasure a
    have hFa_u : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) := by
      refine (memLp_complex (hSt.cnFaU.memLp0 D.ha)).ae_eq ?_
      filter_upwards [hae_pos] with x hpos
      congr 1; unfold refFaU profF'; simp only [hpos.le, ↓reduceIte]
    have hFa_v : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) := by
      refine (memLp_complex (hSt.cnFaV.memLp0 D.ha)).ae_eq ?_
      filter_upwards [hae_pos] with x hpos
      congr 1; unfold refFaV profW'; simp only [hpos.le, ↓reduceIte]
    have hnorm_Fa : ‖(R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
        R10.toLpOU a (fun x => (refFaV ν β x : ℂ)))‖ ≤ N_Fa.eval a * √P :=
      (norm_toX2_le_x2Norm D.ha hFa_u hFa_v).trans hFa_x2
    calc |S.psiFn j (refFaU ν β) (refFaV ν β)|
        ≤ ‖S.psi j (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
            R10.toLpOU a (fun x => (refFaV ν β x : ℂ)))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖S.psi j‖ * ‖(R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
            R10.toLpOU a (fun x => (refFaV ν β x : ℂ)))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (N_base.eval a / √P) * (N_Fa.eval a * √P) :=
          mul_le_mul (hfr_Nbase j hj) hnorm_Fa (norm_nonneg _)
            (div_nonneg (N_base.eval_nonneg ha0.le) hsP0.le)
      _ = N_Fa.eval a * N_base.eval a := by field_simp [hsP0.ne']
      _ ≤ N.eval a := hNFa_mul_le

/-! ### 3. Global continuity (hence measurability) of `refSdotU/V` and `refFaDotU/V` on `ℝ` -/

private lemma continuous_of_even_Icc {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x)
    (hIcc : ∀ X ≥ (0 : ℝ), ContinuousOn g (Icc 0 X)) : Continuous g := by
  have hIci : ContinuousOn g (Ici 0) := by
    intro x hx
    have h1 := hIcc (x + 1) (by linarith [mem_Ici.mp hx]) x ⟨hx, by linarith⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : x < x + 1)),
      self_mem_nhdsWithin] with y hy1 hy2
    exact ⟨hy2, hy1.le⟩
  have hcomp : Continuous (fun x => g |x|) :=
    hIci.comp_continuous continuous_abs (fun x => abs_nonneg x)
  have heq : (fun x => g |x|) = g := funext fun x => by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven]
  rwa [heq] at hcomp

set_option maxHeartbeats 800000 in
/-- Global continuity of `refSdotU`, `refSdotV`, `refFaDotU`, `refFaDotV` on `ℝ` for large `β`. -/
theorem refSdot_refFaDot_continuous {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀,
      Continuous (refSdotU ν β) ∧ Continuous (refSdotV ν β) ∧
      Continuous (refFaDotU ν β) ∧ Continuous (refFaDotV ν β) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_j, hβ_j1, hj⟩ := refProfile_joint_continuous
  obtain ⟨β_c, hc⟩ := ProfileC1.cutv3_global_C1 canonColdFamily
  obtain ⟨β_sm, hβ_sm1, hsm⟩ := prof_physODE_and_smooth
  let β_base := max β_c β_sm
  refine ⟨max β_j β_base + 1, by linarith [hβ_j1, le_max_left β_j β_base], fun β hβ => ?_⟩
  have hβ_gt_j : β_j < β := by linarith [le_max_left β_j β_base]
  have hβ_gt_b : β_base < β := by linarith [le_max_right β_j β_base]
  -- Continuity of `refSdotU` and `refSdotV` from `refProfile_joint_continuous` + evenness
  have hSdotU_c : Continuous (refSdotU ν β) := by
    refine continuous_of_even_Icc (fun x => by
      unfold refSdotU refDot
      have h : (fun β' => profF ν β' (-x)) = fun β' => profF ν β' x := funext fun β' => profF_even ν β' x
      rw [h]) fun X hX => ?_
    have h1 := (hj ν hνI X hX).2.2.2.2.1
    have h2 : ContinuousOn (fun x : ℝ => (β, x)) (Icc 0 X) :=
      continuousOn_const.prodMk continuousOn_id
    exact (h1.comp h2 (fun x (hx : x ∈ Icc 0 X) => ⟨hβ_gt_j, hx⟩)).congr (fun _ _ => rfl)
  have hSdotV_c : Continuous (refSdotV ν β) := by
    refine continuous_of_even_Icc (fun x => by
      unfold refSdotV refDot
      have h : (fun β' => profW ν β' (-x)) = fun β' => profW ν β' x := funext fun β' => profW_even ν β' x
      rw [h]) fun X hX => ?_
    have h1 := (hj ν hνI X hX).2.2.2.2.2
    have h2 : ContinuousOn (fun x : ℝ => (β, x)) (Icc 0 X) :=
      continuousOn_const.prodMk continuousOn_id
    exact (h1.comp h2 (fun x (hx : x ∈ Icc 0 X) => ⟨hβ_gt_j, hx⟩)).congr (fun _ _ => rfl)
  -- Continuity of `refFaDotU` and `refFaDotV` from `ProfileC1.cutv3_global_C1` + evenness
  have hFaU_even : ∀ β' x, refFaU ν β' (-x) = refFaU ν β' x := fun β' x => by
    unfold refFaU profF'
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx]; ring
    · simp
    · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]; ring
  have hFaV_even : ∀ β' x, refFaV ν β' (-x) = refFaV ν β' x := fun β' x => by
    unfold refFaV profW'
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx]; ring
    · simp
    · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]; ring
  have hderiv_bcf : ∀ {X : ℝ} (hX : 0 ≤ X)
      (G : ℝ → Icc (0 : ℝ) X →ᵇ ℝ) (g : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 1 G (Ici β_base) →
      (∀ β' ≥ β_base, ∀ x (hx : x ∈ Icc 0 X), G β' ⟨x, hx⟩ = g β' x) →
      ContinuousOn (fun x => deriv (fun β' => g β' x) β) (Icc 0 X) := by
    intro X hX G g hG hG_eq
    have hG_diff : HasDerivAt G (deriv G β) β :=
      ((hG.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hβ_gt_b)).hasDerivAt
    have hpt : ∀ x (hx : x ∈ Icc (0 : ℝ) X), deriv (fun β' => g β' x) β = (deriv G β) ⟨x, hx⟩ := by
      intro x hx
      let ev : (Icc (0 : ℝ) X →ᵇ ℝ) →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun f => f ⟨x, hx⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 (fun f => by rw [one_mul]; exact f.norm_coe_le_norm ⟨x, hx⟩)
      have hcomp : HasDerivAt (fun β' => G β' ⟨x, hx⟩) (ev (deriv G β)) β :=
        ev.hasFDerivAt.comp_hasDerivAt β hG_diff
      have hev : (fun β' => G β' ⟨x, hx⟩) =ᶠ[𝓝 β] (fun β' => g β' x) := by
        filter_upwards [Ici_mem_nhds hβ_gt_b] with β' hβ'
        exact hG_eq β' hβ' x hx
      exact (hcomp.congr_of_eventuallyEq hev.symm).deriv
    have hc_sub : Continuous (fun y : Icc (0 : ℝ) X => (deriv G β) y) := (deriv G β).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc_sub.congr fun ⟨x, hx⟩ => (hpt x hx).symm
  have hFaDotU_c : Continuous (refFaDotU ν β) := by
    refine continuous_of_even_Icc (fun x => by
      unfold refFaDotU refDot
      have h : (fun β' => refFaU ν β' (-x)) = fun β' => refFaU ν β' x := funext fun β' => hFaU_even β' x
      rw [h]) fun X hX => ?_
    have hcd : ContDiffOn ℝ 1 (ProfileC1.refF'BcfIcc canonK canonK' ν X) (Ici β_base) :=
      ((hc ν hνI).2.2.2.2.2.2.1 X hX).2.1.mono (Ici_subset_Ici.mpr (le_max_left _ _))
    have hG_eq : ∀ β' ≥ β_base, ∀ x (hx : x ∈ Icc 0 X),
        ProfileC1.refF'BcfIcc canonK canonK' ν X β' ⟨x, hx⟩ =
          asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      intro β' hβ' x hx
      have hsmβ := hsm ν hνI β' ((le_max_right _ _).trans hβ')
      have hF'c0 : ContinuousOn (ProfileC1.refF' canonK canonK' ν β') (Icc 0 X) := by
        have h1 : Continuous (deriv (profF ν β')) := hsmβ.2.1.continuous_deriv (by simp)
        refine h1.continuousOn.congr fun y hy => ?_
        have hd : deriv (profF ν β') y = profF' ν β' y := (hsmβ.1 y).1.deriv
        rw [hd]; unfold profF'; simp only [hy.1, ↓reduceIte]; rfl
      simp only [ProfileC1.refF'BcfIcc, hF'c0, ↓reduceDIte]; rfl
    have hc_d := hderiv_bcf hX _ _ hcd hG_eq
    refine ((continuousOn_id.mul ((continuousOn_const (c := β)).mul hc_d)).neg).congr fun x hx => ?_
    unfold refFaDotU refDot
    have hfun : (fun β' => refFaU ν β' x) =
        fun β' => (-x) * asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold refFaU profF'; simp only [hx.1, ↓reduceIte]; ring
    rw [hfun, deriv_const_mul_field]; simp only [Pi.neg_apply, Pi.mul_apply, id_eq]; ring
  have hFaDotV_c : Continuous (refFaDotV ν β) := by
    refine continuous_of_even_Icc (fun x => by
      unfold refFaDotV refDot
      have h : (fun β' => refFaV ν β' (-x)) = fun β' => refFaV ν β' x := funext fun β' => hFaV_even β' x
      rw [h]) fun X hX => ?_
    have hcd : ContDiffOn ℝ 1 (ProfileC1.refW'BcfIcc canonK canonK' ν X) (Ici β_base) :=
      ((hc ν hνI).2.2.2.2.2.2.1 X hX).2.2.2.mono (Ici_subset_Ici.mpr (le_max_left _ _))
    have hG_eq : ∀ β' ≥ β_base, ∀ x (hx : x ∈ Icc 0 X),
        ProfileC1.refW'BcfIcc canonK canonK' ν X β' ⟨x, hx⟩ =
          asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      intro β' hβ' x hx
      have hsmβ := hsm ν hνI β' ((le_max_right _ _).trans hβ')
      have hW'c0 : ContinuousOn (ProfileC1.refW' canonK canonK' ν β') (Icc 0 X) := by
        have h1 : Continuous (deriv (profW ν β')) := hsmβ.2.2.continuous_deriv (by simp)
        refine h1.continuousOn.congr fun y hy => ?_
        have hd : deriv (profW ν β') y = profW' ν β' y := (hsmβ.1 y).2.2.1.deriv
        rw [hd]; unfold profW'; simp only [hy.1, ↓reduceIte]; rfl
      simp only [ProfileC1.refW'BcfIcc, hW'c0, ↓reduceDIte]; rfl
    have hc_d := hderiv_bcf hX _ _ hcd hG_eq
    refine ((continuousOn_id.mul ((continuousOn_const (c := β)).mul hc_d)).neg).congr fun x hx => ?_
    unfold refFaDotV refDot
    have hfun : (fun β' => refFaV ν β' x) =
        fun β' => (-x) * asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) x - 2 := by
      funext β'; unfold refFaV profW'; simp only [hx.1, ↓reduceIte]; ring
    rw [hfun, deriv_sub_const, deriv_const_mul_field]; simp only [Pi.neg_apply, Pi.mul_apply, id_eq]; ring
  exact ⟨hSdotU_c, hSdotV_c, hFaDotU_c, hFaDotV_c⟩

end ThermoBlowup.Dyn.Final.S
