/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 4a): Modular Initial Layer (`uc8:initial` — `_of` Theorems)

Re-proves the modular initial-layer theorems against the split & repaired Round 12
propositions (`FinStmt1.lean`: `ct17_norms`, `ct17_moments_final`, `ct17_transfer_diff`,
`ct17_negligible_final`, `IsNegligible'`, `fimiv7_identification_final_statement`) with
ZERO `FinK*` and ZERO `DynVIIC7` imports:
1. `uc8_initial_negligible_C_final_of`: arbitrary `C : CutsData` (no `Kstar ≤ C.Kin` needed),
   matching what Track B (`uc8:ambient`) needs for the negligible initial remainder under `IsNegligible'`.
2. `uc8_initial_uniform_final_of`: uniform-in-`(M₀, Ng)` version of `uc8:initial` (paper line 28453),
   with `(Kstar, c, N)` strictly independent of `(M₀, Ng)` and `Kstar` independent of `C`.
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVIIB4a1

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff Pointwise
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.T

/-! ### Section 1: Private analytic & algebraic helpers (adapted from `DynVIIB4a1`) -/

private lemma integrableOn_Ioi_shift_left {f : ℝ → ℝ} {t : ℝ} (h : IntegrableOn f (Ioi t)) :
    IntegrableOn (fun σ => f (t + σ)) (Ioi 0) := by
  have hpre : (fun σ : ℝ => t + σ) ⁻¹' Ioi t = Ioi 0 := by ext σ; simp
  have h1 := ((measurePreserving_add_left volume t).integrableOn_comp_preimage (measurableEmbedding_addLeft t)).mpr h
  rwa [hpre] at h1

private lemma integral_Ioi_shift_left {f : ℝ → ℝ} (t : ℝ) :
    (∫ σ in Ioi 0, f (t + σ)) = ∫ τ in Ioi t, f τ := by
  have hpre : (fun σ : ℝ => t + σ) ⁻¹' Ioi t = Ioi 0 := by ext σ; simp
  have h1 := (measurePreserving_add_left volume t).setIntegral_preimage_emb (measurableEmbedding_addLeft t) f (Ioi t)
  rwa [hpre] at h1

private lemma uc8_trick_split_bound {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {C : CutsData} {r : SemigroupReal.augDom D.ha}
    {P lamStar t c_dec B_Y B_X : ℝ} {Fa g : H2Space a} {j : ℂ}
    (hP0 : 0 < P) (hP1 : 1 < refP ν β) (hci : innerC0 < refP ν β + C.M * Real.log (refP ν β))
    (hlam : 0 < lamStar) (ht : 0 ≤ t) (hc : 0 < c_dec)
    (hFa_dom : Fa ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hpair_ev : ∀ τ > 0, S.splitKernel τ (-Fa, (1 : ℂ)) =
      (Real.exp (-(P * τ)) : ℂ) • (-Fa, (1 : ℂ)))
    (hTrick_int : IntegrableOn
      (fun σ : ℝ => Real.exp (-(lamStar * σ)) •
        S.augSemigroup (t + σ) (S.projStable (g - j • Fa, j)))
      (Ioi (0 : ℝ)))
    (hTrick_eq : S.augSemigroup t (S.projStable (r : AugSpace a)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lamStar * σ)) •
        S.augSemigroup (t + σ) (S.projStable (g - j • Fa, j)))
    (hY_int : IntegrableOn (fun τ => Real.exp (c_dec * a * τ) *
      S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) (Ioi 0))
    (hX_int : IntegrableOn (fun τ => Real.exp (c_dec * a * τ) *
      ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) (Ioi 0))
    (hY_le : (∫ τ in Ioi 0, Real.exp (c_dec * a * τ) *
      S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) ≤ B_Y)
    (hX_le : (∫ τ in Ioi 0, Real.exp (c_dec * a * τ) *
      ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) ≤ B_X) :
    let out := S.augSemigroup t (S.projStable (r : AugSpace a))
    S.augYNorm C.M out ≤
      ‖j‖ / (lamStar + P) * Real.exp (-(P * t)) * S.augYNorm C.M (-Fa, (1 : ℂ)) +
        Real.exp (-(c_dec * a * t)) * B_Y ∧
    ‖out.1‖ ≤
      ‖j‖ / (lamStar + P) * Real.exp (-(P * t)) * ‖Fa‖ +
        Real.exp (-(c_dec * a * t)) * B_X := by
  have hlamP : 0 < lamStar + P := add_pos hlam hP0
  have hsrc_split : ((g - j • Fa, j) : AugSpace a) = (g, (0 : ℂ)) + j • (-Fa, (1 : ℂ)) := by
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, smul_neg, sub_eq_add_neg]
    · simp
  let fPair : ℝ → AugSpace a := fun σ =>
    (j * (Real.exp (-(P * t)) : ℂ)) • (Real.exp (-((lamStar + P) * σ)) • (-Fa, (1 : ℂ)))
  let fField : ℝ → AugSpace a := fun σ =>
    Real.exp (-(lamStar * σ)) • S.augSemigroup (t + σ) (S.projStable (g, (0 : ℂ)))
  have hpair_int : IntegrableOn fPair (Ioi 0) := by
    have h1 : IntegrableOn (fun σ => Real.exp (-((lamStar + P) * σ))) (Ioi 0) := by
      have h0 := integrableOn_exp_mul_Ioi (a := -(lamStar + P)) (neg_lt_zero.mpr hlamP) 0
      have hfun : (fun σ : ℝ => Real.exp (-((lamStar + P) * σ))) = fun σ => Real.exp (-(lamStar + P) * σ) := by
        funext σ; congr 1; ring
      rw [hfun]; exact h0
    exact (h1.smul_const ((-Fa, (1 : ℂ)) : AugSpace a)).smul (j * (Real.exp (-(P * t)) : ℂ))
  have hpair_val : (∫ σ in Ioi 0, fPair σ) =
      (j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)) • (-Fa, (1 : ℂ)) := by
    have h1 : (∫ σ in Ioi 0, Real.exp (-((lamStar + P) * σ))) = (lamStar + P)⁻¹ := by
      have h0 := integral_exp_mul_Ioi (a := -(lamStar + P)) (neg_lt_zero.mpr hlamP) 0
      have hfun : (fun σ : ℝ => Real.exp (-((lamStar + P) * σ))) = fun σ => Real.exp (-(lamStar + P) * σ) := by
        funext σ; congr 1; ring
      rw [hfun, h0]; simp only [mul_zero, Real.exp_zero]; rw [neg_div_neg_eq, one_div]
    change ∫ σ in Ioi 0, (j * (Real.exp (-(P * t)) : ℂ)) • (Real.exp (-((lamStar + P) * σ)) • (-Fa, (1 : ℂ))) = _
    rw [integral_smul, integral_smul_const, h1, real_smul_aug, smul_smul]
    congr 1; rw [div_eq_mul_inv, Complex.ofReal_inv]; ring
  have hsplit_ae : ∀ σ ∈ Ioi (0 : ℝ),
      Real.exp (-(lamStar * σ)) • S.augSemigroup (t + σ) (S.projStable (g - j • Fa, j)) =
      fField σ + fPair σ := by
    intro σ hσ
    have htσ : 0 < t + σ := by linarith only [ht, hσ.out]
    have hsk : S.augSemigroup (t + σ) (S.projStable (-Fa, (1 : ℂ))) =
        (Real.exp (-(P * (t + σ))) : ℂ) • (-Fa, (1 : ℂ)) := by
      have h := hpair_ev (t + σ) htσ
      unfold FiveModeData.splitKernel at h
      simpa only [htσ, ↓reduceIte] using h
    rw [hsrc_split, map_add, map_add, map_smul, map_smul, hsk, smul_add]
    refine congrArg (fField σ + ·) ?_
    dsimp only [fPair]
    rw [real_smul_aug, real_smul_aug, smul_smul, smul_smul, smul_smul]
    refine congrArg (· • ((-Fa, (1 : ℂ)) : AugSpace a)) ?_
    rw [mul_comm _ j, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    exact congrArg (fun r : ℝ => j * ((Real.exp r : ℝ) : ℂ)) (by ring)
  have hfield_int : IntegrableOn fField (Ioi 0) := by
    have hsub := hTrick_int.sub hpair_int
    refine hsub.congr_fun (fun σ hσ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hsplit_ae σ hσ, add_sub_cancel_right]
  have hout_eq : S.augSemigroup t (S.projStable (r : AugSpace a)) =
      (j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)) • (-Fa, (1 : ℂ)) + ∫ σ in Ioi 0, fField σ := by
    rw [hTrick_eq, setIntegral_congr_fun measurableSet_Ioi hsplit_ae,
      integral_add hfield_int hpair_int, hpair_val, add_comm]
  have hdom_out : R10.pairFormDomain D.ha (S.augSemigroup t (S.projStable (r : AugSpace a))).1 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [FiveModeData.augSemigroup, Sectorial.semigroup_zero, one_apply_eq_self]
      exact pairFormDomain_of_ouDomain (Submodule.mem_prod.mp (projStable_mem_augDom S r.2)).1
    · exact augSemigroup_mem_pairFormDomain S ht_pos _
  have hdom_pair : R10.pairFormDomain D.ha ((-Fa, (1 : ℂ)) : AugSpace a).1 := by
    have : ((-Fa, (1 : ℂ)) : AugSpace a).1 = (-1 : ℂ) • Fa := by simp
    rw [this]; exact (pairFormDomain_of_ouDomain hFa_dom).smul (-1 : ℂ)
  have hdom_field : R10.pairFormDomain D.ha (∫ σ in Ioi 0, fField σ).1 := by
    have heq : (∫ σ in Ioi 0, fField σ).1 = (S.augSemigroup t (S.projStable (r : AugSpace a))).1 -
        (j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)) • ((-Fa, (1 : ℂ)) : AugSpace a).1 := by
      have := congrArg Prod.fst hout_eq
      simp only [Prod.fst_add, Prod.smul_fst] at this
      rw [this]; abel
    rw [heq]; exact hdom_out.sub (hdom_pair.smul _)
  have hfField_eq : ∀ σ ∈ Ioi (0 : ℝ),
      fField σ = ((Real.exp (-(lamStar * σ)) : ℝ) : ℂ) • S.splitKernel (t + σ) (g, (0 : ℂ)) := by
    intro σ hσ
    have htσ : 0 < t + σ := by linarith only [ht, hσ.out]
    dsimp only [fField, FiveModeData.splitKernel]
    simp only [htσ, ↓reduceIte]
    exact real_smul_aug _ _
  have hfField_dom : ∀ σ ∈ Ioi (0 : ℝ), R10.pairFormDomain D.ha (fField σ).1 := fun σ hσ => by
    have htσ : 0 < t + σ := by linarith only [ht, hσ.out]
    rw [hfField_eq σ hσ, Prod.smul_fst]
    have h1 := augSemigroup_mem_pairFormDomain S htσ (S.projStable (g, (0 : ℂ)))
    have hsk : (S.splitKernel (t + σ) (g, (0 : ℂ))).1 = (S.augSemigroup (t + σ) (S.projStable (g, (0 : ℂ)))).1 := by
      unfold FiveModeData.splitKernel; simp only [htσ, ↓reduceIte]
    rw [hsk]; exact h1.smul _
  have hfField_cont : ContinuousOn fField (Ioi 0) := fun σ hσ => by
    have htσ : 0 < t + σ := by linarith only [ht, hσ.out]
    have hc1 : ContinuousAt (fun x => Real.exp (-(lamStar * x))) σ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
    have hc2 : ContinuousAt (fun x => S.augSemigroup (t + x) (S.projStable (g, (0 : ℂ)))) σ := by
      have hderiv := Sectorial.semigroup_hasDerivAt S.hresB htσ
      exact ((ContinuousLinearMap.apply ℂ (AugSpace a) _).continuous.continuousAt.comp hderiv.continuousAt).comp
        (continuous_const.add continuous_id).continuousAt
    exact (hc1.smul hc2).continuousWithinAt
  have hY_shift_int : IntegrableOn (fun σ => Real.exp (-(c_dec * a * t)) *
      (Real.exp (c_dec * a * (t + σ)) * S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ))))) (Ioi 0) :=
    (integrableOn_Ioi_shift_left (hY_int.mono_set (Ioi_subset_Ioi ht))).const_mul _
  have hY_fField_le : ∀ σ ∈ Ioi (0 : ℝ), S.augYNorm C.M (fField σ) ≤
      Real.exp (-(c_dec * a * t)) *
        (Real.exp (c_dec * a * (t + σ)) * S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ)))) := by
    intro σ hσ
    have htσ : 0 < t + σ := by linarith only [ht, hσ.out]
    rw [hfField_eq σ hσ]
    have hdom_sk : R10.pairFormDomain D.ha (S.splitKernel (t + σ) (g, (0 : ℂ))).1 := by
      unfold FiveModeData.splitKernel; simp only [htσ, ↓reduceIte]; exact augSemigroup_mem_pairFormDomain S htσ _
    have hsm := augYNorm_smul_le S (M := C.M) ((Real.exp (-(lamStar * σ)) : ℝ) : ℂ) hdom_sk
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsm
    have hexp1 : Real.exp (-(lamStar * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hlam, hσ.out])
    have hexp2 : 1 ≤ Real.exp (-(c_dec * a * t)) * Real.exp (c_dec * a * (t + σ)) := by
      rw [← Real.exp_add]
      have heq : -(c_dec * a * t) + c_dec * a * (t + σ) = c_dec * a * σ := by ring
      rw [heq]; exact Real.one_le_exp (by have := D.ha; have := hσ.out; positivity)
    have hnn := augYNorm_nonneg S C.M (S.splitKernel (t + σ) (g, (0 : ℂ)))
    calc S.augYNorm C.M (((Real.exp (-(lamStar * σ)) : ℝ) : ℂ) • S.splitKernel (t + σ) (g, (0 : ℂ)))
        ≤ Real.exp (-(lamStar * σ)) * S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ))) := hsm
      _ ≤ 1 * S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ))) := mul_le_mul_of_nonneg_right hexp1 hnn
      _ ≤ (Real.exp (-(c_dec * a * t)) * Real.exp (c_dec * a * (t + σ))) *
            S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ))) := mul_le_mul_of_nonneg_right hexp2 hnn
      _ = _ := by ring
  have hY_fField_int : IntegrableOn (fun σ => S.augYNorm C.M (fField σ)) (Ioi 0) := by
    have hmeas_strip := stripSup_aestronglyMeasurable_of_continuousOn D.ha hP1 C.hM_pos hci
      measurableSet_Ioi (continuous_fst.comp_continuousOn hfField_cont) hfField_dom
    have hmeas_wf : AEStronglyMeasurable
        (fun σ => a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (fField σ).1.1‖)
        (volume.restrict (Ioi 0)) :=
      (continuousOn_const.mul ((D.prof.SE.op.continuous.comp (continuous_fst.comp continuous_fst)).norm.comp_continuousOn hfField_cont)).aestronglyMeasurable measurableSet_Ioi
    have hmeas_k : AEStronglyMeasurable (fun σ => ‖(fField σ).2‖) (volume.restrict (Ioi 0)) :=
      (continuous_snd.norm.comp_continuousOn hfField_cont).aestronglyMeasurable measurableSet_Ioi
    have hmeas_ell : AEStronglyMeasurable (fun σ => ‖(refP ν β : ℂ) * S.ellCLM (fField σ).1‖) (volume.restrict (Ioi 0)) :=
      ((continuous_const.mul (S.ellCLM.continuous.comp continuous_fst)).norm.comp_continuousOn hfField_cont).aestronglyMeasurable measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun σ => S.augYNorm C.M (fField σ)) (volume.restrict (Ioi 0)) := by
      unfold FiveModeData.augYNorm R10.y0C2Norm R10.y0Norm
      exact ((hmeas_strip.add hmeas_wf).add hmeas_k).add hmeas_ell
    refine Integrable.mono' hY_shift_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (augYNorm_nonneg S C.M _)]
    exact hY_fField_le σ hσ
  have hY_field_bd : S.augYNorm C.M (∫ σ in Ioi 0, fField σ) ≤ Real.exp (-(c_dec * a * t)) * B_Y := by
    have h1 := augYNorm_integral_le S hP1 C.hM_pos hci measurableSet_Ioi hfield_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hfField_dom) hdom_field hY_fField_int
    have h2 : (∫ σ in Ioi 0, S.augYNorm C.M (fField σ)) ≤
        ∫ σ in Ioi 0, Real.exp (-(c_dec * a * t)) *
          (Real.exp (c_dec * a * (t + σ)) * S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ)))) :=
      setIntegral_mono_on hY_fField_int hY_shift_int measurableSet_Ioi hY_fField_le
    have h3 : (∫ σ in Ioi 0, Real.exp (c_dec * a * (t + σ)) *
        S.augYNorm C.M (S.splitKernel (t + σ) (g, (0 : ℂ)))) ≤ B_Y := by
      rw [integral_Ioi_shift_left (f := fun τ => Real.exp (c_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) t]
      exact (setIntegral_mono_set hY_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ =>
          mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg S C.M _))
        (Eventually.of_forall (Ioi_subset_Ioi ht))).trans hY_le
    rw [integral_const_mul] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hX_field_bd : ‖(∫ σ in Ioi 0, fField σ).1‖ ≤ Real.exp (-(c_dec * a * t)) * B_X := by
    let Lfst : AugSpace a →L[ℝ] H2Space a :=
      (ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ
    have h1 : (∫ σ in Ioi 0, fField σ).1 = ∫ σ in Ioi 0, (fField σ).1 :=
      (Lfst.integral_comp_comm hfield_int).symm
    have hF1_int : IntegrableOn (fun σ => ‖(fField σ).1‖) (Ioi 0) := (Lfst.integrable_comp hfield_int).norm
    have hX_shift_int : IntegrableOn (fun σ => Real.exp (-(c_dec * a * t)) *
        (Real.exp (c_dec * a * (t + σ)) * ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖)) (Ioi 0) :=
      (integrableOn_Ioi_shift_left (hX_int.mono_set (Ioi_subset_Ioi ht))).const_mul _
    have hX_le_pt : ∀ σ ∈ Ioi (0 : ℝ), ‖(fField σ).1‖ ≤
        Real.exp (-(c_dec * a * t)) *
          (Real.exp (c_dec * a * (t + σ)) * ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖) := fun σ hσ => by
      rw [hfField_eq σ hσ, Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(lamStar * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hlam, hσ.out])
      have hexp2 : 1 ≤ Real.exp (-(c_dec * a * t)) * Real.exp (c_dec * a * (t + σ)) := by
        rw [← Real.exp_add]
        have heq : -(c_dec * a * t) + c_dec * a * (t + σ) = c_dec * a * σ := by ring
        rw [heq]; exact Real.one_le_exp (by have := D.ha; have := hσ.out; positivity)
      calc Real.exp (-(lamStar * σ)) * ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖
          ≤ 1 * ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
        _ ≤ (Real.exp (-(c_dec * a * t)) * Real.exp (c_dec * a * (t + σ))) *
              ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖ := mul_le_mul_of_nonneg_right hexp2 (norm_nonneg _)
        _ = _ := by ring
    have h2 : ‖(∫ σ in Ioi 0, fField σ).1‖ ≤
        ∫ σ in Ioi 0, Real.exp (-(c_dec * a * t)) *
          (Real.exp (c_dec * a * (t + σ)) * ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖) := by
      rw [h1]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hF1_int hX_shift_int measurableSet_Ioi hX_le_pt)
    have h3 : (∫ σ in Ioi 0, Real.exp (c_dec * a * (t + σ)) * ‖(S.splitKernel (t + σ) (g, (0 : ℂ))).1‖) ≤ B_X := by
      rw [integral_Ioi_shift_left (f := fun τ => Real.exp (c_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) t]
      exact (setIntegral_mono_set hX_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (Eventually.of_forall (Ioi_subset_Ioi ht))).trans hX_le
    rw [integral_const_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
  have hcoef_norm : ‖j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)‖ =
      ‖j‖ / (lamStar + P) * Real.exp (-(P * t)) := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hlamP, abs_of_pos (Real.exp_pos _)]
  constructor
  · rw [hout_eq]
    have hdom_psm : R10.pairFormDomain D.ha
        (((j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)) • (-Fa, (1 : ℂ)) : AugSpace a)).1 := by
      rw [Prod.smul_fst]; exact hdom_pair.smul _
    have htri := augYNorm_add_le S (M := C.M) hdom_psm hdom_field
    have hsm := augYNorm_smul_le S (M := C.M) (j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)) hdom_pair
    rw [hcoef_norm] at hsm
    linarith only [htri, hsm, hY_field_bd]
  · rw [hout_eq, Prod.fst_add, Prod.smul_fst]
    have htri := norm_add_le ((j / ((lamStar + P : ℝ) : ℂ) * (Real.exp (-(P * t)) : ℂ)) • (-Fa))
      (∫ σ in Ioi 0, fField σ).1
    rw [norm_smul, norm_neg, hcoef_norm] at htri
    linarith only [htri, hX_field_bd]

private lemma splitKernel_decomp_moment {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {C : CutsData} {P σ_dec N_id N_ord : ℝ} {g gP : H2Space a} {hB : HSpace a}
    {θ : ModeIdx → ℂ} {B_p B_b B_c : ℝ}
    (hP1 : 1 < refP ν β) (hci : innerC0 < refP ν β + C.M * Real.log (refP ν β))
    (hdecomp : g = gP + R10.burnSource ν D.prof hB +
      ∑ i ∈ centralModes, θ i • (((S.eig i + a : ℝ) : ℂ) • (S.phi i : H2Space a)))
    (hP_Yint : IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ)))) (Ioi 0))
    (hP_Xint : IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖) (Ioi 0))
    (hP_Yle : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ)))) ≤ N_id / P * B_p)
    (hP_Xle : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖) ≤ N_id / √P * B_p)
    (hB_Yint : IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ)))) (Ioi 0))
    (hB_Xint : IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖) (Ioi 0))
    (hB_Yle : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ)))) ≤ N_id * B_b)
    (hB_Xle : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖) ≤ N_id * B_b)
    (hC_all : ∀ i ∈ centralModes,
      let imp : H2Space a := (((S.eig i + a : ℝ) : ℂ)) • (S.phi i : H2Space a)
      ‖θ i‖ ≤ B_c ∧
      IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (imp, (0 : ℂ)))) (Ioi 0) ∧
      IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (imp, (0 : ℂ))).1‖) (Ioi 0) ∧
      (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (imp, (0 : ℂ)))) ≤ N_ord * a / P ∧
      (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (imp, (0 : ℂ))).1‖) ≤ N_ord) :
    IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) (Ioi 0) ∧
    IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) (Ioi 0) ∧
    (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) ≤
      N_id / P * B_p + N_id * B_b + 2 * B_c * (N_ord * a / P) ∧
    (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) ≤
      N_id / √P * B_p + N_id * B_b + 2 * B_c * N_ord := by
  set impW : H2Space a := (((S.eig .weak + a : ℝ) : ℂ)) • (S.phi .weak : H2Space a)
  set impA : H2Space a := (((S.eig .amp + a : ℝ) : ℂ)) • (S.phi .amp : H2Space a)
  have hcw := hC_all .weak (by simp [centralModes])
  have hca := hC_all .amp (by simp [centralModes])
  have hBc0 : 0 ≤ B_c := (norm_nonneg (θ .weak)).trans hcw.1
  have hlin : ∀ τ > 0, S.splitKernel τ (g, (0 : ℂ)) =
      S.splitKernel τ (gP, (0 : ℂ)) + S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ)) +
      θ .weak • S.splitKernel τ (impW, (0 : ℂ)) + θ .amp • S.splitKernel τ (impA, (0 : ℂ)) := fun τ hτ => by
    unfold FiveModeData.splitKernel
    simp only [hτ, ↓reduceIte]
    have hg' : (g, (0 : ℂ)) = (gP, (0 : ℂ)) + (R10.burnSource ν D.prof hB, (0 : ℂ)) +
        θ .weak • (impW, (0 : ℂ)) + θ .amp • (impA, (0 : ℂ)) := by
      have hne : (ModeIdx.weak : ModeIdx) ≠ .amp := by decide
      ext1
      · change g = gP + R10.burnSource ν D.prof hB + θ .weak • impW + θ .amp • impA
        rw [hdecomp, centralModes, Finset.sum_pair hne]; abel
      · simp
    rw [hg', map_add, map_add, map_add, map_smul, map_smul, map_add, map_add, map_add, map_smul, map_smul]
  have hdom_sk : ∀ (x : H2Space a) (τ : ℝ), 0 < τ → R10.pairFormDomain D.ha (S.splitKernel τ (x, (0 : ℂ))).1 :=
    fun x τ hτ => by unfold FiveModeData.splitKernel; simp only [hτ, ↓reduceIte]; exact augSemigroup_mem_pairFormDomain S hτ _
  have hdomY : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ))) ≤
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ))) +
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))) +
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ)))) +
      ‖θ .amp‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impA, (0 : ℂ)))) := fun τ hτ => by
    rw [hlin τ hτ.out]
    have d1 := hdom_sk gP τ hτ.out
    have d2 := hdom_sk (R10.burnSource ν D.prof hB) τ hτ.out
    have d3 : R10.pairFormDomain D.ha (θ .weak • S.splitKernel τ (impW, (0 : ℂ))).1 := by
      rw [Prod.smul_fst]; exact (hdom_sk impW τ hτ.out).smul (θ .weak)
    have d4 : R10.pairFormDomain D.ha (θ .amp • S.splitKernel τ (impA, (0 : ℂ))).1 := by
      rw [Prod.smul_fst]; exact (hdom_sk impA τ hτ.out).smul (θ .amp)
    have d12 : R10.pairFormDomain D.ha (S.splitKernel τ (gP, (0 : ℂ)) + S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1 := by
      rw [Prod.fst_add]; exact d1.add d2
    have d123 : R10.pairFormDomain D.ha (S.splitKernel τ (gP, (0 : ℂ)) + S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ)) +
        θ .weak • S.splitKernel τ (impW, (0 : ℂ))).1 := by
      rw [Prod.fst_add]; exact d12.add d3
    have t1 := augYNorm_add_le S (M := C.M) d123 d4
    have t2 := augYNorm_add_le S (M := C.M) d12 d3
    have t3 := augYNorm_add_le S (M := C.M) d1 d2
    have s3 := augYNorm_smul_le S (M := C.M) (θ .weak) (hdom_sk impW τ hτ.out)
    have s4 := augYNorm_smul_le S (M := C.M) (θ .amp) (hdom_sk impA τ hτ.out)
    have hsum : S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ)) + S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ)) +
        θ .weak • S.splitKernel τ (impW, (0 : ℂ)) + θ .amp • S.splitKernel τ (impA, (0 : ℂ))) ≤
        S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ))) + S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))) +
        ‖θ .weak‖ * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ))) +
        ‖θ .amp‖ * S.augYNorm C.M (S.splitKernel τ (impA, (0 : ℂ))) := by linarith only [t1, t2, t3, s3, s4]
    have hm := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (σ_dec * a * τ)).le
    linarith only [hm]
  have hdomX : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖ ≤
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖ +
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖ +
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖) +
      ‖θ .amp‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impA, (0 : ℂ))).1‖) := fun τ hτ => by
    rw [hlin τ hτ.out]
    simp only [Prod.fst_add, Prod.smul_fst]
    have t1 := norm_add_le ((S.splitKernel τ (gP, (0 : ℂ))).1 + (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1 +
      θ .weak • (S.splitKernel τ (impW, (0 : ℂ))).1) (θ .amp • (S.splitKernel τ (impA, (0 : ℂ))).1)
    have t2 := norm_add_le ((S.splitKernel τ (gP, (0 : ℂ))).1 + (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1)
      (θ .weak • (S.splitKernel τ (impW, (0 : ℂ))).1)
    have t3 := norm_add_le (S.splitKernel τ (gP, (0 : ℂ))).1 (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1
    rw [norm_smul] at t1 t2
    have hsum : ‖(S.splitKernel τ (gP, (0 : ℂ))).1 + (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1 +
        θ .weak • (S.splitKernel τ (impW, (0 : ℂ))).1 + θ .amp • (S.splitKernel τ (impA, (0 : ℂ))).1‖ ≤
        ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖ + ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖ +
        ‖θ .weak‖ * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖ + ‖θ .amp‖ * ‖(S.splitKernel τ (impA, (0 : ℂ))).1‖ := by
      linarith only [t1, t2, t3]
    have hm := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (σ_dec * a * τ)).le
    linarith only [hm]
  have hcont_sk : ContinuousOn (fun τ => S.splitKernel τ (g, (0 : ℂ))) (Ioi 0) := fun τ hτ => by
    have hderiv := Sectorial.semigroup_hasDerivAt S.hresB hτ.out
    have hc : ContinuousWithinAt (fun τ => S.augSemigroup τ (S.projStable (g, (0 : ℂ)))) (Ioi 0) τ :=
      ((ContinuousLinearMap.apply ℂ (AugSpace a) (S.projStable (g, (0 : ℂ)))).continuous.continuousAt.comp
        hderiv.continuousAt).continuousWithinAt
    exact hc.congr (fun s hs => by unfold FiveModeData.splitKernel; simp only [hs.out, ↓reduceIte])
      (by unfold FiveModeData.splitKernel; simp only [hτ.out, ↓reduceIte])
  have hY12 : IntegrableOn (fun τ =>
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ))) +
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ)))) (Ioi 0) :=
    hP_Yint.add hB_Yint
  have hY3 : IntegrableOn (fun τ =>
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ))))) (Ioi 0) :=
    hcw.2.1.const_mul _
  have hY4 : IntegrableOn (fun τ =>
      ‖θ .amp‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impA, (0 : ℂ))))) (Ioi 0) :=
    hca.2.1.const_mul _
  have hY123 := hY12.add hY3
  have hY_rhs_int := hY123.add hY4
  have hX12 := hP_Xint.add hB_Xint
  have hX3 := hcw.2.2.1.const_mul ‖θ .weak‖
  have hX4 := hca.2.2.1.const_mul ‖θ .amp‖
  have hX123 := hX12.add hX3
  have hX_rhs_int := hX123.add hX4
  have hY_int : IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) (Ioi 0) := by
    have hmeas_strip := stripSup_aestronglyMeasurable_of_continuousOn D.ha hP1 C.hM_pos hci
      measurableSet_Ioi (continuous_fst.comp_continuousOn hcont_sk) (fun τ hτ => hdom_sk g τ hτ.out)
    have hmeas_wf : AEStronglyMeasurable
        (fun τ => a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (S.splitKernel τ (g, (0 : ℂ))).1.1‖)
        (volume.restrict (Ioi 0)) :=
      (continuousOn_const.mul ((D.prof.SE.op.continuous.comp (continuous_fst.comp continuous_fst)).norm.comp_continuousOn hcont_sk)).aestronglyMeasurable measurableSet_Ioi
    have hmeas_k : AEStronglyMeasurable (fun τ => ‖(S.splitKernel τ (g, (0 : ℂ))).2‖) (volume.restrict (Ioi 0)) :=
      (continuous_snd.norm.comp_continuousOn hcont_sk).aestronglyMeasurable measurableSet_Ioi
    have hmeas_ell : AEStronglyMeasurable (fun τ => ‖(refP ν β : ℂ) * S.ellCLM (S.splitKernel τ (g, (0 : ℂ))).1‖) (volume.restrict (Ioi 0)) :=
      ((continuous_const.mul (S.ellCLM.continuous.comp continuous_fst)).norm.comp_continuousOn hcont_sk).aestronglyMeasurable measurableSet_Ioi
    have hmeas_exp : AEStronglyMeasurable (fun τ => Real.exp (σ_dec * a * τ)) (volume.restrict (Ioi 0)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun τ => Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) (volume.restrict (Ioi 0)) := by
      unfold FiveModeData.augYNorm R10.y0C2Norm R10.y0Norm
      exact hmeas_exp.mul (((hmeas_strip.add hmeas_wf).add hmeas_k).add hmeas_ell)
    refine Integrable.mono' hY_rhs_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg S C.M _))]
    exact hdomY τ hτ
  have hX_int : IntegrableOn (fun τ => Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun τ => Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuous_fst.norm.comp_continuousOn hcont_sk)).aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hX_rhs_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact hdomX τ hτ
  have hY_le : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, (0 : ℂ)))) ≤
      N_id / P * B_p + N_id * B_b + 2 * B_c * (N_ord * a / P) := by
    have h1 := (setIntegral_mono_on hY_int hY_rhs_int measurableSet_Ioi hdomY).trans_eq
      ((integral_add hY123 hY4).trans
        (congrArg₂ (· + ·)
          ((integral_add hY12 hY3).trans
            (congrArg₂ (· + ·) (integral_add hP_Yint hB_Yint) (integral_const_mul _ _)))
          (integral_const_mul _ _)))
    have hcw_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ))) :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg S C.M _)
    have hca_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impA, (0 : ℂ))) :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg S C.M _)
    have hm1 := mul_le_mul hcw.1 hcw.2.2.2.1 hcw_nn hBc0
    have hm2 := mul_le_mul hca.1 hca.2.2.2.1 hca_nn hBc0
    linarith only [h1, hP_Yle, hB_Yle, hm1, hm2]
  have hX_le : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) ≤
      N_id / √P * B_p + N_id * B_b + 2 * B_c * N_ord := by
    have h1 := (setIntegral_mono_on hX_int hX_rhs_int measurableSet_Ioi hdomX).trans_eq
      ((integral_add hX123 hX4).trans
        (congrArg₂ (· + ·)
          ((integral_add hX12 hX3).trans
            (congrArg₂ (· + ·) (integral_add hP_Xint hB_Xint) (integral_const_mul _ _)))
          (integral_const_mul _ _)))
    have hcw_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖ :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hca_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impA, (0 : ℂ))).1‖ :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hm1 := mul_le_mul hcw.1 hcw.2.2.2.2 hcw_nn hBc0
    have hm2 := mul_le_mul hca.1 hca.2.2.2.2 hca_nn hBc0
    linarith only [h1, hP_Xle, hB_Xle, hm1, hm2]
  exact ⟨hY_int, hX_int, hY_le, hX_le⟩

private lemma mul_exp_neg_two_le {t r : ℝ} (_ht : 0 ≤ t) (hr : 0 < r) :
    t * Real.exp (-(2 * r * t)) ≤ Real.exp (-(r * t)) / r := by
  have h1 : r * t ≤ Real.exp (r * t) := by linarith only [Real.add_one_le_exp (r * t)]
  have h2 : r * t * Real.exp (-(2 * r * t)) ≤ Real.exp (-(r * t)) := by
    calc r * t * Real.exp (-(2 * r * t))
        ≤ Real.exp (r * t) * Real.exp (-(2 * r * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(r * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [le_div_iff₀ hr]; linarith only [h2]

private lemma sep_combine_alg {as Ps lamStar t c A₀ j_n g_n Fa_n Nord_s NFa_s Nsep_s e₀ a₀ : ℝ}
    {Msep : ℕ} {val : ℝ}
    (_has0 : 0 < as) (hPs1 : 1 < Ps) (hlam : 0 < lamStar) (ht0 : 0 ≤ t)
    (hA₀ : 0 ≤ A₀) (hj0 : 0 ≤ j_n) (_hg0 : 0 ≤ g_n) (hFa0 : 0 ≤ Fa_n)
    (hNord0 : 0 ≤ Nord_s) (hNFa0 : 0 ≤ NFa_s) (hNsep0 : 0 ≤ Nsep_s)
    (h3c_Ps : 3 * c * as ≤ Ps)
    (hval : val ≤ j_n / (lamStar + Ps) * Real.exp (-(Ps * t)) * Fa_n +
      Real.exp (-(3 * c * as * t)) * (Nord_s * Ps * g_n))
    (hj_bd : j_n ≤ Nsep_s * A₀ * Ps ^ Msep)
    (hg_bd : g_n ≤ Nsep_s * A₀ * Ps ^ Msep)
    (hFa_bd : Fa_n ≤ NFa_s * Ps)
    (hbase : (Nord_s + NFa_s) * (1 + Nsep_s) * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t)) ≤
      e₀ * Real.exp (-(c * a₀ * t))) :
    val ≤ A₀ * e₀ * Real.exp (-(c * a₀ * t)) := by
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hexp_P_3c : Real.exp (-(Ps * t)) ≤ Real.exp (-(3 * c * as * t)) :=
    Real.exp_le_exp.mpr (by nlinarith only [h3c_Ps, ht0])
  have hPs_div : Ps / (lamStar + Ps) ≤ 1 := (div_le_one (add_pos hlam hPs0)).mpr (by linarith only [hlam])
  have hp1 : j_n / (lamStar + Ps) * Real.exp (-(Ps * t)) * Fa_n ≤
      NFa_s * Nsep_s * A₀ * Ps ^ Msep * Real.exp (-(3 * c * as * t)) := by
    calc j_n / (lamStar + Ps) * Real.exp (-(Ps * t)) * Fa_n
        ≤ j_n / (lamStar + Ps) * Real.exp (-(3 * c * as * t)) * (NFa_s * Ps) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_P_3c (div_nonneg hj0 (add_pos hlam hPs0).le))
            hFa_bd hFa0 (by positivity)
      _ = (Ps / (lamStar + Ps)) * (NFa_s * j_n * Real.exp (-(3 * c * as * t))) := by ring
      _ ≤ 1 * (NFa_s * (Nsep_s * A₀ * Ps ^ Msep) * Real.exp (-(3 * c * as * t))) :=
          mul_le_mul hPs_div (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_bd hNFa0)
            (Real.exp_pos _).le) (by positivity) zero_le_one
      _ = NFa_s * Nsep_s * A₀ * Ps ^ Msep * Real.exp (-(3 * c * as * t)) := by ring
  have hp2 : Real.exp (-(3 * c * as * t)) * (Nord_s * Ps * g_n) ≤
      Nord_s * Nsep_s * A₀ * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t)) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_bd (mul_nonneg hNord0 hPs0.le))
      (Real.exp_pos (-(3 * c * as * t))).le
    refine hm.trans_eq ?_; rw [pow_succ]; ring
  have hPsM : Ps ^ Msep ≤ Ps ^ (Msep + 1) := pow_le_pow_right₀ hPs1.le (Nat.le_succ Msep)
  have hsum : NFa_s * Nsep_s * A₀ * Ps ^ Msep * Real.exp (-(3 * c * as * t)) +
      Nord_s * Nsep_s * A₀ * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t)) ≤
      A₀ * ((Nord_s + NFa_s) * (1 + Nsep_s) * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t))) := by
    have h1 : NFa_s * Nsep_s * A₀ * Ps ^ Msep * Real.exp (-(3 * c * as * t)) ≤
        NFa_s * Nsep_s * A₀ * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPsM (by positivity)) (Real.exp_pos _).le
    have h2 : (Nord_s + NFa_s) * Nsep_s ≤ (Nord_s + NFa_s) * (1 + Nsep_s) :=
      mul_le_mul_of_nonneg_left (by linarith only [hNsep0]) (add_nonneg hNord0 hNFa0)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA₀)
      (mul_nonneg (pow_nonneg hPs0.le (Msep + 1)) (Real.exp_pos (-(3 * c * as * t))).le)
    linarith only [h1, h3]
  have h4 := mul_le_mul_of_nonneg_left hbase hA₀
  linarith only [hval, hp1, hp2, hsum, h4]

private lemma near_F_alg {a₀ as P₀ Ps δ e₀ t c Ce Ntr Nord_s Nsc_ord NFa_s Nsc_fa A2 Nb_0 Nbound : ℝ}
    {j_n FaY FaX outY outX : ℝ}
    (ha₀1 : 1 ≤ a₀) (has0 : 0 < as) (ha0_s : a₀ ≤ as) (hP₀1 : 1 ≤ P₀) (hP0_s : P₀ ≤ Ps)
    (has_Ps : as ≤ Ps) (hδ0 : 0 ≤ δ) (he₀0 : 0 ≤ e₀) (ht0 : 0 ≤ t) (hc : 0 < c) (hCe1 : 1 ≤ Ce)
    (hNtr0 : 0 ≤ Ntr) (hNord_le : Nord_s ≤ Nsc_ord) (hNord0 : 0 ≤ Nord_s)
    (hNFa_le : NFa_s ≤ Nsc_fa) (hNFa0 : 0 ≤ NFa_s) (hA2_1 : 1 ≤ A2)
    (hFaY0 : 0 ≤ FaY) (hFaX0 : 0 ≤ FaX) (hj_bd : j_n ≤ Ntr * δ * P₀ ^ 2)
    (hFaY_bd : FaY ≤ NFa_s * Ps) (hFaX_bd : FaX ≤ NFa_s * √Ps)
    (hδ_le : δ ≤ Ce * e₀ * t)
    (hnb : Real.exp (Nb_0 * Ps * δ) ≤ Real.exp (c * a₀ * t))
    (ht_expP : t * Ps * Real.exp (-(Ps * t)) ≤ 2 * Real.exp (-(c * a₀ * t)))
    (hdomY : 2 * Ce * Ntr * Nsc_fa + 6 * Ce * c⁻¹ * Nsc_ord * Ntr * A2 ≤ Nbound)
    (hdomX : 2 * Ce * Ntr * Nsc_fa + 4 * Ce * c⁻¹ * Nsc_ord * Ntr ≤ Nbound)
    (hY : outY ≤ j_n / (as + Ps) * Real.exp (-(Ps * t)) * FaY +
      Real.exp (-(3 * c * as * t)) * (Nord_s / Ps * (Ntr * δ * P₀ ^ 2) +
        Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
        2 * (Ntr * δ * P₀) * (Nord_s * as / Ps)))
    (hX : outX ≤ j_n / (as + Ps) * Real.exp (-(Ps * t)) * FaX +
      Real.exp (-(3 * c * as * t)) * (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2) +
        Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
        2 * (Ntr * δ * P₀) * Nord_s)) :
    outY ≤ Nbound * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
    outX ≤ Nbound * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
  have ha₀0 : 0 < a₀ := by linarith only [ha₀1]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hPs1 : 1 ≤ Ps := hP₀1.trans hP0_s
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hNsc_ord0 : 0 ≤ Nsc_ord := hNord0.trans hNord_le
  have hNsc_fa0 : 0 ≤ Nsc_fa := hNFa0.trans hNFa_le
  have ht_2c := mul_exp_neg_two_le ht0 (mul_pos hc ha₀0)
  have hca_le : c * a₀ ≤ c * as := mul_le_mul_of_nonneg_left ha0_s hc.le
  have h32_le : 2 * c * a₀ ≤ 3 * c * as := by nlinarith only [hca_le, hc, ha₀0]
  have hexp3_2 : Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ) ≤ Real.exp (-(2 * c * a₀ * t)) := by
    calc Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ)
        ≤ Real.exp (-(3 * c * a₀ * t)) * Real.exp (c * a₀ * t) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hca_le, ht0])) hnb (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(2 * c * a₀ * t)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp3_le2 : Real.exp (-(3 * c * as * t)) ≤ Real.exp (-(2 * c * a₀ * t)) :=
    Real.exp_le_exp.mpr (by nlinarith only [h32_le, ht0])
  have hδ_exp2 : δ * Real.exp (-(2 * c * a₀ * t)) ≤ Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t)) := by
    calc δ * Real.exp (-(2 * c * a₀ * t))
        ≤ (Ce * e₀ * t) * Real.exp (-(2 * c * a₀ * t)) := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos _).le
      _ = Ce * e₀ * (t * Real.exp (-(2 * (c * a₀) * t))) := by ring_nf
      _ ≤ Ce * e₀ * (Real.exp (-(c * a₀ * t)) / (c * a₀)) := mul_le_mul_of_nonneg_left ht_2c (by positivity)
      _ ≤ Ce * e₀ * (Real.exp (-(c * a₀ * t)) / c) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hc (by nlinarith only [hc, ha₀1])) (by positivity)
      _ = Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t)) := by rw [div_eq_mul_inv]; ring
  have hδ_expP : δ * Ps * Real.exp (-(Ps * t)) ≤ 2 * Ce * e₀ * Real.exp (-(c * a₀ * t)) := by
    calc δ * Ps * Real.exp (-(Ps * t))
        ≤ (Ce * e₀ * t) * Ps * Real.exp (-(Ps * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_le hPs0.le) (Real.exp_pos _).le
      _ = Ce * e₀ * (t * Ps * Real.exp (-(Ps * t))) := by ring
      _ ≤ Ce * e₀ * (2 * Real.exp (-(c * a₀ * t))) := mul_le_mul_of_nonneg_left ht_expP (by positivity)
      _ = 2 * Ce * e₀ * Real.exp (-(c * a₀ * t)) := by ring
  have h1 : Ps / (as + Ps) ≤ 1 := (div_le_one (add_pos has0 hPs0)).mpr (by linarith only [has0])
  have hP0_sq : P₀ ^ 2 / Ps ≤ P₀ := by rw [div_le_iff₀ hPs0]; nlinarith only [hP0_s, hP₀0]
  have has_div : as / Ps ≤ 1 := (div_le_one hPs0).mpr has_Ps
  have hsqPs1 : 1 ≤ √Ps := by have := Real.sqrt_le_sqrt hPs1; rwa [Real.sqrt_one] at this
  have hsq_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs1]); rwa [Real.sqrt_sq hPs0.le] at this
  have hP₀_sq_le : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
  constructor
  · have hpair : j_n / (as + Ps) * Real.exp (-(Ps * t)) * FaY ≤
        2 * Ce * Ntr * Nsc_fa * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      have hP0_div : P₀ / Ps ≤ 1 := (div_le_one hPs0).mpr hP0_s
      calc _ ≤ (Ntr * δ * P₀ ^ 2) / (as + Ps) * Real.exp (-(Ps * t)) * (NFa_s * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_bd (add_pos has0 hPs0).le) (Real.exp_pos _).le)
              hFaY_bd hFaY0 (by positivity)
        _ = (Ps / (as + Ps)) * (P₀ / Ps) * (Ntr * NFa_s * P₀ * (δ * Ps * Real.exp (-(Ps * t)))) := by
            field_simp [hPs0.ne', (add_pos has0 hPs0).ne']
        _ ≤ 1 * 1 * (Ntr * Nsc_fa * P₀ * (2 * Ce * e₀ * Real.exp (-(c * a₀ * t)))) :=
            mul_le_mul (mul_le_mul h1 hP0_div (div_nonneg hP₀0.le hPs0.le) zero_le_one)
              (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNFa_le hNtr0) hP₀0.le)
                hδ_expP (by positivity) (by positivity)) (by positivity) (by norm_num)
        _ = 2 * Ce * Ntr * Nsc_fa * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have ht1 : Real.exp (-(3 * c * as * t)) * (Nord_s / Ps * (Ntr * δ * P₀ ^ 2)) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr) * (P₀ ^ 2 / Ps) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ (Nsc_ord * Ntr) * P₀ * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP0_sq (by positivity) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have ht2 : Real.exp (-(3 * c * as * t)) * (Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ))) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * P₀) * (δ * (Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ))) := by ring
        _ ≤ (Nsc_ord * Ntr * P₀) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀0.le)
              ((mul_le_mul_of_nonneg_left hexp3_2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have ht3 : Real.exp (-(3 * c * as * t)) * (2 * (Ntr * δ * P₀) * (Nord_s * as / Ps)) ≤
        2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ = 2 * (Nord_s * Ntr * P₀) * (as / Ps) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 2 * (Nsc_ord * Ntr * P₀) * 1 * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀0.le) two_pos.le)
              has_div (by positivity) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = 2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have hfac : 0 ≤ Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by positivity
    have hfield : Real.exp (-(3 * c * as * t)) *
        (Nord_s / Ps * (Ntr * δ * P₀ ^ 2) + Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
          2 * (Ntr * δ * P₀) * (Nord_s * as / Ps)) ≤
        6 * Ce * c⁻¹ * Nsc_ord * Ntr * A2 * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      rw [mul_add, mul_add]; nlinarith only [ht1, ht2, ht3, hA2_1, hfac]
    have hm := mul_le_mul_of_nonneg_right hdomY (show 0 ≤ e₀ * P₀ * Real.exp (-(c * a₀ * t)) by positivity)
    linarith only [hY, hpair, hfield, hm]
  · have hpair : j_n / (as + Ps) * Real.exp (-(Ps * t)) * FaX ≤
        2 * Ce * Ntr * Nsc_fa * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ (Ntr * δ * P₀ ^ 2) / (as + Ps) * Real.exp (-(Ps * t)) * (NFa_s * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_bd (add_pos has0 hPs0).le) (Real.exp_pos _).le)
              (hFaX_bd.trans (mul_le_mul_of_nonneg_left hsq_le hNFa0)) hFaX0 (by positivity)
        _ = (Ps / (as + Ps)) * (1 / Ps) * (Ntr * NFa_s * P₀ ^ 2 * (δ * Ps * Real.exp (-(Ps * t)))) := by
            field_simp [hPs0.ne', (add_pos has0 hPs0).ne']
        _ ≤ 1 * 1 * (Ntr * Nsc_fa * P₀ ^ 2 * (2 * Ce * e₀ * Real.exp (-(c * a₀ * t)))) :=
            mul_le_mul (mul_le_mul h1 (div_le_one_of_le₀ hPs1 hPs0.le) (by positivity) zero_le_one)
              (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNFa_le hNtr0) (sq_nonneg P₀))
                hδ_expP (by positivity) (by positivity)) (by positivity) (by norm_num)
        _ = 2 * Ce * Ntr * Nsc_fa * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have ht1 : Real.exp (-(3 * c * as * t)) * (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2)) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s / √Ps) * (Ntr * P₀ ^ 2) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ Nsc_ord * (Ntr * P₀ ^ 2) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_self hNord0 hsqPs1).trans hNord_le) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have ht2 : Real.exp (-(3 * c * as * t)) * (Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ))) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * P₀) * (δ * (Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ))) := by ring
        _ ≤ (Nsc_ord * Ntr * P₀ ^ 2) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀_sq_le hP₀0.le (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have ht3 : Real.exp (-(3 * c * as * t)) * (2 * (Ntr * δ * P₀) * Nord_s) ≤
        2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ = 2 * (Nord_s * Ntr * P₀) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 2 * (Nsc_ord * Ntr * P₀ ^ 2) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀_sq_le hP₀0.le (by positivity)) two_pos.le)
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = 2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have hfield : Real.exp (-(3 * c * as * t)) *
        (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2) + Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
          2 * (Ntr * δ * P₀) * Nord_s) ≤
        4 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      rw [mul_add, mul_add]; linarith only [ht1, ht2, ht3]
    have hm := mul_le_mul_of_nonneg_right hdomX (show 0 ≤ e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) by positivity)
    linarith only [hX, hpair, hfield, hm]

private lemma near_frame_alg {a₀ as P₀ Ps δ e₀ t c Ce lamj ϖj cj Ntr Nord_s Nsc_ord NFa_s Nsc_fa A2 Nb_0 Nbound : ℝ}
    {j_n FaY FaX outY outX : ℝ}
    (ha₀1 : 1 ≤ a₀) (has0 : 0 < as) (ha0_s : a₀ ≤ as) (hP₀1 : 1 ≤ P₀) (hP0_s : P₀ ≤ Ps)
    (has_Ps : as ≤ Ps) (hδ0 : 0 ≤ δ) (he₀0 : 0 ≤ e₀) (ht0 : 0 ≤ t) (hc : 0 < c) (hCe1 : 1 ≤ Ce)
    (hlamj : 0 < lamj) (hϖ1 : 1 ≤ ϖj) (hcj0 : 0 ≤ cj)
    (hNtr0 : 0 ≤ Ntr) (hNord_le : Nord_s ≤ Nsc_ord) (hNord0 : 0 ≤ Nord_s)
    (hNFa_le : NFa_s ≤ Nsc_fa) (hNFa0 : 0 ≤ NFa_s) (hA2_1 : 1 ≤ A2) (ha_A2 : a₀ ≤ A2)
    (hFaY0 : 0 ≤ FaY) (hFaX0 : 0 ≤ FaX) (hj_bd : j_n ≤ Ntr * ϖj * δ * a₀ * P₀ * cj)
    (hFaY_bd : FaY ≤ NFa_s * Ps) (hFaX_bd : FaX ≤ NFa_s * √Ps)
    (hδ_le : δ ≤ Ce * e₀ * t)
    (hnb : Real.exp (Nb_0 * Ps * δ) ≤ Real.exp (c * a₀ * t))
    (ht_expP : t * Ps * Real.exp (-(Ps * t)) ≤ 2 * Real.exp (-(c * a₀ * t)))
    (hdomY : 2 * Ce * Ntr * Nsc_fa * A2 + 6 * Ce * c⁻¹ * Nsc_ord * Ntr * A2 ≤ Nbound)
    (hdomX : 2 * Ce * Ntr * Nsc_fa * A2 + 4 * Ce * c⁻¹ * Nsc_ord * Ntr * A2 ≤ Nbound)
    (hY : outY ≤ j_n / (lamj + Ps) * Real.exp (-(Ps * t)) * FaY +
      Real.exp (-(3 * c * as * t)) * (Nord_s / Ps * (Ntr * δ * P₀ ^ 2 * cj) +
        Nord_s * (Ntr * δ * P₀ * cj * Real.exp (Nb_0 * Ps * δ)) +
        2 * (Ntr * δ * P₀ * cj) * (Nord_s * as / Ps)))
    (hX : outX ≤ j_n / (lamj + Ps) * Real.exp (-(Ps * t)) * FaX +
      Real.exp (-(3 * c * as * t)) * (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2 * cj) +
        Nord_s * (Ntr * δ * P₀ * cj * Real.exp (Nb_0 * Ps * δ)) +
        2 * (Ntr * δ * P₀ * cj) * Nord_s)) :
    outY ≤ Nbound * ϖj * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) ∧
    outX ≤ Nbound * ϖj * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by
  have ha₀0 : 0 < a₀ := by linarith only [ha₀1]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hPs1 : 1 ≤ Ps := hP₀1.trans hP0_s
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hϖ0 : 0 ≤ ϖj := by linarith only [hϖ1]
  have hNsc_ord0 : 0 ≤ Nsc_ord := hNord0.trans hNord_le
  have hNsc_fa0 : 0 ≤ Nsc_fa := hNFa0.trans hNFa_le
  have ht_2c := mul_exp_neg_two_le ht0 (mul_pos hc ha₀0)
  have hca_le : c * a₀ ≤ c * as := mul_le_mul_of_nonneg_left ha0_s hc.le
  have h32_le : 2 * c * a₀ ≤ 3 * c * as := by nlinarith only [hca_le, hc, ha₀0]
  have hexp3_2 : Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ) ≤ Real.exp (-(2 * c * a₀ * t)) := by
    calc Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ)
        ≤ Real.exp (-(3 * c * a₀ * t)) * Real.exp (c * a₀ * t) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hca_le, ht0])) hnb (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(2 * c * a₀ * t)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp3_le2 : Real.exp (-(3 * c * as * t)) ≤ Real.exp (-(2 * c * a₀ * t)) :=
    Real.exp_le_exp.mpr (by nlinarith only [h32_le, ht0])
  have hδ_exp2 : δ * Real.exp (-(2 * c * a₀ * t)) ≤ Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t)) := by
    calc δ * Real.exp (-(2 * c * a₀ * t))
        ≤ (Ce * e₀ * t) * Real.exp (-(2 * c * a₀ * t)) := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos _).le
      _ = Ce * e₀ * (t * Real.exp (-(2 * (c * a₀) * t))) := by ring_nf
      _ ≤ Ce * e₀ * (Real.exp (-(c * a₀ * t)) / (c * a₀)) := mul_le_mul_of_nonneg_left ht_2c (by positivity)
      _ ≤ Ce * e₀ * (Real.exp (-(c * a₀ * t)) / c) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hc (by nlinarith only [hc, ha₀1])) (by positivity)
      _ = Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t)) := by rw [div_eq_mul_inv]; ring
  have hδ_expP : δ * Ps * Real.exp (-(Ps * t)) ≤ 2 * Ce * e₀ * Real.exp (-(c * a₀ * t)) := by
    calc δ * Ps * Real.exp (-(Ps * t))
        ≤ (Ce * e₀ * t) * Ps * Real.exp (-(Ps * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_le hPs0.le) (Real.exp_pos _).le
      _ = Ce * e₀ * (t * Ps * Real.exp (-(Ps * t))) := by ring
      _ ≤ Ce * e₀ * (2 * Real.exp (-(c * a₀ * t))) := mul_le_mul_of_nonneg_left ht_expP (by positivity)
      _ = 2 * Ce * e₀ * Real.exp (-(c * a₀ * t)) := by ring
  have h1 : Ps / (lamj + Ps) ≤ 1 := (div_le_one (add_pos hlamj hPs0)).mpr (by linarith only [hlamj])
  have hP0_sq : P₀ ^ 2 / Ps ≤ P₀ := by rw [div_le_iff₀ hPs0]; nlinarith only [hP0_s, hP₀0]
  have has_div : as / Ps ≤ 1 := (div_le_one hPs0).mpr has_Ps
  have hsqPs1 : 1 ≤ √Ps := by have := Real.sqrt_le_sqrt hPs1; rwa [Real.sqrt_one] at this
  have hsq_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs1]); rwa [Real.sqrt_sq hPs0.le] at this
  have hP₀_sq_le : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
  have hAϖ : 1 ≤ A2 * ϖj := one_le_mul_of_one_le_of_one_le hA2_1 hϖ1
  constructor
  · have hpair : j_n / (lamj + Ps) * Real.exp (-(Ps * t)) * FaY ≤
        2 * Ce * Ntr * Nsc_fa * A2 * ϖj * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ (Ntr * ϖj * δ * a₀ * P₀ * cj) / (lamj + Ps) * Real.exp (-(Ps * t)) * (NFa_s * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_bd (add_pos hlamj hPs0).le) (Real.exp_pos _).le)
              hFaY_bd hFaY0 (by positivity)
        _ = (Ps / (lamj + Ps)) * (1 / Ps) * (Ntr * NFa_s * a₀ * ϖj * P₀ * cj * (δ * Ps * Real.exp (-(Ps * t)))) := by
            field_simp [hPs0.ne', (add_pos hlamj hPs0).ne']
        _ ≤ 1 * 1 * (Ntr * Nsc_fa * A2 * ϖj * P₀ * cj * (2 * Ce * e₀ * Real.exp (-(c * a₀ * t)))) := by
            have hfac1 : Ntr * NFa_s * a₀ * ϖj * P₀ * cj ≤ Ntr * Nsc_fa * A2 * ϖj * P₀ * cj :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hNFa_le hNtr0) ha_A2 ha₀0.le (by positivity)) hϖ0) hP₀0.le) hcj0
            exact mul_le_mul (mul_le_mul h1 (div_le_one_of_le₀ hPs1 hPs0.le) (by positivity) zero_le_one)
              (mul_le_mul hfac1 hδ_expP (by positivity) (by positivity)) (by positivity) (by norm_num)
        _ = 2 * Ce * Ntr * Nsc_fa * A2 * ϖj * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by ring
    have ht1 : Real.exp (-(3 * c * as * t)) * (Nord_s / Ps * (Ntr * δ * P₀ ^ 2 * cj)) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * cj) * (P₀ ^ 2 / Ps) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ (Nsc_ord * Ntr * cj) * P₀ * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hcj0) hP0_sq (by positivity) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by ring
    have ht2 : Real.exp (-(3 * c * as * t)) * (Nord_s * (Ntr * δ * P₀ * cj * Real.exp (Nb_0 * Ps * δ))) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * P₀ * cj) * (δ * (Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ))) := by ring
        _ ≤ (Nsc_ord * Ntr * P₀ * cj) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀0.le) hcj0)
              ((mul_le_mul_of_nonneg_left hexp3_2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by ring
    have ht3 : Real.exp (-(3 * c * as * t)) * (2 * (Ntr * δ * P₀ * cj) * (Nord_s * as / Ps)) ≤
        2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ = 2 * (Nord_s * Ntr * P₀ * cj) * (as / Ps) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 2 * (Nsc_ord * Ntr * P₀ * cj) * 1 * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀0.le) hcj0) two_pos.le)
              has_div (by positivity) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = 2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by ring
    have hfac : 0 ≤ Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by positivity
    have hfield : Real.exp (-(3 * c * as * t)) *
        (Nord_s / Ps * (Ntr * δ * P₀ ^ 2 * cj) + Nord_s * (Ntr * δ * P₀ * cj * Real.exp (Nb_0 * Ps * δ)) +
          2 * (Ntr * δ * P₀ * cj) * (Nord_s * as / Ps)) ≤
        6 * Ce * c⁻¹ * Nsc_ord * Ntr * A2 * ϖj * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) := by
      rw [mul_add, mul_add]; nlinarith only [ht1, ht2, ht3, hAϖ, hfac]
    have hm := mul_le_mul_of_nonneg_right hdomY (show 0 ≤ ϖj * e₀ * P₀ * cj * Real.exp (-(c * a₀ * t)) by positivity)
    linarith only [hY, hpair, hfield, hm]
  · have hpair : j_n / (lamj + Ps) * Real.exp (-(Ps * t)) * FaX ≤
        2 * Ce * Ntr * Nsc_fa * A2 * ϖj * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ (Ntr * ϖj * δ * a₀ * P₀ * cj) / (lamj + Ps) * Real.exp (-(Ps * t)) * (NFa_s * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_bd (add_pos hlamj hPs0).le) (Real.exp_pos _).le)
              (hFaX_bd.trans (mul_le_mul_of_nonneg_left hsq_le hNFa0)) hFaX0 (by positivity)
        _ = (Ps / (lamj + Ps)) * (1 / Ps) * (Ntr * NFa_s * a₀ * ϖj * P₀ * cj * (δ * Ps * Real.exp (-(Ps * t)))) := by
            field_simp [hPs0.ne', (add_pos hlamj hPs0).ne']
        _ ≤ 1 * 1 * (Ntr * Nsc_fa * A2 * ϖj * P₀ ^ 2 * cj * (2 * Ce * e₀ * Real.exp (-(c * a₀ * t)))) := by
            have hfac1 : Ntr * NFa_s * a₀ * ϖj * P₀ * cj ≤ Ntr * Nsc_fa * A2 * ϖj * P₀ ^ 2 * cj :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hNFa_le hNtr0) ha_A2 ha₀0.le (by positivity)) hϖ0)
                hP₀_sq_le hP₀0.le (by positivity)) hcj0
            exact mul_le_mul (mul_le_mul h1 (div_le_one_of_le₀ hPs1 hPs0.le) (by positivity) zero_le_one)
              (mul_le_mul hfac1 hδ_expP (by positivity) (by positivity)) (by positivity) (by norm_num)
        _ = 2 * Ce * Ntr * Nsc_fa * A2 * ϖj * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by ring
    have ht1 : Real.exp (-(3 * c * as * t)) * (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2 * cj)) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s / √Ps) * (Ntr * P₀ ^ 2 * cj) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ Nsc_ord * (Ntr * P₀ ^ 2 * cj) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_self hNord0 hsqPs1).trans hNord_le) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by ring
    have ht2 : Real.exp (-(3 * c * as * t)) * (Nord_s * (Ntr * δ * P₀ * cj * Real.exp (Nb_0 * Ps * δ))) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * P₀ * cj) * (δ * (Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ))) := by ring
        _ ≤ (Nsc_ord * Ntr * P₀ ^ 2 * cj) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀_sq_le hP₀0.le (by positivity)) hcj0)
              ((mul_le_mul_of_nonneg_left hexp3_2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by ring
    have ht3 : Real.exp (-(3 * c * as * t)) * (2 * (Ntr * δ * P₀ * cj) * Nord_s) ≤
        2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by
      calc _ = 2 * (Nord_s * Ntr * P₀ * cj) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 2 * (Nsc_ord * Ntr * P₀ ^ 2 * cj) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀_sq_le hP₀0.le (by positivity)) hcj0) two_pos.le)
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = 2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by ring
    have hfac : 0 ≤ Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by positivity
    have hfield : Real.exp (-(3 * c * as * t)) *
        (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2 * cj) + Nord_s * (Ntr * δ * P₀ * cj * Real.exp (Nb_0 * Ps * δ)) +
          2 * (Ntr * δ * P₀ * cj) * Nord_s) ≤
        4 * Ce * c⁻¹ * Nsc_ord * Ntr * A2 * ϖj * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) := by
      rw [mul_add, mul_add]; nlinarith only [ht1, ht2, ht3, hAϖ, hfac]
    have hm := mul_le_mul_of_nonneg_right hdomX (show 0 ≤ ϖj * e₀ * P₀ ^ 2 * cj * Real.exp (-(c * a₀ * t)) by positivity)
    linarith only [hX, hpair, hfield, hm]

private lemma near_fast_alg {a₀ as P₀ Ps δ e₀ t c Ce Ω₁ lamf Ntr Nord_s Nsc_ord NFa_s Nsc_fa Nb_0 Nbound : ℝ}
    {j_n FaY FaX outY outX : ℝ}
    (ha₀1 : 1 ≤ a₀) (has0 : 0 < as) (ha0_s : a₀ ≤ as) (hP₀1 : 1 ≤ P₀) (hP0_s : P₀ ≤ Ps)
    (has_Ps : as ≤ Ps) (hδ0 : 0 ≤ δ) (he₀0 : 0 ≤ e₀) (ht0 : 0 ≤ t) (hc : 0 < c) (hCe1 : 1 ≤ Ce)
    (hΩ₁ : 0 < Ω₁) (hlamf_lo : (Ω₁ / 2) * P₀ ^ 2 ≤ lamf)
    (hNtr0 : 0 ≤ Ntr) (hNord_le : Nord_s ≤ Nsc_ord) (hNord0 : 0 ≤ Nord_s)
    (hNFa_le : NFa_s ≤ Nsc_fa) (hNFa0 : 0 ≤ NFa_s)
    (hFaY0 : 0 ≤ FaY) (hFaX0 : 0 ≤ FaX) (hj_bd : j_n ≤ Ntr * δ * P₀ ^ 2)
    (hFaY_bd : FaY ≤ NFa_s * Ps) (hFaX_bd : FaX ≤ NFa_s * √Ps)
    (hδ_le : δ ≤ Ce * e₀ * t)
    (hnb : Real.exp (Nb_0 * Ps * δ) ≤ Real.exp (c * a₀ * t))
    (ht_expP : t * Ps * Real.exp (-(Ps * t)) ≤ 2 * Real.exp (-(c * a₀ * t)))
    (hdom : 4 * Ce * Ω₁⁻¹ * Ntr * Nsc_fa + 4 * Ce * c⁻¹ * Nsc_ord * Ntr ≤ Nbound)
    (hY : outY ≤ j_n / (lamf + Ps) * Real.exp (-(Ps * t)) * FaY +
      Real.exp (-(3 * c * as * t)) * (Nord_s / Ps * (Ntr * δ * P₀ ^ 2) +
        Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
        2 * (Ntr * δ) * (Nord_s * as / Ps)))
    (hX : outX ≤ j_n / (lamf + Ps) * Real.exp (-(Ps * t)) * FaX +
      Real.exp (-(3 * c * as * t)) * (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2) +
        Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
        2 * (Ntr * δ) * Nord_s)) :
    outY ≤ Nbound * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
    outX ≤ Nbound * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
  have ha₀0 : 0 < a₀ := by linarith only [ha₀1]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hPs1 : 1 ≤ Ps := hP₀1.trans hP0_s
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hNsc_ord0 : 0 ≤ Nsc_ord := hNord0.trans hNord_le
  have hNsc_fa0 : 0 ≤ Nsc_fa := hNFa0.trans hNFa_le
  have ht_2c := mul_exp_neg_two_le ht0 (mul_pos hc ha₀0)
  have hca_le : c * a₀ ≤ c * as := mul_le_mul_of_nonneg_left ha0_s hc.le
  have h32_le : 2 * c * a₀ ≤ 3 * c * as := by nlinarith only [hca_le, hc, ha₀0]
  have hexp3_2 : Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ) ≤ Real.exp (-(2 * c * a₀ * t)) := by
    calc Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ)
        ≤ Real.exp (-(3 * c * a₀ * t)) * Real.exp (c * a₀ * t) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hca_le, ht0])) hnb (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(2 * c * a₀ * t)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp3_le2 : Real.exp (-(3 * c * as * t)) ≤ Real.exp (-(2 * c * a₀ * t)) :=
    Real.exp_le_exp.mpr (by nlinarith only [h32_le, ht0])
  have hδ_exp2 : δ * Real.exp (-(2 * c * a₀ * t)) ≤ Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t)) := by
    calc δ * Real.exp (-(2 * c * a₀ * t))
        ≤ (Ce * e₀ * t) * Real.exp (-(2 * c * a₀ * t)) := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos _).le
      _ = Ce * e₀ * (t * Real.exp (-(2 * (c * a₀) * t))) := by ring_nf
      _ ≤ Ce * e₀ * (Real.exp (-(c * a₀ * t)) / (c * a₀)) := mul_le_mul_of_nonneg_left ht_2c (by positivity)
      _ ≤ Ce * e₀ * (Real.exp (-(c * a₀ * t)) / c) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hc (by nlinarith only [hc, ha₀1])) (by positivity)
      _ = Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t)) := by rw [div_eq_mul_inv]; ring
  have hδ_expP : δ * Ps * Real.exp (-(Ps * t)) ≤ 2 * Ce * e₀ * Real.exp (-(c * a₀ * t)) := by
    calc δ * Ps * Real.exp (-(Ps * t))
        ≤ (Ce * e₀ * t) * Ps * Real.exp (-(Ps * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_le hPs0.le) (Real.exp_pos _).le
      _ = Ce * e₀ * (t * Ps * Real.exp (-(Ps * t))) := by ring
      _ ≤ Ce * e₀ * (2 * Real.exp (-(c * a₀ * t))) := mul_le_mul_of_nonneg_left ht_expP (by positivity)
      _ = 2 * Ce * e₀ * Real.exp (-(c * a₀ * t)) := by ring
  have hden : (Ω₁ / 2) * P₀ ^ 2 ≤ lamf + Ps := by linarith only [hlamf_lo, hPs0]
  have hP0_sq : P₀ ^ 2 / Ps ≤ P₀ := by rw [div_le_iff₀ hPs0]; nlinarith only [hP0_s, hP₀0]
  have has_div : as / Ps ≤ 1 := (div_le_one hPs0).mpr has_Ps
  have hsqPs1 : 1 ≤ √Ps := by have := Real.sqrt_le_sqrt hPs1; rwa [Real.sqrt_one] at this
  have hsq_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs1]); rwa [Real.sqrt_sq hPs0.le] at this
  have hP₀_sq_le : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
  have hP02 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
  constructor
  · have hpair : j_n / (lamf + Ps) * Real.exp (-(Ps * t)) * FaY ≤
        4 * Ce * Ω₁⁻¹ * Ntr * Nsc_fa * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ (Ntr * δ * P₀ ^ 2) / ((Ω₁ / 2) * P₀ ^ 2) * Real.exp (-(Ps * t)) * (NFa_s * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hj_bd (by positivity) hden) (Real.exp_pos _).le)
              hFaY_bd hFaY0 (by positivity)
        _ = 2 * Ω₁⁻¹ * Ntr * NFa_s * (δ * Ps * Real.exp (-(Ps * t))) := by field_simp [hΩ₁.ne', hP₀0.ne']
        _ ≤ 2 * Ω₁⁻¹ * Ntr * Nsc_fa * (2 * Ce * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNFa_le (by positivity)) hδ_expP (by positivity) (by positivity)
        _ ≤ 4 * Ce * Ω₁⁻¹ * Ntr * Nsc_fa * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
            have hnn : 0 ≤ Ce * Ω₁⁻¹ * Ntr * Nsc_fa * e₀ * Real.exp (-(c * a₀ * t)) := by positivity
            nlinarith only [hP₀1, hnn]
    have ht1 : Real.exp (-(3 * c * as * t)) * (Nord_s / Ps * (Ntr * δ * P₀ ^ 2)) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr) * (P₀ ^ 2 / Ps) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ (Nsc_ord * Ntr) * P₀ * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP0_sq (by positivity) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have ht2 : Real.exp (-(3 * c * as * t)) * (Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ))) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * P₀) * (δ * (Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ))) := by ring
        _ ≤ (Nsc_ord * Ntr * P₀) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀0.le)
              ((mul_le_mul_of_nonneg_left hexp3_2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have ht3 : Real.exp (-(3 * c * as * t)) * (2 * (Ntr * δ) * (Nord_s * as / Ps)) ≤
        2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      calc _ = 2 * (Nord_s * Ntr) * (as / Ps) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 2 * (Nsc_ord * Ntr * P₀) * 1 * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (mul_nonneg hNord0 hNtr0) hP₀1).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀0.le)) two_pos.le)
              has_div (by positivity) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = 2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by ring
    have hfield : Real.exp (-(3 * c * as * t)) *
        (Nord_s / Ps * (Ntr * δ * P₀ ^ 2) + Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
          2 * (Ntr * δ) * (Nord_s * as / Ps)) ≤
        4 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ * Real.exp (-(c * a₀ * t)) := by
      rw [mul_add, mul_add]; linarith only [ht1, ht2, ht3]
    have hm := mul_le_mul_of_nonneg_right hdom (show 0 ≤ e₀ * P₀ * Real.exp (-(c * a₀ * t)) by positivity)
    linarith only [hY, hpair, hfield, hm]
  · have hpair : j_n / (lamf + Ps) * Real.exp (-(Ps * t)) * FaX ≤
        4 * Ce * Ω₁⁻¹ * Ntr * Nsc_fa * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ (Ntr * δ * P₀ ^ 2) / ((Ω₁ / 2) * P₀ ^ 2) * Real.exp (-(Ps * t)) * (NFa_s * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hj_bd (by positivity) hden) (Real.exp_pos _).le)
              (hFaX_bd.trans (mul_le_mul_of_nonneg_left hsq_le hNFa0)) hFaX0 (by positivity)
        _ = 2 * Ω₁⁻¹ * Ntr * NFa_s * (δ * Ps * Real.exp (-(Ps * t))) := by field_simp [hΩ₁.ne', hP₀0.ne']
        _ ≤ 2 * Ω₁⁻¹ * Ntr * Nsc_fa * (2 * Ce * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNFa_le (by positivity)) hδ_expP (by positivity) (by positivity)
        _ ≤ 4 * Ce * Ω₁⁻¹ * Ntr * Nsc_fa * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
            have hnn : 0 ≤ Ce * Ω₁⁻¹ * Ntr * Nsc_fa * e₀ * Real.exp (-(c * a₀ * t)) := by positivity
            nlinarith only [hP02, hnn]
    have ht1 : Real.exp (-(3 * c * as * t)) * (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2)) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s / √Ps) * (Ntr * P₀ ^ 2) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ Nsc_ord * (Ntr * P₀ ^ 2) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_self hNord0 hsqPs1).trans hNord_le) (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have ht2 : Real.exp (-(3 * c * as * t)) * (Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ))) ≤
        Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ = (Nord_s * Ntr * P₀) * (δ * (Real.exp (-(3 * c * as * t)) * Real.exp (Nb_0 * Ps * δ))) := by ring
        _ ≤ (Nsc_ord * Ntr * P₀ ^ 2) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hNord_le hNtr0) hP₀_sq_le hP₀0.le (by positivity))
              ((mul_le_mul_of_nonneg_left hexp3_2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have ht3 : Real.exp (-(3 * c * as * t)) * (2 * (Ntr * δ) * Nord_s) ≤
        2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      calc _ = 2 * (Nord_s * Ntr) * (δ * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 2 * (Nsc_ord * Ntr * P₀ ^ 2) * (Ce * c⁻¹ * e₀ * Real.exp (-(c * a₀ * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (mul_nonneg hNord0 hNtr0) hP02).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNord_le hNtr0) (sq_nonneg P₀))) two_pos.le)
              ((mul_le_mul_of_nonneg_left hexp3_le2 hδ0).trans hδ_exp2) (by positivity) (by positivity)
        _ = 2 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by ring
    have hfield : Real.exp (-(3 * c * as * t)) *
        (Nord_s / √Ps * (Ntr * δ * P₀ ^ 2) + Nord_s * (Ntr * δ * P₀ * Real.exp (Nb_0 * Ps * δ)) +
          2 * (Ntr * δ) * Nord_s) ≤
        4 * Ce * c⁻¹ * Nsc_ord * Ntr * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      rw [mul_add, mul_add]; linarith only [ht1, ht2, ht3]
    have hm := mul_le_mul_of_nonneg_right hdom (show 0 ≤ e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) by positivity)
    linarith only [hX, hpair, hfield, hm]

private lemma uc8_initial_N_pack {c Ce Ω₁ : ℝ} (hc : 0 < c) (hCe1 : 1 ≤ Ce) (hΩ₁ : 0 < Ω₁)
    (Ntr Nord NFa Nfc Nneg : PosPoly) :
    ∃ (sc_ord sc_fa sc_neg A2 N_core N : PosPoly),
      (∀ {a₀ as : ℝ}, 0 < a₀ → 0 ≤ as → as ≤ 2 * a₀ →
        Nord.eval as ≤ sc_ord.eval a₀ ∧ NFa.eval as ≤ sc_fa.eval a₀) ∧
      (∀ {a₀ : ℝ}, 0 ≤ a₀ →
        (2 : ℝ) ^ NFa.deg * NFa.eval a₀ = sc_fa.eval a₀ ∧
        (2 : ℝ) ^ Nneg.deg * Nneg.eval a₀ = sc_neg.eval a₀) ∧
      (∀ {a₀ : ℝ}, 1 ≤ a₀ →
        a₀ ^ 2 ≤ A2.eval a₀ ∧ 1 ≤ A2.eval a₀ ∧ a₀ ≤ A2.eval a₀ ∧
        N_core.eval a₀ ≤ N.eval a₀ ∧ 1 ≤ N.eval a₀ ∧
        1 ≤ N_core.eval a₀ / (4 * (1 + Nfc.eval a₀)) ∧
        1 ≤ N_core.eval a₀ / 2 ∧
        16 * a₀ * sc_fa.eval a₀ ≤ N_core.eval a₀ / 2 ∧
        2 * (sc_fa.eval a₀ + sc_neg.eval a₀) ≤ N.eval a₀ ∧
        2 * Ce * Ntr.eval a₀ * sc_fa.eval a₀ + 6 * Ce * c⁻¹ * sc_ord.eval a₀ * Ntr.eval a₀ * A2.eval a₀ ≤
          N_core.eval a₀ / (4 * (1 + Nfc.eval a₀)) ∧
        2 * Ce * Ntr.eval a₀ * sc_fa.eval a₀ + 4 * Ce * c⁻¹ * sc_ord.eval a₀ * Ntr.eval a₀ ≤
          N_core.eval a₀ / (4 * (1 + Nfc.eval a₀)) ∧
        2 * Ce * Ntr.eval a₀ * sc_fa.eval a₀ * A2.eval a₀ + 6 * Ce * c⁻¹ * sc_ord.eval a₀ * Ntr.eval a₀ * A2.eval a₀ ≤
          N.eval a₀ ∧
        2 * Ce * Ntr.eval a₀ * sc_fa.eval a₀ * A2.eval a₀ + 4 * Ce * c⁻¹ * sc_ord.eval a₀ * Ntr.eval a₀ * A2.eval a₀ ≤
          N.eval a₀ ∧
        4 * Ce * Ω₁⁻¹ * Ntr.eval a₀ * sc_fa.eval a₀ + 4 * Ce * c⁻¹ * sc_ord.eval a₀ * Ntr.eval a₀ ≤
          N_core.eval a₀ / 2) := by
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let A2 : PosPoly := A1.pow 2
  let sc2 : PosPoly → PosPoly := fun p => PosPoly.mul (PosPoly.const ((2 : ℝ) ^ p.deg) (by positivity)) p
  have hsc2 : ∀ (p : PosPoly) {a₀ as : ℝ}, 0 < a₀ → 0 ≤ as → as ≤ 2 * a₀ → p.eval as ≤ (sc2 p).eval a₀ := by
    intro p a₀ as ha₀ has0 has
    have h1 : p.eval as ≤ p.eval (2 * a₀) := p.eval_mono has0 has
    have h2 : p.eval (2 * a₀) ≤ (2 : ℝ) ^ p.deg * p.eval a₀ := by
      unfold PosPoly.eval; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_pow]
      have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ p.deg := pow_le_pow_right₀ (by norm_num) hk_le
      have hterm : 0 ≤ p.coeff k * a₀ ^ k := mul_nonneg (p.nonneg k) (pow_nonneg ha₀.le k)
      calc p.coeff k * ((2 : ℝ) ^ k * a₀ ^ k) = (2 : ℝ) ^ k * (p.coeff k * a₀ ^ k) := by ring
        _ ≤ (2 : ℝ) ^ p.deg * (p.coeff k * a₀ ^ k) := mul_le_mul_of_nonneg_right h2k hterm
    dsimp only [sc2]; rw [PosPoly.eval_mul, PosPoly.eval_const]; exact h1.trans h2
  let c_c : ℝ := 1 + c⁻¹ + Ω₁⁻¹
  let N_core : PosPoly := PosPoly.mul (PosPoly.const (256 * Ce * c_c) (by positivity))
    (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) Ntr)
      (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) (sc2 Nord))
        (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) (sc2 NFa))
          (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) Nfc) (A2.pow 2)))))
  let N : PosPoly := PosPoly.add (PosPoly.add (PosPoly.const 64 (by norm_num)) N_core)
    (PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.add (sc2 NFa) (sc2 Nneg)))
  refine ⟨sc2 Nord, sc2 NFa, sc2 Nneg, A2, N_core, N,
    fun ha₀ has0 has => ⟨hsc2 Nord ha₀ has0 has, hsc2 NFa ha₀ has0 has⟩,
    fun _ => ⟨by dsimp only [sc2]; rw [PosPoly.eval_mul, PosPoly.eval_const],
      by dsimp only [sc2]; rw [PosPoly.eval_mul, PosPoly.eval_const]⟩,
    fun {a₀} ha₀1 => ?_⟩
  have ha₀0 : 0 < a₀ := by linarith only [ha₀1]
  have hA1_0 : a₀ ≤ A1.eval a₀ := by
    have h := PosPoly.eval_linear 1 1 one_pos zero_le_one a₀; dsimp only [A1]; linarith only [h]
  have hA1_1 : 1 ≤ A1.eval a₀ := by linarith only [hA1_0, ha₀1]
  have hA2_0 : a₀ ^ 2 ≤ A2.eval a₀ := by dsimp only [A2]; rw [PosPoly.eval_pow]; exact pow_le_pow_left₀ ha₀0.le hA1_0 2
  have hA2_1 : 1 ≤ A2.eval a₀ := by dsimp only [A2]; rw [PosPoly.eval_pow]; exact one_le_pow₀ hA1_1
  have ha_A2 : a₀ ≤ A2.eval a₀ := (show a₀ ≤ a₀ ^ 2 by nlinarith only [ha₀1]).trans hA2_0
  have hNtr0 := Ntr.eval_nonneg ha₀0.le
  have hNord0 := (sc2 Nord).eval_nonneg ha₀0.le
  have hNFa0 := (sc2 NFa).eval_nonneg ha₀0.le
  have hNneg0 := (sc2 Nneg).eval_nonneg ha₀0.le
  have hNfc0 := Nfc.eval_nonneg ha₀0.le
  have hNcore_eq : N_core.eval a₀ = 256 * Ce * c_c * ((1 + Ntr.eval a₀) * ((1 + (sc2 Nord).eval a₀) *
      ((1 + (sc2 NFa).eval a₀) * ((1 + Nfc.eval a₀) * (A2.eval a₀) ^ 2)))) := by
    dsimp only [N_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_pow]
  have hN_eq : N.eval a₀ = 64 + N_core.eval a₀ + 4 * ((sc2 NFa).eval a₀ + (sc2 Nneg).eval a₀) := by
    dsimp only [N]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  have hcc1 : 1 ≤ c_c := by dsimp only [c_c]; linarith only [inv_nonneg.mpr hc.le, inv_nonneg.mpr hΩ₁.le]
  have hcc_c : c⁻¹ ≤ c_c := by dsimp only [c_c]; linarith only [inv_nonneg.mpr hΩ₁.le]
  have hcc_Ω : Ω₁⁻¹ ≤ c_c := by dsimp only [c_c]; linarith only [inv_nonneg.mpr hc.le]
  have hA2_sq : 1 ≤ (A2.eval a₀) ^ 2 := one_le_pow₀ hA2_1
  have hA2_le_sq : A2.eval a₀ ≤ (A2.eval a₀) ^ 2 := by nlinarith only [hA2_1]
  let B := Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    have m1 : 1 ≤ Ce * c_c := one_le_mul_of_one_le_of_one_le hCe1 hcc1
    have m2 : 1 ≤ (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hNtr0]) (by linarith only [hNord0])
    have m3 : 1 ≤ (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hNFa0]) hA2_sq
    calc (1 : ℝ) ≤ (Ce * c_c) * ((1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀)) *
            ((1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le m1 m2) m3
      _ = _ := by ring
  have hNcore_div : N_core.eval a₀ / (4 * (1 + Nfc.eval a₀)) = 64 * B := by
    have hden : (4 * (1 + Nfc.eval a₀)) ≠ 0 := by positivity
    rw [div_eq_iff hden, hNcore_eq]; dsimp only [B]; ring
  have hNcore_half : 128 * B ≤ N_core.eval a₀ / 2 := by
    have h1 : 1 ≤ 1 + Nfc.eval a₀ := by linarith only [hNfc0]
    have h2 : N_core.eval a₀ / 2 = 128 * B * (1 + Nfc.eval a₀) := by rw [hNcore_eq]; dsimp only [B]; ring
    rw [h2]; nlinarith only [h1, hB0]
  have hNcore_le_N : N_core.eval a₀ ≤ N.eval a₀ := by linarith only [hN_eq, hNFa0, hNneg0]
  have h256B_le_N : 256 * B ≤ N.eval a₀ := by linarith only [hNcore_half, hNcore_le_N]
  have hp1 : Ce * Ntr.eval a₀ * (sc2 NFa).eval a₀ ≤ B := by
    dsimp only [B]
    calc Ce * Ntr.eval a₀ * (sc2 NFa).eval a₀ = Ce * 1 * Ntr.eval a₀ * 1 * (sc2 NFa).eval a₀ * 1 := by ring
      _ ≤ Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 := by
          gcongr <;> linarith only [hcc1, hNtr0, hNord0, hNFa0, hA2_sq]
  have hp2 : Ce * Ntr.eval a₀ * (sc2 NFa).eval a₀ * A2.eval a₀ ≤ B := by
    dsimp only [B]
    calc Ce * Ntr.eval a₀ * (sc2 NFa).eval a₀ * A2.eval a₀ = Ce * 1 * Ntr.eval a₀ * 1 * (sc2 NFa).eval a₀ * A2.eval a₀ := by ring
      _ ≤ Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 := by
          gcongr <;> linarith only [hcc1, hNtr0, hNord0, hNFa0, hA2_le_sq]
  have hp3 : Ce * c⁻¹ * (sc2 Nord).eval a₀ * Ntr.eval a₀ ≤ B := by
    dsimp only [B]
    calc Ce * c⁻¹ * (sc2 Nord).eval a₀ * Ntr.eval a₀ = Ce * c⁻¹ * Ntr.eval a₀ * (sc2 Nord).eval a₀ * 1 * 1 := by ring
      _ ≤ Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 := by
          gcongr <;> linarith only [hcc_c, hNtr0, hNord0, hNFa0, hA2_sq]
  have hp4 : Ce * c⁻¹ * (sc2 Nord).eval a₀ * Ntr.eval a₀ * A2.eval a₀ ≤ B := by
    dsimp only [B]
    calc Ce * c⁻¹ * (sc2 Nord).eval a₀ * Ntr.eval a₀ * A2.eval a₀ = Ce * c⁻¹ * Ntr.eval a₀ * (sc2 Nord).eval a₀ * 1 * A2.eval a₀ := by ring
      _ ≤ Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 := by
          gcongr <;> linarith only [hcc_c, hNtr0, hNord0, hNFa0, hA2_le_sq]
  have hp5 : Ce * Ω₁⁻¹ * Ntr.eval a₀ * (sc2 NFa).eval a₀ ≤ B := by
    dsimp only [B]
    calc Ce * Ω₁⁻¹ * Ntr.eval a₀ * (sc2 NFa).eval a₀ = Ce * Ω₁⁻¹ * Ntr.eval a₀ * 1 * (sc2 NFa).eval a₀ * 1 := by ring
      _ ≤ Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 := by
          gcongr <;> linarith only [hcc_Ω, hNtr0, hNord0, hNFa0, hA2_sq]
  have hp6 : a₀ * (sc2 NFa).eval a₀ ≤ B := by
    dsimp only [B]
    calc a₀ * (sc2 NFa).eval a₀ = 1 * 1 * 1 * 1 * (sc2 NFa).eval a₀ * a₀ := by ring
      _ ≤ Ce * c_c * (1 + Ntr.eval a₀) * (1 + (sc2 Nord).eval a₀) * (1 + (sc2 NFa).eval a₀) * (A2.eval a₀) ^ 2 := by
          gcongr <;> linarith only [hCe1, hcc1, hNtr0, hNord0, hNFa0, ha_A2, hA2_le_sq]
  refine ⟨hA2_0, hA2_1, ha_A2, hNcore_le_N, by linarith only [h256B_le_N, hB1],
    by rw [hNcore_div]; linarith only [hB1],
    by linarith only [hNcore_half, hB1],
    by linarith only [hNcore_half, hp6, hB0],
    by linarith only [hN_eq, hNcore_half, hB0, hNFa0, hNneg0],
    by rw [hNcore_div]; linarith only [hp1, hp4, hB0],
    by rw [hNcore_div]; linarith only [hp1, hp3, hB0],
    by linarith only [h256B_le_N, hp2, hp4, hB0],
    by linarith only [h256B_le_N, hp2, hp4, hB0],
    by linarith only [hNcore_half, hp5, hp3, hB0]⟩

private lemma uc8_initial_thresholds {ν : ℝ} {ρ : ℕ} {c Ω₁ Ce ce_lo ce_hi : ℝ}
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (hc : 0 < c) (hΩ₁ : 0 < Ω₁) (hCe1 : 1 ≤ Ce) (hce_lo : 0 < ce_lo) (hce_hi : 0 < ce_hi)
    (C : CutsData) (Msep : ℕ) (Nb Nfive Nord Nneg NFa Nsep A2 : PosPoly)
    (hA2_sq : ∀ {a : ℝ}, 1 ≤ a → a ^ 2 ≤ A2.eval a)
    (hA2_1 : ∀ {a : ℝ}, 1 ≤ a → 1 ≤ A2.eval a) :
    ∃ (K_abs : ℝ) (Nsep_prod : PosPoly) (β_th : ℝ),
      0 < K_abs ∧
      ((Nord.deg + NFa.deg + Nsep.deg + Msep + 1 : ℕ) : ℝ) ≤ K_abs ∧
      ((Msep + 3 : ℕ) : ℝ) + 1 ≤ K_abs + 10 ∧
      C.H + 4 + (NFa.deg : ℝ) ≤ K_abs ∧
      C.H + 4 + (Nneg.deg : ℝ) ≤ K_abs ∧
      (∀ {a₀ : ℝ}, 0 < a₀ →
        (2 : ℝ) ^ (Nord.deg + NFa.deg) * (Nord.eval a₀ + NFa.eval a₀) *
          ((2 : ℝ) ^ Nsep.deg * (1 + Nsep.eval a₀)) ≤ Nsep_prod.eval a₀) ∧
      ∀ β₀ ≥ β_th, 1 ≤ refA ν β₀ → 0 < β₀ →
        Nb.eval (refA ν β₀) * (refA ν β₀) ^ 2 * β₀ ^ (-(pExp ρ - 1)) ≤ c / (32 * Ce * ce_hi) ∧
        Nfive.eval (refA ν β₀) * β₀ ^ (-1 : ℝ) ≤ Ω₁ / 2 ∧
        β₀ ^ (-pExp ρ) ≤ c / (4 * K_abs * Ce * ce_hi) ∧
        Nsep_prod.eval (refA ν β₀) * β₀ ^ (-1 : ℝ) ≤ 1 ∧
        refA ν β₀ * β₀ ^ (-pExp ρ) ≤ c / (3 * Ce * ce_hi * (K_abs + 10)) ∧
        β₀ ^ (-(2 - pExp ρ)) ≤ ce_lo := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp1_pos : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  have h2mp : 0 < 2 - pExp ρ := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let K_abs : ℝ := max (C.H + 4 + (Nord.deg : ℝ) + (Nneg.deg : ℝ) + (NFa.deg : ℝ) + 2)
    ((Msep : ℝ) + (Nord.deg : ℝ) + (NFa.deg : ℝ) + (Nsep.deg : ℝ) + 8)
  have hKabs_pos : 0 < K_abs := by dsimp only [K_abs]; positivity
  let C_2d : ℝ := (2 : ℝ) ^ (Nord.deg + NFa.deg + Nsep.deg)
  let Nsep_prod : PosPoly := PosPoly.mul (PosPoly.const (4 * C_2d) (by positivity))
    (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) (PosPoly.add Nord NFa))
      (PosPoly.add (PosPoly.const 1 one_pos) Nsep))
  obtain ⟨β_nb, hβ_nb⟩ := eventually_poly_rpow_neg_le hν12 hν1 hp1_pos (show 0 < c / (32 * Ce * ce_hi) by positivity)
    (PosPoly.mul Nb (A2.pow 2))
  obtain ⟨β_Ω, hβ_Ω⟩ := eventually_poly_rpow_neg_le hν12 hν1 zero_lt_one (show 0 < Ω₁ / 2 by positivity) Nfive
  obtain ⟨β_abs1, hβ_abs1⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ)
    (show 0 < c / (4 * K_abs * Ce * ce_hi) by positivity) (PosPoly.const 1 one_pos)
  obtain ⟨β_sep1, hβ_sep1⟩ := eventually_poly_rpow_neg_le hν12 hν1 zero_lt_one one_pos Nsep_prod
  obtain ⟨β_sep2, hβ_sep2⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ)
    (show 0 < c / (3 * Ce * ce_hi * (K_abs + 10)) by positivity) A1
  obtain ⟨β_e0lo, hβ_e0lo⟩ := eventually_poly_rpow_neg_le hν12 hν1 h2mp hce_lo (PosPoly.const 1 one_pos)
  refine ⟨K_abs, Nsep_prod, max (max β_nb β_Ω) (max (max β_abs1 β_sep1) (max β_sep2 β_e0lo)),
    hKabs_pos,
    by dsimp only [K_abs]; refine le_trans ?_ (le_max_right _ _); push_cast; linarith only,
    by
      dsimp only [K_abs]
      have h1 := le_max_right (C.H + 4 + (Nord.deg : ℝ) + (Nneg.deg : ℝ) + (NFa.deg : ℝ) + 2)
        ((Msep : ℝ) + (Nord.deg : ℝ) + (NFa.deg : ℝ) + (Nsep.deg : ℝ) + 8)
      have h2 : (0 : ℝ) ≤ Nord.deg := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ NFa.deg := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ Nsep.deg := Nat.cast_nonneg _
      push_cast; linarith only [h1, h2, h3, h4],
    by
      dsimp only [K_abs]; refine le_trans ?_ (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ Nord.deg := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ Nneg.deg := Nat.cast_nonneg _
      linarith only [h2, h3],
    by
      dsimp only [K_abs]; refine le_trans ?_ (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ Nord.deg := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ NFa.deg := Nat.cast_nonneg _
      linarith only [h2, h3],
    fun {a₀} ha₀0 => by
      have hNp : Nsep_prod.eval a₀ = 4 * C_2d * ((1 + (Nord.eval a₀ + NFa.eval a₀)) * (1 + Nsep.eval a₀)) := by
        dsimp only [Nsep_prod]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      rw [hNp]; dsimp only [C_2d]
      have h2pow : (2 : ℝ) ^ (Nord.deg + NFa.deg) * (2 : ℝ) ^ Nsep.deg = (2 : ℝ) ^ (Nord.deg + NFa.deg + Nsep.deg) := by
        rw [← pow_add]
      have hN10 := Nord.eval_nonneg ha₀0.le
      have hN20 := NFa.eval_nonneg ha₀0.le
      have hN30 := Nsep.eval_nonneg ha₀0.le
      have hnn : 0 ≤ (2 : ℝ) ^ (Nord.deg + NFa.deg + Nsep.deg) * (1 + Nsep.eval a₀) := by positivity
      have hsum_le : Nord.eval a₀ + NFa.eval a₀ ≤ 4 * (1 + (Nord.eval a₀ + NFa.eval a₀)) := by linarith only [hN10, hN20]
      calc (2 : ℝ) ^ (Nord.deg + NFa.deg) * (Nord.eval a₀ + NFa.eval a₀) * ((2 : ℝ) ^ Nsep.deg * (1 + Nsep.eval a₀))
          = (Nord.eval a₀ + NFa.eval a₀) * ((2 : ℝ) ^ (Nord.deg + NFa.deg) * (2 : ℝ) ^ Nsep.deg * (1 + Nsep.eval a₀)) := by ring
        _ = (Nord.eval a₀ + NFa.eval a₀) * ((2 : ℝ) ^ (Nord.deg + NFa.deg + Nsep.deg) * (1 + Nsep.eval a₀)) := by rw [h2pow]
        _ ≤ (4 * (1 + (Nord.eval a₀ + NFa.eval a₀))) * ((2 : ℝ) ^ (Nord.deg + NFa.deg + Nsep.deg) * (1 + Nsep.eval a₀)) :=
            mul_le_mul_of_nonneg_right hsum_le hnn
        _ = 4 * (2 : ℝ) ^ (Nord.deg + NFa.deg + Nsep.deg) * ((1 + (Nord.eval a₀ + NFa.eval a₀)) * (1 + Nsep.eval a₀)) := by ring,
    fun β₀ hβ₀ ha₁ hβ₀_pos => ?_⟩
  have h1 := hβ_nb β₀ ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hβ₀)
  have h2 := hβ_Ω β₀ ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ₀)
  have h3 := hβ_abs1 β₀ ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ₀)
  have h4 := hβ_sep1 β₀ ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ₀)
  have h5 := hβ_sep2 β₀ ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβ₀)
  have h6 := hβ_e0lo β₀ ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβ₀)
  simp only [PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const, one_mul] at h1 h3 h6
  have ha2_le : (refA ν β₀) ^ 2 ≤ (A2.eval (refA ν β₀)) ^ 2 := by
    have ha := hA2_sq ha₁; have h1' := hA2_1 ha₁; nlinarith only [ha, h1']
  have hA1_0 : refA ν β₀ ≤ A1.eval (refA ν β₀) := by
    have h := PosPoly.eval_linear 1 1 one_pos zero_le_one (refA ν β₀); dsimp only [A1]; linarith only [h]
  refine ⟨?_, h2, h3, h4, ?_, h6⟩
  · have hm := mul_le_mul_of_nonneg_left ha2_le (Nb.eval_nonneg (by linarith only [ha₁]))
    exact (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hβ₀_pos.le _)).trans h1
  · exact (mul_le_mul_of_nonneg_right hA1_0 (Real.rpow_nonneg hβ₀_pos.le _)).trans h5

/-! ### Section 2: Negligible initial-field bound for arbitrary `C : CutsData` (`IsNegligible'`) -/

set_option maxHeartbeats 1800000 in
/-- **Negligible initial-field bound for ANY `C : CutsData`** (no `Kstar ≤ C.Kin` needed!),
repaired for Round 12 (`IsNegligible'`, `ct17_norms`, `ct17_negligible_final`,
`fimiv7_identification_final_statement`). Used by Track B (`uc8:ambient`). -/
theorem uc8_initial_negligible_C_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : fimiv7_identification_final_statement PF C)
    (hnorms : ct17_norms PF C)
    (hneg : ct17_negligible_final PF C)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng : PosPoly) :
    ∃ (c_neg : ℝ) (N_neg : PosPoly) (βneg : ℝ), 0 < c_neg ∧ βmin ≤ βneg ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        βneg ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          ∀ (ρu ρv : ℝ → ℝ), IsNegligible' PF C (y.β s₀) ρu ρv →
            let a₀ := refA ν (y.β s₀)
            let P₀ := refP ν (y.β s₀)
            let as := refA ν (y.β s)
            let Ss := PF.five (y.β s) hβs
            let out := Ss.augSemigroup (s - s₀)
              (Ss.projStable ((R10.toLpOU as (fun x => (ρu x : ℂ)),
                R10.toLpOU as (fun x => (ρv x : ℂ))), (0 : ℂ)))
            Ss.augYNorm C.M out + ‖out.1‖ ≤
              N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * (s - s₀))) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨βtrick, _, htrick1, _⟩ := uc8_trick_of PF hspec
  obtain ⟨_, βid, _, _, hid_all⟩ := hident
  obtain ⟨NFa, βFa, _, hFa_all⟩ := hnorms
  obtain ⟨σ_neg, Nneg, βneg0, hσneg_pos, _, hneg_all⟩ := hneg
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βg, hCe1, _, hg_all⟩ := chart_path_growth_bounds (M₀ := M₀) (Ng := Ng)
    hν12 hν1 hρ hpν C.hKminus_pos C.hKmp
  obtain ⟨_, hce_hi, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  let Ce : ℝ := chartSpeedCe ρ C.Kminus C.Kplus
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  let c : ℝ := min σ_neg (1 / 4) / 4
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have h3c_pos : 0 < 3 * c := by positivity
  have h3c_le : 3 * c ≤ σ_neg := by
    have : min σ_neg (1 / 4) ≤ σ_neg := min_le_left _ _
    dsimp only [c]; linarith only [this, hσneg_pos]
  have h3c_le1 : 3 * c ≤ 1 := by
    have : min σ_neg (1 / 4) ≤ 1 / 4 := min_le_right _ _
    dsimp only [c]; linarith only [this]
  let sc_fa : PosPoly := PosPoly.mul (PosPoly.const ((2 : ℝ) ^ NFa.deg) (by positivity)) NFa
  let sc_neg : PosPoly := PosPoly.mul (PosPoly.const ((2 : ℝ) ^ Nneg.deg) (by positivity)) Nneg
  let N_neg : PosPoly := PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.add sc_fa sc_neg)
  let K_abs : ℝ := C.H + 4 + max (NFa.deg : ℝ) (Nneg.deg : ℝ) + 1
  have hK_pos : 0 < K_abs := by
    dsimp only [K_abs]
    linarith only [C.hH, le_max_left (NFa.deg : ℝ) (Nneg.deg : ℝ), (Nat.cast_nonneg NFa.deg : (0 : ℝ) ≤ NFa.deg)]
  obtain ⟨β_abs, hβ_abs⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ)
    (show 0 < c / (2 * K_abs * Ce * ce_hi) by positivity) (PosPoly.const 1 one_pos)
  obtain ⟨βneg, hβneg_min, hβ_pack⟩ : ∃ βneg : ℝ, βmin ≤ βneg ∧
      ∀ β, βneg ≤ β → βtrick ≤ β ∧ βid ≤ β ∧ βFa ≤ β ∧ βneg0 ≤ β ∧ βsc ≤ β ∧ βg ≤ β ∧ βsp ≤ β ∧ β_abs ≤ β := by
    refine ⟨max (max (max βmin βtrick) (max βid βFa)) (max (max βneg0 βsc) (max (max βg βsp) β_abs)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβ => ?_⟩
    have hL := (le_max_left _ _).trans hβ; have hR := (le_max_right _ _).trans hβ
    exact ⟨(le_trans (le_max_right _ _) (le_max_left _ _)).trans hL,
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL,
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans hR,
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hR,
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR,
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR⟩
  refine ⟨c, N_neg, βneg, hc_pos, hβneg_min, fun y s₀ s₁ hPath hβ₀ _ hH1 s hs hβs ρu ρv hNeg => ?_⟩
  obtain ⟨_, _, _, _, hβ₀_sc, hβ₀_g, hβ₀_sp, hβ₀_abs⟩ := hβ_pack (y.β s₀) hβ₀
  have hgs := hg_all hPath hβ₀_g hH1 s hs
  obtain ⟨hβ0_s, ha0_s, hP0_s, _, _, _, hδ_le, hlogP_le, _, _⟩ := hgs
  obtain ⟨hβs_trick, hβs_id, hβs_Fa, hβs_neg0, hβs_sc, _, _, _⟩ := hβ_pack (y.β s) (hβ₀.trans hβ0_s)
  set β₀ := y.β s₀; set βs := y.β s
  set a₀ := refA ν β₀; set as := refA ν βs
  set P₀ := refP ν β₀; set Ps := refP ν βs
  set t := s - s₀
  set Ds := PF.coupled βs hβs; set Ss := PF.five βs hβs
  have ht0 : 0 ≤ t := sub_nonneg.mpr hs.1
  have hsc₀ := hsc_all β₀ hβ₀_sc; have hscs := hsc_all βs hβs_sc
  have ha₀5 : 50000 ≤ a₀ := hsc₀.1; have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has5 : 50000 ≤ as := hscs.1; have has0 : 0 < as := by linarith only [has5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc₀.2.2.2.2.1; have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hscs.2.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs_gt1 : 1 < Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hsqPs1 : 1 ≤ √Ps := by have := Real.sqrt_le_sqrt hPs1; rwa [Real.sqrt_one] at this
  have hsqPs_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
  have h3c_as_le_Ps : 3 * c * as ≤ Ps := by
    have haP : as ≤ Ps := by
      have h2 : Real.exp (as / 2) ≤ Ps := hscs.2.2.2.2.2.2.2.1
      have h3 : (as / 2) ^ 2 / 2 ≤ Real.exp (as / 2) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ as / 2 by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this, has0]
      nlinarith only [h2, h3, has5]
    nlinarith only [h3c_le1, haP, has0]
  have hci_s : innerC0 < Ps + C.M * Real.log Ps := by
    have hlog1 : 10 ^ 6 ≤ Real.log Ps := hscs.2.2.2.1.trans (Real.log_le_log (lt_trans zero_lt_one (hPath.β_gt_one s hs)) hscs.2.2.2.2.2.1)
    have hMlog : 0 ≤ C.M * Real.log Ps := mul_nonneg C.hM_pos.le (by linarith only [hlog1])
    linarith only [hPs8, hMlog, (abs_le.mp abs_innerC0_le).2]
  have hFa_s := hFa_all βs hβs hβs_Fa
  have hid_s := hid_all βs hβs hβs_id
  have hpair_ev : ∀ τ > 0, Ss.splitKernel τ (-(refColAt ν βs as), (1 : ℂ)) =
      (Real.exp (-(Ps * τ)) : ℂ) • (-(refColAt ν βs as), (1 : ℂ)) :=
    fun τ hτ => by simpa only [hτ, ↓reduceIte] using hid_s.2.2 τ
  -- Unpack `IsNegligible'` at `βs` and invoke `uc8_trick_split_bound` with `lamStar = as`
  obtain ⟨hρu_c2, hρv_c2, hNeg_all⟩ := hNeg
  obtain ⟨_, _, hρdom, hNeg_lam⟩ := hNeg_all βs hβs hβ0_s
  obtain ⟨hresU_m, hresV_m, hres_fin, haeU, haeV, hNeg_as⟩ :=
    hNeg_lam as ⟨by linarith only [has0], by linarith only [has0]⟩
  set ρX : H2Space as := (R10.toLpOU as (fun x => (ρu x : ℂ)), R10.toLpOU as (fun x => (ρv x : ℂ)))
  set g : H2Space as := (as : ℂ) • ρX - Ss.artOp ⟨ρX, hρdom⟩
  set resU : ℝ → ℝ := fun x => (ouRep Ds.ha g.1 |x|).re
  set resV : ℝ → ℝ := fun x => (ouRep Ds.ha g.2 |x|).re
  let rρ : SemigroupReal.augDom Ds.ha := ⟨(ρX, (0 : ℂ)), Submodule.mem_prod.mpr ⟨hρdom, trivial⟩⟩
  obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hβs_trick rρ as t has0 ht0
  obtain ⟨hnY_int, hnX_int, hnY_le, hnX_le⟩ :=
    hneg_all βs hβs hβs_neg0 ρu ρv hρu_c2 hρv_c2 hρdom hresU_m hresV_m hres_fin haeU haeV
  have hdown : ∀ {f : ℝ → ℝ}, (∀ τ > 0, 0 ≤ f τ) →
      IntegrableOn (fun τ => Real.exp (σ_neg * as * τ) * f τ) (Ioi 0) →
      IntegrableOn (fun τ => Real.exp (3 * c * as * τ) * f τ) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * f τ ≤
        ∫ τ in Ioi (0 : ℝ), Real.exp (σ_neg * as * τ) * f τ := fun {f} hf_nn hi => by
    have hle : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * f τ ≤ Real.exp (σ_neg * as * τ) * f τ :=
      fun τ hτ => mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3c_le has0.le) hτ.out.le))
        (hf_nn τ hτ.out)
    have hmeas : AEStronglyMeasurable (fun τ => Real.exp (3 * c * as * τ) * f τ) (volume.restrict (Ioi 0)) := by
      have h1 : AEStronglyMeasurable (fun τ => Real.exp (-(σ_neg * as * τ)) * (Real.exp (σ_neg * as * τ) * f τ))
          (volume.restrict (Ioi 0)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable).mul hi.aestronglyMeasurable
      have hf_m : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := h1.congr (Eventually.of_forall fun τ => by
        dsimp only; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hf_m
    have hi' : IntegrableOn (fun τ => Real.exp (3 * c * as * τ) * f τ) (Ioi 0) :=
      hi.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn τ hτ.out))]
        exact hle τ hτ)
    exact ⟨hi', setIntegral_mono_on hi' hi measurableSet_Ioi hle⟩
  obtain ⟨hY_int, hY_d⟩ := hdown (fun τ _ => augYNorm_nonneg Ss C.M _) hnY_int
  obtain ⟨hX_int, hX_d⟩ := hdown (fun τ _ => norm_nonneg _) hnX_int
  have hρ_eq : (rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as = ρX := by
    change ρX + (0 : ℂ) • refColAt ν βs as = ρX; simp
  have hg_eq : (as : ℂ) • ((rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as) -
      Ss.artOp ⟨(rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as,
        Submodule.add_mem _ (Submodule.mem_prod.mp rρ.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ = g := by
    have hsub : (⟨(rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as,
        Submodule.add_mem _ (Submodule.mem_prod.mp rρ.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
        (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨ρX, hρdom⟩ := by ext1; exact hρ_eq
    rw [hsub, hρ_eq]
  change IntegrableOn (fun σ => Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ) (Ss.projStable (_, _))) (Ioi 0) at hT_int
  change Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as)) =
    ∫ σ in Ioi 0, Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ) (Ss.projStable (_, _)) at hT_eq
  rw [hg_eq] at hT_int hT_eq
  obtain ⟨hY, hX⟩ := uc8_trick_split_bound Ss hPs0 hPs_gt1 hci_s has0 ht0 h3c_pos Ss.hFa_dom hpair_ev
    hT_int hT_eq hY_int hX_int (hY_d.trans hnY_le) (hX_d.trans hnX_le)
  -- Absorb `(Ps / P₀)^(C.H + 4 + deg)` into `exp(-(c * as * t))`
  set B_neg : ℝ := P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)
  have hcut_ge_s : -1 ≤ cutPoint C.Kout Ps := by
    unfold cutPoint
    have hKout_nn : 0 ≤ C.Kout := by
      have h1 := C.hKout_eq
      have h2 : 0 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [h1, h2, abs_nonneg innerC0]
    have hnum : -1 ≤ (C.Kout * Real.log Ps - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; have := mul_nonneg hKout_nn (Real.log_nonneg hPs1)
      linarith only [this, (abs_le.mp abs_innerC0_le).2, hPs8]
    linarith only [hnum]
  have hprep_nn : 0 ≤ prepFnNorm as Ps C.H C.Jsp C.Kout resU resV :=
    prepFnNorm_nonneg hPs0.le hcut_ge_s resU resV
  have hpin_nn : 0 ≤ Ps * |pinFnAt wPin ν βs ρu ρv| := mul_nonneg hPs0.le (abs_nonneg _)
  have hx2_nn : 0 ≤ √Ps * x2Norm as ρu ρv := mul_nonneg hsqPs0.le (x2Norm_nonneg _ _ _)
  change prepFnNorm as Ps C.H C.Jsp C.Kout resU resV + Ps * |pinFnAt wPin ν βs ρu ρv| +
    √Ps * x2Norm as ρu ρv ≤ B_neg at hNeg_as
  have hprep_bd : prepFnNorm as Ps C.H C.Jsp C.Kout resU resV ≤ B_neg := by linarith only [hNeg_as, hpin_nn, hx2_nn]
  have hj_bd : ‖(as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1‖ ≤ B_neg := by
    change ‖(as : ℂ) * (0 : ℂ) - (Ps : ℂ) * Ss.ellCLM ρX‖ ≤ B_neg
    rw [mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0]
    have h1 := mul_le_mul_of_nonneg_left (norm_ellCLM_toLpOU_le_abs_pinFnAt Ss ρu ρv) hPs0.le
    linarith only [h1, hNeg_as, hprep_nn, hx2_nn]
  have habs_ratio : ∀ {K : ℝ}, 0 ≤ K → K ≤ K_abs → (Ps / P₀) ^ K * Real.exp (-(c * as * t)) ≤ 1 := by
    intro K _ hK
    have hrat_pos : 0 < Ps / P₀ := div_pos hPs0 hP₀0
    rw [Real.rpow_def_of_pos hrat_pos, ← Real.exp_add, Real.exp_le_one_iff]
    have he₀_hi := (hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hβ₀_sp).2.2.2.2.2.2.1
    have hrate : 2 * K_abs * Ce * (y.state s₀).speedE ν ρ ≤ c * a₀ := by
      have hsm := hβ_abs β₀ hβ₀_abs
      rw [PosPoly.eval_const, one_mul] at hsm
      have h1 : (y.state s₀).speedE ν ρ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := he₀_hi
      calc 2 * K_abs * Ce * (y.state s₀).speedE ν ρ
          ≤ 2 * K_abs * Ce * (ce_hi * a₀ * β₀ ^ (-pExp ρ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K_abs * Ce * ce_hi) * β₀ ^ (-pExp ρ) * a₀ := by ring
        _ ≤ (2 * K_abs * Ce * ce_hi) * (c / (2 * K_abs * Ce * ce_hi)) * a₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm (by positivity)) ha₀0.le
        _ = c * a₀ := by rw [mul_div_cancel₀ _ (by positivity)]
    have hlogP_t : Real.log (Ps / P₀) ≤ 2 * Ce * (y.state s₀).speedE ν ρ * t := by
      linarith only [hδ_le, hlogP_le]
    have hnn : 0 ≤ Real.log (Ps / P₀) := Real.log_nonneg ((one_le_div hP₀0).mpr hP0_s)
    have hK_log : K * Real.log (Ps / P₀) ≤ 2 * K_abs * Ce * (y.state s₀).speedE ν ρ * t :=
      (mul_le_mul_of_nonneg_right hK hnn).trans ((mul_le_mul_of_nonneg_left hlogP_t hK_pos.le).trans_eq (by ring))
    have hrt : 2 * K_abs * Ce * (y.state s₀).speedE ν ρ * t ≤ c * a₀ * t := mul_le_mul_of_nonneg_right hrate ht0
    have hca : c * a₀ * t ≤ c * as * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha0_s hc_pos.le) ht0
    linarith only [hK_log, hrt, hca]
  have has_div_a0 : as / a₀ ≤ 2 * (Ps / P₀) := by
    by_cases h2a : as ≤ 2 * a₀
    · have h1 : as / a₀ ≤ 2 := (div_le_iff₀ ha₀0).mpr h2a
      have h2 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      linarith only [h1, h2]
    · push Not at h2a
      have hrat_e : Real.exp ((as - a₀) / 2) / (4 * √a₀) ≤ Ps / P₀ := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha₀0)) hP₀0]
        calc Real.exp ((as - a₀) / 2) * P₀
            ≤ Real.exp ((as - a₀) / 2) * (4 * √a₀ * Real.exp (a₀ / 2)) :=
              mul_le_mul_of_nonneg_left hsc₀.2.2.2.2.2.2.2.2.1 (Real.exp_pos _).le
          _ = 4 * √a₀ * (Real.exp ((as - a₀) / 2) * Real.exp (a₀ / 2)) := by ring
          _ = 4 * √a₀ * Real.exp (as / 2) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ 4 * √a₀ * Ps := mul_le_mul_of_nonneg_left hscs.2.2.2.2.2.2.2.1 (by positivity)
          _ = Ps * (4 * √a₀) := by ring
      have hexp_sq : (as / 8) ^ 2 ≤ Real.exp ((as - a₀) / 2) := by
        have hdiff : as / 4 ≤ (as - a₀) / 2 := by linarith only [h2a]
        have h1 : (as / 4) ^ 2 / 2 ≤ Real.exp (as / 4) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ as / 4 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this, has0]
        have h2 : Real.exp (as / 4) ≤ Real.exp ((as - a₀) / 2) := Real.exp_le_exp.mpr hdiff
        nlinarith only [h1, h2, has0]
      have hfinal : as / a₀ ≤ 2 * (Real.exp ((as - a₀) / 2) / (4 * √a₀)) := by
        rw [show 2 * (Real.exp ((as - a₀) / 2) / (4 * √a₀)) = Real.exp ((as - a₀) / 2) / (2 * √a₀) by ring]
        rw [div_le_div_iff₀ ha₀0 (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha₀0))]
        have hsq : √a₀ ≤ a₀ := by have := Real.sqrt_le_sqrt (show a₀ ≤ a₀ ^ 2 by nlinarith only [ha₀5]); rwa [Real.sqrt_sq ha₀0.le] at this
        have h1 : as * (2 * √a₀) ≤ 2 * as * a₀ := by nlinarith only [hsq, has0]
        have h2 : 2 * as * a₀ ≤ (as / 8) ^ 2 * a₀ := by nlinarith only [h2a, ha₀5]
        nlinarith only [h1, h2, hexp_sq, ha₀0]
      linarith only [hfinal, hrat_e]
  have hpoly_ratio : ∀ (p : PosPoly), p.eval as ≤ (2 : ℝ) ^ p.deg * p.eval a₀ * (Ps / P₀) ^ p.deg := fun p => by
    have hrat1 : 1 ≤ 2 * (Ps / P₀) := by have : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s; linarith only [this]
    have h1 : p.eval as ≤ p.eval (a₀ * (2 * (Ps / P₀))) :=
      p.eval_mono has0.le (by have := (div_le_iff₀ ha₀0).mp has_div_a0; linarith only [this])
    have h2 : p.eval (a₀ * (2 * (Ps / P₀))) ≤ (2 * (Ps / P₀)) ^ p.deg * p.eval a₀ := by
      unfold PosPoly.eval; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_pow]
      have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc p.coeff k * (a₀ ^ k * (2 * (Ps / P₀)) ^ k) = (2 * (Ps / P₀)) ^ k * (p.coeff k * a₀ ^ k) := by ring
        _ ≤ (2 * (Ps / P₀)) ^ p.deg * (p.coeff k * a₀ ^ k) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hrat1 hk_le) (mul_nonneg (p.nonneg k) (pow_nonneg ha₀0.le k))
    rw [mul_pow] at h2; linarith only [h1, h2]
  have hexp_P_3c : Real.exp (-(Ps * t)) ≤ Real.exp (-(3 * c * as * t)) :=
    Real.exp_le_exp.mpr (by nlinarith only [h3c_as_le_Ps, ht0])
  have hexp_3c_split : Real.exp (-(3 * c * as * t)) = Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_2c_le : Real.exp (-(2 * c * as * t)) ≤ Real.exp (-(c * a₀ * t)) :=
    Real.exp_le_exp.mpr (by
      have h1 : c * a₀ ≤ 2 * c * as := by nlinarith only [ha0_s, ha₀0, hc_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 ht0
      linarith only [h2])
  have haP0 : 0 < as + Ps := add_pos has0 hPs0
  have hPs_div : Ps / (as + Ps) ≤ 1 := (div_le_one haP0).mpr (by linarith only [has0])
  have habs_poly : ∀ (p sc_p : PosPoly), C.H + 4 + (p.deg : ℝ) ≤ K_abs →
      (2 : ℝ) ^ p.deg * p.eval a₀ = sc_p.eval a₀ →
      p.eval as * B_neg * Real.exp (-(3 * c * as * t)) ≤ sc_p.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    intro p sc_p hK_le hsc_eq
    have hr := habs_ratio (by linarith only [C.hH, (Nat.cast_nonneg p.deg : (0 : ℝ) ≤ p.deg)]) hK_le
    have hp_r := hpoly_ratio p
    have hpow_add : (Ps / P₀) ^ (p.deg : ℝ) * (Ps / P₀) ^ (C.H + 4) = (Ps / P₀) ^ (C.H + 4 + (p.deg : ℝ)) := by
      rw [← Real.rpow_add (div_pos hPs0 hP₀0)]; congr 1; ring
    rw [show (Ps / P₀) ^ p.deg = (Ps / P₀) ^ (p.deg : ℝ) from (Real.rpow_natCast _ _).symm] at hp_r
    rw [hexp_3c_split]
    calc p.eval as * (P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)) * (Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t)))
        ≤ ((2 : ℝ) ^ p.deg * p.eval a₀ * (Ps / P₀) ^ (p.deg : ℝ)) *
            (P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)) * (Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_r (by positivity)) (by positivity)
      _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * (((Ps / P₀) ^ (p.deg : ℝ) * (Ps / P₀) ^ (C.H + 4)) * Real.exp (-(c * as * t))) *
            Real.exp (-(2 * c * as * t)) := by rw [← hsc_eq]; ring
      _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * ((Ps / P₀) ^ (C.H + 4 + (p.deg : ℝ)) * Real.exp (-(c * as * t))) *
            Real.exp (-(2 * c * as * t)) := by rw [hpow_add]
      _ ≤ sc_p.eval a₀ * P₀ ^ (-C.H0) * 1 * Real.exp (-(c * a₀ * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (by have := sc_p.eval_nonneg ha₀0.le; positivity))
            hexp_2c_le (Real.exp_pos _).le (by have := sc_p.eval_nonneg ha₀0.le; positivity)
      _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by ring
  have hFa_abs := habs_poly NFa sc_fa (by dsimp only [K_abs]; linarith only [le_max_left (NFa.deg : ℝ) (Nneg.deg : ℝ)])
    (by dsimp only [sc_fa]; simp only [PosPoly.eval_mul, PosPoly.eval_const])
  have hNeg_abs := habs_poly Nneg sc_neg (by dsimp only [K_abs]; linarith only [le_max_right (NFa.deg : ℝ) (Nneg.deg : ℝ)])
    (by dsimp only [sc_neg]; simp only [PosPoly.eval_mul, PosPoly.eval_const])
  have hY_p1 : ‖(as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1‖ / (as + Ps) *
      Real.exp (-(Ps * t)) * Ss.augYNorm C.M (-refColAt ν βs as, (1 : ℂ)) ≤
      sc_fa.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    calc _ ≤ B_neg / (as + Ps) * Real.exp (-(3 * c * as * t)) * (NFa.eval as * Ps) :=
          mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hj_bd haP0.le) hexp_P_3c (Real.exp_pos _).le (by positivity))
            hFa_s.1 (augYNorm_nonneg Ss C.M _) (by positivity)
      _ = (Ps / (as + Ps)) * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) := by ring
      _ ≤ 1 * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) :=
          mul_le_mul_of_nonneg_right hPs_div (by have := NFa.eval_nonneg has0.le; positivity)
      _ ≤ _ := by rw [one_mul]; exact hFa_abs
  have hX_p1 : ‖(as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1‖ / (as + Ps) *
      Real.exp (-(Ps * t)) * ‖refColAt ν βs as‖ ≤
      sc_fa.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    calc _ ≤ B_neg / (as + Ps) * Real.exp (-(3 * c * as * t)) * (NFa.eval as * Ps) :=
          mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hj_bd haP0.le) hexp_P_3c (Real.exp_pos _).le (by positivity))
            (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsqPs_le (NFa.eval_nonneg has0.le))) (norm_nonneg _) (by positivity)
      _ = (Ps / (as + Ps)) * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) := by ring
      _ ≤ 1 * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) :=
          mul_le_mul_of_nonneg_right hPs_div (by have := NFa.eval_nonneg has0.le; positivity)
      _ ≤ _ := by rw [one_mul]; exact hFa_abs
  have hY_p2 : Real.exp (-(3 * c * as * t)) * (Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) ≤
      sc_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    have h1 := mul_le_mul (div_le_self (Nneg.eval_nonneg has0.le) hPs1) hprep_bd hprep_nn (Nneg.eval_nonneg has0.le)
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith only [hNeg_abs])
  have hX_p2 : Real.exp (-(3 * c * as * t)) * (Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) ≤
      sc_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    have h1 := mul_le_mul (div_le_self (Nneg.eval_nonneg has0.le) hsqPs1) hprep_bd hprep_nn (Nneg.eval_nonneg has0.le)
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith only [hNeg_abs])
  have hN_eq : N_neg.eval a₀ = 2 * (sc_fa.eval a₀ + sc_neg.eval a₀) := by
    dsimp only [N_neg]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  change Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))) +
    ‖(Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1‖ ≤
      N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t))
  rw [hN_eq]
  linarith only [hY, hX, hY_p1, hX_p1, hY_p2, hX_p2]

/-! ### Section 3: Uniform-in-`(M₀, Ng)` modular `uc8:initial` (`uc8_initial_uniform_final_of`) -/

set_option maxHeartbeats 2800000 in
/-- **Uniform-in-`(M₀, Ng)` modular `uc8:initial` (SEAMS S7, S12, paper line 28453)**:
takes the split & repaired Round 12 inputs (`ct17_norms`, `ct17_moments_final`,
`ct17_transfer_diff` in the paper's cut order `∃ Ktr > 0, ∀ C, C.H ≤ Htarget → Ktr ≤ C.Kin → ...`,
`ct17_negligible_final`, and `fimiv7_identification_final_statement`) and yields `(Kstar, c, N)`
strictly independent of `(M₀, Ng)` (with `Kstar` also independent of `C`). -/
theorem uc8_initial_uniform_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : ∀ C, fimiv7_identification_final_statement PF C)
    (hfive : Dyn.VIIB.Need.frozenallv4_five PF)
    (hnorms : ∀ C, ct17_norms PF C)
    (hmom : ∀ C, ct17_moments_final PF C)
    (htr : ∀ Htarget : ℝ, 0 ≤ Htarget →
      ∃ Ktr : ℝ, 0 < Ktr ∧ ∀ C : CutsData, C.H ≤ Htarget → Ktr ≤ C.Kin → ct17_transfer_diff PF C)
    (hneg : ∀ C, ct17_negligible_final PF C)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget) :
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ C : CutsData, C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (c : ℝ) (N : PosPoly), 0 < c ∧
          ∀ (M₀ Ng : PosPoly), ∃ βstar : ℝ, βmin ≤ βstar ∧
            ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
              ChartPathCtx ν ρ y s₀ s₁ →
              βstar ≤ y.β s₀ →
              (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
              ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
              (∀ s ∈ Icc s₀ s₁, ProfileHypH1_H9 ν (y.β s) C Np ch Cf cf ηh) →
              (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s, ∀ j ∈ unstableModes,
                QualHypQ (PF.five (y.β s) hβ) j) →
              ∀ hβ₀ : βmin ≤ y.β s₀, ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
                let a₀ := refA ν (y.β s₀)
                let P₀ := refP ν (y.β s₀)
                let as := refA ν (y.β s)
                let Ps := refP ν (y.β s)
                let e₀ := (y.state s₀).speedE ν ρ
                let S₀ := PF.five (y.β s₀) hβ₀
                let Ss := PF.five (y.β s) hβs
                let t := s - s₀
                let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
                  ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
                (∀ j ∈ frameModes,
                  let Φ0 := embAug
                    (fun x => S₀.phiU j x - S₀.kMode j * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV j x - S₀.kMode j * refFaV ν (y.β s₀) x)
                    (S₀.kMode j)
                  let out := Ss.augSemigroup t (Ss.projStable Φ0)
                  let ϖj := frameVarpi ν (y.β s₀) (S₀.eig j) Np
                  Ss.augYNorm C.M out ≤
                    N.eval a₀ * ϖj * e₀ * P₀ * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t)) ∧
                  ‖out.1‖ ≤
                    N.eval a₀ * ϖj * e₀ * P₀ ^ 2 * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t))) ∧
                (let Φf := embAug
                    (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν (y.β s₀) x)
                    (S₀.kMode .fast)
                 let out := Ss.augSemigroup t (Ss.projStable Φf)
                 Ss.augYNorm C.M out ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
                 ‖out.1‖ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))) ∧
                (let pair0 := embAug (fun x => -(refFaU ν (y.β s₀) x))
                    (fun x => -(refFaV ν (y.β s₀) x)) 1
                 let out := Ss.augSemigroup t (Ss.projStable pair0)
                 Ss.augYNorm C.M out ≤
                   N.eval a₀ * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
                 ‖out.1‖ ≤
                   N.eval a₀ * √P₀ *
                     (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t)))) ∧
                (∀ (ρu ρv : ℝ → ℝ), IsNegligible' PF C (y.β s₀) ρu ρv →
                  let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
                  Ss.augYNorm C.M out + ‖out.1‖ ≤
                    N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t))) := by
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨Kf_fc, Kstar_fc, hKf_pos, _, hfc_all⟩ :=
    uc8_fastcol_of PF hfive hν23le hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  obtain ⟨Ktr, _, htr_H⟩ := htr Htarget hHt
  refine ⟨max (max Kf_fc Kstar_fc) Ktr,
    lt_of_lt_of_le hKf_pos (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun C hCH hKstar_Kin => ?_⟩
  have hKf_le : Kf_fc ≤ C.Kin := le_trans (le_max_left _ _) ((le_max_left _ _).trans hKstar_Kin)
  have hKstar_le : Kstar_fc ≤ C.K :=
    (le_trans (le_max_right _ _) ((le_max_left _ _).trans hKstar_Kin)).trans
      (C.Kin_le_Kout.trans (by linarith only [C.hK_ge_out]))
  have hKtr_le : Ktr ≤ C.Kin := (le_max_right _ _).trans hKstar_Kin
  obtain ⟨Nfc, βfc, _, hfc⟩ := hfc_all C hCH hKf_le hKstar_le
  obtain ⟨βtrick, _, htrick1, _⟩ := uc8_trick_of PF hspec
  obtain ⟨_, βid, _, _, hid_all⟩ := hident C
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨NFa, βFa, _, hFa⟩ := hnorms C
  obtain ⟨σ_ord, Nord, βord, hσord_pos, _, hord⟩ := hmom C
  obtain ⟨σ_neg, Nneg, βneg, hσneg_pos, _, hneg_C⟩ := hneg C
  obtain ⟨Msep, Ntr, Nb, Nsep, βtr, _, htr_C⟩ := htr_H C hCH hKtr_le Np ch Cf cf ηh hch hCf hcf
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  let Ce : ℝ := chartSpeedCe ρ C.Kminus C.Kplus
  have hCe1 : 1 ≤ Ce := le_max_left _ _
  let ce_lo : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (C.Kminus / 2)) ^ pExp ρ
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hp0 : 0 < pExp ρ := by linarith only [pExp_gt_one hρ]
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hce_lo : 0 < ce_lo := by dsimp only [ce_lo]; have := C.hKminus_pos; positivity
  have hce_hi : 0 < ce_hi := by dsimp only [ce_hi]; positivity
  let σ₀ : ℝ := min (min σ_ord σ_neg) (1 / 4)
  have hσ₀_pos : 0 < σ₀ := lt_min (lt_min hσord_pos hσneg_pos) (by norm_num)
  have hσ₀_ord : σ₀ ≤ σ_ord := (min_le_left _ _).trans (min_le_left _ _)
  have hσ₀_neg : σ₀ ≤ σ_neg := (min_le_left _ _).trans (min_le_right _ _)
  let c : ℝ := σ₀ / 4
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have h3c_pos : 0 < 3 * c := by positivity
  have h3c_le_σ : 3 * c ≤ σ_ord := by dsimp only [c]; linarith only [hσ₀_ord, hσ₀_pos]
  have h3c_le_σneg : 3 * c ≤ σ_neg := by dsimp only [c]; linarith only [hσ₀_neg, hσ₀_pos]
  have h3c_le1 : 3 * c ≤ 1 := by
    have hσ_le : σ₀ ≤ 1 / 4 := min_le_right _ _
    dsimp only [c]; linarith only [hσ_le]
  obtain ⟨sc_ord, sc_fa, sc_neg, A2, N_core, N, hsc2_eval, hsc2_eq, hN_props⟩ :=
    uc8_initial_N_pack hc_pos hCe1 hΩ₁ Ntr Nord NFa Nfc Nneg
  obtain ⟨K_abs, Nsep_prod, β_th, hKabs_pos, hK_sep, hK_Msep, hK_Fa, hK_neg, hNsep_dom, hth⟩ :=
    uc8_initial_thresholds hν23 hν1 hρ hpν hc_pos hΩ₁ hCe1 hce_lo hce_hi C Msep Nb Nfive Nord Nneg NFa Nsep A2
      (fun ha => (hN_props ha).1) (fun ha => (hN_props ha).2.1)
  refine ⟨c, N, hc_pos, fun M₀ Ng => ?_⟩
  obtain ⟨βg, _, _, hg_all⟩ := chart_path_growth_bounds (M₀ := M₀) (Ng := Ng)
    hν12 hν1 hρ hpν C.hKminus_pos C.hKmp
  obtain ⟨_, _, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βstar, hβstar_min, hβ_unpack⟩ : ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β, βstar ≤ β →
        βfc ≤ β ∧ βtrick ≤ β ∧ βid ≤ β ∧ βfive ≤ β ∧ βFa ≤ β ∧
        βord ≤ β ∧ βneg ≤ β ∧ βtr ≤ β ∧ βg ≤ β ∧ βsc ≤ β ∧ βsp ≤ β ∧ β_th ≤ β := by
    refine ⟨max (max (max βmin βfc) (max βtrick βid))
      (max (max (max βfive βFa) (max βord βneg)) (max (max βtr βg) (max (max βsc βsp) β_th))),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβ => ?_⟩
    have hL := (le_max_left _ _).trans hβ
    have hR := (le_max_right _ _).trans hβ
    have hRL := (le_max_left _ _).trans hR
    have hRR := (le_max_right _ _).trans hR
    exact ⟨(le_trans (le_max_right _ _) (le_max_left _ _)).trans hL,
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL,
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans hRL,
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hRL,
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRL,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hRL,
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans hRR,
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hRR,
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hRR,
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hRR,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hRR⟩
  refine ⟨βstar, hβstar_min, fun y s₀ s₁ hPath hβ₀ _ hH1 hProf hQ hβ₀m s hs hβs => ?_⟩
  set β₀ := y.β s₀; set βs := y.β s
  set a₀ := refA ν β₀; set as := refA ν βs
  set P₀ := refP ν β₀; set Ps := refP ν βs
  set e₀ := (y.state s₀).speedE ν ρ
  set S₀ := PF.five β₀ hβ₀m; set Ds := PF.coupled βs hβs; set Ss := PF.five βs hβs
  set t := s - s₀; set δ := Real.log (βs / β₀)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hs.1
  have hu0 := hβ_unpack β₀ hβ₀
  have hg_s := hg_all hPath hu0.2.2.2.2.2.2.2.2.1 hH1 s hs
  obtain ⟨hβ0_s, ha0_s, hP0_s, _, _, hδ0, hδ_le, hlogP_le, _, has_hi⟩ := hg_s
  have hus := hβ_unpack βs (hβ₀.trans hβ0_s)
  have hsc₀ := hsc_all β₀ hu0.2.2.2.2.2.2.2.2.2.1
  have hscs := hsc_all βs hus.2.2.2.2.2.2.2.2.2.1
  have ha₀5 : 50000 ≤ a₀ := hsc₀.1
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀5]
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has5 : 50000 ≤ as := hscs.1
  have has0 : 0 < as := by linarith only [has5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc₀.2.2.2.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hscs.2.2.2.2.1
  have hPs1 : 1 < Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hsqP₀0 : 0 < √P₀ := Real.sqrt_pos.mpr hP₀0
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hβ₀_pos : 0 < β₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩)
  have he₀_nn : 0 ≤ e₀ := (hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩).2.2.1
  have hsp₀ := hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hu0.2.2.2.2.2.2.2.2.2.2.1
  have he₀_lo : ce_lo * a₀ * β₀ ^ (-pExp ρ) ≤ e₀ := hsp₀.2.2.2.2.2.1
  have he₀_hi : e₀ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := hsp₀.2.2.2.2.2.2.1
  have hth₀ := hth β₀ hu0.2.2.2.2.2.2.2.2.2.2.2 ha₀1 hβ₀_pos
  have hNp₀ := hN_props ha₀1
  have hci_s : innerC0 < Ps + C.M * Real.log Ps := by
    have hlogP : 0 ≤ Real.log Ps := Real.log_nonneg hPs1.le
    have h1 := (abs_le.mp abs_innerC0_le).2
    have h2 : 0 ≤ C.M * Real.log Ps := mul_nonneg C.hM_pos.le hlogP
    linarith only [h1, h2, hPs8]
  have hFa_s := hFa βs hβs hus.2.2.2.2.1
  have hord_s := hord βs hβs hus.2.2.2.2.2.1
  have hid_s := hid_all βs hβs hus.2.2.1
  have hpair_ev : ∀ τ > 0, Ss.splitKernel τ (-(refColAt ν βs as), (1 : ℂ)) =
      (Real.exp (-(Ps * τ)) : ℂ) • (-(refColAt ν βs as), (1 : ℂ)) := fun τ hτ => by
    have h := hid_s.2.2 τ; simpa only [hτ, ↓reduceIte] using h
  have hfc₀ := hfc β₀ hβ₀m hu0.1 (hProf s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩)
    (hQ s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hβ₀m .fast (by simp [unstableModes]))
  have hfive₀ := hfive_all β₀ hβ₀m hu0.2.2.2.1
  have hkf_bd : |S₀.kMode .fast| ≤ Nfc.eval a₀ / P₀ := hfc₀.2.2.2.2.2.2
  have hlamf_lo : (Ω₁ / 2) * P₀ ^ 2 ≤ S₀.eig .fast := by
    have h1 := (abs_le.mp hfive₀.2.2.2.2.2.2.2.2.2.2.1).1
    have h2 : Nfive.eval a₀ / P₀ ≤ Ω₁ / 2 := by
      have hsm := hth₀.2.1
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm
      exact (div_le_div_of_nonneg_left (Nfive.eval_nonneg ha₀0.le) hβ₀_pos hsc₀.2.2.2.2.2.1).trans hsm
    exact (le_div_iff₀ (sq_pos_of_pos hP₀0)).mp (by linarith only [h1, h2])
  have htr_s := htr_C β₀ βs hβ₀m hβs hu0.2.2.2.2.2.2.2.1 hβ0_s
    (hProf s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩) (hProf s hs) (hQ s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hβ₀m)
  obtain ⟨hMem_FaU, hMem_FaV, hF0_dom, hMem_phi⟩ := htr_s.1
  have hdown : ∀ {σ : ℝ}, 3 * c ≤ σ → ∀ {f : ℝ → ℝ}, (∀ τ ∈ Ioi (0 : ℝ), 0 ≤ f τ) →
      IntegrableOn (fun τ => Real.exp (σ * as * τ) * f τ) (Ioi 0) →
      IntegrableOn (fun τ => Real.exp (3 * c * as * τ) * f τ) (Ioi 0) ∧
      (∫ τ in Ioi 0, Real.exp (3 * c * as * τ) * f τ) ≤ ∫ τ in Ioi 0, Real.exp (σ * as * τ) * f τ := by
    intro σ hσ f hfnn hint
    have hle : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * f τ ≤ Real.exp (σ * as * τ) * f τ := fun τ hτ =>
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ has0.le) hτ.out.le))
        (hfnn τ hτ)
    have hmeas : AEStronglyMeasurable (fun τ => Real.exp (3 * c * as * τ) * f τ) (volume.restrict (Ioi 0)) := by
      have hrat : (fun τ => Real.exp (3 * c * as * τ) * f τ) =
          fun τ => Real.exp ((3 * c - σ) * as * τ) * (Real.exp (σ * as * τ) * f τ) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hrat]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hint.aestronglyMeasurable
    have hi : IntegrableOn (fun τ => Real.exp (3 * c * as * τ) * f τ) (Ioi 0) := by
      refine Integrable.mono' hint hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hfnn τ hτ))]
      exact hle τ hτ
    exact ⟨hi, setIntegral_mono_on hi hint measurableSet_Ioi hle⟩
  have ha₀_le_P₀ : a₀ ≤ P₀ := by
    have hP_exp : Real.exp (a₀ / 2) ≤ P₀ := hsc₀.2.2.2.2.2.2.2.1
    have hlin : a₀ / 4 + 1 ≤ Real.exp (a₀ / 4) := Real.add_one_le_exp (a₀ / 4)
    have hsq : (a₀ / 4) ^ 2 ≤ Real.exp (a₀ / 2) := by
      have : Real.exp (a₀ / 4) ^ 2 = Real.exp (a₀ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith only [hlin, this, ha₀0]
    nlinarith only [hsq, hP_exp, ha₀5]
  have has_le_Ps : as ≤ Ps := by
    have hP_exp : Real.exp (as / 2) ≤ Ps := hscs.2.2.2.2.2.2.2.1
    have hlin : as / 4 + 1 ≤ Real.exp (as / 4) := Real.add_one_le_exp (as / 4)
    have hsq : (as / 4) ^ 2 ≤ Real.exp (as / 2) := by
      have : Real.exp (as / 4) ^ 2 = Real.exp (as / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith only [hlin, this, has0]
    nlinarith only [hsq, hP_exp, has5]
  have h3c_as_le_Ps : 3 * c * as ≤ Ps := by nlinarith only [h3c_le1, has_le_Ps, has0]
  have h2c_a₀_le_Ps : 2 * c * a₀ ≤ Ps := by nlinarith only [h3c_le1, hc_pos, ha₀_le_P₀, hP0_s, ha₀0]
  have ht_expP : t * Ps * Real.exp (-(Ps * t)) ≤ 2 * Real.exp (-(c * a₀ * t)) := by
    have h1 := mul_exp_neg_two_le ht0 (show 0 < Ps / 2 by positivity)
    have h2 : t * Ps * Real.exp (-(Ps * t)) ≤ 2 * Real.exp (-(Ps / 2 * t)) := by
      have heq : 2 * (Ps / 2) = Ps := by ring
      rw [heq] at h1
      have hm := mul_le_mul_of_nonneg_right h1 hPs0.le
      have hr : Real.exp (-(Ps / 2 * t)) / (Ps / 2) * Ps = 2 * Real.exp (-(Ps / 2 * t)) := by field_simp [hPs0.ne']
      linarith only [hm, hr]
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [h2c_a₀_le_Ps, ht0])) two_pos.le)
  have hexp_s_le_0 : Real.exp (-(c * as * t)) ≤ Real.exp (-(c * a₀ * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha0_s hc_pos.le) ht0))
  have he₀_ge_P2 : P₀ ^ (-2 : ℝ) ≤ e₀ := by
    have hsm := hth₀.2.2.2.2.2
    have h1 : β₀ ^ (-2 : ℝ) ≤ ce_lo * a₀ * β₀ ^ (-pExp ρ) := by
      have hpow : β₀ ^ (-2 : ℝ) = β₀ ^ (-(2 - pExp ρ)) * β₀ ^ (-pExp ρ) := by
        rw [← Real.rpow_add hβ₀_pos]; congr 1; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hsm, ha₀5, hce_lo]) (Real.rpow_nonneg hβ₀_pos.le _)
    have hP2 : P₀ ^ (-2 : ℝ) ≤ β₀ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hP₀0.le, Real.rpow_neg hβ₀_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hβ₀_pos _) (Real.rpow_le_rpow hβ₀_pos.le hsc₀.2.2.2.2.2.1 (by norm_num))
    exact hP2.trans (h1.trans he₀_lo)
  have habs_ratio1 : ∀ {K : ℝ}, 0 ≤ K → K ≤ K_abs → (Ps / P₀) ^ K * Real.exp (-(c * as * t)) ≤ 1 := fun {K} _ hK => by
    have hpos : 0 < (Ps / P₀) ^ K * Real.exp (-(c * as * t)) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hPs0 hP₀0) _) (Real.exp_pos _)
    rw [← Real.exp_zero, ← Real.log_le_iff_le_exp hpos,
      Real.log_mul (Real.rpow_pos_of_pos (div_pos hPs0 hP₀0) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (div_pos hPs0 hP₀0), Real.log_exp]
    have hlogP_t : Real.log (Ps / P₀) ≤ 2 * Ce * e₀ * t := hlogP_le.trans (by linarith only [hδ_le])
    have hrate : 2 * K_abs * Ce * e₀ ≤ c * a₀ := by
      have h2 : 2 * K_abs * Ce * ce_hi * β₀ ^ (-pExp ρ) ≤ c / 2 := by
        have := mul_le_mul_of_nonneg_left hth₀.2.2.1 (show 0 ≤ 2 * K_abs * Ce * ce_hi by positivity)
        have heq : 2 * K_abs * Ce * ce_hi * (c / (4 * K_abs * Ce * ce_hi)) = c / 2 := by
          field_simp [(show K_abs * Ce * ce_hi ≠ 0 by positivity)]; ring
        linarith only [this, heq]
      calc 2 * K_abs * Ce * e₀ ≤ 2 * K_abs * Ce * (ce_hi * a₀ * β₀ ^ (-pExp ρ)) := mul_le_mul_of_nonneg_left he₀_hi (by positivity)
        _ = (2 * K_abs * Ce * ce_hi * β₀ ^ (-pExp ρ)) * a₀ := by ring
        _ ≤ (c / 2) * a₀ := mul_le_mul_of_nonneg_right h2 ha₀0.le
        _ ≤ c * a₀ := by nlinarith only [hc_pos, ha₀0]
    have hK_log : K * Real.log (Ps / P₀) ≤ 2 * K_abs * Ce * e₀ * t := by
      have hnn : 0 ≤ Real.log (Ps / P₀) := Real.log_nonneg ((one_le_div hP₀0).mpr hP0_s)
      calc K * Real.log (Ps / P₀) ≤ K_abs * Real.log (Ps / P₀) := mul_le_mul_of_nonneg_right hK hnn
        _ ≤ K_abs * (2 * Ce * e₀ * t) := mul_le_mul_of_nonneg_left hlogP_t hKabs_pos.le
        _ = 2 * K_abs * Ce * e₀ * t := by ring
    have hrt : 2 * K_abs * Ce * e₀ * t ≤ c * a₀ * t := mul_le_mul_of_nonneg_right hrate ht0
    have hca : c * a₀ * t ≤ c * as * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha0_s hc_pos.le) ht0
    linarith only [hK_log, hrt, hca]
  have has_div_a0 : as / a₀ ≤ 2 * (Ps / P₀) := by
    by_cases h2a : as ≤ 2 * a₀
    · have h1 : as / a₀ ≤ 2 := (div_le_iff₀ ha₀0).mpr h2a
      have h2 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      linarith only [h1, h2]
    · push Not at h2a
      have hrat_e : Real.exp ((as - a₀) / 2) / (4 * √a₀) ≤ Ps / P₀ := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha₀0)) hP₀0]
        calc Real.exp ((as - a₀) / 2) * P₀
            ≤ Real.exp ((as - a₀) / 2) * (4 * √a₀ * Real.exp (a₀ / 2)) :=
              mul_le_mul_of_nonneg_left hsc₀.2.2.2.2.2.2.2.2.1 (Real.exp_pos _).le
          _ = 4 * √a₀ * (Real.exp ((as - a₀) / 2) * Real.exp (a₀ / 2)) := by ring
          _ = 4 * √a₀ * Real.exp (as / 2) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ 4 * √a₀ * Ps := mul_le_mul_of_nonneg_left hscs.2.2.2.2.2.2.2.1 (by positivity)
          _ = Ps * (4 * √a₀) := by ring
      have hexp_sq : (as / 8) ^ 2 ≤ Real.exp ((as - a₀) / 2) := by
        have h1 : as / 8 + 1 ≤ Real.exp (as / 8) := Real.add_one_le_exp (as / 8)
        have h2 : Real.exp (as / 8) ^ 2 = Real.exp (as / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : Real.exp (as / 4) ≤ Real.exp ((as - a₀) / 2) := Real.exp_le_exp.mpr (by linarith only [h2a])
        nlinarith only [h1, h2, h3, has0]
      have hsqa : √a₀ ≤ a₀ := by
        have := Real.sqrt_le_sqrt (show a₀ ≤ a₀ ^ 2 by nlinarith only [ha₀5]); rwa [Real.sqrt_sq ha₀0.le] at this
      have hfinal : as / a₀ ≤ Real.exp ((as - a₀) / 2) / (4 * √a₀) := by
        rw [div_le_div_iff₀ ha₀0 (by positivity)]
        have h1 : as * (4 * √a₀) ≤ 4 * as * a₀ := by nlinarith only [hsqa, has0]
        have h2 : 4 * as * a₀ ≤ (as / 8) ^ 2 * a₀ := by nlinarith only [h2a, ha₀5]
        nlinarith only [h1, h2, hexp_sq, ha₀0]
      linarith only [hfinal, hrat_e, div_pos hPs0 hP₀0]
  have hpoly_ratio : ∀ (p : PosPoly), p.eval as ≤ (2 : ℝ) ^ p.deg * p.eval a₀ * (Ps / P₀) ^ p.deg := fun p => by
    have hrat1 : 1 ≤ 2 * (Ps / P₀) := by have : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s; linarith only [this]
    have h1 : p.eval as ≤ p.eval (a₀ * (2 * (Ps / P₀))) :=
      p.eval_mono has0.le (by have := (div_le_iff₀ ha₀0).mp has_div_a0; linarith only [this])
    have h2 : p.eval (a₀ * (2 * (Ps / P₀))) ≤ (2 * (Ps / P₀)) ^ p.deg * p.eval a₀ := by
      unfold PosPoly.eval; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_pow]
      have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hterm : 0 ≤ p.coeff k * a₀ ^ k := mul_nonneg (p.nonneg k) (pow_nonneg ha₀0.le k)
      calc p.coeff k * (a₀ ^ k * (2 * (Ps / P₀)) ^ k) = (2 * (Ps / P₀)) ^ k * (p.coeff k * a₀ ^ k) := by ring
        _ ≤ (2 * (Ps / P₀)) ^ p.deg * (p.coeff k * a₀ ^ k) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hrat1 hk_le) hterm
    rw [mul_pow] at h2; linarith only [h1, h2]
  have hnear_P : as - a₀ ≤ 1 → as ≤ 2 * a₀ ∧ Ps ≤ 16 * a₀ * P₀ ∧ √Ps ≤ 4 * a₀ * √P₀ := fun hnear => by
    have has2 : as ≤ 2 * a₀ := by linarith only [hnear, ha₀5]
    have hexp_half : Real.exp ((as - a₀) / 2) ≤ 2 := by
      have h1 : Real.exp ((as - a₀) / 2) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hnear])
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9
      nlinarith only [h1, hsq, this, Real.exp_pos (1 / 2 : ℝ)]
    have hsqas : √as ≤ 2 * a₀ := by
      have := Real.sqrt_le_sqrt (show as ≤ (2 * a₀) ^ 2 by nlinarith only [has2, ha₀5])
      rwa [Real.sqrt_sq (by positivity)] at this
    have hPs16 : Ps ≤ 16 * a₀ * P₀ := by
      calc Ps ≤ 4 * √as * Real.exp (as / 2) := hscs.2.2.2.2.2.2.2.2.1
        _ = 4 * √as * (Real.exp ((as - a₀) / 2) * Real.exp (a₀ / 2)) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ 4 * (2 * a₀) * (2 * P₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqas (by norm_num))
              (mul_le_mul hexp_half hsc₀.2.2.2.2.2.2.2.1 (Real.exp_pos _).le (by norm_num)) (by positivity) (by positivity)
        _ = 16 * a₀ * P₀ := by ring
    have hsqPs : √Ps ≤ 4 * a₀ * √P₀ := by
      have h1 : Ps ≤ (4 * a₀ * √P₀) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hP₀0.le]
        have hm := mul_le_mul_of_nonneg_right (show 16 * a₀ ≤ 16 * a₀ ^ 2 by nlinarith only [ha₀5]) hP₀0.le
        linarith only [hPs16, hm]
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    exact ⟨has2, hPs16, hsqPs⟩
  have hnb_exp : as - a₀ ≤ 1 → Real.exp (Nb.eval a₀ * Ps * δ) ≤ Real.exp (c * a₀ * t) := fun hnear => by
    apply Real.exp_le_exp.mpr
    obtain ⟨_, hPs16, _⟩ := hnear_P hnear
    have hPs_β : Ps ≤ 32 * a₀ ^ 2 * β₀ := by nlinarith only [hPs16, hsc₀.2.2.2.2.2.2.1, ha₀0]
    have hβ_pow : β₀ * β₀ ^ (-pExp ρ) = β₀ ^ (-(pExp ρ - 1)) := by
      calc β₀ * β₀ ^ (-pExp ρ) = β₀ ^ (1 : ℝ) * β₀ ^ (-pExp ρ) := by rw [Real.rpow_one]
        _ = β₀ ^ (1 + -pExp ρ) := (Real.rpow_add hβ₀_pos 1 (-pExp ρ)).symm
        _ = β₀ ^ (-(pExp ρ - 1)) := by congr 1; ring
    have hNb_Ps : Nb.eval a₀ * Ps * (Ce * e₀) ≤ c * a₀ := by
      calc Nb.eval a₀ * Ps * (Ce * e₀)
          ≤ Nb.eval a₀ * (32 * a₀ ^ 2 * β₀) * (Ce * (ce_hi * a₀ * β₀ ^ (-pExp ρ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPs_β (Nb.eval_nonneg ha₀0.le))
              (mul_le_mul_of_nonneg_left he₀_hi (by linarith only [hCe1]))
              (mul_nonneg (by linarith only [hCe1]) he₀_nn) (by have := Nb.eval_nonneg ha₀0.le; positivity)
        _ = (32 * Ce * ce_hi) * (Nb.eval a₀ * a₀ ^ 2 * (β₀ * β₀ ^ (-pExp ρ))) * a₀ := by ring
        _ = (32 * Ce * ce_hi) * (Nb.eval a₀ * a₀ ^ 2 * β₀ ^ (-(pExp ρ - 1))) * a₀ := by rw [hβ_pow]
        _ ≤ (32 * Ce * ce_hi) * (c / (32 * Ce * ce_hi)) * a₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth₀.1 (by positivity)) ha₀0.le
        _ = c * a₀ := by field_simp [(show 32 * Ce * ce_hi ≠ 0 by positivity)]
    calc Nb.eval a₀ * Ps * δ ≤ Nb.eval a₀ * Ps * (Ce * e₀ * t) :=
          mul_le_mul_of_nonneg_left hδ_le (mul_nonneg (Nb.eval_nonneg ha₀0.le) hPs0.le)
      _ = (Nb.eval a₀ * Ps * (Ce * e₀)) * t := by ring
      _ ≤ (c * a₀) * t := mul_le_mul_of_nonneg_right hNb_Ps ht0
      _ = c * a₀ * t := by ring
  have hsep_base : 1 < as - a₀ →
      (Nord.eval as + NFa.eval as) * (1 + Nsep.eval as) * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t)) ≤
        e₀ * Real.exp (-(c * a₀ * t)) := fun hsep => by
    have he₀_pos : 0 < e₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hP₀0 _) he₀_ge_P2
    have ht_lo : (3 * Ce * e₀)⁻¹ ≤ t := by
      have h1 : 1 < (11 / 5 : ℝ) * (Ce * e₀ * t) := by
        have := mul_le_mul_of_nonneg_left hδ_le (by norm_num : (0 : ℝ) ≤ 11 / 5)
        linarith only [hsep, has_hi, this]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [h1]
    have hrat1 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
    have hdeg_sum : (Nord.eval as + NFa.eval as) * (1 + Nsep.eval as) * Ps ^ (Msep + 1) ≤
        (Nsep_prod.eval a₀ * P₀ ^ (Msep + 1)) * (Ps / P₀) ^ ((Nord.deg + NFa.deg + Nsep.deg + Msep + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hPs_eq : Ps ^ (Msep + 1) = P₀ ^ (Msep + 1) * (Ps / P₀) ^ (Msep + 1) := by
        rw [← mul_pow, mul_div_cancel₀ _ hP₀0.ne']
      have h1 : Nord.eval as + NFa.eval as ≤
          (2 : ℝ) ^ (Nord.deg + NFa.deg) * (Nord.eval a₀ + NFa.eval a₀) * (Ps / P₀) ^ (Nord.deg + NFa.deg) := by
        have ha1 := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.le_add_right Nord.deg NFa.deg)) (Nord.eval_nonneg ha₀0.le))
          (pow_le_pow_right₀ hrat1 (Nat.le_add_right Nord.deg NFa.deg)) (by positivity) (by have := Nord.eval_nonneg ha₀0.le; positivity)
        have ha2 := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.le_add_left NFa.deg Nord.deg)) (NFa.eval_nonneg ha₀0.le))
          (pow_le_pow_right₀ hrat1 (Nat.le_add_left NFa.deg Nord.deg)) (by positivity) (by have := NFa.eval_nonneg ha₀0.le; positivity)
        linarith only [hpoly_ratio Nord, hpoly_ratio NFa, ha1, ha2]
      have h1s : 1 + Nsep.eval as ≤ (2 : ℝ) ^ Nsep.deg * (1 + Nsep.eval a₀) * (Ps / P₀) ^ Nsep.deg := by
        have h1_le : 1 ≤ (2 : ℝ) ^ Nsep.deg * 1 * (Ps / P₀) ^ Nsep.deg := by
          have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ Nsep.deg := one_le_pow₀ (by norm_num)
          have hrg : 1 ≤ (Ps / P₀) ^ Nsep.deg := one_le_pow₀ hrat1
          nlinarith only [h2g, hrg]
        linarith only [hpoly_ratio Nsep, h1_le]
      have hN1s := Nord.eval_nonneg has0.le; have hN2s := NFa.eval_nonneg has0.le; have hN3s := Nsep.eval_nonneg has0.le
      have hN10 := Nord.eval_nonneg ha₀0.le; have hN20 := NFa.eval_nonneg ha₀0.le; have hN30 := Nsep.eval_nonneg ha₀0.le
      rw [hPs_eq]
      calc (Nord.eval as + NFa.eval as) * (1 + Nsep.eval as) * (P₀ ^ (Msep + 1) * (Ps / P₀) ^ (Msep + 1))
          ≤ ((2 : ℝ) ^ (Nord.deg + NFa.deg) * (Nord.eval a₀ + NFa.eval a₀) * (Ps / P₀) ^ (Nord.deg + NFa.deg)) *
              ((2 : ℝ) ^ Nsep.deg * (1 + Nsep.eval a₀) * (Ps / P₀) ^ Nsep.deg) *
              (P₀ ^ (Msep + 1) * (Ps / P₀) ^ (Msep + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h1s (by positivity) (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ (Nord.deg + NFa.deg) * (Nord.eval a₀ + NFa.eval a₀) * ((2 : ℝ) ^ Nsep.deg * (1 + Nsep.eval a₀))) *
              P₀ ^ (Msep + 1) * ((Ps / P₀) ^ (Nord.deg + NFa.deg) * (Ps / P₀) ^ Nsep.deg * (Ps / P₀) ^ (Msep + 1)) := by ring
        _ ≤ Nsep_prod.eval a₀ * P₀ ^ (Msep + 1) *
              ((Ps / P₀) ^ (Nord.deg + NFa.deg) * (Ps / P₀) ^ Nsep.deg * (Ps / P₀) ^ (Msep + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNsep_dom ha₀0) (pow_nonneg hP₀0.le _)) (by positivity)
        _ = (Nsep_prod.eval a₀ * P₀ ^ (Msep + 1)) * (Ps / P₀) ^ (Nord.deg + NFa.deg + Nsep.deg + Msep + 1) := by
            rw [pow_add, pow_add, pow_add, pow_add]; ring
    have hP0_kill : Nsep_prod.eval a₀ * P₀ ^ (Msep + 1) * Real.exp (-(c * a₀ * t)) ≤ P₀ ^ (-2 : ℝ) := by
      have hpos : 0 < Nsep_prod.eval a₀ * P₀ ^ (Msep + 3) * Real.exp (-(c * a₀ * t)) :=
        mul_pos (mul_pos (Nsep_prod.eval_pos ha₀0.le) (pow_pos hP₀0 _)) (Real.exp_pos _)
      have hle1 : Nsep_prod.eval a₀ * P₀ ^ (Msep + 3) * Real.exp (-(c * a₀ * t)) ≤ 1 := by
        rw [← Real.exp_zero, ← Real.log_le_iff_le_exp hpos,
          Real.log_mul (mul_pos (Nsep_prod.eval_pos ha₀0.le) (pow_pos hP₀0 _)).ne' (Real.exp_pos _).ne',
          Real.log_mul (Nsep_prod.eval_pos ha₀0.le).ne' (pow_pos hP₀0 _).ne', Real.log_pow, Real.log_exp]
        have hNp_le_β : Nsep_prod.eval a₀ ≤ β₀ := by
          have hsm := hth₀.2.2.2.1; rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm
          exact (div_le_one hβ₀_pos).mp hsm
        have hlogNp : Real.log (Nsep_prod.eval a₀) ≤ a₀ :=
          (Real.log_le_log (Nsep_prod.eval_pos ha₀0.le) hNp_le_β).trans hsc₀.2.1
        have hct_lo : (K_abs + 10) * a₀ ≤ c * a₀ * t := by
          have hβp : (K_abs + 10) * a₀ ≤ c / (3 * Ce * ce_hi) * β₀ ^ pExp ρ := by
            have h2 := hth₀.2.2.2.2.1
            rw [Real.rpow_neg hβ₀_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hβ₀_pos _)] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K_abs + 10 by positivity)
            have heq : (K_abs + 10) * (c / (3 * Ce * ce_hi * (K_abs + 10)) * β₀ ^ pExp ρ) =
                c / (3 * Ce * ce_hi) * β₀ ^ pExp ρ := by field_simp [(show K_abs + 10 ≠ 0 by positivity)]
            linarith only [h3, heq]
          have ht_β : β₀ ^ pExp ρ / (3 * Ce * ce_hi * a₀) ≤ t := by
            have h1 : 3 * Ce * e₀ ≤ 3 * Ce * ce_hi * a₀ * β₀ ^ (-pExp ρ) := by
              have := mul_le_mul_of_nonneg_left he₀_hi (show 0 ≤ 3 * Ce by positivity); linarith only [this]
            have h2 := inv_anti₀ (mul_pos (by positivity) he₀_pos) h1
            have h3 : (3 * Ce * ce_hi * a₀ * β₀ ^ (-pExp ρ))⁻¹ = β₀ ^ pExp ρ / (3 * Ce * ce_hi * a₀) := by
              rw [Real.rpow_neg hβ₀_pos.le]; field_simp [(Real.rpow_pos_of_pos hβ₀_pos _).ne', (show 3 * Ce * ce_hi * a₀ ≠ 0 by positivity)]
            exact (h3 ▸ h2).trans ht_lo
          have h4 := mul_le_mul_of_nonneg_left ht_β (show 0 ≤ c * a₀ by positivity)
          have h5 : c * a₀ * (β₀ ^ pExp ρ / (3 * Ce * ce_hi * a₀)) = c / (3 * Ce * ce_hi) * β₀ ^ pExp ρ := by
            field_simp [ha₀0.ne', (show 3 * Ce * ce_hi ≠ 0 by positivity)]
          linarith only [hβp, h4, h5]
        have hMlog := mul_le_mul_of_nonneg_left hsc₀.2.2.2.2.2.2.2.2.2.1 (Nat.cast_nonneg (Msep + 3))
        nlinarith only [hlogNp, hMlog, hK_Msep, hct_lo, ha₀0]
      rw [Real.rpow_neg hP₀0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← one_div, le_div_iff₀ (pow_pos hP₀0 2)]
      calc Nsep_prod.eval a₀ * P₀ ^ (Msep + 1) * Real.exp (-(c * a₀ * t)) * P₀ ^ 2
          = Nsep_prod.eval a₀ * P₀ ^ (Msep + 3) * Real.exp (-(c * a₀ * t)) := by rw [pow_add]; ring
        _ ≤ 1 := hle1
    have hratio := habs_ratio1 (Nat.cast_nonneg _) hK_sep
    have hexp_split : Real.exp (-(3 * c * as * t)) =
        Real.exp (-(c * as * t)) * Real.exp (-(c * as * t)) * Real.exp (-(c * as * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Nord.eval as + NFa.eval as) * (1 + Nsep.eval as) * Ps ^ (Msep + 1) * Real.exp (-(3 * c * as * t))
        ≤ (Nsep_prod.eval a₀ * P₀ ^ (Msep + 1)) * (Ps / P₀) ^ ((Nord.deg + NFa.deg + Nsep.deg + Msep + 1 : ℕ) : ℝ) *
            (Real.exp (-(c * as * t)) * Real.exp (-(c * as * t)) * Real.exp (-(c * as * t))) := by
          rw [← hexp_split]; exact mul_le_mul_of_nonneg_right hdeg_sum (Real.exp_pos _).le
      _ = ((Ps / P₀) ^ ((Nord.deg + NFa.deg + Nsep.deg + Msep + 1 : ℕ) : ℝ) * Real.exp (-(c * as * t))) *
            (Nsep_prod.eval a₀ * P₀ ^ (Msep + 1) * Real.exp (-(c * as * t))) * Real.exp (-(c * as * t)) := by ring
      _ ≤ 1 * (Nsep_prod.eval a₀ * P₀ ^ (Msep + 1) * Real.exp (-(c * a₀ * t))) * Real.exp (-(c * a₀ * t)) := by
          have hNp0 := Nsep_prod.eval_nonneg ha₀0.le
          exact mul_le_mul (mul_le_mul hratio (mul_le_mul_of_nonneg_left hexp_s_le_0 (mul_nonneg hNp0 (pow_nonneg hP₀0.le (Msep + 1))))
            (by positivity) zero_le_one) hexp_s_le_0 (Real.exp_pos _).le (by positivity)
      _ ≤ P₀ ^ (-2 : ℝ) * Real.exp (-(c * a₀ * t)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hP0_kill (Real.exp_pos _).le
      _ ≤ e₀ * Real.exp (-(c * a₀ * t)) := mul_le_mul_of_nonneg_right he₀_ge_P2 (Real.exp_pos _).le
  have hsep_trick : ∀ (r : SemigroupReal.augDom Ds.ha) (lamStar A₀ : ℝ),
      1 < as - a₀ → 0 < lamStar → 0 ≤ A₀ →
      (let ρX := (r : AugSpace as).1 + (r : AugSpace as).2 • refColAt ν βs as
       let hρDom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
         Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)
       ‖(lamStar : ℂ) • ρX - Ss.artOp ⟨ρX, hρDom⟩‖ +
         ‖(lamStar : ℂ) * (r : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (r : AugSpace as).1‖ ≤
         Nsep.eval as * A₀ * Ps ^ Msep) →
      Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (r : AugSpace as))) ≤ A₀ * e₀ * Real.exp (-(c * a₀ * t)) ∧
      ‖(Ss.augSemigroup t (Ss.projStable (r : AugSpace as))).1‖ ≤ A₀ * e₀ * Real.exp (-(c * a₀ * t)) := by
    intro r lamStar A₀ hsep hlam hA₀ hbd
    set ρX := (r : AugSpace as).1 + (r : AugSpace as).2 • refColAt ν βs as
    have hρDom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
      Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)
    set g := (lamStar : ℂ) • ρX - Ss.artOp ⟨ρX, hρDom⟩
    set j := (lamStar : ℂ) * (r : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (r : AugSpace as).1
    obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 r lamStar t hlam ht0
    obtain ⟨hord_Yint, hord_Xint, hord_Yle, hord_Xle⟩ := hord_s.2.2.1 g
    obtain ⟨hY_int, hY_d⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hord_Yint
    obtain ⟨hX_int, hX_d⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hord_Xint
    obtain ⟨hY, hX⟩ := uc8_trick_split_bound Ss hPs0 hPs1 hci_s hlam ht0 h3c_pos Ss.hFa_dom hpair_ev
      hT_int hT_eq hY_int hX_int (hY_d.trans hord_Yle) (hX_d.trans hord_Xle)
    have hsqPs_le : √Ps ≤ Ps := by
      have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
    exact ⟨sep_combine_alg has0 hPs1 hlam ht0 hA₀ (norm_nonneg j) (norm_nonneg g) (augYNorm_nonneg Ss C.M _)
        (Nord.eval_nonneg has0.le) (NFa.eval_nonneg has0.le) (Nsep.eval_nonneg has0.le) h3c_as_le_Ps
        hY (by linarith only [hbd, norm_nonneg g]) (by linarith only [hbd, norm_nonneg j]) hFa_s.1 (hsep_base hsep),
      sep_combine_alg has0 hPs1 hlam ht0 hA₀ (norm_nonneg j) (norm_nonneg g) (norm_nonneg _)
        (Nord.eval_nonneg has0.le) (NFa.eval_nonneg has0.le) (Nsep.eval_nonneg has0.le) h3c_as_le_Ps
        hX (by linarith only [hbd, norm_nonneg g]) (by linarith only [hbd, norm_nonneg j])
        (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsqPs_le (NFa.eval_nonneg has0.le))) (hsep_base hsep)⟩
  -- Shared `(F) = (Fs - F0, 0)` bound
  let F0 : H2Space as := (R10.toLpOU as (fun x => (refFaU ν β₀ x : ℂ)), R10.toLpOU as (fun x => (refFaV ν β₀ x : ℂ)))
  let Fs : H2Space as := refColAt ν βs as
  have hFdiff_dom : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := Submodule.sub_mem _ Ss.hFa_dom hF0_dom
  have hFdiff_aug : ((Fs - F0, (0 : ℂ)) : AugSpace as) ∈ SemigroupReal.augDom Ds.ha :=
    Submodule.mem_prod.mpr ⟨hFdiff_dom, trivial⟩
  have hdom_Fdiff : R10.pairFormDomain Ds.ha (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1 := by
    rcases eq_or_lt_of_le ht0 with h0 | ht_pos
    · rw [← h0, FiveModeData.augSemigroup, Sectorial.semigroup_zero, one_apply_eq_self]
      exact pairFormDomain_of_ouDomain (Submodule.mem_prod.mp (projStable_mem_augDom Ss hFdiff_aug)).1
    · exact augSemigroup_mem_pairFormDomain Ss ht_pos _
  have hFdiff_bd :
      Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))) ≤
        (N_core.eval a₀ / (4 * (1 + Nfc.eval a₀))) * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
      ‖(Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1‖ ≤
        (N_core.eval a₀ / (4 * (1 + Nfc.eval a₀))) * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
    let rF : SemigroupReal.augDom Ds.ha := ⟨(Fs - F0, 0), Submodule.mem_prod.mpr ⟨hFdiff_dom, trivial⟩⟩
    by_cases hnear : as - a₀ ≤ 1
    · obtain ⟨has2, _, _⟩ := hnear_P hnear
      obtain ⟨hdomF, gP, gPu, gPv, hB, θ, hg_eq, hm1, hm2, hfin, hae1, hae2, hprep_bd, hB_bd, hθ_bd, hj_bd⟩ := (htr_s.2.1 hnear).1
      obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 rF as t has0 ht0
      obtain ⟨hNord_le, hNFa_le⟩ := hsc2_eval ha₀0 has0.le has2
      obtain ⟨hpY, hpX, hpYl, hpXl⟩ := hord_s.1 gP gPu gPv hm1 hm2 hfin hae1 hae2
      obtain ⟨hbY, hbX, hbYl, hbXl⟩ := hord_s.2.1 hB
      obtain ⟨hpY', hpYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hpY
      obtain ⟨hpX', hpXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hpX
      obtain ⟨hbY', hbYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hbY
      obtain ⟨hbX', hbXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hbX
      have hg_eq' : (as : ℂ) • ((Fs - F0) + (0 : ℂ) • Fs) -
          Ss.artOp ⟨(Fs - F0) + (0 : ℂ) • Fs, Submodule.add_mem _ hFdiff_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ =
          gP + R10.burnSource ν Ds.prof hB +
            ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
        have h0 : (⟨(Fs - F0) + (0 : ℂ) • Fs, Submodule.add_mem _ hFdiff_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
            (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨Fs - F0, hdomF⟩ := by ext1; simp
        rw [h0]; simpa only [zero_smul, add_zero] using hg_eq
      obtain ⟨hY_int, hX_int, hY_mom, hX_mom⟩ := splitKernel_decomp_moment Ss (P := Ps) hPs1 hci_s hg_eq'
        hpY' hpX' ((hpYd.trans hpYl).trans (mul_le_mul_of_nonneg_left hprep_bd (div_nonneg (Nord.eval_nonneg has0.le) hPs0.le)))
        ((hpXd.trans hpXl).trans (mul_le_mul_of_nonneg_left hprep_bd (div_nonneg (Nord.eval_nonneg has0.le) hsqPs0.le)))
        hbY' hbX' ((hbYd.trans hbYl).trans (mul_le_mul_of_nonneg_left hB_bd (Nord.eval_nonneg has0.le)))
        ((hbXd.trans hbXl).trans (mul_le_mul_of_nonneg_left hB_bd (Nord.eval_nonneg has0.le)))
        (fun i hi => by
          obtain ⟨cY, cX, cYl, cXl⟩ := hord_s.2.2.2 i hi
          obtain ⟨cY', cYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) cY
          obtain ⟨cX', cXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) cX
          exact ⟨hθ_bd i hi, cY', cX', cYd.trans cYl, cXd.trans cXl⟩)
      obtain ⟨hY, hX⟩ := uc8_trick_split_bound Ss hPs0 hPs1 hci_s has0 ht0 h3c_pos Ss.hFa_dom hpair_ev
        hT_int hT_eq hY_int hX_int hY_mom hX_mom
      have hj_simp : ‖(as : ℂ) * (0 : ℂ) - (Ps : ℂ) * Ss.ellCLM (Fs - F0)‖ ≤ Ntr.eval a₀ * δ * P₀ ^ 2 := by
        simpa only [mul_zero, zero_sub] using hj_bd
      exact near_F_alg ha₀1 has0 ha0_s hP₀1 hP0_s has_le_Ps hδ0 he₀_nn ht0 hc_pos hCe1
        (Ntr.eval_nonneg ha₀0.le) hNord_le (Nord.eval_nonneg has0.le) hNFa_le (NFa.eval_nonneg has0.le)
        hNp₀.2.1 (augYNorm_nonneg Ss C.M _) (norm_nonneg _) hj_simp hFa_s.1 hFa_s.2.1
        hδ_le (hnb_exp hnear) ht_expP hNp₀.2.2.2.2.2.2.2.2.2.1 hNp₀.2.2.2.2.2.2.2.2.2.2.1 hY hX
    · push Not at hnear
      obtain ⟨hdomF, hsepF⟩ := (htr_s.2.2 hnear).1
      have hsepF' : ‖(as : ℂ) • ((Fs - F0) + (0 : ℂ) • Fs) -
          Ss.artOp ⟨(Fs - F0) + (0 : ℂ) • Fs, Submodule.add_mem _ hFdiff_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩‖ +
          ‖(as : ℂ) * (0 : ℂ) - (Ps : ℂ) * Ss.ellCLM (Fs - F0)‖ ≤ Nsep.eval as * 1 * Ps ^ Msep := by
        have h0 : (⟨(Fs - F0) + (0 : ℂ) • Fs, Submodule.add_mem _ hFdiff_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
            (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨Fs - F0, hdomF⟩ := by ext1; simp
        rw [h0]; simpa only [zero_smul, add_zero, mul_zero, zero_sub, mul_one] using hsepF
      obtain ⟨hY, hX⟩ := hsep_trick rF as 1 hnear has0 zero_le_one hsepF'
      have hge1 := hNp₀.2.2.2.2.2.1
      have hP₀2 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
      exact ⟨hY.trans (by nlinarith only [one_le_mul_of_one_le_of_one_le hge1 hP₀1, show 0 ≤ e₀ * Real.exp (-(c * a₀ * t)) by positivity]),
        hX.trans (by nlinarith only [one_le_mul_of_one_le_of_one_le hge1 hP₀2, show 0 ≤ e₀ * Real.exp (-(c * a₀ * t)) by positivity])⟩
  -- Assemble all four conclusions
  refine ⟨fun j hj => ?_, ?_, ?_, fun ρu ρv hNeg => ?_⟩
  · -- (1) `(uc8:initframe)`
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    have hlamj_pos : 0 < S₀.eig j := S₀.heig_pos j hj_unst
    obtain ⟨hmU, hmV, hphi_dom⟩ := hMem_phi j hj_unst
    set phi0 : H2Space as := (R10.toLpOU as (fun x => (S₀.phiU j x : ℂ)), R10.toLpOU as (fun x => (S₀.phiV j x : ℂ)))
    set kj := S₀.kMode j
    set w0 : H2Space as := phi0 - (kj : ℂ) • F0
    have hw0_eq : (R10.toLpOU as (fun x => ((S₀.phiU j x - kj * refFaU ν β₀ x : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((S₀.phiV j x - kj * refFaV ν β₀ x : ℝ) : ℂ))) = w0 := by
      ext1
      · exact toLpOU_sub_mul hmU hMem_FaU
      · exact toLpOU_sub_mul hmV hMem_FaV
    have hw0_dom : w0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
      Submodule.sub_mem _ hphi_dom (Submodule.smul_mem _ _ hF0_dom)
    let rj : SemigroupReal.augDom Ds.ha := ⟨(w0, (kj : ℂ)), Submodule.mem_prod.mpr ⟨hw0_dom, trivial⟩⟩
    have hϖ_ge1 : 1 ≤ frameVarpi ν β₀ (S₀.eig j) Np := by
      unfold frameVarpi
      have hH1_0 := (hProf s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩).1
      have hNp_pos := Np.eval_pos ha₀0.le
      have hNp_ge1 : 1 ≤ Np.eval a₀ := by
        have := (inv_le_iff_one_le_mul₀ hNp_pos).mp (hH1_0.1.trans hH1_0.2.1); nlinarith only [this, hNp_pos]
      exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hNp_ge1 hP₀1)
        (mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _) (div_nonneg two_pos.le (Real.log_nonneg hP₀1))))
    dsimp only
    rw [hw0_eq]
    by_cases hnear : as - a₀ ≤ 1
    · obtain ⟨has2, _, _⟩ := hnear_P hnear
      obtain ⟨hdomj, gP, gPu, gPv, hB, θ, hg_eq, hm1, hm2, hfin, hae1, hae2, hprep_bd, hB_bd, hθ_bd, hj_bd⟩ := (htr_s.2.1 hnear).2.1 j hj
      obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 rj (S₀.eig j) t hlamj_pos ht0
      obtain ⟨hNord_le, hNFa_le⟩ := hsc2_eval ha₀0 has0.le has2
      obtain ⟨hpY, hpX, hpYl, hpXl⟩ := hord_s.1 gP gPu gPv hm1 hm2 hfin hae1 hae2
      obtain ⟨hbY, hbX, hbYl, hbXl⟩ := hord_s.2.1 hB
      obtain ⟨hpY', hpYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hpY
      obtain ⟨hpX', hpXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hpX
      obtain ⟨hbY', hbYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hbY
      obtain ⟨hbX', hbXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hbX
      have hg_eq' : (S₀.eig j : ℂ) • (w0 + (kj : ℂ) • Fs) -
          Ss.artOp ⟨w0 + (kj : ℂ) • Fs, Submodule.add_mem _ hw0_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ =
          gP + R10.burnSource ν Ds.prof hB +
            ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
        have h0 : (⟨w0 + (kj : ℂ) • Fs, Submodule.add_mem _ hw0_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
            (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨w0 + (kj : ℂ) • Fs, hdomj⟩ := rfl
        rw [h0]; exact hg_eq
      obtain ⟨hY_int, hX_int, hY_mom, hX_mom⟩ := splitKernel_decomp_moment Ss (P := Ps) hPs1 hci_s hg_eq'
        hpY' hpX' ((hpYd.trans hpYl).trans (mul_le_mul_of_nonneg_left hprep_bd (div_nonneg (Nord.eval_nonneg has0.le) hPs0.le)))
        ((hpXd.trans hpXl).trans (mul_le_mul_of_nonneg_left hprep_bd (div_nonneg (Nord.eval_nonneg has0.le) hsqPs0.le)))
        hbY' hbX' ((hbYd.trans hbYl).trans (mul_le_mul_of_nonneg_left hB_bd (Nord.eval_nonneg has0.le)))
        ((hbXd.trans hbXl).trans (mul_le_mul_of_nonneg_left hB_bd (Nord.eval_nonneg has0.le)))
        (fun i hi => by
          obtain ⟨cY, cX, cYl, cXl⟩ := hord_s.2.2.2 i hi
          obtain ⟨cY', cYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) cY
          obtain ⟨cX', cXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) cX
          exact ⟨hθ_bd i hi, cY', cX', cYd.trans cYl, cXd.trans cXl⟩)
      obtain ⟨hY, hX⟩ := uc8_trick_split_bound Ss hPs0 hPs1 hci_s hlamj_pos ht0 h3c_pos Ss.hFa_dom hpair_ev
        hT_int hT_eq hY_int hX_int hY_mom hX_mom
      exact near_frame_alg ha₀1 has0 ha0_s hP₀1 hP0_s has_le_Ps hδ0 he₀_nn ht0 hc_pos hCe1
        hlamj_pos hϖ_ge1 (abs_nonneg _) (Ntr.eval_nonneg ha₀0.le) hNord_le (Nord.eval_nonneg has0.le)
        hNFa_le (NFa.eval_nonneg has0.le) hNp₀.2.1 hNp₀.2.2.1 (augYNorm_nonneg Ss C.M _) (norm_nonneg _)
        hj_bd hFa_s.1 hFa_s.2.1 hδ_le (hnb_exp hnear) ht_expP
        hNp₀.2.2.2.2.2.2.2.2.2.2.2.1 hNp₀.2.2.2.2.2.2.2.2.2.2.2.2.1 hY hX
    · push Not at hnear
      obtain ⟨_, hsepj⟩ := (htr_s.2.2 hnear).2.1 j hj
      obtain ⟨hY, hX⟩ := hsep_trick rj (S₀.eig j) |S₀.pinCoeff j| hnear hlamj_pos (abs_nonneg _) hsepj
      have h1Y := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNp₀.2.2.2.2.1 hϖ_ge1) hP₀1
      have h1X := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNp₀.2.2.2.2.1 hϖ_ge1) (one_le_pow₀ hP₀1 (n := 2))
      exact ⟨hY.trans (by nlinarith only [h1Y, show 0 ≤ |S₀.pinCoeff j| * e₀ * Real.exp (-(c * a₀ * t)) by positivity]),
        hX.trans (by nlinarith only [h1X, show 0 ≤ |S₀.pinCoeff j| * e₀ * Real.exp (-(c * a₀ * t)) by positivity])⟩
  · -- (2) `(uc8:initfast)`: split `Φf = r₁ + k_f • (Fs - F0, 0)`
    obtain ⟨hmU, hmV, hphi_dom⟩ := hMem_phi .fast (by simp [unstableModes])
    have hlamf_pos : 0 < S₀.eig .fast := S₀.heig_pos .fast (by simp [unstableModes])
    set phif : H2Space as := (R10.toLpOU as (fun x => (S₀.phiU .fast x : ℂ)), R10.toLpOU as (fun x => (S₀.phiV .fast x : ℂ)))
    set kf := S₀.kMode .fast
    have hw_eq : (R10.toLpOU as (fun x => ((S₀.phiU .fast x - kf * refFaU ν β₀ x : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((S₀.phiV .fast x - kf * refFaV ν β₀ x : ℝ) : ℂ))) = phif - (kf : ℂ) • F0 := by
      ext1
      · exact toLpOU_sub_mul hmU hMem_FaU
      · exact toLpOU_sub_mul hmV hMem_FaV
    have hr1_dom : phif - (kf : ℂ) • Fs ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
      Submodule.sub_mem _ hphi_dom (Submodule.smul_mem _ _ Ss.hFa_dom)
    let r1 : SemigroupReal.augDom Ds.ha := ⟨(phif - (kf : ℂ) • Fs, (kf : ℂ)), Submodule.mem_prod.mpr ⟨hr1_dom, trivial⟩⟩
    have hsplit_Φf : ((phif - (kf : ℂ) • F0, (kf : ℂ)) : AugSpace as) =
        (r1 : AugSpace as) + (kf : ℂ) • (Fs - F0, (0 : ℂ)) := by
      ext1
      · simp only [r1, Prod.fst_add, Prod.smul_fst, smul_sub]; abel
      · simp [r1]
    have hdom_out1 : R10.pairFormDomain Ds.ha (Ss.augSemigroup t (Ss.projStable (r1 : AugSpace as))).1 := by
      rcases eq_or_lt_of_le ht0 with h0 | ht_pos
      · rw [← h0, FiveModeData.augSemigroup, Sectorial.semigroup_zero, one_apply_eq_self]
        exact pairFormDomain_of_ouDomain (Submodule.mem_prod.mp (projStable_mem_augDom Ss r1.2)).1
      · exact augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_out2 : R10.pairFormDomain Ds.ha (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1 := hdom_Fdiff
    have hr1_bd :
        Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (r1 : AugSpace as))) ≤
          (N_core.eval a₀ / 2) * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
        ‖(Ss.augSemigroup t (Ss.projStable (r1 : AugSpace as))).1‖ ≤
          (N_core.eval a₀ / 2) * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
      by_cases hnear : as - a₀ ≤ 1
      · obtain ⟨has2, _, _⟩ := hnear_P hnear
        obtain ⟨hdomf, gP, gPu, gPv, hB, θ, hg_eq, hm1, hm2, hfin, hae1, hae2, hprep_bd, hB_bd, hθ_bd, hj_bd⟩ := (htr_s.2.1 hnear).2.2
        obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 r1 (S₀.eig .fast) t hlamf_pos ht0
        obtain ⟨hNord_le, hNFa_le⟩ := hsc2_eval ha₀0 has0.le has2
        obtain ⟨hpY, hpX, hpYl, hpXl⟩ := hord_s.1 gP gPu gPv hm1 hm2 hfin hae1 hae2
        obtain ⟨hbY, hbX, hbYl, hbXl⟩ := hord_s.2.1 hB
        obtain ⟨hpY', hpYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hpY
        obtain ⟨hpX', hpXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hpX
        obtain ⟨hbY', hbYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) hbY
        obtain ⟨hbX', hbXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) hbX
        have hg_eq' : (S₀.eig .fast : ℂ) • ((phif - (kf : ℂ) • Fs) + (kf : ℂ) • Fs) -
            Ss.artOp ⟨(phif - (kf : ℂ) • Fs) + (kf : ℂ) • Fs,
              Submodule.add_mem _ hr1_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ =
            gP + R10.burnSource ν Ds.prof hB +
              ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
          have h0 : (⟨(phif - (kf : ℂ) • Fs) + (kf : ℂ) • Fs,
              Submodule.add_mem _ hr1_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
              (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨phif, hdomf⟩ := by ext1; simp
          rw [h0, sub_add_cancel]; exact hg_eq
        obtain ⟨hY_int, hX_int, hY_mom, hX_mom⟩ := splitKernel_decomp_moment Ss (P := Ps) hPs1 hci_s hg_eq'
          hpY' hpX' ((hpYd.trans hpYl).trans (mul_le_mul_of_nonneg_left hprep_bd (div_nonneg (Nord.eval_nonneg has0.le) hPs0.le)))
          ((hpXd.trans hpXl).trans (mul_le_mul_of_nonneg_left hprep_bd (div_nonneg (Nord.eval_nonneg has0.le) hsqPs0.le)))
          hbY' hbX' ((hbYd.trans hbYl).trans (mul_le_mul_of_nonneg_left hB_bd (Nord.eval_nonneg has0.le)))
          ((hbXd.trans hbXl).trans (mul_le_mul_of_nonneg_left hB_bd (Nord.eval_nonneg has0.le)))
          (fun i hi => by
            obtain ⟨cY, cX, cYl, cXl⟩ := hord_s.2.2.2 i hi
            obtain ⟨cY', cYd⟩ := hdown h3c_le_σ (fun τ _ => augYNorm_nonneg Ss C.M _) cY
            obtain ⟨cX', cXd⟩ := hdown h3c_le_σ (fun τ _ => norm_nonneg _) cX
            exact ⟨hθ_bd i hi, cY', cX', cYd.trans cYl, cXd.trans cXl⟩)
        obtain ⟨hY, hX⟩ := uc8_trick_split_bound Ss hPs0 hPs1 hci_s hlamf_pos ht0 h3c_pos Ss.hFa_dom hpair_ev
          hT_int hT_eq hY_int hX_int hY_mom hX_mom
        exact near_fast_alg ha₀1 has0 ha0_s hP₀1 hP0_s has_le_Ps hδ0 he₀_nn ht0 hc_pos hCe1 hΩ₁ hlamf_lo
          (Ntr.eval_nonneg ha₀0.le) hNord_le (Nord.eval_nonneg has0.le) hNFa_le (NFa.eval_nonneg has0.le)
          (augYNorm_nonneg Ss C.M _) (norm_nonneg _) hj_bd hFa_s.1 hFa_s.2.1 hδ_le (hnb_exp hnear) ht_expP
          hNp₀.2.2.2.2.2.2.2.2.2.2.2.2.2 hY hX
      · push Not at hnear
        obtain ⟨hdomf, hsepf⟩ := (htr_s.2.2 hnear).2.2
        have hsepf' : ‖(S₀.eig .fast : ℂ) • ((phif - (kf : ℂ) • Fs) + (kf : ℂ) • Fs) -
            Ss.artOp ⟨(phif - (kf : ℂ) • Fs) + (kf : ℂ) • Fs, Submodule.add_mem _ hr1_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩‖ +
            ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
            Nsep.eval as * 1 * Ps ^ Msep := by
          have h0 : (⟨(phif - (kf : ℂ) • Fs) + (kf : ℂ) • Fs, Submodule.add_mem _ hr1_dom (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
              (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨phif, hdomf⟩ := by ext1; simp
          rw [h0, sub_add_cancel]; simpa only [mul_one] using hsepf
        obtain ⟨hY, hX⟩ := hsep_trick r1 (S₀.eig .fast) 1 hnear hlamf_pos zero_le_one hsepf'
        have hge2 := hNp₀.2.2.2.2.2.2.1
        exact ⟨hY.trans (by nlinarith only [one_le_mul_of_one_le_of_one_le hge2 hP₀1, show 0 ≤ e₀ * Real.exp (-(c * a₀ * t)) by positivity]),
          hX.trans (by nlinarith only [one_le_mul_of_one_le_of_one_le hge2 (one_le_pow₀ hP₀1 (n := 2)), show 0 ≤ e₀ * Real.exp (-(c * a₀ * t)) by positivity])⟩
    dsimp only
    rw [hw_eq, hsplit_Φf, map_add, map_add, map_smul, map_smul]
    have hkf_mul : |kf| * (N_core.eval a₀ / (4 * (1 + Nfc.eval a₀))) ≤ N_core.eval a₀ / 4 := by
      have hkf1 : |kf| ≤ Nfc.eval a₀ := hkf_bd.trans (div_le_self (Nfc.eval_nonneg ha₀0.le) hP₀1)
      have hden : 0 < 1 + Nfc.eval a₀ := by linarith only [Nfc.eval_nonneg ha₀0.le]
      have hrat : |kf| / (1 + Nfc.eval a₀) ≤ 1 := (div_le_one hden).mpr (by linarith only [hkf1])
      calc |kf| * (N_core.eval a₀ / (4 * (1 + Nfc.eval a₀)))
          = (|kf| / (1 + Nfc.eval a₀)) * (N_core.eval a₀ / 4) := by field_simp [hden.ne']
        _ ≤ 1 * (N_core.eval a₀ / 4) := mul_le_mul_of_nonneg_right hrat (by linarith only [N_core.eval_nonneg ha₀0.le])
        _ = N_core.eval a₀ / 4 := one_mul _
    have hNcore_le_N := hNp₀.2.2.2.1
    constructor
    · have hdom_sm : R10.pairFormDomain Ds.ha ((kf : ℂ) • Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1 := by
        rw [Prod.smul_fst]; exact hdom_out2.smul (kf : ℂ)
      have htri := augYNorm_add_le Ss (M := C.M) hdom_out1 hdom_sm
      have hsm := augYNorm_smul_le Ss (M := C.M) (kf : ℂ) hdom_out2
      rw [Complex.norm_real, Real.norm_eq_abs] at hsm
      have hm2 : |kf| * Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))) ≤
          (N_core.eval a₀ / 4) * e₀ * P₀ * Real.exp (-(c * a₀ * t)) :=
        (mul_le_mul_of_nonneg_left hFdiff_bd.1 (abs_nonneg kf)).trans
          (by have := mul_le_mul_of_nonneg_right hkf_mul (show 0 ≤ e₀ * P₀ * Real.exp (-(c * a₀ * t)) by positivity); linarith only [this])
      change _ ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t))
      have hNc0 := N_core.eval_nonneg ha₀0.le
      nlinarith only [htri, hsm, hr1_bd.1, hm2, hNcore_le_N, hNc0, show 0 ≤ e₀ * P₀ * Real.exp (-(c * a₀ * t)) by positivity]
    · rw [Prod.fst_add, Prod.smul_fst]
      have htri := norm_add_le (Ss.augSemigroup t (Ss.projStable (r1 : AugSpace as))).1
        ((kf : ℂ) • (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
      have hm2 : |kf| * ‖(Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1‖ ≤
          (N_core.eval a₀ / 4) * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) :=
        (mul_le_mul_of_nonneg_left hFdiff_bd.2 (abs_nonneg kf)).trans
          (by have := mul_le_mul_of_nonneg_right hkf_mul (show 0 ≤ e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) by positivity); linarith only [this])
      change _ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))
      have hNc0 := N_core.eval_nonneg ha₀0.le
      nlinarith only [htri, hr1_bd.2, hm2, hNcore_le_N, hNc0, show 0 ≤ e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) by positivity]
  · -- (3) `(uc8:initfilter)`: split `(-F0, 1) = (-Fs, 1) + (Fs - F0, 0)`
    have hneg_eq : (R10.toLpOU as (fun x => ((-(refFaU ν β₀ x) : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((-(refFaV ν β₀ x) : ℝ) : ℂ))) = -F0 := by
      ext1
      · have h := toLpOU_smul (-1) hMem_FaU
        simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
        exact h
      · have h := toLpOU_smul (-1) hMem_FaV
        simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
        exact h
    have hsplit_pair : ((-F0, (1 : ℂ)) : AugSpace as) = (-Fs, (1 : ℂ)) + (Fs - F0, (0 : ℂ)) := by
      ext1
      · simp only [Prod.fst_add]; abel
      · simp
    have hpair_flow : Ss.augSemigroup t (Ss.projStable (-Fs, (1 : ℂ))) =
        (Real.exp (-(Ps * t)) : ℂ) • (-Fs, (1 : ℂ)) := by
      rcases eq_or_lt_of_le ht0 with h0 | ht_pos
      · rw [← h0, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
          FiveModeData.augSemigroup, Sectorial.semigroup_zero, one_apply_eq_self]
        unfold FiveModeData.projStable FiveModeData.projUnstable
        simp only [sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
          Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
        have hzero : ∀ j ∈ unstableModes, Ss.PsiAug j (-Fs, (1 : ℂ)) = 0 := fun j _ => by
          unfold FiveModeData.PsiAug
          change Ss.psi j (-Fs + (1 : ℂ) • Fs) = 0
          rw [one_smul, neg_add_cancel, map_zero]
        rw [Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_smul], sub_zero]
      · have h := hpair_ev t ht_pos
        unfold FiveModeData.splitKernel at h; simpa only [ht_pos, ↓reduceIte] using h
    have hdom_p1 : R10.pairFormDomain Ds.ha ((-Fs, (1 : ℂ)) : AugSpace as).1 := by
      have : ((-Fs, (1 : ℂ)) : AugSpace as).1 = (-1 : ℂ) • Fs := by simp
      rw [this]; exact (pairFormDomain_of_ouDomain Ss.hFa_dom).smul (-1 : ℂ)
    have hdom_out2 : R10.pairFormDomain Ds.ha (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1 := hdom_Fdiff
    have hP₀32 : √P₀ * P₀ ^ (3 / 2 : ℝ) = P₀ ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP₀0]; norm_num
    have hlead_bd :
        Real.exp (-(Ps * t)) * Ss.augYNorm C.M (-Fs, (1 : ℂ)) ≤
          (N_core.eval a₀ / 2) * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
        Real.exp (-(Ps * t)) * ‖Fs‖ ≤
          (N_core.eval a₀ / 2) * √P₀ * (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t))) := by
      by_cases hnear : as - a₀ ≤ 1
      · obtain ⟨has2, hPs16, hsqPs4⟩ := hnear_P hnear
        have hNFa_le := (hsc2_eval ha₀0 has0.le has2).2
        have h16_le := hNp₀.2.2.2.2.2.2.2.1
        constructor
        · have h1 : Ss.augYNorm C.M (-Fs, (1 : ℂ)) ≤ (N_core.eval a₀ / 2) * P₀ := by
            calc Ss.augYNorm C.M (-Fs, (1 : ℂ)) ≤ NFa.eval as * Ps := hFa_s.1
              _ ≤ sc_fa.eval a₀ * (16 * a₀ * P₀) := mul_le_mul hNFa_le hPs16 hPs0.le (sc_fa.eval_nonneg ha₀0.le)
              _ = (16 * a₀ * sc_fa.eval a₀) * P₀ := by ring
              _ ≤ (N_core.eval a₀ / 2) * P₀ := mul_le_mul_of_nonneg_right h16_le hP₀0.le
          have hnn : 0 ≤ (N_core.eval a₀ / 2) * P₀ * (e₀ * Real.exp (-(c * a₀ * t))) := by
            have := N_core.eval_nonneg ha₀0.le; positivity
          have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(Ps * t))).le
          linarith only [hm, hnn]
        · have h1 : ‖Fs‖ ≤ (N_core.eval a₀ / 2) * √P₀ := by
            calc ‖Fs‖ ≤ NFa.eval as * √Ps := hFa_s.2.1
              _ ≤ sc_fa.eval a₀ * (4 * a₀ * √P₀) := mul_le_mul hNFa_le hsqPs4 hsqPs0.le (sc_fa.eval_nonneg ha₀0.le)
              _ ≤ (16 * a₀ * sc_fa.eval a₀) * √P₀ := by
                  have hnn := mul_nonneg (sc_fa.eval_nonneg ha₀0.le) (mul_nonneg ha₀0.le hsqP₀0.le)
                  linarith only [hnn]
              _ ≤ (N_core.eval a₀ / 2) * √P₀ := mul_le_mul_of_nonneg_right h16_le hsqP₀0.le
          have hnn : 0 ≤ (N_core.eval a₀ / 2) * √P₀ * (e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t))) := by
            have := N_core.eval_nonneg ha₀0.le; positivity
          have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(Ps * t))).le
          linarith only [hm, hnn]
      · push Not at hnear
        have hexp_P_3c : Real.exp (-(Ps * t)) ≤ Real.exp (-(3 * c * as * t)) :=
          Real.exp_le_exp.mpr (by nlinarith only [h3c_as_le_Ps, ht0])
        have hbase := hsep_base hnear
        have hPs1_le : Ps ≤ Ps ^ (Msep + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ hPs1.le (Nat.succ_le_succ (Nat.zero_le Msep))
        have hNFa_kill : Real.exp (-(Ps * t)) * (NFa.eval as * Ps) ≤ e₀ * Real.exp (-(c * a₀ * t)) := by
          have ha : NFa.eval as ≤ (Nord.eval as + NFa.eval as) * (1 + Nsep.eval as) := by
            have := Nord.eval_nonneg has0.le; have := NFa.eval_nonneg has0.le; have := Nsep.eval_nonneg has0.le
            nlinarith only [‹0 ≤ Nord.eval as›, ‹0 ≤ NFa.eval as›, ‹0 ≤ Nsep.eval as›]
          have h1 := mul_le_mul ha hPs1_le hPs0.le (by have := Nord.eval_nonneg has0.le; have := NFa.eval_nonneg has0.le; have := Nsep.eval_nonneg has0.le; positivity)
          exact (mul_le_mul hexp_P_3c h1 (by have := NFa.eval_nonneg has0.le; positivity) (Real.exp_pos _).le).trans (by linarith only [hbase])
        have hsq_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
        have hge2 := hNp₀.2.2.2.2.2.2.1
        constructor
        · have h1 := (mul_le_mul_of_nonneg_left hFa_s.1 (Real.exp_pos (-(Ps * t))).le).trans hNFa_kill
          have h2 : 1 ≤ (N_core.eval a₀ / 2) * P₀ := one_le_mul_of_one_le_of_one_le hge2 hP₀1
          have hnn : 0 ≤ (N_core.eval a₀ / 2) * P₀ * Real.exp (-(Ps * t)) := by positivity
          nlinarith only [h1, h2, hnn, show 0 ≤ e₀ * Real.exp (-(c * a₀ * t)) by positivity]
        · have h1 := (mul_le_mul_of_nonneg_left (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsq_le (NFa.eval_nonneg has0.le))) (Real.exp_pos (-(Ps * t))).le).trans hNFa_kill
          have heq : (N_core.eval a₀ / 2) * √P₀ * (e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t))) =
              (N_core.eval a₀ / 2) * P₀ ^ 2 * (e₀ * Real.exp (-(c * a₀ * t))) := by
            calc _ = (N_core.eval a₀ / 2) * (√P₀ * P₀ ^ (3 / 2 : ℝ)) * (e₀ * Real.exp (-(c * a₀ * t))) := by ring
              _ = _ := by rw [hP₀32]
          have h2 : 1 ≤ (N_core.eval a₀ / 2) * P₀ ^ 2 := one_le_mul_of_one_le_of_one_le hge2 (one_le_pow₀ hP₀1)
          have hnn : 0 ≤ (N_core.eval a₀ / 2) * √P₀ * Real.exp (-(Ps * t)) := by positivity
          rw [mul_add, heq]; nlinarith only [h1, h2, hnn, show 0 ≤ e₀ * Real.exp (-(c * a₀ * t)) by positivity]
    dsimp only
    rw [show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one, hneg_eq, hsplit_pair, map_add, map_add, hpair_flow]
    have hNdiv_le : N_core.eval a₀ / (4 * (1 + Nfc.eval a₀)) ≤ N_core.eval a₀ / 2 :=
      div_le_div_of_nonneg_left (N_core.eval_nonneg ha₀0.le) two_pos (by linarith only [Nfc.eval_nonneg ha₀0.le])
    have hNcore_le_N := hNp₀.2.2.2.1
    constructor
    · have hdom_sm : R10.pairFormDomain Ds.ha (((Real.exp (-(Ps * t)) : ℂ) • (-Fs, (1 : ℂ)) : AugSpace as)).1 := by
        rw [Prod.smul_fst]; exact hdom_p1.smul _
      have htri := augYNorm_add_le Ss (M := C.M) hdom_sm hdom_out2
      have hsm := augYNorm_smul_le Ss (M := C.M) (Real.exp (-(Ps * t)) : ℂ) hdom_p1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsm
      have h2 : Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))) ≤
          (N_core.eval a₀ / 2) * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) := by
        have ha := hFdiff_bd.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNdiv_le he₀_nn) hP₀0.le) (Real.exp_pos _).le)
        have hnn : 0 ≤ (N_core.eval a₀ / 2) * P₀ * Real.exp (-(Ps * t)) := by have := N_core.eval_nonneg ha₀0.le; positivity
        linarith only [ha, hnn]
      have hnn : 0 ≤ P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) := by positivity
      nlinarith only [htri, hsm, hlead_bd.1, h2, hNcore_le_N, hnn]
    · rw [Prod.fst_add, Prod.smul_fst]
      have htri := norm_add_le ((Real.exp (-(Ps * t)) : ℂ) • (-Fs)) (Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htri
      have h2 : ‖(Ss.augSemigroup t (Ss.projStable (Fs - F0, (0 : ℂ)))).1‖ ≤
          (N_core.eval a₀ / 2) * √P₀ * (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t))) := by
        have ha := hFdiff_bd.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNdiv_le he₀_nn) (sq_nonneg P₀)) (Real.exp_pos _).le)
        have heq : (N_core.eval a₀ / 2) * √P₀ * (e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t))) =
            (N_core.eval a₀ / 2) * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t)) := by
          calc _ = (N_core.eval a₀ / 2) * e₀ * (√P₀ * P₀ ^ (3 / 2 : ℝ)) * Real.exp (-(c * a₀ * t)) := by ring
            _ = _ := by rw [hP₀32]
        have hnn : 0 ≤ (N_core.eval a₀ / 2) * √P₀ * Real.exp (-(Ps * t)) := by have := N_core.eval_nonneg ha₀0.le; positivity
        rw [mul_add, heq]; linarith only [ha, hnn]
      have hnn : 0 ≤ √P₀ * (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t))) := by positivity
      nlinarith only [htri, hlead_bd.2, h2, hNcore_le_N, hnn]
  · -- (4) Negligible field `ρ = (ρu, ρv)` under `IsNegligible'` via `uc8_trick_of` with `lamStar = as`
    obtain ⟨hρu_c2, hρv_c2, hNeg_all⟩ := hNeg
    obtain ⟨_, _, hρdom, hNeg_lam⟩ := hNeg_all βs hβs hβ0_s
    obtain ⟨hresU_m, hresV_m, hres_fin, haeU, haeV, hNeg_as⟩ :=
      hNeg_lam as ⟨by linarith only [has0], by linarith only [has0]⟩
    let ρX : H2Space as := (R10.toLpOU as (fun x => (ρu x : ℂ)), R10.toLpOU as (fun x => (ρv x : ℂ)))
    let g : H2Space as := (as : ℂ) • ρX - Ss.artOp ⟨ρX, hρdom⟩
    let resU : ℝ → ℝ := fun x => (ouRep Ds.ha g.1 |x|).re
    let resV : ℝ → ℝ := fun x => (ouRep Ds.ha g.2 |x|).re
    let rρ : SemigroupReal.augDom Ds.ha := ⟨(ρX, 0), Submodule.mem_prod.mpr ⟨hρdom, trivial⟩⟩
    obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 rρ as t has0 ht0
    obtain ⟨hnY_int, hnX_int, hnY_le, hnX_le⟩ :=
      hneg_C βs hβs hus.2.2.2.2.2.2.1 ρu ρv hρu_c2 hρv_c2 hρdom hresU_m hresV_m hres_fin haeU haeV
    have hρ_eq : (rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as = ρX := by
      show ρX + (0 : ℂ) • refColAt ν βs as = ρX; rw [zero_smul, add_zero]
    have hg_eq : (as : ℂ) • ((rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as) -
        Ss.artOp ⟨(rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as,
          Submodule.add_mem _ (Submodule.mem_prod.mp rρ.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ = g := by
      have hsub : (⟨(rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as,
          Submodule.add_mem _ (Submodule.mem_prod.mp rρ.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
          (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨ρX, hρdom⟩ := by ext1; exact hρ_eq
      rw [hsub, hρ_eq]
    obtain ⟨hY_int, hY_d⟩ := hdown h3c_le_σneg (fun τ _ => augYNorm_nonneg Ss C.M _) hnY_int
    obtain ⟨hX_int, hX_d⟩ := hdown h3c_le_σneg (fun τ _ => norm_nonneg _) hnX_int
    change IntegrableOn (fun σ => Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ) (Ss.projStable (_, _))) (Ioi 0) at hT_int
    change Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as)) =
      ∫ σ in Ioi 0, Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ) (Ss.projStable (_, _)) at hT_eq
    rw [hg_eq] at hT_int hT_eq
    obtain ⟨hY, hX⟩ := uc8_trick_split_bound Ss hPs0 hPs1 hci_s has0 ht0 h3c_pos Ss.hFa_dom hpair_ev
      hT_int hT_eq hY_int hX_int (hY_d.trans hnY_le) (hX_d.trans hnX_le)
    let B_neg : ℝ := P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)
    have hcut_ge_s : -1 ≤ cutPoint C.Kout Ps := by
      unfold cutPoint
      have hKout_nn : 0 ≤ C.Kout := by
        have h1 := C.hKout_eq
        have h2 : 0 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        have h3 : 0 ≤ |innerC0| := abs_nonneg _
        linarith only [h1, h2, h3]
      have hnum : -1 ≤ (C.Kout * Real.log Ps - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; have := mul_nonneg hKout_nn (Real.log_nonneg hPs1.le)
        linarith only [this, (abs_le.mp abs_innerC0_le).2, hPs8]
      linarith only [hnum]
    have hprep_nn : 0 ≤ prepFnNorm as Ps C.H C.Jsp C.Kout resU resV :=
      prepFnNorm_nonneg hPs0.le hcut_ge_s resU resV
    have hpin_nn : 0 ≤ Ps * |pinFnAt wPin ν βs ρu ρv| := mul_nonneg hPs0.le (abs_nonneg _)
    have hx2_nn : 0 ≤ √Ps * x2Norm as ρu ρv := mul_nonneg hsqPs0.le (x2Norm_nonneg _ _ _)
    change prepFnNorm as Ps C.H C.Jsp C.Kout resU resV + Ps * |pinFnAt wPin ν βs ρu ρv| +
      √Ps * x2Norm as ρu ρv ≤ B_neg at hNeg_as
    have hprep_bd : prepFnNorm as Ps C.H C.Jsp C.Kout resU resV ≤ B_neg := by linarith only [hNeg_as, hpin_nn, hx2_nn]
    have hj_bd : ‖(as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1‖ ≤ B_neg := by
      change ‖(as : ℂ) * (0 : ℂ) - (Ps : ℂ) * Ss.ellCLM ρX‖ ≤ B_neg
      rw [mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0]
      have h1 := mul_le_mul_of_nonneg_left (norm_ellCLM_toLpOU_le_abs_pinFnAt Ss ρu ρv) hPs0.le
      linarith only [h1, hNeg_as, hprep_nn, hx2_nn]
    have hexp_P_3c : Real.exp (-(Ps * t)) ≤ Real.exp (-(3 * c * as * t)) :=
      Real.exp_le_exp.mpr (by nlinarith only [h3c_as_le_Ps, ht0])
    have hexp_3c_split : Real.exp (-(3 * c * as * t)) = Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_2c_le : Real.exp (-(2 * c * as * t)) ≤ Real.exp (-(c * a₀ * t)) :=
      Real.exp_le_exp.mpr (by
        have h1 : c * a₀ ≤ 2 * c * as := by nlinarith only [ha0_s, ha₀0, hc_pos]
        have h2 : c * a₀ * t ≤ 2 * c * as * t := mul_le_mul_of_nonneg_right h1 ht0
        linarith only [h2])
    have hPs_div : Ps / (as + Ps) ≤ 1 := (div_le_one (add_pos has0 hPs0)).mpr (by linarith only [has0])
    have hsqPs_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
    have hsqPs1 : 1 ≤ √Ps := by have := Real.sqrt_le_sqrt hPs1.le; rwa [Real.sqrt_one] at this
    have habs_poly : ∀ (p sc_p : PosPoly), C.H + 4 + (p.deg : ℝ) ≤ K_abs →
        (2 : ℝ) ^ p.deg * p.eval a₀ = sc_p.eval a₀ →
        p.eval as * B_neg * Real.exp (-(3 * c * as * t)) ≤ sc_p.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
      intro p sc_p hK_le hsc_eq
      have hr := habs_ratio1 (by linarith only [C.hH, (Nat.cast_nonneg p.deg : (0 : ℝ) ≤ p.deg)]) hK_le
      have hp_r := hpoly_ratio p
      have hpow_add : (Ps / P₀) ^ (p.deg : ℝ) * (Ps / P₀) ^ (C.H + 4) = (Ps / P₀) ^ (C.H + 4 + (p.deg : ℝ)) := by
        rw [← Real.rpow_add (div_pos hPs0 hP₀0)]; congr 1; ring
      rw [show (Ps / P₀) ^ p.deg = (Ps / P₀) ^ (p.deg : ℝ) from (Real.rpow_natCast _ _).symm] at hp_r
      rw [hexp_3c_split]
      calc p.eval as * (P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)) * (Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t)))
          ≤ ((2 : ℝ) ^ p.deg * p.eval a₀ * (Ps / P₀) ^ (p.deg : ℝ)) *
              (P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)) * (Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_r (by positivity)) (by positivity)
        _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * (((Ps / P₀) ^ (p.deg : ℝ) * (Ps / P₀) ^ (C.H + 4)) * Real.exp (-(c * as * t))) *
              Real.exp (-(2 * c * as * t)) := by rw [← hsc_eq]; ring
        _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * ((Ps / P₀) ^ (C.H + 4 + (p.deg : ℝ)) * Real.exp (-(c * as * t))) *
              Real.exp (-(2 * c * as * t)) := by rw [hpow_add]
        _ ≤ sc_p.eval a₀ * P₀ ^ (-C.H0) * 1 * Real.exp (-(c * a₀ * t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr (by have := sc_p.eval_nonneg ha₀0.le; positivity))
              hexp_2c_le (Real.exp_pos _).le (by have := sc_p.eval_nonneg ha₀0.le; positivity)
        _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by ring
    have hFa_abs := habs_poly NFa sc_fa hK_Fa (hsc2_eq ha₀0.le).1
    have hNeg_abs := habs_poly Nneg sc_neg hK_neg (hsc2_eq ha₀0.le).2
    have hY_p1 : ‖(as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1‖ / (as + Ps) *
        Real.exp (-(Ps * t)) * Ss.augYNorm C.M (-(refColAt ν βs as), (1 : ℂ)) ≤
        sc_fa.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ B_neg / (as + Ps) * Real.exp (-(3 * c * as * t)) * (NFa.eval as * Ps) :=
            mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hj_bd (add_pos has0 hPs0).le)
              hexp_P_3c (Real.exp_pos _).le (div_nonneg (by positivity) (add_pos has0 hPs0).le))
              hFa_s.1 (augYNorm_nonneg Ss C.M _) (by positivity)
        _ = (Ps / (as + Ps)) * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 1 * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) :=
            mul_le_mul_of_nonneg_right hPs_div (by have := NFa.eval_nonneg has0.le; positivity)
        _ ≤ _ := by rw [one_mul]; exact hFa_abs
    have hX_p1 : ‖(as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1‖ / (as + Ps) *
        Real.exp (-(Ps * t)) * ‖refColAt ν βs as‖ ≤
        sc_fa.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
      calc _ ≤ B_neg / (as + Ps) * Real.exp (-(3 * c * as * t)) * (NFa.eval as * Ps) :=
            mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hj_bd (add_pos has0 hPs0).le)
              hexp_P_3c (Real.exp_pos _).le (div_nonneg (by positivity) (add_pos has0 hPs0).le))
              (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsqPs_le (NFa.eval_nonneg has0.le))) (norm_nonneg _) (by positivity)
        _ = (Ps / (as + Ps)) * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) := by ring
        _ ≤ 1 * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) :=
            mul_le_mul_of_nonneg_right hPs_div (by have := NFa.eval_nonneg has0.le; positivity)
        _ ≤ _ := by rw [one_mul]; exact hFa_abs
    have hY_p2 : Real.exp (-(3 * c * as * t)) * (Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) ≤
        sc_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
      have h1 := mul_le_mul (div_le_self (Nneg.eval_nonneg has0.le) hPs1.le) hprep_bd hprep_nn (Nneg.eval_nonneg has0.le)
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith only [hNeg_abs])
    have hX_p2 : Real.exp (-(3 * c * as * t)) * (Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) ≤
        sc_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
      have h1 := mul_le_mul (div_le_self (Nneg.eval_nonneg has0.le) hsqPs1) hprep_bd hprep_nn (Nneg.eval_nonneg has0.le)
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith only [hNeg_abs])
    have hsum_le : 2 * (sc_fa.eval a₀ + sc_neg.eval a₀) * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) ≤
        N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNp₀.2.2.2.2.2.2.2.2.1 (Real.rpow_nonneg hP₀0.le _)) (Real.exp_pos _).le
    have h0_eq : (rρ : AugSpace as) =
        ((R10.toLpOU as (fun x => (ρu x : ℂ)), R10.toLpOU as (fun x => (ρv x : ℂ))), ((0 : ℝ) : ℂ)) := by
      show (ρX, (0 : ℂ)) = (ρX, ((0 : ℝ) : ℂ)); rw [Complex.ofReal_zero]
    have hY_comb : Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))) ≤
        (sc_fa.eval a₀ + sc_neg.eval a₀) * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) :=
      (hY.trans (add_le_add hY_p1 hY_p2)).trans_eq (by ring)
    have hX_comb : ‖(Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1‖ ≤
        (sc_fa.eval a₀ + sc_neg.eval a₀) * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) :=
      (hX.trans (add_le_add hX_p1 hX_p2)).trans_eq (by ring)
    dsimp only
    rw [← h0_eq]
    linarith only [hY_comb, hX_comb, hsum_le]

end ThermoBlowup.Dyn.Final.T
