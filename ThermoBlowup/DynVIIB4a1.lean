/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 4a1): Initial Layer (`#56 uc8:initial`) & Shared Chart-Path Helpers

Delivers:
- Shared augmented `𝒴`-norm, chart-path growth/absorption helpers, and `Need.ct17_transfer_and_moments`.
- `#56` `uc8_initial_of` (`DynStmtR5.uc8_initial_statement'`, paper line 28453),
  chaining `#54 uc8_trick_of`, `#55 uc8_fastcol_of`, `fimiv7_spectral_statement'`,
  `fimiv7_identification_statement'`, and `Need.ct17_transfer_and_moments`.
-/
import ThermoBlowup.DynVIIB3c1
import ThermoBlowup.DynVIIB3a1

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff Pointwise
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Augmented `𝒴` norm, domain, and Riesz-commutation helpers -/

section AugNormHelpers

lemma augYNorm_nonneg {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (out : AugSpace a) :
    0 ≤ S.augYNorm M out := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  have h1 := R10.y0Norm_nonneg D.ha D.prof (refP ν β) M out.1
  positivity

lemma augYNormWithDeriv_nonneg {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (out : AugSpace a) (kDeriv : ℂ) :
    0 ≤ S.augYNormWithDeriv M out kDeriv := by
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
  have h1 := R10.y0Norm_nonneg D.ha D.prof (refP ν β) M out.1
  positivity

lemma augYNorm_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {M : ℝ} {u v : AugSpace a}
    (hu : R10.pairFormDomain D.ha u.1) (hv : R10.pairFormDomain D.ha v.1) :
    S.augYNorm M (u + v) ≤ S.augYNorm M u + S.augYNorm M v := by
  unfold FiveModeData.augYNorm R10.y0C2Norm; dsimp only
  rw [Prod.fst_add]
  have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos hu hv
  have h2 : ‖(u + v).2‖ ≤ ‖u.2‖ + ‖v.2‖ := norm_add_le u.2 v.2
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (u.1 + v.1)‖ ≤
      ‖(refP ν β : ℂ) * S.ellCLM u.1‖ + ‖(refP ν β : ℂ) * S.ellCLM v.1‖ := by
    rw [map_add, mul_add]; exact norm_add_le _ _
  linarith only [h1, h2, h3]

lemma augYNorm_smul_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {M : ℝ} (c : ℂ) {u : AugSpace a}
    (hu : R10.pairFormDomain D.ha u.1) :
    S.augYNorm M (c • u) ≤ ‖c‖ * S.augYNorm M u := by
  unfold FiveModeData.augYNorm R10.y0C2Norm; dsimp only
  rw [Prod.smul_fst]
  have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos c hu
  have h2 : ‖(c • u).2‖ = ‖c‖ * ‖u.2‖ := norm_smul c u.2
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (c • u.1)‖ = ‖c‖ * ‖(refP ν β : ℂ) * S.ellCLM u.1‖ := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (refP ν β : ℂ) c, mul_assoc, norm_mul]
  linarith only [h1, h2, h3]

lemma augYNorm_sub_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {M : ℝ} {u v : AugSpace a}
    (hu : R10.pairFormDomain D.ha u.1) (hv : R10.pairFormDomain D.ha v.1) :
    S.augYNorm M (u - v) ≤ S.augYNorm M u + S.augYNorm M v := by
  rw [sub_eq_add_neg]
  have hneg : R10.pairFormDomain D.ha (-v).1 := by
    have : (-v).1 = (-1 : ℂ) • v.1 := by simp
    rw [this]; exact hv.smul (-1 : ℂ)
  have h1 := augYNorm_add_le S (M := M) hu hneg
  have h2 : S.augYNorm M (-v) ≤ S.augYNorm M v := by
    have : -v = (-1 : ℂ) • v := by simp
    rw [this]
    simpa only [norm_neg, norm_one, one_mul] using augYNorm_smul_le S (M := M) (-1 : ℂ) hv
  linarith only [h1, h2]

lemma augYNormWithDeriv_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {M : ℝ} {u v : AugSpace a} {ku kv : ℂ}
    (hu : R10.pairFormDomain D.ha u.1) (hv : R10.pairFormDomain D.ha v.1) :
    S.augYNormWithDeriv M (u + v) (ku + kv) ≤
      S.augYNormWithDeriv M u ku + S.augYNormWithDeriv M v kv := by
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm; dsimp only
  rw [Prod.fst_add]
  have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos hu hv
  have h2 : ‖(u + v).2‖ ≤ ‖u.2‖ + ‖v.2‖ := norm_add_le u.2 v.2
  have h3 : ‖ku + kv‖ ≤ ‖ku‖ + ‖kv‖ := norm_add_le ku kv
  linarith only [h1, h2, h3]

/-- Integral triangle inequality for `S.augYNorm M` over any measurable set `s ⊆ ℝ`. -/
lemma augYNorm_integral_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {M : ℝ} {s : Set ℝ} {F : ℝ → AugSpace a}
    (hP1 : 1 < refP ν β) (hM : 0 < M) (hci : innerC0 < refP ν β + M * Real.log (refP ν β))
    (hs : MeasurableSet s) (hF_int : IntegrableOn F s)
    (hF_dom : ∀ᵐ t ∂volume.restrict s, R10.pairFormDomain D.ha (F t).1)
    (hI_dom : R10.pairFormDomain D.ha (∫ t in s, F t).1)
    (hY_int : IntegrableOn (fun t => S.augYNorm M (F t)) s) :
    S.augYNorm M (∫ t in s, F t) ≤ ∫ t in s, S.augYNorm M (F t) := by
  let Lfst : AugSpace a →L[ℝ] H2Space a :=
    (ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ
  let Lsnd : AugSpace a →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).restrictScalars ℝ
  let Lell : AugSpace a →L[ℝ] ℂ :=
    (((refP ν β : ℂ) • S.ellCLM).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ)).restrictScalars ℝ
  have hF1_int : IntegrableOn (fun t => (F t).1) s := Lfst.integrable_comp hF_int
  have hF2_int : IntegrableOn (fun t => (F t).2) s := Lsnd.integrable_comp hF_int
  have hF3_int : IntegrableOn (fun t => (refP ν β : ℂ) * S.ellCLM (F t).1) s := Lell.integrable_comp hF_int
  have hI1_eq : (∫ t in s, F t).1 = ∫ t in s, (F t).1 := Lfst.integral_comp_comm hF_int |>.symm
  have hI2_eq : (∫ t in s, F t).2 = ∫ t in s, (F t).2 := Lsnd.integral_comp_comm hF_int |>.symm
  have hI3_eq : (refP ν β : ℂ) * S.ellCLM (∫ t in s, F t).1 =
      ∫ t in s, (refP ν β : ℂ) * S.ellCLM (F t).1 := Lell.integral_comp_comm hF_int |>.symm
  have hy0_int : IntegrableOn (fun t => R10.y0Norm D.ha D.prof (refP ν β) M (F t).1) s := by
    have heq : (fun t => R10.y0Norm D.ha D.prof (refP ν β) M (F t).1) =
        fun t => S.augYNorm M (F t) - ‖(F t).2‖ - ‖(refP ν β : ℂ) * S.ellCLM (F t).1‖ := by
      funext t; unfold FiveModeData.augYNorm R10.y0C2Norm; ring
    rw [heq]; exact (hY_int.sub hF2_int.norm).sub hF3_int.norm
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) M (∫ t in s, F t).1 ≤
      ∫ t in s, R10.y0Norm D.ha D.prof (refP ν β) M (F t).1 := by
    rw [hI1_eq]
    exact y0Norm_integral_le D.ha hP1 hM hci hs hF1_int hF_dom (hI1_eq ▸ hI_dom) hy0_int
  have h2 : ‖(∫ t in s, F t).2‖ ≤ ∫ t in s, ‖(F t).2‖ := by
    rw [hI2_eq]; exact norm_integral_le_integral_norm _
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (∫ t in s, F t).1‖ ≤
      ∫ t in s, ‖(refP ν β : ℂ) * S.ellCLM (F t).1‖ := by
    rw [hI3_eq]; exact norm_integral_le_integral_norm _
  have hsum : (∫ t in s, R10.y0Norm D.ha D.prof (refP ν β) M (F t).1) +
      (∫ t in s, ‖(F t).2‖) + (∫ t in s, ‖(refP ν β : ℂ) * S.ellCLM (F t).1‖) =
      ∫ t in s, S.augYNorm M (F t) := by
    have h12 : (∫ t in s, R10.y0Norm D.ha D.prof (refP ν β) M (F t).1) + (∫ t in s, ‖(F t).2‖) =
        ∫ t in s, (R10.y0Norm D.ha D.prof (refP ν β) M (F t).1 + ‖(F t).2‖) :=
      (integral_add hy0_int hF2_int.norm).symm
    have hadd : IntegrableOn (fun t => R10.y0Norm D.ha D.prof (refP ν β) M (F t).1 + ‖(F t).2‖) s :=
      hy0_int.add hF2_int.norm
    rw [h12, ← integral_add hadd hF3_int.norm]
    rfl
  rw [← hsum]
  unfold FiveModeData.augYNorm R10.y0C2Norm; dsimp only
  linarith only [h1, h2, h3]

lemma pairFormDomain_of_ouDomain {a : ℝ} {ha : 0 < a} {u : H2Space a}
    (hu : u ∈ (ouDomain ha).prod (ouDomain ha)) : R10.pairFormDomain ha u :=
  ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hu).1⟩,
   mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hu).2⟩⟩

lemma augSemigroup_mem_pairFormDomain {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {t : ℝ} (ht : 0 < t) (x : AugSpace a) :
    R10.pairFormDomain D.ha (S.augSemigroup t x).1 :=
  pairFormDomain_of_ouDomain (Submodule.mem_prod.mp (Sectorial.semigroup_mem_dom S.hresB ht x)).1

lemma projStable_mem_augDom {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {r : AugSpace a} (hr : r ∈ SemigroupReal.augDom D.ha) :
    S.projStable r ∈ SemigroupReal.augDom D.ha := by
  have hPhi : ∀ j ∈ unstableModes, S.PhiAug j ∈ SemigroupReal.augDom D.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (S.phi j).2 (Submodule.smul_mem _ _ S.hFa_dom), trivial⟩
  have hPu : S.projUnstable r ∈ SemigroupReal.augDom D.ha := by
    unfold FiveModeData.projUnstable
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hPhi j hj)
  exact Submodule.sub_mem _ hr hPu

/-- `S.projComp Fa` lies in `(ouDomain D.ha) × (ouDomain D.ha)` and satisfies
`S.artOp (S.projComp Fa) = 2 a • S.projComp Fa + 2 μ • S.projComp F0`. -/
lemma artOp_projComp_refFa {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hLinFa : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
      ((2 * refMu ν β : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)) :
    ∃ hQFa : S.projComp (refColAt ν β a) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      S.artOp ⟨S.projComp (refColAt ν β a), hQFa⟩ =
        ((2 * a : ℝ) : ℂ) • S.projComp (refColAt ν β a) +
        ((2 * refMu ν β : ℝ) : ℂ) •
          S.projComp (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) := by
  have hRc := D.hres_diff.continuousOn.mono S.hcentralCirc
  obtain ⟨hPFa, hcomm⟩ := rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc hRc
    ⟨refColAt ν β a, S.hFa_dom⟩
  have hQFa : S.projComp (refColAt ν β a) ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    simpa only [FiveModeData.projComp, FiveModeData.projCentral, sub_apply,
      ContinuousLinearMap.id_apply] using Submodule.sub_mem _ S.hFa_dom hPFa
  refine ⟨hQFa, ?_⟩
  obtain ⟨hPD, hPT⟩ := rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc hRc
    (S.projComp (refColAt ν β a))
  have hQQ : (1 - rieszP D.res 0 S.centralRad) (S.projComp (refColAt ν β a)) ∈
      (ouDomain D.ha).prod (ouDomain D.ha) := by
    simpa only [sub_apply, one_apply_eq_self] using Submodule.sub_mem _ hQFa hPD
  have hart : artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) ⟨S.projComp (refColAt ν β a), hQFa⟩ =
      D.linOp ⟨(1 - rieszP D.res 0 S.centralRad) (S.projComp (refColAt ν β a)), hQQ⟩ -
        (a : ℂ) • rieszP D.res 0 S.centralRad (S.projComp (refColAt ν β a)) := by
    have heq : (⟨(1 - rieszP D.res 0 S.centralRad) (S.projComp (refColAt ν β a)), hQQ⟩ :
        (ouDomain D.ha).prod (ouDomain D.ha)) =
        ⟨S.projComp (refColAt ν β a), hQFa⟩ - ⟨rieszP D.res 0 S.centralRad (S.projComp (refColAt ν β a)), hPD⟩ := by
      ext1; simp
    rw [heq, map_sub, hPT]
    simp only [artificialLin, artificialPerturb, LinearMap.add_apply, LinearMap.domRestrict_apply,
      ContinuousLinearMap.coe_coe, neg_apply, add_apply, smul_apply]
    abel
  have hP_QFa : rieszP D.res 0 S.centralRad (S.projComp (refColAt ν β a)) = 0 := by
    have hidem := projCentral_idem S
    have h0 := congrArg (fun L : H2Space a →L[ℂ] H2Space a => L (refColAt ν β a)) hidem
    simp only [FiveModeData.projComp, FiveModeData.projCentral, sub_apply,
      ContinuousLinearMap.id_apply, map_sub] at h0 ⊢
    change rieszP D.res 0 S.centralRad (refColAt ν β a) -
      (rieszP D.res 0 S.centralRad * rieszP D.res 0 S.centralRad) (refColAt ν β a) = 0
    rw [show (rieszP D.res 0 S.centralRad * rieszP D.res 0 S.centralRad) (refColAt ν β a) =
      rieszP D.res 0 S.centralRad (refColAt ν β a) from h0]
    exact sub_self _
  have h1Q : (1 - rieszP D.res 0 S.centralRad) (S.projComp (refColAt ν β a)) =
      S.projComp (refColAt ν β a) := by
    simp only [sub_apply, one_apply_eq_self, hP_QFa, sub_zero]
  have heq_dom : (⟨(1 - rieszP D.res 0 S.centralRad) (S.projComp (refColAt ν β a)), hQQ⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) = ⟨S.projComp (refColAt ν β a), hQFa⟩ := by
    ext1; exact h1Q
  have hsub_dom : (⟨S.projComp (refColAt ν β a), hQFa⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) =
      ⟨refColAt ν β a, S.hFa_dom⟩ - ⟨rieszP D.res 0 S.centralRad (refColAt ν β a), hPFa⟩ := by
    ext1; rfl
  change artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) ⟨S.projComp (refColAt ν β a), hQFa⟩ = _
  rw [hart, heq_dom, hP_QFa, smul_zero, sub_zero, hsub_dom, map_sub, hcomm]
  have hL : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ -
      rieszP D.res 0 S.centralRad (D.linOp ⟨refColAt ν β a, S.hFa_dom⟩) =
      S.projComp (D.linOp ⟨refColAt ν β a, S.hFa_dom⟩) := rfl
  rw [hL, hLinFa, map_add, map_smul, map_smul]

/-- Unconditional bound `‖S.ellCLM (toLpOU u, toLpOU v)‖ ≤ |pinFnAt wPin ν β u v|` for real
functions `u, v : ℝ → ℝ`. -/
lemma norm_ellCLM_toLpOU_le_abs_pinFnAt {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (u v : ℝ → ℝ) :
    ‖S.ellCLM (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ ≤
      |pinFnAt wPin ν β u v| := by
  by_cases hmem : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)
  · have heq : S.ellCLM (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) =
        (pinFnAt wPin ν β u v : ℂ) := by
      unfold FiveModeData.ellCLM R10.pinCLM R10.pinRawCLM pinFnAt pinRaw R10.toLpOU
      simp only [dite_eq_left, hmem, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
      rw [L2.inner_def]
      have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).toLp
          (R10.pinWeight a wPin (refP ν β)) : HSpace a) x) ((hmem.toLp (fun x => (v x : ℂ)) : HSpace a) x))
          =ᵐ[ouMeasure a]
          fun x => starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ) := by
        filter_upwards [(R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).coeFn_toLp,
          hmem.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae h1, integral_ouMeasure a]
      have h2 : (∫ x in Ioi (0 : ℝ), ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
          ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
        have hfun : (fun x => ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
            fun x => ((wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
          funext x
          simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
          have hne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
          push_cast; field_simp
        rw [hfun]
        exact integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      rw [h2]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  · have hv0 : R10.toLpOU a (fun x => (v x : ℂ)) = 0 := by unfold R10.toLpOU; simp [hmem]
    rw [hv0]
    have h0 : S.ellCLM (R10.toLpOU a (fun x => (u x : ℂ)), (0 : HSpace a)) = 0 := by
      unfold FiveModeData.ellCLM R10.pinCLM R10.pinRawCLM
      simp
    rw [h0, norm_zero]; exact abs_nonneg _

lemma abs_innerC0_le : |innerC0| ≤ 5 / 4 :=
  abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩

lemma toLpOU_sub_mul {a c : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => ((f x - c * g x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (f x : ℂ)) - (c : ℂ) • R10.toLpOU a (fun x => (g x : ℂ)) := by
  have hcg : MemLp (fun x => ((c * g x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have : (fun x => ((c * g x : ℝ) : ℂ)) = fun x => (c : ℂ) * (g x : ℂ) := by funext x; push_cast; rfl
    rw [this]; exact hg.const_mul (c : ℂ)
  rw [toLpOU_sub hf hcg, toLpOU_smul c hg]

lemma real_smul_aug {a : ℝ} (r : ℝ) (x : AugSpace a) : r • x = (r : ℂ) • x :=
  (Complex.coe_smul r x).symm

end AugNormHelpers

/-! ### 2. Chart-path growth, speed monotonicity, time-gap, and log-derivative absorption -/

section ChartPathGrowth

/-- Monotonicity of `y.β` along a `ChartPathCtx` with `ChartGaugeH1'`. -/
lemma beta_monoOn_of_pathCtx {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {y : ChartTraj} {s₀ s₁ : ℝ}
    (hPath : ChartPathCtx ν ρ y s₀ s₁)
    (hH1 : ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁) :
    MonotoneOn y.β (Icc s₀ s₁) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁)
    (fun s hs => (hPath.deriv_β s hs).continuousWithinAt)
    (fun s hs => (hPath.deriv_β s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
    (fun s hs => ?_)
  have hs_cc := interior_subset hs
  have hd : HasDerivAt y.β ((y.state s).phiBeta ν ρ) s :=
    (hPath.deriv_β s hs_cc).hasDerivAt
      (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1) (by rw [interior_Icc] at hs; exact hs.2))
  rw [hd.deriv]
  exact mul_nonneg (lt_trans zero_lt_one (hPath.β_gt_one s hs_cc)).le (hH1 s hs_cc).2.2.1

/-- Explicit `M₀, Ng`-independent speed-ratio constant `C_e = max(1, 3 c_{e,hi} / c_{e,lo})`. -/
noncomputable def chartSpeedCe (ρ : ℕ) (Kminus Kplus : ℝ) : ℝ :=
  max 1 (3 * (8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ) /
    ((1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ))

/-- Along a `ChartPathCtx` with `ChartGaugeH1'` and sufficiently large `β(s₀)`:
(1) `e(r) ≤ C_e * e₀` and `μ(r) ≤ e(r)` on `[s₀, s₁]`;
(2) `log(β(s) / β(s₀)) ≤ C_e * e₀ * (s - s₀)` and `log(P(s) / P(s₀)) ≤ 2 * log(β(s) / β(s₀))`;
(3) `a(s) - a(s₀) ≥ (9 / 5) * log(β(s) / β(s₀))` and `a(s) - a(s₀) ≤ (11 / 5) * log(β(s) / β(s₀))`. -/
lemma chart_path_growth_bounds {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) :
    let Ce := chartSpeedCe ρ Kminus Kplus
    ∃ β₁ : ℝ, 1 ≤ Ce ∧ 2 ≤ β₁ ∧
      ∀ {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartPathCtx ν ρ y s₀ s₁ →
        β₁ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁,
          let β₀ := y.β s₀
          let βs := y.β s
          let a₀ := refA ν β₀
          let as := refA ν βs
          let P₀ := refP ν β₀
          let Ps := refP ν βs
          let e₀ := (y.state s₀).speedE ν ρ
          let es := (y.state s).speedE ν ρ
          let μs := refMu ν βs
          let δ := Real.log (βs / β₀)
          β₀ ≤ βs ∧ a₀ ≤ as ∧ P₀ ≤ Ps ∧
          es ≤ Ce * e₀ ∧ μs ≤ es ∧
          0 ≤ δ ∧ δ ≤ Ce * e₀ * (s - s₀) ∧
          Real.log (Ps / P₀) ≤ 2 * δ ∧
          (9 / 5 : ℝ) * δ ≤ as - a₀ ∧ as - a₀ ≤ (11 / 5 : ℝ) * δ := by
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν1 hν2
  let ce_lo : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ
  obtain ⟨hce_lo_raw, hce_hi_raw, _, βsp, _, hsp⟩ :=
    chart_speed_bounds_explicit hν1 hν2 hρ hpν hKm hKmp M₀ Ng
  have hce_lo : 0 < ce_lo := hce_lo_raw
  have hce_hi : 0 < ce_hi := hce_hi_raw
  -- `μ / e ≤ 1` for `β ≥ β_μe`: `μ ≤ 1024 * a^3 * β^{-1/ν}`, `e ≥ ce_lo * a * β^{-p}`
  have hν0 : 0 < ν := by linarith only [hν1]
  have hgap : 0 < ν⁻¹ - pExp ρ := sub_pos.mpr hpν
  let A2 : PosPoly := (PosPoly.linear 1 1 one_pos zero_le_one).pow 2
  obtain ⟨β_μe, hβ_μe⟩ := eventually_poly_rpow_neg_le hν1 hν2 hgap
    (show 0 < ce_lo / 1024 by positivity) A2
  let β₁ : ℝ := max (max (max βsc βsp) β_μe) (Real.exp (2 / pExp ρ) + 4)
  have hβ₁_2 : 2 ≤ β₁ := le_trans (by have := Real.exp_pos (2 / pExp ρ); linarith) (le_max_right _ _)
  let Ce : ℝ := chartSpeedCe ρ Kminus Kplus
  refine ⟨β₁, le_max_left _ _, hβ₁_2, fun {y s₀ s₁} hPath hβ₀ hH1 s hs => ?_⟩
  have hβ_mono : MonotoneOn y.β (Icc s₀ s₁) := beta_monoOn_of_pathCtx hPath hH1
  have hβ_ge : ∀ r ∈ Icc s₀ s₁, β₁ ≤ y.β r := fun r hr =>
    hβ₀.trans (hβ_mono ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hr hr.1)
  have hβ_sc : ∀ r ∈ Icc s₀ s₁, βsc ≤ y.β r := fun r hr =>
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβ_ge r hr)
  have hβ_sp : ∀ r ∈ Icc s₀ s₁, βsp ≤ y.β r := fun r hr =>
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβ_ge r hr)
  have hβ_μe_all : ∀ r ∈ Icc s₀ s₁, β_μe ≤ y.β r := fun r hr =>
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans (hβ_ge r hr)
  have hβ_exp_all : ∀ r ∈ Icc s₀ s₁, Real.exp (2 / pExp ρ) ≤ y.β r := fun r hr => by
    have h := (le_max_right _ _).trans (hβ_ge r hr); linarith only [h]
  -- `g(β) = log β * β^{-p}` is antitone on `[exp(2/p), ∞)`
  have hg_anti : AntitoneOn (fun β => Real.log β * β ^ (-pExp ρ)) (Ici (Real.exp (2 / pExp ρ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · refine ContinuousOn.mul (Real.continuousOn_log.mono fun β hβ => (lt_of_lt_of_le (Real.exp_pos _) hβ).ne')
        (ContinuousOn.rpow_const continuousOn_id fun β hβ => Or.inl (lt_of_lt_of_le (Real.exp_pos _) hβ).ne')
    · intro β hβ
      have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) (interior_subset hβ)
      exact ((Real.hasDerivAt_log hβ0.ne').mul ((hasDerivAt_id β).rpow_const (Or.inl hβ0.ne'))).differentiableAt.differentiableWithinAt
    · intro β hβ
      have hβge : Real.exp (2 / pExp ρ) ≤ β := interior_subset hβ
      have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβge
      have hd : HasDerivAt (fun x => Real.log x * x ^ (-pExp ρ))
          (β⁻¹ * β ^ (-pExp ρ) + Real.log β * ((-pExp ρ) * β ^ (-pExp ρ - 1))) β := by
        exact ((Real.hasDerivAt_log hβ0.ne').mul
          ((hasDerivAt_id' β).rpow_const (p := -pExp ρ) (Or.inl hβ0.ne'))).congr_deriv (by ring)
      rw [hd.deriv]
      have hlog_ge : 2 / pExp ρ ≤ Real.log β := by
        have := Real.log_le_log (Real.exp_pos _) hβge; rwa [Real.log_exp] at this
      have hpow : β ^ (-pExp ρ - 1) = β⁻¹ * β ^ (-pExp ρ) := by
        rw [show -pExp ρ - 1 = -1 + (-pExp ρ) by ring, Real.rpow_add hβ0, Real.rpow_neg_one]
      rw [hpow]
      have hfac : 0 < β⁻¹ * β ^ (-pExp ρ) := mul_pos (inv_pos.mpr hβ0) (Real.rpow_pos_of_pos hβ0 _)
      have hcoef : 1 - pExp ρ * Real.log β ≤ 0 := by
        have hp0 : 0 < pExp ρ := by linarith only [hp1]
        have := mul_le_mul_of_nonneg_left hlog_ge hp0.le
        have h2 : pExp ρ * (2 / pExp ρ) = 2 := by field_simp [hp0.ne']
        linarith only [this, h2]
      nlinarith only [hfac, hcoef]
  have hs₀_mem : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hPath.s₀_lt_s₁.le⟩
  have hβ0_le_s : y.β s₀ ≤ y.β s := hβ_mono hs₀_mem hs hs.1
  -- `e(r) ≤ Ce * e₀` and `μ(r) ≤ e(r)` for all `r ∈ Icc s₀ s₁`
  have he_le : ∀ r ∈ Icc s₀ s₁, (y.state r).speedE ν ρ ≤ Ce * (y.state s₀).speedE ν ρ := fun r hr => by
    have hsp_r := hsp y (Icc s₀ s₁) s₀ s₁ hH1 r hr (hβ_sp r hr)
    have hsp_0 := hsp y (Icc s₀ s₁) s₀ s₁ hH1 s₀ hs₀_mem (hβ_sp s₀ hs₀_mem)
    have hsc_r := hsc (y.β r) (hβ_sc r hr)
    have hsc_0 := hsc (y.β s₀) (hβ_sc s₀ hs₀_mem)
    have hβr0 : 0 < y.β r := lt_trans zero_lt_one (hPath.β_gt_one r hr)
    have hβ0_pos : 0 < y.β s₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)
    have hg := hg_anti (hβ_exp_all s₀ hs₀_mem) (hβ_exp_all r hr) (hβ_mono hs₀_mem hr hr.1)
    have ha_r_le : refA ν (y.β r) ≤ 3 * Real.log (y.β r) := hsc_r.2.2.1
    have ha_0_ge : Real.log (y.β s₀) ≤ refA ν (y.β s₀) := hsc_0.2.1
    have h1 : (y.state r).speedE ν ρ ≤ 3 * ce_hi * (Real.log (y.β r) * (y.β r) ^ (-pExp ρ)) := by
      have h : (y.state r).speedE ν ρ ≤ ce_hi * refA ν (y.β r) * (y.β r) ^ (-pExp ρ) := hsp_r.2.2.2.2.2.2.1
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_r_le hce_hi.le)
        (Real.rpow_nonneg hβr0.le (-pExp ρ))
      linarith only [h, h2]
    have h2 : ce_lo * (Real.log (y.β s₀) * (y.β s₀) ^ (-pExp ρ)) ≤ (y.state s₀).speedE ν ρ := by
      have h : ce_lo * refA ν (y.β s₀) * (y.β s₀) ^ (-pExp ρ) ≤ (y.state s₀).speedE ν ρ := hsp_0.2.2.2.2.2.1
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_0_ge hce_lo.le)
        (Real.rpow_nonneg hβ0_pos.le (-pExp ρ))
      linarith only [h, h']
    have hCe_ge : 3 * ce_hi / ce_lo ≤ Ce := le_max_right _ _
    have hg0 : 0 ≤ Real.log (y.β s₀) * (y.β s₀) ^ (-pExp ρ) :=
      mul_nonneg (Real.log_nonneg (hPath.β_gt_one s₀ hs₀_mem).le) (Real.rpow_nonneg hβ0_pos.le _)
    have h3 : 3 * ce_hi * (Real.log (y.β s₀) * (y.β s₀) ^ (-pExp ρ)) ≤
        (3 * ce_hi / ce_lo) * (y.state s₀).speedE ν ρ := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * ce_hi / ce_lo by positivity)
      have heq : 3 * ce_hi / ce_lo * (ce_lo * (Real.log (y.β s₀) * (y.β s₀) ^ (-pExp ρ))) =
          3 * ce_hi * (Real.log (y.β s₀) * (y.β s₀) ^ (-pExp ρ)) := by field_simp [hce_lo.ne']
      linarith only [this, heq]
    have h4 := mul_le_mul_of_nonneg_right hCe_ge (hH1 s₀ hs₀_mem).2.2.1
    nlinarith only [h1, hg, h3, h4, hce_hi]
  have hμ_le_e : refMu ν (y.β s) ≤ (y.state s).speedE ν ρ := by
    have hsc_s := hsc (y.β s) (hβ_sc s hs)
    have hsp_s := hsp y (Icc s₀ s₁) s₀ s₁ hH1 s hs (hβ_sp s hs)
    have hβs0 : 0 < y.β s := lt_trans zero_lt_one (hPath.β_gt_one s hs)
    have ha50 : 50000 ≤ refA ν (y.β s) := hsc_s.1
    have ha0 : 0 < refA ν (y.β s) := by linarith only [ha50]
    have hP0 : 0 < refP ν (y.β s) := by linarith only [hsc_s.2.2.2.2.1]
    have hβP : y.β s ≤ refP ν (y.β s) := hsc_s.2.2.2.2.2.1
    have hμ0 : 0 < refMu ν (y.β s) := hsc_s.2.2.2.2.2.2.2.2.2.2.1
    have hμP : refMu ν (y.β s) * (refP ν (y.β s)) ^ (1 / ν) ≤ 1024 * (refA ν (y.β s)) ^ 3 :=
      hsc_s.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hμβ : refMu ν (y.β s) * (y.β s) ^ (ν⁻¹) ≤ 1024 * (refA ν (y.β s)) ^ 3 := by
      have h1 : (y.β s) ^ (ν⁻¹) ≤ (refP ν (y.β s)) ^ (1 / ν) := by
        rw [one_div]; exact Real.rpow_le_rpow hβs0.le hβP (inv_nonneg.mpr hν0.le)
      exact (mul_le_mul_of_nonneg_left h1 hμ0.le).trans hμP
    have hsm := hβ_μe (y.β s) (hβ_μe_all s hs)
    have hA2 : (refA ν (y.β s)) ^ 2 ≤ A2.eval (refA ν (y.β s)) := by
      dsimp only [A2]; rw [PosPoly.eval_pow]
      have hlin := PosPoly.eval_linear 1 1 one_pos zero_le_one (refA ν (y.β s))
      exact pow_le_pow_left₀ ha0.le (by linarith only [hlin]) 2
    have hμ_bd : refMu ν (y.β s) ≤ ce_lo * refA ν (y.β s) * (y.β s) ^ (-pExp ρ) := by
      have h1 : refMu ν (y.β s) ≤ 1024 * (refA ν (y.β s)) ^ 3 * (y.β s) ^ (-ν⁻¹) := by
        rw [Real.rpow_neg hβs0.le, ← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hβs0 _)).mpr hμβ
      have h2 : (y.β s) ^ (-ν⁻¹) = (y.β s) ^ (-(ν⁻¹ - pExp ρ)) * (y.β s) ^ (-pExp ρ) := by
        rw [← Real.rpow_add hβs0]; congr 1; ring
      rw [h2] at h1
      have h3 : 1024 * (refA ν (y.β s)) ^ 2 * (y.β s) ^ (-(ν⁻¹ - pExp ρ)) ≤ ce_lo := by
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by norm_num : (0 : ℝ) ≤ 1024))
          (Real.rpow_nonneg hβs0.le (-(ν⁻¹ - pExp ρ)))
        have h5 := mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 1024)
        have h6 : 1024 * (ce_lo / 1024) = ce_lo := by ring
        linarith only [h4, h5, h6]
      calc refMu ν (y.β s)
          ≤ (1024 * (refA ν (y.β s)) ^ 2 * (y.β s) ^ (-(ν⁻¹ - pExp ρ))) *
              (refA ν (y.β s) * (y.β s) ^ (-pExp ρ)) := by linarith only [h1]
        _ ≤ ce_lo * (refA ν (y.β s) * (y.β s) ^ (-pExp ρ)) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg ha0.le (Real.rpow_nonneg hβs0.le _))
        _ = ce_lo * refA ν (y.β s) * (y.β s) ^ (-pExp ρ) := by ring
    exact hμ_bd.trans hsp_s.2.2.2.2.2.1
  -- MVT / derivative bounds for `log β`, `log P`, `a(β)` along `[s₀, s]`
  have hlogβ_le : Real.log (y.β s / y.β s₀) ≤ Ce * (y.state s₀).speedE ν ρ * (s - s₀) := by
    let φ : ℝ → ℝ := fun r => Ce * (y.state s₀).speedE ν ρ * (r - s₀) - Real.log (y.β r / y.β s₀)
    have hφ_mono : MonotoneOn φ (Icc s₀ s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) ?_ ?_ ?_
      · intro r hr
        have hβr0 : 0 < y.β r := lt_trans zero_lt_one (hPath.β_gt_one r hr)
        have hβ00 : 0 < y.β s₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)
        exact ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) r hr).sub
          ((((hPath.deriv_β r hr).continuousWithinAt.div_const (y.β s₀)).log (div_pos hβr0 hβ00).ne'))
      · intro r hr
        have hr_cc := interior_subset hr
        have hβr0 : 0 < y.β r := lt_trans zero_lt_one (hPath.β_gt_one r hr_cc)
        have hβ00 : 0 < y.β s₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)
        have hdβ : HasDerivAt y.β ((y.state r).phiBeta ν ρ) r :=
          (hPath.deriv_β r hr_cc).hasDerivAt
            (Icc_mem_nhds (by rw [interior_Icc] at hr; exact hr.1) (by rw [interior_Icc] at hr; exact hr.2))
        have hd1 : HasDerivAt (fun x => Ce * (y.state s₀).speedE ν ρ * (x - s₀))
            (Ce * (y.state s₀).speedE ν ρ) r :=
          (((hasDerivAt_id' r).sub_const s₀).const_mul (Ce * (y.state s₀).speedE ν ρ)).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x => Real.log (y.β x / y.β s₀)) ((y.state r).speedE ν ρ) r := by
          have h := (hdβ.div_const (y.β s₀)).log (div_pos hβr0 hβ00).ne'
          refine h.congr_deriv ?_
          change (y.β r * (y.state r).speedE ν ρ / y.β s₀) / (y.β r / y.β s₀) = _
          field_simp [hβr0.ne', hβ00.ne']
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro r hr
        have hr_cc := interior_subset hr
        have hβr0 : 0 < y.β r := lt_trans zero_lt_one (hPath.β_gt_one r hr_cc)
        have hβ00 : 0 < y.β s₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)
        have hdβ : HasDerivAt y.β ((y.state r).phiBeta ν ρ) r :=
          (hPath.deriv_β r hr_cc).hasDerivAt
            (Icc_mem_nhds (by rw [interior_Icc] at hr; exact hr.1) (by rw [interior_Icc] at hr; exact hr.2))
        have hd : HasDerivAt φ (Ce * (y.state s₀).speedE ν ρ - (y.state r).speedE ν ρ) r := by
          have hd1 : HasDerivAt (fun x => Ce * (y.state s₀).speedE ν ρ * (x - s₀))
              (Ce * (y.state s₀).speedE ν ρ) r :=
            (((hasDerivAt_id' r).sub_const s₀).const_mul (Ce * (y.state s₀).speedE ν ρ)).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun x => Real.log (y.β x / y.β s₀)) ((y.state r).speedE ν ρ) r := by
            have h := (hdβ.div_const (y.β s₀)).log (div_pos hβr0 hβ00).ne'
            refine h.congr_deriv ?_
            change (y.β r * (y.state r).speedE ν ρ / y.β s₀) / (y.β r / y.β s₀) = _
            field_simp [hβr0.ne', hβ00.ne']
          exact hd1.sub hd2
        rw [hd.deriv]; linarith only [he_le r hr_cc]
    have h0 : φ s₀ = 0 := by
      dsimp only [φ]
      have hβ00 : 0 < y.β s₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)
      rw [sub_self, mul_zero, div_self hβ00.ne', Real.log_one, sub_zero]
    have hle := hφ_mono hs₀_mem hs hs.1
    rw [h0] at hle; dsimp only [φ] at hle; linarith only [hle]
  -- Pure `β`-monotonicity bounds on `[y.β s₀, y.β s]` for `refA ν` and `refP ν`
  have hβ_in_sc : ∀ β ∈ Icc (y.β s₀) (y.β s), βsc ≤ β := fun β hβ => (hβ_sc s₀ hs₀_mem).trans hβ.1
  have hβ_pos_in : ∀ β ∈ Icc (y.β s₀) (y.β s), 0 < β := fun β hβ =>
    lt_of_lt_of_le (lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)) hβ.1
  have ha_bounds : (9 / 5 : ℝ) * Real.log (y.β s / y.β s₀) ≤ refA ν (y.β s) - refA ν (y.β s₀) ∧
      refA ν (y.β s) - refA ν (y.β s₀) ≤ (11 / 5 : ℝ) * Real.log (y.β s / y.β s₀) := by
    have hlo : MonotoneOn (fun β => refA ν β - (9 / 5) * Real.log β) (Icc (y.β s₀) (y.β s)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro β hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc β (hβ_in_sc β hβ)
        exact ha'.continuousAt.continuousWithinAt.sub
          (continuousWithinAt_const.mul (Real.continuousAt_log (hβ_pos_in β hβ).ne').continuousWithinAt)
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc β (hβ_in_sc β hβc)
        exact (ha'.sub ((Real.hasDerivAt_log (hβ_pos_in β hβc).ne').const_mul _)).differentiableAt.differentiableWithinAt
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', hba1, _, _⟩, _⟩ := hsc β (hβ_in_sc β hβc)
        have hd : HasDerivAt (fun β => refA ν β - (9 / 5 : ℝ) * Real.log β) (a' - (9 / 5 : ℝ) * β⁻¹) β :=
          ha'.sub ((Real.hasDerivAt_log (hβ_pos_in β hβc).ne').const_mul _)
        rw [hd.deriv]
        have hβp := hβ_pos_in β hβc
        have : 9 / 5 * β⁻¹ ≤ a' := by
          rw [← div_eq_mul_inv, div_le_iff₀ hβp]; linarith only [hba1]
        linarith only [this]
    have hhi : MonotoneOn (fun β => (11 / 5) * Real.log β - refA ν β) (Icc (y.β s₀) (y.β s)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro β hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc β (hβ_in_sc β hβ)
        exact (continuousWithinAt_const.mul (Real.continuousAt_log (hβ_pos_in β hβ).ne').continuousWithinAt).sub
          ha'.continuousAt.continuousWithinAt
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc β (hβ_in_sc β hβc)
        exact (((Real.hasDerivAt_log (hβ_pos_in β hβc).ne').const_mul _).sub ha').differentiableAt.differentiableWithinAt
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, hba2, _⟩, _⟩ := hsc β (hβ_in_sc β hβc)
        have hd : HasDerivAt (fun β => (11 / 5 : ℝ) * Real.log β - refA ν β) ((11 / 5 : ℝ) * β⁻¹ - a') β :=
          ((Real.hasDerivAt_log (hβ_pos_in β hβc).ne').const_mul _).sub ha'
        rw [hd.deriv]
        have hβp := hβ_pos_in β hβc
        have : a' ≤ 11 / 5 * β⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hβp]; linarith only [hba2]
        linarith only [this]
    have h1 := hlo ⟨le_rfl, hβ0_le_s⟩ ⟨hβ0_le_s, le_rfl⟩ hβ0_le_s
    have h2 := hhi ⟨le_rfl, hβ0_le_s⟩ ⟨hβ0_le_s, le_rfl⟩ hβ0_le_s
    have hlog_sub : Real.log (y.β s / y.β s₀) = Real.log (y.β s) - Real.log (y.β s₀) :=
      Real.log_div (lt_trans zero_lt_one (hPath.β_gt_one s hs)).ne'
        (lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)).ne'
    rw [hlog_sub]; constructor <;> linarith only [h1, h2]
  have hP_bounds : refP ν (y.β s₀) ≤ refP ν (y.β s) ∧
      Real.log (refP ν (y.β s) / refP ν (y.β s₀)) ≤ 2 * Real.log (y.β s / y.β s₀) := by
    have hP_mono : MonotoneOn (refP ν) (Icc (y.β s₀) (y.β s)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro β hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, _⟩⟩ := hsc β (hβ_in_sc β hβ)
        exact hP'.continuousAt.continuousWithinAt
      · intro β hβ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, _⟩⟩ := hsc β (hβ_in_sc β (interior_subset hβ))
        exact hP'.differentiableAt.differentiableWithinAt
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, hPerr⟩⟩ := hsc β (hβ_in_sc β hβc)
        rw [hP'.deriv]
        have ha0 : 0 < refA ν β := by linarith only [ha50]
        have hP0 : 0 < refP ν β := by linarith only [hP8]
        have hβp := hβ_pos_in β hβc
        have herr : 4 * 10 ^ 4 / refA ν β ≤ 4 / 5 := by
          rw [div_le_iff₀ ha0]; linarith only [ha50]
        have hge : 1 / 5 ≤ β * P' / refP ν β := by
          have := (abs_le.mp hPerr).1; linarith only [this, herr]
        have hpos : 0 ≤ β * P' := by
          have := (le_div_iff₀ hP0).mp hge; nlinarith only [this, hP0]
        exact nonneg_of_mul_nonneg_right hpos hβp
    have hlogP_mono : MonotoneOn (fun β => 2 * Real.log β - Real.log (refP ν β)) (Icc (y.β s₀) (y.β s)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro β hβ
        obtain ⟨_, _, _, _, hP8, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, _⟩⟩ := hsc β (hβ_in_sc β hβ)
        exact (continuousWithinAt_const.mul (Real.continuousAt_log (hβ_pos_in β hβ).ne').continuousWithinAt).sub
          (hP'.continuousAt.log (by linarith only [hP8])).continuousWithinAt
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨_, _, _, _, hP8, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, _⟩⟩ := hsc β (hβ_in_sc β hβc)
        exact (((Real.hasDerivAt_log (hβ_pos_in β hβc).ne').const_mul 2).sub
          (hP'.log (by linarith only [hP8]))).differentiableAt.differentiableWithinAt
      · intro β hβ
        have hβc := interior_subset hβ
        obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, hPerr⟩⟩ := hsc β (hβ_in_sc β hβc)
        have hd : HasDerivAt (fun β => (2 : ℝ) * Real.log β - Real.log (refP ν β)) (2 * β⁻¹ - P' / refP ν β) β :=
          ((Real.hasDerivAt_log (hβ_pos_in β hβc).ne').const_mul 2).sub (hP'.log (by linarith only [hP8]))
        rw [hd.deriv]
        have ha0 : 0 < refA ν β := by linarith only [ha50]
        have hP0 : 0 < refP ν β := by linarith only [hP8]
        have hβp := hβ_pos_in β hβc
        have herr : 4 * 10 ^ 4 / refA ν β ≤ 1 := by rw [div_le_iff₀ ha0]; linarith only [ha50]
        have hle : β * P' / refP ν β ≤ 2 := by
          have := (abs_le.mp hPerr).2; linarith only [this, herr]
        have hle' : P' / refP ν β ≤ 2 * β⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hP0 hβp]
          have := (div_le_iff₀ hP0).mp hle; linarith only [this]
        linarith only [hle']
    have hP0_pos : 0 < refP ν (y.β s₀) := by linarith only [(hsc (y.β s₀) (hβ_sc s₀ hs₀_mem)).2.2.2.2.1]
    have hPs_pos : 0 < refP ν (y.β s) := by linarith only [(hsc (y.β s) (hβ_sc s hs)).2.2.2.2.1]
    have h1 := hP_mono ⟨le_rfl, hβ0_le_s⟩ ⟨hβ0_le_s, le_rfl⟩ hβ0_le_s
    have h2 := hlogP_mono ⟨le_rfl, hβ0_le_s⟩ ⟨hβ0_le_s, le_rfl⟩ hβ0_le_s
    rw [Real.log_div hPs_pos.ne' hP0_pos.ne',
      Real.log_div (lt_trans zero_lt_one (hPath.β_gt_one s hs)).ne'
        (lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem)).ne']
    exact ⟨h1, by linarith only [h2]⟩
  have hδ0 : 0 ≤ Real.log (y.β s / y.β s₀) :=
    Real.log_nonneg ((one_le_div (lt_trans zero_lt_one (hPath.β_gt_one s₀ hs₀_mem))).mpr hβ0_le_s)
  exact ⟨hβ0_le_s, by linarith only [ha_bounds.1, hδ0], hP_bounds.1, he_le s hs, hμ_le_e,
    hδ0, hlogβ_le, hP_bounds.2, ha_bounds.1, ha_bounds.2⟩

/-- Universal log-derivative absorption lemma along a `ChartPathCtx` with `ChartGaugeH1'`
(paper lines 28890–28903): for any `c > 0`, `k_P ≥ 0`, and `PosPoly` `Q`, for sufficiently large
`β(s₀)` we have on `[s₀, s₁]`:
(1) `J(s) * (P_s / P_0)^{k_P} * (Δ_0 / Δ_s) * exp(-(c * a_0 * (s - s₀))) ≤ 1`,
(2) `J(s) * (P_s / P_0)^{k_P} * (𝒮_0 / 𝒮_s) * exp(-(c * a_0 * (s - s₀))) ≤ 1`,
(3) `J(s) * (Q.recip a_0 / Q.recip a_s) * (Δ_0 / Δ_s) * exp(-(P_s * (s - s₀))) ≤ 1`. -/
lemma chart_path_absorption {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng Q : PosPoly}
    {c kP : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hc : 0 < c) (hkP : 0 ≤ kP) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartPathCtx ν ρ y s₀ s₁ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁,
          let a₀ := refA ν (y.β s₀)
          let as := refA ν (y.β s)
          let P₀ := refP ν (y.β s₀)
          let Ps := refP ν (y.β s)
          let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
          let Δs := deltaScale M₀ ρ as (y.β s)
          let S₀ := ambientS P₀ Δ₀
          let Ss := ambientS Ps Δs
          let Js := y.factorJ ν ρ s₀ s
          let t := s - s₀
          Js * (Ps / P₀) ^ kP * (Δ₀ / Δs) * Real.exp (-(c * a₀ * t)) ≤ 1 ∧
          Js * (Ps / P₀) ^ kP * (S₀ / Ss) * Real.exp (-(c * a₀ * t)) ≤ 1 ∧
          Js * (Q.recip a₀ / Q.recip as) * (Δ₀ / Δs) * Real.exp (-(Ps * t)) ≤ 1 := by
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp2 : pExp ρ < 2 := by
    have hν0 : 0 < ν := by linarith only [hν1]
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
    linarith only [hpν, hνinv]
  let Ce := chartSpeedCe ρ Kminus Kplus
  obtain ⟨βg, hCe1, hβg2, hg_all⟩ := chart_path_growth_bounds (M₀ := M₀) (Ng := Ng)
    hν1 hν2 hρ hpν hKm hKmp
  obtain ⟨βsc, _, hsc⟩ := ref_profile_scales hν1 hν2
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ
  obtain ⟨_, hce_hi_raw, _, βsp, _, hsp⟩ :=
    chart_speed_bounds_explicit hν1 hν2 hρ hpν hKm hKmp M₀ Ng
  have hce_hi : 0 < ce_hi := hce_hi_raw
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  let Ctot : ℝ := 5 + 2 * kP + 2 * pExp ρ + 6 * (M₀.deg : ℝ) + 3 * (Q.deg : ℝ)
  have hCtot_pos : 0 < Ctot := by dsimp only [Ctot]; positivity
  -- Need `Ctot * Ce * ce_hi * β₀^{-p} ≤ min c 1` (since `e₀ ≤ ce_hi * a₀ * β₀^{-p}` and `a₀ ≤ P₀ ≤ Ps`)
  obtain ⟨β_sm, hβ_sm⟩ := eventually_poly_rpow_neg_le hν1 hν2 (by linarith only [hp1] : 0 < pExp ρ)
    (show 0 < min c 1 / (Ctot * Ce * ce_hi) by positivity) (PosPoly.const 1 one_pos)
  let βstar : ℝ := max (max (max βg βsh) (max βsc βsp)) β_sm
  have hβstar2 : 2 ≤ βstar := le_trans hβg2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨βstar, hβstar2, fun {y s₀ s₁} hPath hβ₀ hH1 s hs => ?_⟩
  have hβ₀_g : βg ≤ y.β s₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ₀
  have hβ₀_sh : βsh ≤ y.β s₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ₀
  have hβ₀_sc : βsc ≤ y.β s₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ₀
  have hβ₀_sp : βsp ≤ y.β s₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ₀
  have hβ₀_sm : β_sm ≤ y.β s₀ := (le_max_right _ _).trans hβ₀
  have hg_s := hg_all hPath hβ₀_g hH1 s hs
  obtain ⟨hβ0_s, ha0_s, hP0_s, hes_le, hμs_le, hδ0, hδ_le, hlogP_le, _, has_sub⟩ := hg_s
  set β₀ := y.β s₀; set βs := y.β s
  set a₀ := refA ν β₀; set as := refA ν βs
  set P₀ := refP ν β₀; set Ps := refP ν βs
  set e₀ := (y.state s₀).speedE ν ρ
  set Δ₀ := deltaScale M₀ ρ a₀ β₀; set Δs := deltaScale M₀ ρ as βs
  set S₀ := ambientS P₀ Δ₀; set Ss := ambientS Ps Δs
  set Js := y.factorJ ν ρ s₀ s; set t := s - s₀
  set δ := Real.log (βs / β₀)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hs.1
  have hβ₀_pos : 0 < β₀ := lt_trans zero_lt_one (hPath.β_gt_one s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩)
  have hβs_pos : 0 < βs := lt_of_lt_of_le hβ₀_pos hβ0_s
  have ha₀_50 : 50000 ≤ a₀ := (hsc β₀ hβ₀_sc).1
  have ha₀_pos : 0 < a₀ := by linarith only [ha₀_50]
  have has_pos : 0 < as := lt_of_lt_of_le ha₀_pos ha0_s
  have hP₀_pos : 0 < P₀ := by linarith only [(hsc β₀ hβ₀_sc).2.2.2.2.1]
  have hPs_pos : 0 < Ps := lt_of_lt_of_le hP₀_pos hP0_s
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀_pos.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hΔs_pos : 0 < Δs := mul_pos (M₀.eval_pos has_pos.le) (Real.rpow_pos_of_pos hβs_pos _)
  have hS₀_pos : 0 < S₀ := by dsimp only [S₀, ambientS]; positivity
  have hSs_pos : 0 < Ss := by dsimp only [Ss, ambientS]; positivity
  -- Bound `log Js ≤ 3 * Ce * e₀ * t`
  have hlogJ_le : Real.log Js ≤ 3 * Ce * e₀ * t := by
    dsimp only [Js, ChartTraj.factorJ]; rw [Real.log_exp]
    have hε_bd : ∀ r ∈ Icc s₀ s, (y.state r).eps ν ρ ≤ 3 * Ce * e₀ := fun r hr => by
      have hr1 : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.trans hs.2⟩
      have hgr := hg_all hPath hβ₀_g hH1 r hr1
      have hA2 : (y.state r).A ≤ 2 := (hsp y (Icc s₀ s₁) s₀ s₁ hH1 r hr1 (hβ₀_sp.trans hgr.1)).2.2.1
      have hμr_pos : 0 ≤ refMu ν (y.β r) := (hsc (y.β r) (hβ₀_sc.trans hgr.1)).2.2.2.2.2.2.2.2.2.2.1.le
      change (y.state r).speedE ν ρ + (y.state r).A * refMu ν (y.β r) ≤ _
      nlinarith only [hgr.2.2.2.1, hgr.2.2.2.2.1, hA2, hμr_pos]
    have hint_ε : IntervalIntegrable (fun r => (y.state r).eps ν ρ) volume s₀ s := by
      have hcont : ContinuousOn (fun r => (y.state r).eps ν ρ) (Icc s₀ s) := by
        have hβ_c : ContinuousOn y.β (Icc s₀ s) :=
          fun r hr => (hPath.deriv_β r ⟨hr.1, hr.2.trans hs.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right hs.2)
        have hK_c : ContinuousOn y.K (Icc s₀ s) :=
          fun r hr => (hPath.deriv_K r ⟨hr.1, hr.2.trans hs.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right hs.2)
        have hh_c : ContinuousOn y.h (Icc s₀ s) := hPath.contDiff_h.continuousOn.mono (Icc_subset_Icc_right hs.2)
        have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
        have hc_B : ContinuousOn (fun r => (y.state r).B ρ) (Icc s₀ s) := by
          unfold ChartState.B chartB
          exact (hβ_c.div (hK_c.const_mul (ρ : ℝ)) fun r hr => (mul_pos hρ0 (hPath.K_pos r ⟨hr.1, hr.2.trans hs.2⟩)).ne').rpow_const
            fun r hr => Or.inl (div_pos (lt_trans zero_lt_one (hPath.β_gt_one r ⟨hr.1, hr.2.trans hs.2⟩))
              (mul_pos hρ0 (hPath.K_pos r ⟨hr.1, hr.2.trans hs.2⟩))).ne'
        have hc_a : ContinuousOn (fun r => refA ν (y.β r)) (Icc s₀ s) := fun r hr => by
          have hr1 : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.trans hs.2⟩
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ :=
            hsc (y.β r) (hβ₀_sc.trans (hg_all hPath hβ₀_g hH1 r hr1).1)
          exact ha'.continuousAt.comp_continuousWithinAt (hβ_c r hr)
        have hc_μ : ContinuousOn (fun r => refMu ν (y.β r)) (Icc s₀ s) := fun r hr => by
          have hr1 : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.trans hs.2⟩
          obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ :=
            hsharp (y.β r) (hβ₀_sh.trans (hg_all hPath hβ₀_g hH1 r hr1).1) ν ⟨hν1, hν2.le⟩
          exact hμ'.continuousAt.comp_continuousWithinAt (hβ_c r hr)
        have hc_A : ContinuousOn (fun r => (y.state r).A) (Icc s₀ s) :=
          Real.continuous_exp.comp_continuousOn (hh_c.const_mul 2)
        have hc_Wd : ContinuousOn (fun r => calWdot (y.β r)) (Icc s₀ s) := by
          unfold calWdot
          have hlogβ := hβ_c.log fun r hr => (lt_trans zero_lt_one (hPath.β_gt_one r ⟨hr.1, hr.2.trans hs.2⟩)).ne'
          exact continuousOn_const.add (continuousOn_const.div hlogβ fun r hr => (Real.log_pos (hPath.β_gt_one r ⟨hr.1, hr.2.trans hs.2⟩)).ne')
        have hc_e : ContinuousOn (fun r => (y.state r).speedE ν ρ) (Icc s₀ s) := by
          unfold ChartState.speedE chartSpeed
          exact (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
            ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun r hr => (sub_pos.mpr (hPath.denom_pos r ⟨hr.1, hr.2.trans hs.2⟩)).ne'
        exact hc_e.add (hc_A.mul hc_μ)
      exact hcont.intervalIntegrable_of_Icc hs.1
    calc ∫ r in s₀..s, (y.state r).eps ν ρ
        ≤ ∫ _ in s₀..s, (3 * Ce * e₀) :=
          intervalIntegral.integral_mono_on hs.1 hint_ε intervalIntegrable_const hε_bd
      _ = 3 * Ce * e₀ * t := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- Bound `log(Δ₀ / Δs)`, `log(S₀ / Ss)`, `log(Q.recip a₀ / Q.recip as)` in terms of `δ`
  have hlogΔ : Real.log (Δ₀ / Δs) ≤ (pExp ρ - 1) * δ := by
    have hM_le : M₀.eval a₀ ≤ M₀.eval as := M₀.eval_mono ha₀_pos.le ha0_s
    have hrat : Δ₀ / Δs ≤ (βs / β₀) ^ (pExp ρ - 1) := by
      dsimp only [Δ₀, Δs, deltaScale]
      have hdiv : M₀.eval a₀ / M₀.eval as ≤ 1 := (div_le_one (M₀.eval_pos has_pos.le)).mpr hM_le
      have hrp : β₀ ^ (1 - pExp ρ) / βs ^ (1 - pExp ρ) = (βs / β₀) ^ (pExp ρ - 1) := by
        rw [← Real.div_rpow hβ₀_pos.le hβs_pos.le, show 1 - pExp ρ = -(pExp ρ - 1) by ring,
          Real.rpow_neg (div_nonneg hβ₀_pos.le hβs_pos.le),
          ← Real.inv_rpow (div_nonneg hβ₀_pos.le hβs_pos.le), inv_div]
      calc M₀.eval a₀ * β₀ ^ (1 - pExp ρ) / (M₀.eval as * βs ^ (1 - pExp ρ))
          = (M₀.eval a₀ / M₀.eval as) * (β₀ ^ (1 - pExp ρ) / βs ^ (1 - pExp ρ)) := by ring
        _ ≤ 1 * (βs / β₀) ^ (pExp ρ - 1) := by
            rw [hrp]; exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (div_nonneg hβs_pos.le hβ₀_pos.le) _)
        _ = (βs / β₀) ^ (pExp ρ - 1) := one_mul _
    calc Real.log (Δ₀ / Δs) ≤ Real.log ((βs / β₀) ^ (pExp ρ - 1)) :=
          Real.log_le_log (div_pos hΔ₀_pos hΔs_pos) hrat
      _ = (pExp ρ - 1) * δ := Real.log_rpow (div_pos hβs_pos hβ₀_pos) _
  have hlogS : Real.log (S₀ / Ss) ≤ 2 * (pExp ρ - 1) * δ := by
    have hrat : S₀ / Ss ≤ (βs / β₀) ^ (2 * (pExp ρ - 1)) := by
      have h1 : Δ₀ / Δs ≤ (βs / β₀) ^ (pExp ρ - 1) := by
        have := Real.exp_le_exp.mpr hlogΔ
        rwa [Real.exp_log (div_pos hΔ₀_pos hΔs_pos),
          ← Real.log_rpow (div_pos hβs_pos hβ₀_pos), Real.exp_log (Real.rpow_pos_of_pos (div_pos hβs_pos hβ₀_pos) _)] at this
      have h2 : 1 ≤ (βs / β₀) ^ (pExp ρ - 1) :=
        Real.one_le_rpow ((one_le_div hβ₀_pos).mpr hβ0_s) (by linarith only [hp1])
      have hΔ1 : Δ₀ ≤ (βs / β₀) ^ (2 * (pExp ρ - 1)) * Δs := by
        have h' : Δ₀ ≤ (βs / β₀) ^ (pExp ρ - 1) * Δs := (div_le_iff₀ hΔs_pos).mp h1
        have hsq : (βs / β₀) ^ (pExp ρ - 1) ≤ (βs / β₀) ^ (2 * (pExp ρ - 1)) :=
          Real.rpow_le_rpow_of_exponent_le ((one_le_div hβ₀_pos).mpr hβ0_s) (by linarith only [hp1])
        exact h'.trans (mul_le_mul_of_nonneg_right hsq hΔs_pos.le)
      have hΔ2 : P₀ * Δ₀ ^ 2 ≤ (βs / β₀) ^ (2 * (pExp ρ - 1)) * (Ps * Δs ^ 2) := by
        have hsq : Δ₀ ^ 2 ≤ ((βs / β₀) ^ (pExp ρ - 1) * Δs) ^ 2 :=
          pow_le_pow_left₀ hΔ₀_pos.le ((div_le_iff₀ hΔs_pos).mp h1) 2
        have hpow : ((βs / β₀) ^ (pExp ρ - 1)) ^ 2 = (βs / β₀) ^ (2 * (pExp ρ - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hβs_pos.le hβ₀_pos.le)]; congr 1; push_cast; ring
        rw [mul_pow, hpow] at hsq
        calc P₀ * Δ₀ ^ 2 ≤ Ps * ((βs / β₀) ^ (2 * (pExp ρ - 1)) * Δs ^ 2) :=
              mul_le_mul hP0_s hsq (sq_nonneg _) hPs_pos.le
          _ = (βs / β₀) ^ (2 * (pExp ρ - 1)) * (Ps * Δs ^ 2) := by ring
      rw [div_le_iff₀ hSs_pos]; dsimp only [S₀, Ss, ambientS]; linarith only [hΔ1, hΔ2]
    calc Real.log (S₀ / Ss) ≤ Real.log ((βs / β₀) ^ (2 * (pExp ρ - 1))) :=
          Real.log_le_log (div_pos hS₀_pos hSs_pos) hrat
      _ = 2 * (pExp ρ - 1) * δ := Real.log_rpow (div_pos hβs_pos hβ₀_pos) _
  have hlogQ : Real.log (Q.recip a₀ / Q.recip as) ≤ 3 * (Q.deg : ℝ) * δ := by
    have heq : Q.recip a₀ / Q.recip as = Q.eval as / Q.eval a₀ := by
      unfold PosPoly.recip; field_simp [(Q.eval_pos ha₀_pos.le).ne', (Q.eval_pos has_pos.le).ne']
    rw [heq]
    have hlog_mono : MonotoneOn (fun a => (Q.deg : ℝ) * Real.log a - Real.log (Q.eval a)) (Icc a₀ as) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro a ha
        have ha_p : 0 < a := lt_of_lt_of_le ha₀_pos ha.1
        exact (continuousWithinAt_const.mul (Real.continuousAt_log ha_p.ne').continuousWithinAt).sub
          ((Q.hasDerivAt_eval a).continuousAt.log (Q.eval_pos ha_p.le).ne').continuousWithinAt
      · intro a ha
        have ha_p : 0 < a := lt_of_lt_of_le ha₀_pos (interior_subset ha).1
        exact (((Real.hasDerivAt_log ha_p.ne').const_mul _).sub
          ((Q.hasDerivAt_eval a).log (Q.eval_pos ha_p.le).ne')).differentiableAt.differentiableWithinAt
      · intro a ha
        have ha_p : 0 < a := lt_of_lt_of_le ha₀_pos (interior_subset ha).1
        have hd : HasDerivAt (fun a => (Q.deg : ℝ) * Real.log a - Real.log (Q.eval a))
            ((Q.deg : ℝ) * a⁻¹ - Q.derivEval a / Q.eval a) a :=
          ((Real.hasDerivAt_log ha_p.ne').const_mul _).sub ((Q.hasDerivAt_eval a).log (Q.eval_pos ha_p.le).ne')
        rw [hd.deriv]
        have hle := Q.derivEval_div_eval_le ha_p
        have heq : (Q.deg : ℝ) / a = (Q.deg : ℝ) * a⁻¹ := div_eq_mul_inv _ _
        linarith only [hle, heq]
    have h1 := hlog_mono ⟨le_rfl, ha0_s⟩ ⟨ha0_s, le_rfl⟩ ha0_s
    have hlog_a : Real.log (as / a₀) ≤ (as - a₀) / a₀ := by
      have h := Real.log_le_sub_one_of_pos (div_pos has_pos ha₀_pos)
      have heq' : as / a₀ - 1 = (as - a₀) / a₀ := by field_simp [ha₀_pos.ne']
      linarith only [h, heq']
    have hsub_le : (as - a₀) / a₀ ≤ 3 * δ := by
      have h1' : (as - a₀) / a₀ ≤ as - a₀ := div_le_self (by linarith only [ha0_s]) (by linarith only [ha₀_50])
      linarith only [h1', has_sub, hδ0]
    rw [Real.log_div (Q.eval_pos has_pos.le).ne' (Q.eval_pos ha₀_pos.le).ne']
    have hlog_a_eq := Real.log_div has_pos.ne' ha₀_pos.ne'
    have hdeg0 : (0 : ℝ) ≤ (Q.deg : ℝ) := Nat.cast_nonneg _
    have h2 : (Q.deg : ℝ) * Real.log (as / a₀) ≤ 3 * (Q.deg : ℝ) * δ := by
      nlinarith only [hlog_a, hsub_le, hdeg0]
    have h3 : (Q.deg : ℝ) * (Real.log as - Real.log a₀) = (Q.deg : ℝ) * Real.log (as / a₀) := by
      rw [hlog_a_eq]
    linarith only [h1, h2, h3]
  -- Core rate comparison: `Ctot * Ce * e₀ ≤ min c 1 * a₀` (giving both `≤ c * a₀` and `≤ a₀ ≤ P₀ ≤ Ps`)
  have hrate_min : Ctot * Ce * e₀ ≤ min c 1 * a₀ := by
    have he₀_ub : e₀ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) :=
      (hsp y (Icc s₀ s₁) s₀ s₁ hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hβ₀_sp).2.2.2.2.2.2.1
    have hsm := hβ_sm β₀ hβ₀_sm
    simp only [PosPoly.eval_const, one_mul] at hsm
    have h1 : Ctot * Ce * (ce_hi * a₀ * β₀ ^ (-pExp ρ)) =
        (Ctot * Ce * ce_hi * β₀ ^ (-pExp ρ)) * a₀ := by ring
    have h2 : Ctot * Ce * ce_hi * β₀ ^ (-pExp ρ) ≤ min c 1 := by
      have hCe0 : 0 < Ce := by linarith only [hCe1]
      have := mul_le_mul_of_nonneg_left hsm (show 0 ≤ Ctot * Ce * ce_hi by positivity)
      have heq : Ctot * Ce * ce_hi * (min c 1 / (Ctot * Ce * ce_hi)) = min c 1 := by
        field_simp [(show Ctot * Ce * ce_hi ≠ 0 by positivity)]
      linarith only [this, heq]
    calc Ctot * Ce * e₀ ≤ Ctot * Ce * (ce_hi * a₀ * β₀ ^ (-pExp ρ)) :=
          mul_le_mul_of_nonneg_left he₀_ub (by positivity)
      _ = (Ctot * Ce * ce_hi * β₀ ^ (-pExp ρ)) * a₀ := h1
      _ ≤ min c 1 * a₀ := mul_le_mul_of_nonneg_right h2 ha₀_pos.le
  have hrate : Ctot * Ce * e₀ ≤ c * a₀ :=
    hrate_min.trans (mul_le_mul_of_nonneg_right (min_le_left c 1) ha₀_pos.le)
  have hrate_P : Ctot * Ce * e₀ ≤ Ps := by
    have h1 : Ctot * Ce * e₀ ≤ a₀ := by
      have := hrate_min.trans (mul_le_mul_of_nonneg_right (min_le_right c 1) ha₀_pos.le)
      linarith only [this]
    have ha_le_P₀ : a₀ ≤ P₀ := by
      have hP_exp : Real.exp (a₀ / 2) ≤ P₀ := (hsc β₀ hβ₀_sc).2.2.2.2.2.2.2.1
      have hlin : a₀ / 4 + 1 ≤ Real.exp (a₀ / 4) := Real.add_one_le_exp (a₀ / 4)
      have hsq : (a₀ / 4) ^ 2 ≤ Real.exp (a₀ / 2) := by
        have hsq_exp : Real.exp (a₀ / 4) ^ 2 = Real.exp (a₀ / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        nlinarith only [hlin, hsq_exp, ha₀_pos]
      nlinarith only [hsq, hP_exp, ha₀_50]
    linarith only [h1, ha_le_P₀, hP0_s]
  have hJs_pos : 0 < Js := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · have hpos1 : 0 < Js * (Ps / P₀) ^ kP := mul_pos hJs_pos (Real.rpow_pos_of_pos (div_pos hPs_pos hP₀_pos) _)
    have hpos2 : 0 < Js * (Ps / P₀) ^ kP * (Δ₀ / Δs) := mul_pos hpos1 (div_pos hΔ₀_pos hΔs_pos)
    have hpos : 0 < Js * (Ps / P₀) ^ kP * (Δ₀ / Δs) * Real.exp (-(c * a₀ * t)) := mul_pos hpos2 (Real.exp_pos _)
    rw [← Real.exp_zero, ← Real.log_le_iff_le_exp hpos]
    rw [Real.log_mul hpos2.ne' (Real.exp_pos _).ne',
      Real.log_mul hpos1.ne' (div_pos hΔ₀_pos hΔs_pos).ne',
      Real.log_mul hJs_pos.ne' (Real.rpow_pos_of_pos (div_pos hPs_pos hP₀_pos) _).ne',
      Real.log_rpow (div_pos hPs_pos hP₀_pos), Real.log_exp]
    have h1 : kP * Real.log (Ps / P₀) ≤ 2 * kP * δ := by
      have := mul_le_mul_of_nonneg_left hlogP_le hkP; linarith only [this]
    have h2 : (3 + 2 * kP + (pExp ρ - 1)) * (Ce * e₀ * t) ≤ Ctot * Ce * e₀ * t := by
      have hcoef : 3 + 2 * kP + (pExp ρ - 1) ≤ Ctot := by
        dsimp only [Ctot]; have : (0 : ℝ) ≤ M₀.deg := Nat.cast_nonneg _; have : (0 : ℝ) ≤ Q.deg := Nat.cast_nonneg _
        linarith only [hp1, this, ‹(0 : ℝ) ≤ M₀.deg›]
      have hnn : 0 ≤ Ce * e₀ * t := mul_nonneg (mul_nonneg (by linarith only [hCe1]) (hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩).2.2.1) ht0
      nlinarith only [hcoef, hnn]
    have h3 : (2 * kP + (pExp ρ - 1)) * δ ≤ (2 * kP + (pExp ρ - 1)) * (Ce * e₀ * t) :=
      mul_le_mul_of_nonneg_left hδ_le (by linarith only [hkP, hp1])
    nlinarith only [hlogJ_le, h1, hlogΔ, h2, h3, hrate, ht0]
  · have hpos1 : 0 < Js * (Ps / P₀) ^ kP := mul_pos hJs_pos (Real.rpow_pos_of_pos (div_pos hPs_pos hP₀_pos) _)
    have hpos2 : 0 < Js * (Ps / P₀) ^ kP * (S₀ / Ss) := mul_pos hpos1 (div_pos hS₀_pos hSs_pos)
    have hpos : 0 < Js * (Ps / P₀) ^ kP * (S₀ / Ss) * Real.exp (-(c * a₀ * t)) := mul_pos hpos2 (Real.exp_pos _)
    rw [← Real.exp_zero, ← Real.log_le_iff_le_exp hpos]
    rw [Real.log_mul hpos2.ne' (Real.exp_pos _).ne',
      Real.log_mul hpos1.ne' (div_pos hS₀_pos hSs_pos).ne',
      Real.log_mul hJs_pos.ne' (Real.rpow_pos_of_pos (div_pos hPs_pos hP₀_pos) _).ne',
      Real.log_rpow (div_pos hPs_pos hP₀_pos), Real.log_exp]
    have h1 : kP * Real.log (Ps / P₀) ≤ 2 * kP * δ := by
      have := mul_le_mul_of_nonneg_left hlogP_le hkP; linarith only [this]
    have h2 : (3 + 2 * kP + 2 * (pExp ρ - 1)) * (Ce * e₀ * t) ≤ Ctot * Ce * e₀ * t := by
      have hcoef : 3 + 2 * kP + 2 * (pExp ρ - 1) ≤ Ctot := by
        dsimp only [Ctot]; have : (0 : ℝ) ≤ M₀.deg := Nat.cast_nonneg _; have : (0 : ℝ) ≤ Q.deg := Nat.cast_nonneg _
        linarith only [hp1, this, ‹(0 : ℝ) ≤ M₀.deg›]
      have hnn : 0 ≤ Ce * e₀ * t := mul_nonneg (mul_nonneg (by linarith only [hCe1]) (hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩).2.2.1) ht0
      nlinarith only [hcoef, hnn]
    have h3 : (2 * kP + 2 * (pExp ρ - 1)) * δ ≤ (2 * kP + 2 * (pExp ρ - 1)) * (Ce * e₀ * t) :=
      mul_le_mul_of_nonneg_left hδ_le (by linarith only [hkP, hp1])
    nlinarith only [hlogJ_le, h1, hlogS, h2, h3, hrate, ht0]
  · have hpos1 : 0 < Js * (Q.recip a₀ / Q.recip as) :=
      mul_pos hJs_pos (div_pos (Q.recip_pos ha₀_pos.le) (Q.recip_pos has_pos.le))
    have hpos2 : 0 < Js * (Q.recip a₀ / Q.recip as) * (Δ₀ / Δs) := mul_pos hpos1 (div_pos hΔ₀_pos hΔs_pos)
    have hpos : 0 < Js * (Q.recip a₀ / Q.recip as) * (Δ₀ / Δs) * Real.exp (-(Ps * t)) := mul_pos hpos2 (Real.exp_pos _)
    rw [← Real.exp_zero, ← Real.log_le_iff_le_exp hpos]
    rw [Real.log_mul hpos2.ne' (Real.exp_pos _).ne',
      Real.log_mul hpos1.ne' (div_pos hΔ₀_pos hΔs_pos).ne',
      Real.log_mul hJs_pos.ne' (div_pos (Q.recip_pos ha₀_pos.le) (Q.recip_pos has_pos.le)).ne',
      Real.log_exp]
    have h2 : (3 + 3 * (Q.deg : ℝ) + (pExp ρ - 1)) * (Ce * e₀ * t) ≤ Ctot * Ce * e₀ * t := by
      have hcoef : 3 + 3 * (Q.deg : ℝ) + (pExp ρ - 1) ≤ Ctot := by
        dsimp only [Ctot]; have : (0 : ℝ) ≤ M₀.deg := Nat.cast_nonneg _
        linarith only [hp1, hkP, this]
      have hnn : 0 ≤ Ce * e₀ * t := mul_nonneg (mul_nonneg (by linarith only [hCe1]) (hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩).2.2.1) ht0
      nlinarith only [hcoef, hnn]
    have h3 : (3 * (Q.deg : ℝ) + (pExp ρ - 1)) * δ ≤ (3 * (Q.deg : ℝ) + (pExp ρ - 1)) * (Ce * e₀ * t) :=
      mul_le_mul_of_nonneg_left hδ_le (by have : (0 : ℝ) ≤ Q.deg := Nat.cast_nonneg _; linarith only [hp1, this])
    nlinarith only [hlogJ_le, hlogQ, hlogΔ, h2, h3, hrate_P, ht0]

end ChartPathGrowth

/-! ### 3. Initial Layer (`#56 uc8:initial`, `uc8_initial_of`) -/

section InitialLayer

/-- Literal Parts III–IV transfer, `F_a` norm, ordinary-kernel, and central-impulse moment package
used by `#56 uc8:initial`, `#57 ct17:causal`, and `#58 uc8:ambient`:
1. `filteredprepv6:Favalues` / `uc8:Fanorm`: `‖(-F_a, 1)‖_𝒴 ≤ N P`, `‖F_a‖_{X²} ≤ N √P`, `‖F_a‖_{Y₀} ≤ N P`.
2. `ordinarykernelv4:theorem` + `artificialv4:moment`: exponential-weighted `L¹(0, ∞)` moments
   for ordinary `X²` inputs (gain `N P`) and central impulses `(λ_i + a) φ_i` (gain `N a / P` in `𝒴`, `N` in `X²`).
3. `ct17:transfer` + `ct17:Ldiff` + `ct17:gclasses`: domain membership and operator-difference
   decompositions for the three initial-layer columns (`F_s - F₀`, `Φ_j^{(β₀)}`, `r₁ = (φ_f^{(β₀)} - k_f F_s, k_f)`)
   in the nearby regime `a_s - a₀ ≤ 1` and ordinary `X²` bounds in the separated regime `1 < a_s - a₀`. -/
def Need.ct17_transfer_and_moments {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  -- (1) `filteredprepv6:Favalues` / `uc8:Fanorm`
  (∀ C : CutsData, ∃ (NFa : PosPoly) (βFa : ℝ), βmin ≤ βFa ∧
    ∀ β (hβ : βmin ≤ β), βFa ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      S.augYNorm C.M (-Fa, 1) ≤ NFa.eval a * P ∧
      ‖Fa‖ ≤ NFa.eval a * √P ∧
      y0FnNorm a P C.M (profEvalE ν β) (refFaU ν β) (refFaV ν β) ≤ NFa.eval a * P) ∧
  -- (2) `filteredkernelv4:prepared-L1`, `filteredkernelv4:burning-L1`, `ambientkernelv4:filtered`,
  --     `ordinarykernelv4:theorem`, and `artificialv4:moment` (uniform-in-`β` `L¹(0, ∞)` exponential moments)
  (∀ C : CutsData, ∃ (σ_ord : ℝ) (Nord : PosPoly) (βord : ℝ), 0 < σ_ord ∧ βmin ≤ βord ∧
    ∀ β (hβ : βmin ≤ β), βord ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Prepared source (`filteredkernelv4:prepared-L1`, `ambientkernelv4:filtered`)
      (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, 0))) (Ioi 0) ∧
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (g, 0)).1‖) (Ioi 0) ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, 0))) ≤ Nord.eval a / P * ng ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (g, 0)).1‖) ≤ Nord.eval a / √P * ng) ∧
      -- Burning source (`filteredkernelv4:burning-L1`, `ambientkernelv4:filtered`)
      (∀ (h : HSpace a),
        let src := R10.burnSource ν D.prof h
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (src, 0))) (Ioi 0) ∧
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (src, 0)).1‖) (Ioi 0) ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (src, 0))) ≤ Nord.eval a * ‖h‖ ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (src, 0)).1‖) ≤ Nord.eval a * ‖h‖) ∧
      -- Ordinary source (`ordinarykernelv4:theorem`, `ordinarykernelv4:fieldmoment`)
      (∀ g : H2Space a,
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, 0))) (Ioi 0) ∧
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (g, 0)).1‖) (Ioi 0) ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (g, 0))) ≤ Nord.eval a * P * ‖g‖ ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (g, 0)).1‖) ≤ Nord.eval a * P * ‖g‖) ∧
      -- Central impulse (`artificialv4:moment`)
      (∀ i ∈ centralModes,
        let imp : H2Space a := (((S.eig i + a : ℝ) : ℂ)) • (S.phi i : H2Space a)
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (imp, 0))) (Ioi 0) ∧
        IntegrableOn (fun τ => Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (imp, 0)).1‖) (Ioi 0) ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * S.augYNorm C.M (S.splitKernel τ (imp, 0))) ≤ Nord.eval a * a / P ∧
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (imp, 0)).1‖) ≤ Nord.eval a)) ∧
  -- (3) `ct17:transfer` + `ct17:Ldiff` + `ct17:gclasses`
  (∀ (Np : PosPoly) (ch Cf cf ηh : ℝ) (C : CutsData), 0 < ch → 0 < Cf → 0 < cf →
    ∃ (Msep : ℕ) (Ntr Nb Nsep : PosPoly) (βtr : ℝ), βmin ≤ βtr ∧
      ∀ (β₀ β : ℝ) (hβ₀ : βmin ≤ β₀) (hβ : βmin ≤ β), βtr ≤ β₀ → β₀ ≤ β →
        ProfileHypH1_H9 ν β₀ C Np ch Cf cf ηh →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        (∀ j ∈ unstableModes, QualHypQ (PF.five β₀ hβ₀) j) →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let as := refA ν β
        let Ps := refP ν β
        let S₀ := PF.five β₀ hβ₀
        let Ds := PF.coupled β hβ
        let Ss := PF.five β hβ
        let δ := Real.log (β / β₀)
        let emb : (ℝ → ℝ) → (ℝ → ℝ) → H2Space as := fun u v =>
          (R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ)))
        let Fs : H2Space as := refColAt ν β as
        let F0 : H2Space as := emb (refFaU ν β₀) (refFaV ν β₀)
        -- `MemLp` & domain membership at profile `β`
        (MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
         MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
         F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) ∧
         ∀ j ∈ unstableModes,
           MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure as) ∧
           MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure as) ∧
           emb (S₀.phiU j) (S₀.phiV j) ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha)) ∧
        -- Nearby regime `as - a₀ ≤ 1`
        (as - a₀ ≤ 1 →
          -- (F) `r = (Fs - F0, 0)`, `lamStar = as`
          (∃ hdom : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
            ∃ (gP : H2Space as) (gPu gPv : ℝ → ℝ) (hB : HSpace as) (θ : ModeIdx → ℂ),
              (as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom⟩ =
                gP + R10.burnSource ν Ds.prof hB +
                  ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) ∧
              Measurable gPu ∧ Measurable gPv ∧
              (gP.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPu x : ℂ)) ∧
              (gP.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPv x : ℂ)) ∧
              prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 ∧
              ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ * Real.exp (Nb.eval a₀ * Ps * δ) ∧
              (∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ * P₀) ∧
              ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ Ntr.eval a₀ * δ * P₀ ^ 2) ∧
          -- (frame) `j ∈ frameModes`, `r = (phi0 j - k_j F0, k_j)`, `lamStar = S₀.eig j`
          (∀ j ∈ frameModes,
            let phi0 := emb (S₀.phiU j) (S₀.phiV j)
            let kj := S₀.kMode j
            let ρX := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
            let ϖj := frameVarpi ν β₀ (S₀.eig j) Np
            ∃ hdom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
              ∃ (gP : H2Space as) (gPu gPv : ℝ → ℝ) (hB : HSpace as) (θ : ModeIdx → ℂ),
                (S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom⟩ =
                  gP + R10.burnSource ν Ds.prof hB +
                    ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) ∧
                Measurable gPu ∧ Measurable gPv ∧
                (gP.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPu x : ℂ)) ∧
                (gP.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPv x : ℂ)) ∧
                prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 * |S₀.pinCoeff j| ∧
                ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ * |S₀.pinCoeff j| * Real.exp (Nb.eval a₀ * Ps * δ) ∧
                (∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ * P₀ * |S₀.pinCoeff j|) ∧
                ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
                  Ntr.eval a₀ * ϖj * δ * a₀ * P₀ * |S₀.pinCoeff j|) ∧
          -- (fast `r₁`) `r₁ = (phif - k_f Fs, k_f)`, `lamStar = S₀.eig .fast`
          (let phif := emb (S₀.phiU .fast) (S₀.phiV .fast)
           let kf := S₀.kMode .fast
           ∃ hdom : phif ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
             ∃ (gP : H2Space as) (gPu gPv : ℝ → ℝ) (hB : HSpace as) (θ : ModeIdx → ℂ),
               (S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom⟩ =
                 gP + R10.burnSource ν Ds.prof hB +
                   ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) ∧
               Measurable gPu ∧ Measurable gPv ∧
               (gP.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPu x : ℂ)) ∧
               (gP.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPv x : ℂ)) ∧
               prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 ∧
               ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ * Real.exp (Nb.eval a₀ * Ps * δ) ∧
               (∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ) ∧
               ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
                 Ntr.eval a₀ * δ * P₀ ^ 2)) ∧
        -- Separated regime `1 < as - a₀`: ordinary `X²` bounds
        (1 < as - a₀ →
          (∃ hdom : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
            ‖(as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom⟩‖ +
              ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ Nsep.eval as * Ps ^ Msep) ∧
          (∀ j ∈ frameModes,
            let phi0 := emb (S₀.phiU j) (S₀.phiV j)
            let kj := S₀.kMode j
            let ρX := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
            ∃ hdom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
              ‖(S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom⟩‖ +
                ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
                  Nsep.eval as * |S₀.pinCoeff j| * Ps ^ Msep) ∧
          (let phif := emb (S₀.phiU .fast) (S₀.phiV .fast)
           let kf := S₀.kMode .fast
           ∃ hdom : phif ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
             ‖(S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom⟩‖ +
               ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
                 Nsep.eval as * Ps ^ Msep))) ∧
  -- (4) `filteredkernelv4:prepared-L1` + `ambientkernelv4:filtered` on real `C²` negligible residuals
  --     `res = (a - 𝒜_β) ρ` represented via `ouRep` (used in `IsNegligible`)
  (∀ C : CutsData, ∃ (σ_neg : ℝ) (Nneg : PosPoly) (βneg : ℝ), 0 < σ_neg ∧ βmin ≤ βneg ∧
    ∀ β (hβ : βmin ≤ β), βneg ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (ρu ρv : ℝ → ℝ), ContDiff ℝ 2 ρu → ContDiff ℝ 2 ρv →
        let ρX : H2Space a := (R10.toLpOU a (fun x => (ρu x : ℂ)), R10.toLpOU a (fun x => (ρv x : ℂ)))
        ∀ (hdom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha)),
          let res := (a : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩
          let resU := fun x => (ouRep D.ha res.1 |x|).re
          let resV := fun x => (ouRep D.ha res.2 |x|).re
          let ng := prepFnNorm a P C.H C.Jsp C.Kout resU resV
          IntegrableOn (fun τ => Real.exp (σ_neg * a * τ) * S.augYNorm C.M (S.splitKernel τ (res, 0))) (Ioi 0) ∧
          IntegrableOn (fun τ => Real.exp (σ_neg * a * τ) * ‖(S.splitKernel τ (res, 0)).1‖) (Ioi 0) ∧
          (∫ τ in Ioi 0, Real.exp (σ_neg * a * τ) * S.augYNorm C.M (S.splitKernel τ (res, 0))) ≤ Nneg.eval a / P * ng ∧
          (∫ τ in Ioi 0, Real.exp (σ_neg * a * τ) * ‖(S.splitKernel τ (res, 0)).1‖) ≤ Nneg.eval a / √P * ng)


/-- Translation invariance of `IntegrableOn` on `Ioi 0` vs `Ioi t`. -/
private lemma integrableOn_Ioi_shift_left {f : ℝ → ℝ} {t : ℝ} (h : IntegrableOn f (Ioi t)) :
    IntegrableOn (fun σ => f (t + σ)) (Ioi 0) := by
  have hpre : (fun σ : ℝ => t + σ) ⁻¹' Ioi t = Ioi 0 := by ext σ; simp
  have h1 := ((measurePreserving_add_left volume t).integrableOn_comp_preimage (measurableEmbedding_addLeft t)).mpr h
  rwa [hpre] at h1

/-- Translation invariance of set integrals on `Ioi 0` vs `Ioi t`. -/
private lemma integral_Ioi_shift_left {f : ℝ → ℝ} (t : ℝ) :
    (∫ σ in Ioi 0, f (t + σ)) = ∫ τ in Ioi t, f τ := by
  have hpre : (fun σ : ℝ => t + σ) ⁻¹' Ioi t = Ioi 0 := by ext σ; simp
  have h1 := (measurePreserving_add_left volume t).setIntegral_preimage_emb (measurableEmbedding_addLeft t) f (Ioi t)
  rwa [hpre] at h1

/-- Exact `uc8:trick` split into explicit pair term `j / (λ_* + P) e^{-Pt} (-F_s, 1)` plus
field integral bounded by `e^{-c_dec a t}` times the exponentially weighted `L¹(0, ∞)` moment.
All profile scalars/vectors are abstracted to avoid kernel `whnf` unfolding of `refP`/`refColAt`. -/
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

/-- Helper combining the `(ct17:gclasses)` three-piece decomposition `g = gP + burnSource hB + ∑ θ_i imp_i`
into a single `exp(σ a τ)`-weighted `L¹(0, ∞)` moment bound for `S.splitKernel τ (g, 0)`.
Abstracts `P : ℝ` and uses explicit pointwise `IntegrableOn` bindings to avoid kernel `whnf` blowup. -/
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
  have hY123 : IntegrableOn (fun τ =>
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ))) +
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))) +
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ))))) (Ioi 0) :=
    hY12.add hY3
  have hY_rhs_int : IntegrableOn (fun τ =>
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (gP, (0 : ℂ))) +
      Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))) +
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ)))) +
      ‖θ .amp‖ * (Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impA, (0 : ℂ))))) (Ioi 0) :=
    hY123.add hY4
  have hX12 : IntegrableOn (fun τ =>
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖ +
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖) (Ioi 0) :=
    hP_Xint.add hB_Xint
  have hX3 : IntegrableOn (fun τ =>
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖)) (Ioi 0) :=
    hcw.2.2.1.const_mul _
  have hX4 : IntegrableOn (fun τ =>
      ‖θ .amp‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impA, (0 : ℂ))).1‖)) (Ioi 0) :=
    hca.2.2.1.const_mul _
  have hX123 : IntegrableOn (fun τ =>
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖ +
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖ +
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖)) (Ioi 0) :=
    hX12.add hX3
  have hX_rhs_int : IntegrableOn (fun τ =>
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (gP, (0 : ℂ))).1‖ +
      Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (R10.burnSource ν D.prof hB, (0 : ℂ))).1‖ +
      ‖θ .weak‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖) +
      ‖θ .amp‖ * (Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impA, (0 : ℂ))).1‖)) (Ioi 0) :=
    hX123.add hX4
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
    have h1 := setIntegral_mono_on hY_int hY_rhs_int measurableSet_Ioi hdomY
    rw [integral_add hY123 hY4, integral_add hY12 hY3, integral_add hP_Yint hB_Yint,
      integral_const_mul, integral_const_mul] at h1
    have hcw_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impW, (0 : ℂ))) :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg S C.M _)
    have hca_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * S.augYNorm C.M (S.splitKernel τ (impA, (0 : ℂ))) :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg S C.M _)
    have hm1 := mul_le_mul hcw.1 hcw.2.2.2.1 hcw_nn hBc0
    have hm2 := mul_le_mul hca.1 hca.2.2.2.1 hca_nn hBc0
    linarith only [h1, hP_Yle, hB_Yle, hm1, hm2]
  have hX_le : (∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (g, (0 : ℂ))).1‖) ≤
      N_id / √P * B_p + N_id * B_b + 2 * B_c * N_ord := by
    have h1 := setIntegral_mono_on hX_int hX_rhs_int measurableSet_Ioi hdomX
    rw [integral_add hX123 hX4, integral_add hX12 hX3, integral_add hP_Xint hB_Xint,
      integral_const_mul, integral_const_mul] at h1
    have hcw_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impW, (0 : ℂ))).1‖ :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hca_nn : 0 ≤ ∫ τ in Ioi 0, Real.exp (σ_dec * a * τ) * ‖(S.splitKernel τ (impA, (0 : ℂ))).1‖ :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hm1 := mul_le_mul hcw.1 hcw.2.2.2.2 hcw_nn hBc0
    have hm2 := mul_le_mul hca.1 hca.2.2.2.2 hca_nn hBc0
    linarith only [h1, hP_Xle, hB_Xle, hm1, hm2]
  exact ⟨hY_int, hX_int, hY_le, hX_le⟩

/-- Elementary exponential-time helper: for `t ≥ 0` and `r > 0`, `t * exp(-(2 r t)) ≤ exp(-(r t)) / r`. -/
private lemma mul_exp_neg_two_le {t r : ℝ} (_ht : 0 ≤ t) (hr : 0 < r) :
    t * Real.exp (-(2 * r * t)) ≤ Real.exp (-(r * t)) / r := by
  have h1 : r * t ≤ Real.exp (r * t) := by linarith only [Real.add_one_le_exp (r * t)]
  have h2 : r * t * Real.exp (-(2 * r * t)) ≤ Real.exp (-(r * t)) := by
    calc r * t * Real.exp (-(2 * r * t))
        ≤ Real.exp (r * t) * Real.exp (-(2 * r * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(r * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [le_div_iff₀ hr]; linarith only [h2]

/-- Pure-`ℝ` helper for separated-regime `uc8:trick` algebraic combination. -/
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
      mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hNord0 hNFa0)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA₀)
      (mul_nonneg (pow_nonneg hPs0.le (Msep + 1)) (Real.exp_pos (-(3 * c * as * t))).le)
    linarith only [h1, h3]
  have h4 := mul_le_mul_of_nonneg_left hbase hA₀
  linarith only [hval, hp1, hp2, hsum, h4]

/-- Pure-`ℝ` helper for the nearby regime (`as - a₀ ≤ 1`) of `(F) = (Fs - F0, 0)`. -/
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

/-- Pure-`ℝ` helper for the nearby regime (`as - a₀ ≤ 1`) of a frame column `j ∈ frameModes`. -/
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

/-- Pure-`ℝ` helper for the nearby regime (`as - a₀ ≤ 1`) of the fast-column piece `r₁`. -/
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

/-- Opaque polynomial pack for `uc8_initial_of`, preventing kernel unfolding of composite
`PosPoly.mul`/`PosPoly.add` trees. -/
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

/-- Opaque threshold pack for `uc8_initial_of`, hiding all 6 `eventually_poly_rpow_neg_le`
thresholds and `max` trees from the kernel. -/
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
    by dsimp only [K_abs]; refine le_trans ?_ (le_max_right _ _); push_cast; linarith,
    by
      dsimp only [K_abs]
      have h1 := le_max_right (C.H + 4 + (Nord.deg : ℝ) + (Nneg.deg : ℝ) + (NFa.deg : ℝ) + 2)
        ((Msep : ℝ) + (Nord.deg : ℝ) + (NFa.deg : ℝ) + (Nsep.deg : ℝ) + 8)
      have : (0 : ℝ) ≤ Nord.deg := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ NFa.deg := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Nsep.deg := Nat.cast_nonneg _
      push_cast; linarith,
    by
      dsimp only [K_abs]; refine le_trans ?_ (le_max_left _ _)
      have : (0 : ℝ) ≤ Nord.deg := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Nneg.deg := Nat.cast_nonneg _
      linarith,
    by
      dsimp only [K_abs]; refine le_trans ?_ (le_max_left _ _)
      have : (0 : ℝ) ≤ Nord.deg := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ NFa.deg := Nat.cast_nonneg _
      linarith,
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

set_option maxHeartbeats 2500000 in
/-- Uniform-in-`(M₀, Ng)` version of `#56 uc8:initial`: both the exponential decay rate `c > 0`
and the polynomial `N : PosPoly` depend ONLY on frozen profile data and cuts (NOT on `M₀, Ng`),
so `#58 uc8:ambient` can extract its `M₀, Ng, Ninit, sp`-independent polynomial `Nf` directly. -/
lemma uc8_initial_uniform {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : ∀ C, fimiv7_identification_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (htr : Need.ct17_transfer_and_moments PF)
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
                (∀ (ρu ρv : ℝ → ℝ), IsNegligible PF C (y.β s₀) ρu ρv →
                  let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
                  Ss.augYNorm C.M out + ‖out.1‖ ≤
                    N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t))) := by
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨Kf_fc, Kstar_fc, hKf_pos, _, hfc_all⟩ :=
    uc8_fastcol_of PF hfive hν23le hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  refine ⟨max Kf_fc Kstar_fc, lt_of_lt_of_le hKf_pos (le_max_left _ _), fun C hCH hKstar_Kin => ?_⟩
  have hKf_le : Kf_fc ≤ C.Kin := (le_max_left _ _).trans hKstar_Kin
  have hKstar_le : Kstar_fc ≤ C.K :=
    ((le_max_right _ _).trans hKstar_Kin).trans (C.Kin_le_Kout.trans (by linarith only [C.hK_ge_out]))
  obtain ⟨Nfc, βfc, _, hfc⟩ := hfc_all C hCH hKf_le hKstar_le
  obtain ⟨βtrick, _, htrick1, _⟩ := uc8_trick_of PF hspec
  obtain ⟨_, βid, _, _, hid_all⟩ := hident C
  obtain ⟨Ω₁, _, Nfive, βfive, hΩ₁, _, _, hfive_all⟩ := hfive
  obtain ⟨hFa_all, hord_all, htr_all, hneg_all⟩ := htr
  obtain ⟨NFa, βFa, _, hFa⟩ := hFa_all C
  obtain ⟨σ_ord, Nord, βord, hσord_pos, _, hord⟩ := hord_all C
  obtain ⟨σ_neg, Nneg, βneg, hσneg_pos, _, hneg⟩ := hneg_all C
  obtain ⟨Msep, Ntr, Nb, Nsep, βtr, _, htr_C⟩ := htr_all Np ch Cf cf ηh C hch hCf hcf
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
  -- Opaque polynomial & threshold packs (both independent of `M₀, Ng`!)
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
  refine ⟨βstar, hβstar_min, fun y s₀ s₁ hPath hβ₀ hβmin_all hH1 hProf hQ hβ₀m s hs hβs => ?_⟩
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
  -- Weight downgrade helper for any `σ ≥ 3 c`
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
      obtain ⟨hdomF, gP, gPu, gPv, hB, θ, hg_eq, hm1, hm2, hae1, hae2, hprep_bd, hB_bd, hθ_bd, hj_bd⟩ := (htr_s.2.1 hnear).1
      obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 rF as t has0 ht0
      obtain ⟨hNord_le, hNFa_le⟩ := hsc2_eval ha₀0 has0.le has2
      obtain ⟨hpY, hpX, hpYl, hpXl⟩ := hord_s.1 gP gPu gPv hm1 hm2 hae1 hae2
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
  -- Assemble all four conclusions of `uc8_initial_statement'`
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
      obtain ⟨hdomj, gP, gPu, gPv, hB, θ, hg_eq, hm1, hm2, hae1, hae2, hprep_bd, hB_bd, hθ_bd, hj_bd⟩ := (htr_s.2.1 hnear).2.1 j hj
      obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 rj (S₀.eig j) t hlamj_pos ht0
      obtain ⟨hNord_le, hNFa_le⟩ := hsc2_eval ha₀0 has0.le has2
      obtain ⟨hpY, hpX, hpYl, hpXl⟩ := hord_s.1 gP gPu gPv hm1 hm2 hae1 hae2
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
        obtain ⟨hdomf, gP, gPu, gPv, hB, θ, hg_eq, hm1, hm2, hae1, hae2, hprep_bd, hB_bd, hθ_bd, hj_bd⟩ := (htr_s.2.1 hnear).2.2
        obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 r1 (S₀.eig .fast) t hlamf_pos ht0
        obtain ⟨hNord_le, hNFa_le⟩ := hsc2_eval ha₀0 has0.le has2
        obtain ⟨hpY, hpX, hpYl, hpXl⟩ := hord_s.1 gP gPu gPv hm1 hm2 hae1 hae2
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
  · -- (4) Negligible field `ρ = (ρu, ρv)` directly via `uc8_trick_of` with `lamStar = as`
    obtain ⟨hρu_c2, hρv_c2, hNeg_all⟩ := hNeg
    obtain ⟨hρdom, hNeg_lam⟩ := hNeg_all βs hβs hβ0_s
    have hNeg_as := hNeg_lam as ⟨by linarith only [has0], by linarith only [has0]⟩
    set ρX : H2Space as := (R10.toLpOU as (fun x => (ρu x : ℂ)), R10.toLpOU as (fun x => (ρv x : ℂ)))
    set g : H2Space as := (as : ℂ) • ρX - Ss.artOp ⟨ρX, hρdom⟩
    set resU : ℝ → ℝ := fun x => (ouRep Ds.ha g.1 |x|).re
    set resV : ℝ → ℝ := fun x => (ouRep Ds.ha g.2 |x|).re
    let rρ : SemigroupReal.augDom Ds.ha := ⟨(ρX, 0), Submodule.mem_prod.mpr ⟨hρdom, trivial⟩⟩
    obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hus.2.1 rρ as t has0 ht0
    obtain ⟨hnY_int, hnX_int, hnY_le, hnX_le⟩ := hneg βs hβs hus.2.2.2.2.2.2.1 ρu ρv hρu_c2 hρv_c2 hρdom
    have hρ_eq : (rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as = ρX := by
      change ρX + (0 : ℂ) • refColAt ν βs as = ρX; simp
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
    set B_neg : ℝ := P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)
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
      simp [rρ, ρX]
    have hY_comb : Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))) ≤
        (sc_fa.eval a₀ + sc_neg.eval a₀) * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) :=
      (hY.trans (add_le_add hY_p1 hY_p2)).trans (by linarith only [])
    have hX_comb : ‖(Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1‖ ≤
        (sc_fa.eval a₀ + sc_neg.eval a₀) * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) :=
      (hX.trans (add_le_add hX_p1 hX_p2)).trans (by linarith only [])
    rw [h0_eq] at hY_comb hX_comb
    linarith only [hY_comb, hX_comb, hsum_le]

/-- **#56 Lemma `uc8:initial` (`DynStmtR5.uc8_initial_statement'`, paper line 28453)**
chaining `#54 uc8_trick_of`, `#55 uc8_fastcol_of`, `fimiv7_spectral_statement'`,
`fimiv7_identification_statement'`, `chart_path_growth_bounds`, `uc8_trick_split_bound`,
`splitKernel_decomp_moment`, and `Need.ct17_transfer_and_moments`. -/
theorem uc8_initial_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : ∀ C, fimiv7_identification_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (htr : Need.ct17_transfer_and_moments PF) :
    uc8_initial_statement' PF ρ := by
  intro hν23 hν1 hρ hpν M₀ Ng Np ch Cf cf ηh Htarget hch hCf hcf hHt
  obtain ⟨Kstar, hKstar, hC⟩ :=
    uc8_initial_uniform PF ρ hspec hident hfive htr hν23 hν1 hρ hpν Np ch Cf cf ηh Htarget hch hCf hcf hHt
  refine ⟨Kstar, hKstar, fun C hCH hK => ?_⟩
  obtain ⟨c, N, hc, hMN⟩ := hC C hCH hK
  obtain ⟨βstar, hβ, hall⟩ := hMN M₀ Ng
  exact ⟨c, N, βstar, hc, hβ, hall⟩

end InitialLayer

end ThermoBlowup.Dyn.VIIB
