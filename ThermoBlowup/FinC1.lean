/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 1): `centralpinv4_theorem_all`, `filteredprepv6:compatibility`,
and **C1 (`filteredprepv6:theorem`, S1)** for `Φ.PF`

Delivers in namespace `ThermoBlowup.Dyn.Final.C`:
1. `finalData_centralpinv4_theorem_all`: unconditional transfer of
   `Dyn.PF.canonPF_centralpinv4_theorem_all_VI3` from `Φ.base` to `Φ.PF = Φ.base.flip Φ.σ Φ.hσ`.
2. `finalData_filteredprepv6_compatibility`: unconditional proof of
   `Dyn.VI.filteredprepv6_compatibility_statement'' Φ.PF ρ C χ` (SEAMS S3) via
   `Dyn.VI.filteredprepv6_compatibility_of`.
3. `filteredprepv6_theorem_final_of` & `filteredprepv6_theorem_final` (**C1, SEAMS S1**,
   paper line 24679): proof of `filteredprepv6_theorem_final_statement` replacing the false
   primed `rawprepv5_theorem_statement'` in `DynVI_3.filteredprepv6_theorem_of` with the
   unconditional `Dyn.V.rawprepv5_theorem_proved` (`DynV9`).
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynPF5
import ThermoBlowup.DynVI_3
import ThermoBlowup.DynV9

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.VI
open ThermoBlowup.Dyn.Final

/-! ### 1. Sign-flip transfer of `centralpinv4_theorem_all` & `filteredprepv6:compatibility` (S3) -/

/-- Sign-flip transfer of `Dyn.VI.Need.centralpinv4_theorem_all` for an arbitrary profile family. -/
theorem centralpinv4_theorem_all_flip {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β))
    (h : VI.Need.centralpinv4_theorem_all PF) :
    VI.Need.centralpinv4_theorem_all (PF.flip σ hσ) := by
  intro M hM
  obtain ⟨N, βstar, hβm, hall⟩ := h M hM
  refine ⟨N, βstar, hβm, fun β hβ hβs i hi => ?_⟩
  obtain ⟨hc, hy⟩ := hall β hβ hβs i hi
  have ha0 : 0 < refA ν β := (PF.coupled β hβ).ha
  have hσ_abs : |σ β i| = 1 := (hσ β).abs i
  constructor
  · change |((PF.five β hβ).flip (σ β) (hσ β)).pinCoeff i| ≤ _
    rw [FiveModeData.flip_pinCoeff, abs_mul, hσ_abs, one_mul]
    exact hc
  · change y0FnNorm (refA ν β) (refP ν β) M (profEvalE ν β)
      (((PF.five β hβ).flip (σ β) (hσ β)).chiU i)
      (((PF.five β hβ).flip (σ β) (hσ β)).chiV i) ≤ _
    have hcu : ((PF.five β hβ).flip (σ β) (hσ β)).chiU i =
        fun x => σ β i * (PF.five β hβ).chiU i x :=
      funext fun x => FiveModeData.flip_chiU _ _ i x
    have hcv : ((PF.five β hβ).flip (σ β) (hσ β)).chiV i =
        fun x => σ β i * (PF.five β hβ).chiV i x :=
      funext fun x => FiveModeData.flip_chiV _ _ i x
    rw [hcu, hcv, y0FnNorm_const_mul ha0, hσ_abs, one_mul]
    exact hy

/-- Unconditional transfer of `Dyn.VI.Need.centralpinv4_theorem_all` from `Φ.base` to `Φ.PF`. -/
theorem finalData_centralpinv4_theorem_all {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    VI.Need.centralpinv4_theorem_all Φ.PF :=
  Φ.PF_eq ▸ centralpinv4_theorem_all_flip Φ.base Φ.σ Φ.hσ
    (Dyn.PF.canonPF_centralpinv4_theorem_all Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

/-- Unconditional **Proposition `filteredprepv6:compatibility`** (SEAMS S3, paper line 24755)
for `Φ.PF` on any `C : CutsData`. -/
theorem finalData_filteredprepv6_compatibility {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    VI.filteredprepv6_compatibility_statement'' Φ.PF ρ C χ :=
  VI.filteredprepv6_compatibility_of Φ.PF ρ C χ
    (finalData_centralpinv4_theorem_all Φ C.M (by
      have h1 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
      have h2 : C.Kh < C.Kin := lt_trans C.hKhg C.hKin_gt_Kg
      linarith only [h1, h2, C.hM_gt_Kin]))

/-! ### 2. Local 4-term triangle inequalities (private in `DynVI_3`) -/

private lemma sqrt_xTildeNorm_sq_add_eq {a : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gwHalf a x) (Ioi 0)) :
    √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) = x2Norm (a / 2) u v := by
  have hIu : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hIv : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  unfold xTildeNorm x2Norm
  rw [Real.sq_sqrt hIu, Real.sq_sqrt hIv, ← integral_add hu hv]
  exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw]; ring)

private lemma integrableOn_poly_sq_of_envelope {b M : ℝ} {r k : ℕ} (hb : 1 ≤ b) (_hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hpt : ∀ x ≥ 0, |u x| ≤ M * (1 + x) ^ r) :
    IntegrableOn (fun x => ((1 + x) ^ k * u x) ^ 2 * gw b x) (Ioi 0) := by
  have hdom_int : IntegrableOn (fun x : ℝ => M ^ 2 * ((1 + x) ^ (2 * k + 2 * r) * gw 1 x)) (Ioi 0) := by
    let n : ℕ := 2 * k + 2 * r
    have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
    exact (h.congr_fun (fun x _ => by dsimp only [n]; rw [Real.rpow_natCast]) measurableSet_Ioi).const_mul (M ^ 2)
  refine hdom_int.mono'
    ((((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ k).aestronglyMeasurable.mul hu).pow 2).mul
      (continuous_gw b).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos b x).le)]
  have hgw : gw b x ≤ gw 1 x := by
    unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, hb]
  have hu2 : u x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * r) := by
    rw [← sq_abs (u x)]
    calc |u x| ^ 2 ≤ (M * (1 + x) ^ r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hpt x hx0) 2
      _ = M ^ 2 * (1 + x) ^ (2 * r) := by rw [mul_pow, ← pow_mul, mul_comm r 2]
  have heq : ((1 + x) ^ k * u x) ^ 2 = (1 + x) ^ (2 * k) * u x ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
  rw [heq]
  calc (1 + x) ^ (2 * k) * u x ^ 2 * gw b x
      ≤ (1 + x) ^ (2 * k) * (M ^ 2 * (1 + x) ^ (2 * r)) * gw 1 x :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu2 (by positivity)) hgw (gw_pos b x).le (by positivity)
    _ = M ^ 2 * ((1 + x) ^ (2 * k + 2 * r) * gw 1 x) := by rw [pow_add]; ring

private lemma fiveMode_chi_diff_cont {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {β : ℝ} (hβm : βmin ≤ β)
    (hSteady : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF'_c : Continuous (profF' ν β)) (hprofW'_c : Continuous (profW' ν β)) :
    let S := PF.five β hβm
    (∀ i : ModeIdx, ∀ x > 0,
      DifferentiableAt ℝ (S.chiU i) x ∧ DifferentiableAt ℝ (S.chiV i) x ∧
      DifferentiableAt ℝ (refFaU ν β) x ∧ DifferentiableAt ℝ (refFaV ν β) x) ∧
    (∀ i : ModeIdx, ContinuousOn (S.chiU i) (Ici 0) ∧ ContinuousOn (S.chiV i) (Ici 0)) := by
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  constructor
  · intro i x hx
    obtain ⟨hdU, _, hdV, _, _, _⟩ := refFa_linOpPt_eq hν0 hSteady x
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w1 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).1, hmem.1⟩
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).2, hmem.2⟩
    have hd_p1 : DifferentiableAt ℝ (S.phiU i) x := by
      have h1 : HasDerivAt (fun t => (ouRep D.ha w1 t).re) (ouRepD D.ha w1 x).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w1).2.2.1 x hx)
      have hev : S.phiU i =ᶠ[𝓝 x] fun t => (ouRep D.ha w1 t).re := by
        filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiU; rw [abs_of_pos ht]
      exact (h1.congr_of_eventuallyEq hev).differentiableAt
    have hd_p2 : DifferentiableAt ℝ (S.phiV i) x := by
      have h1 : HasDerivAt (fun t => (ouRep D.ha w2 t).re) (ouRepD D.ha w2 x).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w2).2.2.1 x hx)
      have hev : S.phiV i =ᶠ[𝓝 x] fun t => (ouRep D.ha w2 t).re := by
        filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiV; rw [abs_of_pos ht]
      exact (h1.congr_of_eventuallyEq hev).differentiableAt
    exact ⟨hd_p1.sub (hdU.differentiableAt.const_mul _), hd_p2.sub (hdV.differentiableAt.const_mul _),
      hdU.differentiableAt, hdV.differentiableAt⟩
  · intro i
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w1 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).1, hmem.1⟩
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).2, hmem.2⟩
    have hpU : ContinuousOn (S.phiU i) (Ici 0) :=
      (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w1)).1).congr
        fun x hx => by unfold FiveModeData.phiU; rw [abs_of_nonneg hx]; rfl
    have hpV : ContinuousOn (S.phiV i) (Ici 0) :=
      (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w2)).1).congr
        fun x hx => by unfold FiveModeData.phiV; rw [abs_of_nonneg hx]; rfl
    have hFaU_c : Continuous (refFaU ν β) := (continuous_id.mul hprofF'_c).neg
    have hFaV_c : Continuous (refFaV ν β) := (continuous_id.mul hprofW'_c).neg.sub continuous_const
    exact ⟨hpU.sub (continuousOn_const.mul hFaU_c.continuousOn), hpV.sub (continuousOn_const.mul hFaV_c.continuousOn)⟩

private lemma integrableOn_add_sq_gw {b : ℝ} {f1 f2 : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => f1 x ^ 2 * gw b x) (Ioi 0))
    (h2 : IntegrableOn (fun x => f2 x ^ 2 * gw b x) (Ioi 0))
    (m1 : AEStronglyMeasurable f1 (volume.restrict (Ioi 0)))
    (m2 : AEStronglyMeasurable f2 (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x => (f1 x + f2 x) ^ 2 * gw b x) (Ioi 0) :=
  ((h1.add h2).const_mul 2).mono' (((m1.add m2).pow 2).mul (continuous_gw b).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos b x).le)]
      simp only [Pi.add_apply]
      have hsq : (f1 x + f2 x) ^ 2 ≤ 2 * (f1 x ^ 2 + f2 x ^ 2) := by nlinarith [sq_nonneg (f1 x - f2 x)]
      have := mul_le_mul_of_nonneg_right hsq (gw_pos b x).le; linarith only [this]))

private lemma integrableOn_mul_sq_gw {b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2 * gw b x) (Ioi 0)) :
    IntegrableOn (fun x => (c * f x) ^ 2 * gw b x) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi

private lemma x2Norm_linComb4_le {b c2 c3 c4 : ℝ} {u1 v1 u2 v2 u3 v3 u4 v4 : ℝ → ℝ}
    (iu1 : IntegrableOn (fun x => u1 x ^ 2 * gw b x) (Ioi 0))
    (iv1 : IntegrableOn (fun x => v1 x ^ 2 * gw b x) (Ioi 0))
    (iu2 : IntegrableOn (fun x => u2 x ^ 2 * gw b x) (Ioi 0))
    (iv2 : IntegrableOn (fun x => v2 x ^ 2 * gw b x) (Ioi 0))
    (iu3 : IntegrableOn (fun x => u3 x ^ 2 * gw b x) (Ioi 0))
    (iv3 : IntegrableOn (fun x => v3 x ^ 2 * gw b x) (Ioi 0))
    (iu4 : IntegrableOn (fun x => u4 x ^ 2 * gw b x) (Ioi 0))
    (iv4 : IntegrableOn (fun x => v4 x ^ 2 * gw b x) (Ioi 0))
    (mu1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (mv1 : AEStronglyMeasurable v1 (volume.restrict (Ioi 0)))
    (mu2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (mv2 : AEStronglyMeasurable v2 (volume.restrict (Ioi 0)))
    (mu3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (mv3 : AEStronglyMeasurable v3 (volume.restrict (Ioi 0)))
    (mu4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0)))
    (mv4 : AEStronglyMeasurable v4 (volume.restrict (Ioi 0))) :
    x2Norm b (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x)
      (fun x => v1 x + c2 * v2 x + c3 * v3 x + c4 * v4 x) ≤
    x2Norm b u1 v1 + |c2| * x2Norm b u2 v2 + |c3| * x2Norm b u3 v3 + |c4| * x2Norm b u4 v4 := by
  have i12u := integrableOn_add_sq_gw iu1 (integrableOn_mul_sq_gw c2 iu2) mu1 (mu2.const_mul c2)
  have i12v := integrableOn_add_sq_gw iv1 (integrableOn_mul_sq_gw c2 iv2) mv1 (mv2.const_mul c2)
  have i123u := integrableOn_add_sq_gw i12u (integrableOn_mul_sq_gw c3 iu3) (mu1.add (mu2.const_mul c2)) (mu3.const_mul c3)
  have i123v := integrableOn_add_sq_gw i12v (integrableOn_mul_sq_gw c3 iv3) (mv1.add (mv2.const_mul c2)) (mv3.const_mul c3)
  have s3 := x2Norm_add_le i123u i123v (integrableOn_mul_sq_gw c4 iu4) (integrableOn_mul_sq_gw c4 iv4)
    ((mu1.add (mu2.const_mul c2)).add (mu3.const_mul c3))
    ((mv1.add (mv2.const_mul c2)).add (mv3.const_mul c3)) (mu4.const_mul c4) (mv4.const_mul c4)
  have s2 := x2Norm_add_le i12u i12v (integrableOn_mul_sq_gw c3 iu3) (integrableOn_mul_sq_gw c3 iv3)
    (mu1.add (mu2.const_mul c2)) (mv1.add (mv2.const_mul c2)) (mu3.const_mul c3) (mv3.const_mul c3)
  have s1 := x2Norm_add_le iu1 iv1 (integrableOn_mul_sq_gw c2 iu2) (integrableOn_mul_sq_gw c2 iv2)
    mu1 mv1 (mu2.const_mul c2) (mv2.const_mul c2)
  rw [x2Norm_const_mul] at s1 s2 s3
  linarith only [s1, s2, s3]

private lemma prepFnNorm_linComb4_le {a P H Jsp K c2 c3 c4 M1 M2 M3 M4 : ℝ}
    (hP0 : 0 ≤ P) (hJsp : 4 ≤ Jsp) (hcut : 0 ≤ 1 + (K * Real.log P - innerC0) / P)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4)
    {u1 v1 u2 v2 u3 v3 u4 v4 : ℝ → ℝ}
    (iu1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0))
    (iv1 : IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0))
    (iu2 : IntegrableOn (fun x => u2 x ^ 2 * gw a x) (Ioi 0))
    (iv2 : IntegrableOn (fun x => v2 x ^ 2 * gw a x) (Ioi 0))
    (iu3 : IntegrableOn (fun x => u3 x ^ 2 * gw a x) (Ioi 0))
    (iv3 : IntegrableOn (fun x => v3 x ^ 2 * gw a x) (Ioi 0))
    (iu4 : IntegrableOn (fun x => u4 x ^ 2 * gw a x) (Ioi 0))
    (iv4 : IntegrableOn (fun x => v4 x ^ 2 * gw a x) (Ioi 0))
    (mu1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (mv1 : AEStronglyMeasurable v1 (volume.restrict (Ioi 0)))
    (mu2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (mv2 : AEStronglyMeasurable v2 (volume.restrict (Ioi 0)))
    (mu3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (mv3 : AEStronglyMeasurable v3 (volume.restrict (Ioi 0)))
    (mu4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0)))
    (mv4 : AEStronglyMeasurable v4 (volume.restrict (Ioi 0)))
    (e1 : ∀ x ≥ 0, |u1 x| + |v1 x| ≤ M1 * (1 + x) ^ 4)
    (e2 : ∀ x ≥ 0, |u2 x| + |v2 x| ≤ M2 * (1 + x) ^ 4)
    (e3 : ∀ x ≥ 0, |u3 x| + |v3 x| ≤ M3 * (1 + x) ^ 4)
    (e4 : ∀ x ≥ 0, |u4 x| + |v4 x| ≤ M4 * (1 + x) ^ 4) :
    prepFnNorm a P H Jsp K (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x)
      (fun x => v1 x + c2 * v2 x + c3 * v3 x + c4 * v4 x) ≤
    prepFnNorm a P H Jsp K u1 v1 + |c2| * prepFnNorm a P H Jsp K u2 v2 +
      |c3| * prepFnNorm a P H Jsp K u3 v3 + |c4| * prepFnNorm a P H Jsp K u4 v4 := by
  have hbdd : ∀ {f1 f2 : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ x ≥ 0, |f1 x| + |f2 x| ≤ M * (1 + x) ^ 4) →
      BddAbove ((fun x => |f1 x| + |f2 x|) '' Icc 0 3) ∧
      BddAbove ((fun x => (1 + x) ^ (-Jsp) * |f1 x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    intro f1 f2 M hM hpt
    refine ⟨⟨M * 4 ^ 4, ?_⟩, ⟨M, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hpt x hx.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 4) hM)
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hcut.trans hx
      have hf1 : |f1 x| ≤ M * (1 + x) ^ 4 := le_trans (by linarith only [abs_nonneg (f2 x)]) (hpt x hx0)
      have hpow : (1 + x) ^ (-Jsp) * (1 + x) ^ 4 ≤ 1 := by
        rw [← Real.rpow_natCast (1 + x) 4, ← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by push_cast; linarith only [hJsp])
      calc (1 + x) ^ (-Jsp) * |f1 x| ≤ (1 + x) ^ (-Jsp) * (M * (1 + x) ^ 4) :=
            mul_le_mul_of_nonneg_left hf1 (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = M * ((1 + x) ^ (-Jsp) * (1 + x) ^ 4) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hpow hM
        _ = M := mul_one _
  have i12u := integrableOn_add_sq_gw iu1 (integrableOn_mul_sq_gw c2 iu2) mu1 (mu2.const_mul c2)
  have i12v := integrableOn_add_sq_gw iv1 (integrableOn_mul_sq_gw c2 iv2) mv1 (mv2.const_mul c2)
  have i123u := integrableOn_add_sq_gw i12u (integrableOn_mul_sq_gw c3 iu3) (mu1.add (mu2.const_mul c2)) (mu3.const_mul c3)
  have i123v := integrableOn_add_sq_gw i12v (integrableOn_mul_sq_gw c3 iv3) (mv1.add (mv2.const_mul c2)) (mv3.const_mul c3)
  have b1 := hbdd (f1 := u1) (f2 := v1) hM1 e1
  have b2 := hbdd (f1 := fun x => c2 * u2 x) (f2 := fun x => c2 * v2 x) (mul_nonneg (abs_nonneg c2) hM2) fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (e2 x hx) (abs_nonneg c2)).trans_eq (by ring)
  have b3 := hbdd (f1 := fun x => c3 * u3 x) (f2 := fun x => c3 * v3 x) (mul_nonneg (abs_nonneg c3) hM3) fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (e3 x hx) (abs_nonneg c3)).trans_eq (by ring)
  have b4 := hbdd (f1 := fun x => c4 * u4 x) (f2 := fun x => c4 * v4 x) (mul_nonneg (abs_nonneg c4) hM4) fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (e4 x hx) (abs_nonneg c4)).trans_eq (by ring)
  have b12 := hbdd (f1 := fun x => u1 x + c2 * u2 x) (f2 := fun x => v1 x + c2 * v2 x)
    (add_nonneg hM1 (mul_nonneg (abs_nonneg c2) hM2)) fun x hx => by
    have t1 := abs_add_le (u1 x) (c2 * u2 x); have t2 := abs_add_le (v1 x) (c2 * v2 x)
    rw [abs_mul] at t1 t2
    have := add_le_add (e1 x hx) (mul_le_mul_of_nonneg_left (e2 x hx) (abs_nonneg c2))
    linarith only [t1, t2, this]
  have b123 := hbdd (f1 := fun x => u1 x + c2 * u2 x + c3 * u3 x) (f2 := fun x => v1 x + c2 * v2 x + c3 * v3 x)
    (add_nonneg (add_nonneg hM1 (mul_nonneg (abs_nonneg c2) hM2)) (mul_nonneg (abs_nonneg c3) hM3)) fun x hx => by
    have t1 := abs_add_le (u1 x + c2 * u2 x) (c3 * u3 x); have t2 := abs_add_le (u1 x) (c2 * u2 x)
    have s1 := abs_add_le (v1 x + c2 * v2 x) (c3 * v3 x); have s2 := abs_add_le (v1 x) (c2 * v2 x)
    rw [abs_mul] at t1 t2 s1 s2
    have := add_le_add (add_le_add (e1 x hx) (mul_le_mul_of_nonneg_left (e2 x hx) (abs_nonneg c2)))
      (mul_le_mul_of_nonneg_left (e3 x hx) (abs_nonneg c3))
    linarith only [t1, t2, s1, s2, this]
  have s3 := prepFnNorm_add_le (H := H) hP0 i123u i123v (integrableOn_mul_sq_gw c4 iu4) (integrableOn_mul_sq_gw c4 iv4)
    ((mu1.add (mu2.const_mul c2)).add (mu3.const_mul c3))
    ((mv1.add (mv2.const_mul c2)).add (mv3.const_mul c3)) (mu4.const_mul c4) (mv4.const_mul c4)
    b123.1 b4.1 b123.2 b4.2 hcut
  have s2 := prepFnNorm_add_le (H := H) hP0 i12u i12v (integrableOn_mul_sq_gw c3 iu3) (integrableOn_mul_sq_gw c3 iv3)
    (mu1.add (mu2.const_mul c2)) (mv1.add (mv2.const_mul c2)) (mu3.const_mul c3) (mv3.const_mul c3)
    b12.1 b3.1 b12.2 b3.2 hcut
  have s1 := prepFnNorm_add_le (H := H) hP0 iu1 iv1 (integrableOn_mul_sq_gw c2 iu2) (integrableOn_mul_sq_gw c2 iv2)
    mu1 mv1 (mu2.const_mul c2) (mv2.const_mul c2) b1.1 b2.1 b1.2 b2.2 hcut
  rw [prepFnNorm_const_mul hP0] at s1 s2 s3
  linarith only [s1, s2, s3]

private lemma y0FnNorm_linComb4_le {a P M c2 c3 c4 : ℝ} {E u1 v1 u2 v2 u3 v3 u4 v4 : ℝ → ℝ}
    (ha0 : 0 < a) (hP0 : 0 < P)
    (cu1 : ContinuousOn u1 (Ici 0)) (cv1 : ContinuousOn v1 (Ici 0))
    (cu2 : ContinuousOn u2 (Ici 0)) (cv2 : ContinuousOn v2 (Ici 0))
    (cu3 : ContinuousOn u3 (Ici 0)) (cv3 : ContinuousOn v3 (Ici 0))
    (cu4 : ContinuousOn u4 (Ici 0)) (cv4 : ContinuousOn v4 (Ici 0))
    (ie1 : IntegrableOn (fun x => (√(E x) * u1 x) ^ 2 * gw a x) (Ioi 0))
    (ie2 : IntegrableOn (fun x => (√(E x) * u2 x) ^ 2 * gw a x) (Ioi 0))
    (ie3 : IntegrableOn (fun x => (√(E x) * u3 x) ^ 2 * gw a x) (Ioi 0))
    (ie4 : IntegrableOn (fun x => (√(E x) * u4 x) ^ 2 * gw a x) (Ioi 0))
    (me1 : AEStronglyMeasurable (fun x => √(E x) * u1 x) (volume.restrict (Ioi 0)))
    (me2 : AEStronglyMeasurable (fun x => √(E x) * u2 x) (volume.restrict (Ioi 0)))
    (me3 : AEStronglyMeasurable (fun x => √(E x) * u3 x) (volume.restrict (Ioi 0)))
    (me4 : AEStronglyMeasurable (fun x => √(E x) * u4 x) (volume.restrict (Ioi 0))) :
    y0FnNorm a P M E (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x)
      (fun x => v1 x + c2 * v2 x + c3 * v3 x + c4 * v4 x) ≤
    y0FnNorm a P M E u1 v1 + |c2| * y0FnNorm a P M E u2 v2 +
      |c3| * y0FnNorm a P M E u3 v3 + |c4| * y0FnNorm a P M E u4 v4 := by
  have hbdd : ∀ {f1 f2 : ℝ → ℝ}, ContinuousOn f1 (Ici 0) → ContinuousOn f2 (Ici 0) →
      BddAbove ((fun x => max |f1 x| |f2 x|) '' stripSet P M) := fun h1 h2 =>
    ((isCompact_stripSet hP0).image_of_continuousOn
      (continuous_sup.comp_continuousOn ((h1.mono (fun x (hx : x ∈ stripSet P M) => hx.1)).abs.prodMk
        (h2.mono (fun x (hx : x ∈ stripSet P M) => hx.1)).abs))).bddAbove
  have iE_mul : ∀ (c : ℝ) {f : ℝ → ℝ},
      IntegrableOn (fun x => (√(E x) * f x) ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => (√(E x) * (c * f x)) ^ 2 * gw a x) (Ioi 0) := by
    intro c f hf
    exact IntegrableOn.congr_fun (hf.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi
  have iE_add : ∀ {f1 f2 : ℝ → ℝ},
      IntegrableOn (fun x => (√(E x) * f1 x) ^ 2 * gw a x) (Ioi 0) →
      IntegrableOn (fun x => (√(E x) * f2 x) ^ 2 * gw a x) (Ioi 0) →
      AEStronglyMeasurable (fun x => √(E x) * f1 x) (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable (fun x => √(E x) * f2 x) (volume.restrict (Ioi 0)) →
      IntegrableOn (fun x => (√(E x) * (f1 x + f2 x)) ^ 2 * gw a x) (Ioi 0) := fun h1 h2 m1 m2 =>
    (integrableOn_add_sq_gw h1 h2 m1 m2).congr_fun (fun x _ => by ring) measurableSet_Ioi
  have me2s : AEStronglyMeasurable (fun x => √(E x) * (c2 * u2 x)) (volume.restrict (Ioi 0)) :=
    (me2.const_mul c2).congr (ae_of_all _ fun x => by ring)
  have me3s : AEStronglyMeasurable (fun x => √(E x) * (c3 * u3 x)) (volume.restrict (Ioi 0)) :=
    (me3.const_mul c3).congr (ae_of_all _ fun x => by ring)
  have me4s : AEStronglyMeasurable (fun x => √(E x) * (c4 * u4 x)) (volume.restrict (Ioi 0)) :=
    (me4.const_mul c4).congr (ae_of_all _ fun x => by ring)
  have me12 : AEStronglyMeasurable (fun x => √(E x) * (u1 x + c2 * u2 x)) (volume.restrict (Ioi 0)) :=
    (me1.add me2s).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have me123 : AEStronglyMeasurable (fun x => √(E x) * (u1 x + c2 * u2 x + c3 * u3 x)) (volume.restrict (Ioi 0)) :=
    (me12.add me3s).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have ie12 := iE_add ie1 (iE_mul c2 ie2) me1 me2s
  have ie123 := iE_add ie12 (iE_mul c3 ie3) me12 me3s
  have s3 := y0FnNorm_add_le (u₁ := fun x => u1 x + c2 * u2 x + c3 * u3 x) (v₁ := fun x => v1 x + c2 * v2 x + c3 * v3 x)
    (u₂ := fun x => c4 * u4 x) (v₂ := fun x => c4 * v4 x) ha0
    (hbdd ((cu1.add (continuousOn_const.mul cu2)).add (continuousOn_const.mul cu3))
      ((cv1.add (continuousOn_const.mul cv2)).add (continuousOn_const.mul cv3)))
    (hbdd (continuousOn_const.mul cu4) (continuousOn_const.mul cv4))
    ie123 (iE_mul c4 ie4) me123 me4s
  have s2 := y0FnNorm_add_le (u₁ := fun x => u1 x + c2 * u2 x) (v₁ := fun x => v1 x + c2 * v2 x)
    (u₂ := fun x => c3 * u3 x) (v₂ := fun x => c3 * v3 x) ha0
    (hbdd (cu1.add (continuousOn_const.mul cu2)) (cv1.add (continuousOn_const.mul cv2)))
    (hbdd (continuousOn_const.mul cu3) (continuousOn_const.mul cv3))
    ie12 (iE_mul c3 ie3) me12 me3s
  have s1 := y0FnNorm_add_le (u₁ := u1) (v₁ := v1)
    (u₂ := fun x => c2 * u2 x) (v₂ := fun x => c2 * v2 x) ha0
    (hbdd cu1 cv1) (hbdd (continuousOn_const.mul cu2) (continuousOn_const.mul cv2))
    ie1 (iE_mul c2 ie2) me1 me2s
  rw [y0FnNorm_const_mul ha0] at s1 s2 s3
  linarith only [s1, s2, s3]

private lemma xNuMass_linComb4_le {a ν c2 c3 c4 : ℝ} {u1 u2 u3 u4 : ℝ → ℝ}
    (i1 : IntegrableOn (fun x => |u1 x| * gwNu a ν x) (Ioi 0))
    (i2 : IntegrableOn (fun x => |u2 x| * gwNu a ν x) (Ioi 0))
    (i3 : IntegrableOn (fun x => |u3 x| * gwNu a ν x) (Ioi 0))
    (i4 : IntegrableOn (fun x => |u4 x| * gwNu a ν x) (Ioi 0))
    (m1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (m2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (m3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (m4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0))) :
    xNuMass a ν (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x) ≤
    xNuMass a ν u1 + |c2| * xNuMass a ν u2 + |c3| * xNuMass a ν u3 + |c4| * xNuMass a ν u4 := by
  have hmul : ∀ (c : ℝ) {f : ℝ → ℝ}, IntegrableOn (fun x => |f x| * gwNu a ν x) (Ioi 0) →
      IntegrableOn (fun x => |c * f x| * gwNu a ν x) (Ioi 0) := by
    intro c f hf
    exact IntegrableOn.congr_fun (hf.const_mul |c|) (fun x _ => by rw [abs_mul]; ring) measurableSet_Ioi
  have hadd : ∀ {f1 f2 : ℝ → ℝ}, IntegrableOn (fun x => |f1 x| * gwNu a ν x) (Ioi 0) →
      IntegrableOn (fun x => |f2 x| * gwNu a ν x) (Ioi 0) →
      AEStronglyMeasurable f1 (volume.restrict (Ioi 0)) →
      AEStronglyMeasurable f2 (volume.restrict (Ioi 0)) →
      IntegrableOn (fun x => |f1 x + f2 x| * gwNu a ν x) (Ioi 0) := fun {f1 f2} h1 h2 mf1 mf2 =>
    (h1.add h2).mono' ((mf1.add mf2).norm.mul (by unfold gwNu; fun_prop : Continuous (gwNu a ν)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        have hgw : 0 < gwNu a ν x := Real.exp_pos _
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hgw.le)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_right (abs_add_le (f1 x) (f2 x)) hgw.le; linarith only [this]))
  have i12 := hadd i1 (hmul c2 i2) m1 (m2.const_mul c2)
  have i123 := hadd i12 (hmul c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s3 := xNuMass_add_le i123 (hmul c4 i4) ((m1.add (m2.const_mul c2)).add (m3.const_mul c3)) (m4.const_mul c4)
  have s2 := xNuMass_add_le i12 (hmul c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s1 := xNuMass_add_le i1 (hmul c2 i2) m1 (m2.const_mul c2)
  rw [xNuMass_const_mul] at s1 s2 s3
  linarith only [s1, s2, s3]

private lemma xNorm_linComb4_le {b c2 c3 c4 : ℝ} {u1 u2 u3 u4 : ℝ → ℝ}
    (i1 : IntegrableOn (fun x => u1 x ^ 2 * gw b x) (Ioi 0))
    (i2 : IntegrableOn (fun x => u2 x ^ 2 * gw b x) (Ioi 0))
    (i3 : IntegrableOn (fun x => u3 x ^ 2 * gw b x) (Ioi 0))
    (i4 : IntegrableOn (fun x => u4 x ^ 2 * gw b x) (Ioi 0))
    (m1 : AEStronglyMeasurable u1 (volume.restrict (Ioi 0)))
    (m2 : AEStronglyMeasurable u2 (volume.restrict (Ioi 0)))
    (m3 : AEStronglyMeasurable u3 (volume.restrict (Ioi 0)))
    (m4 : AEStronglyMeasurable u4 (volume.restrict (Ioi 0))) :
    xNorm b (fun x => u1 x + c2 * u2 x + c3 * u3 x + c4 * u4 x) ≤
    xNorm b u1 + |c2| * xNorm b u2 + |c3| * xNorm b u3 + |c4| * xNorm b u4 := by
  have i12 := integrableOn_add_sq_gw i1 (integrableOn_mul_sq_gw c2 i2) m1 (m2.const_mul c2)
  have i123 := integrableOn_add_sq_gw i12 (integrableOn_mul_sq_gw c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s3 := xNorm_add_le i123 (integrableOn_mul_sq_gw c4 i4) ((m1.add (m2.const_mul c2)).add (m3.const_mul c3)) (m4.const_mul c4)
  have s2 := xNorm_add_le i12 (integrableOn_mul_sq_gw c3 i3) (m1.add (m2.const_mul c2)) (m3.const_mul c3)
  have s1 := xNorm_add_le i1 (integrableOn_mul_sq_gw c2 i2) m1 (m2.const_mul c2)
  rw [xNorm_const_mul] at s1 s2 s3
  linarith only [s1, s2, s3]

/-! ### 3. C1: Repaired Theorem `filteredprepv6:theorem` (SEAMS S1, paper line 24679) -/

set_option maxHeartbeats 4000000 in
/-- **C1 (`filteredprepv6:theorem`, SEAMS S1, paper line 24679)** for any profile family `PF`
given `Dyn.VI.Need.centralpinv4_theorem_all PF`, unconditionally discharging `rawprepv5:theorem`
via `Dyn.V.rawprepv5_theorem_proved`. -/
theorem filteredprepv6_theorem_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hpin : VI.Need.centralpinv4_theorem_all PF) :
    filteredprepv6_theorem_final_statement PF ρ C χ := by
  intro hpν hKin hχ M₀ Ng Nδ Nn Ngi Nd Cstar CF S0 Ccap hCstar hCF hS0 hCcap
  by_cases hρ2 : 2 ≤ ρ
  · have hν1 : 1 / 2 ≤ ν := PF.hν1
    have hν2 : ν < 1 := PF.hν2
    have hν0 : 0 < ν := by linarith only [hν1]
    have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
    have hKin_DFa : 20 * (C.H + 3) + 6 ≤ C.Kin := by linarith only [C.hH, hKin]
    -- Gather all five upstream bundles (using unconditional `Dyn.V.rawprepv5_theorem_proved`!)
    obtain ⟨N_raw, β_raw, _, hraw_q⟩ :=
      Dyn.V.rawprepv5_theorem_proved ν ρ C χ hν1 hν2 hρ2 hpν hχ
        M₀ Ng Nδ Nn Ngi Cstar CF S0 Ccap hCstar hCF hS0 hCcap
    obtain ⟨N_pin, β_pin, hβpin_m, hpin_q⟩ := filteredprepv6_pinned_core PF C hpin hKin
    obtain ⟨N_col, β_col, hβcol_m, hcol_bd⟩ := filteredprepv6_columns_of PF C (hpin C.M (by
      have h1 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
      have h2 : C.Kh < C.Kin := lt_trans C.hKhg C.hKin_gt_Kg
      linarith only [h1, h2, C.hM_gt_Kin]))
    obtain ⟨N_res, β_res, hβres_m, hres_bd⟩ :=
      filteredprepv6_rawreserve_of PF ρ C χ hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
    obtain ⟨N_Fa, β_Fa, _, hFa_q⟩ := DFa_global_bounds hν1 hν2 C hKin_DFa
    obtain ⟨β_S, hSt⟩ := steady_profile_family canonColdFamily
    obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
    obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
    obtain ⟨β_N, hN⟩ := mZero_neumann canonColdFamily
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, β_dir, _, hdir⟩ :=
      fiveMode_identify_central PF (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
    obtain ⟨β_a, hβa⟩ := eventually_atTop.mp
      ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop (max 800 (40 + 10 * |innerC0|)))
    -- Build unified `PosPoly` `N_tot`
    set N_base : PosPoly := N_raw.add (N_pin.add (N_col.add (N_res.add N_Fa)))
    set N_nu : PosPoly := N_raw.add ((N_res.mul N_pin).add (Nd.mul N_Fa))
    set N_tot : PosPoly := N_base.add N_nu
    set βstar : ℝ := max (max (max β_raw β_pin) (max β_col β_res))
      (max (max (max β_Fa β_S) (max β_Z β_A)) (max (max β_N β_dir) β_a))
    have hβstar_m : βmin ≤ βstar :=
      le_trans hβpin_m (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    refine ⟨N_tot, βstar, hβstar_m, fun q => ?_⟩
    obtain ⟨Nq_raw, hraw_body⟩ := hraw_q q
    obtain ⟨Nq_pin, hpin_body⟩ := hpin_q q
    obtain ⟨Nq_Fa, hFa_body⟩ := hFa_q q
    set Nq_tot : PosPoly := Nq_raw.add (Nq_pin.add Nq_Fa)
    refine ⟨Nq_tot, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hβm_all hG hH2 hwide hinit_c hinit_s hinit_h s hs hβm => ?_⟩
    -- Unpack `β` thresholds at `s`
    have hβ_ge : βstar ≤ y.β s := hβ₀.trans (beta_mono_of_chartCtx_gauge hctx hG s hs)
    have hL := le_trans (le_max_left _ _) hβ_ge
    have hR := le_trans (le_max_right _ _) hβ_ge
    have b_raw0 : β_raw ≤ y.β s₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hβ₀)
    have b_pin : β_pin ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have b_col : β_col ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have b_res0 : β_res ≤ y.β s₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ₀)
    have hRL := le_trans (le_max_left _ _) hR
    have hRR := le_trans (le_max_right _ _) hR
    have b_Fa : β_Fa ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
    have b_S : β_S ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
    have b_Z : β_Z ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
    have b_A : β_A ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
    have b_N : β_N ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
    have b_dir : β_dir ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
    have b_a : β_a ≤ y.β s := le_trans (le_max_right _ _) hRR
    dsimp only
    set ys := y.state s
    set β := y.β s
    set a := refA ν β
    set P := refP ν β
    set μ := refMu ν β
    set Δ := deltaScale M₀ ρ a β
    set qw := ys.modeQ PF ρ χ F T hβm .weak
    set qa := ys.modeQ PF ρ χ F T hβm .amp
    set Qcoef := |qw| + |qa|
    set d := ys.gaugeG PF ρ χ F T hβm
    set frakB := 1 + Qcoef / (P * Δ) + P * |d| / Δ
    set Vu := ys.cutVu ν ρ χ F
    set Vv := ys.cutVv ν ρ χ T
    set Wu := ys.filtWu PF ρ χ F T hβm
    set Wv := ys.filtWv PF ρ χ F T hβm
    set DVu := dilOp Vu
    set DVv := dilOp Vv
    set DWu := dilOp Wu
    set DWv := dilOp Wv
    set gu := fun x => DWu x / (P * Δ)
    set gv := fun x => DWv x / (P * Δ)
    set gVu := fun x => DVu x / (P * Δ)
    set gVv := fun x => DVv x / (P * Δ)
    set D := PF.coupled β hβm
    set S := PF.five β hβm
    -- Instantiate the five upstream results at `s`
    obtain ⟨hraw_prep, _, _, hraw_mass, hraw_norm, hraw_env, hraw_momq⟩ :=
      hraw_body F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ b_raw0 hG hH2 hwide hinit_c hinit_s hinit_h s hs
    obtain ⟨hDw_cU, hDw_cV, hDw_iu, hDw_iv, hDw_im, hDw_in, hDw_prep, hDw_momq, hDw_env, _, _, hDw_mass, hDw_norm⟩ :=
      hpin_body β hβm b_pin .weak (by simp [centralModes])
    obtain ⟨hDa_cU, hDa_cV, hDa_iu, hDa_iv, hDa_im, hDa_in, hDa_prep, hDa_momq, hDa_env, _, _, hDa_mass, hDa_norm⟩ :=
      hpin_body β hβm b_pin .amp (by simp [centralModes])
    obtain ⟨hcol_chi, hcol_Fa_env, hcol_Fa_xt, hcol_Fa_y0⟩ := hcol_bd β hβm b_col
    obtain ⟨hcol_wk_env, hcol_wk_xt, hcol_wk_y0⟩ := hcol_chi .weak (by simp [centralModes])
    obtain ⟨hcol_amp_env, hcol_amp_xt, hcol_amp_y0⟩ := hcol_chi .amp (by simp [centralModes])
    obtain ⟨hres_env, hres_x2xt, hres_Q⟩ := hres_bd F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ b_res0 hβm_all hG hH2 s hs hβm
    obtain ⟨hDFa_cU, hDFa_cV, hDFa_prep, hDFa_momq, hDFa_env, hDFa_im, hDFa_in, hDFa_mass, hDFa_norm⟩ :=
      hFa_body β b_Fa
    -- Profile facts at `β`
    have hSteady := hSt β b_S ν hνI
    obtain ⟨hyZ, hyG⟩ := hZ β b_Z ν hνI
    have F_asm := hA β b_A ν hνI _ hyZ hyG
    obtain ⟨hf'0, hw'0⟩ := hN β b_N ν hνI
    obtain ⟨Ps, _, _, hPs0, hPsP, _, _, _, _, _, hDir, _⟩ := hdir β hβm b_dir
    have ha_ge := hβa β b_a
    have ha800 : 800 ≤ a := le_trans (le_max_left _ _) ha_ge
    have ha0 : 0 < a := by linarith only [ha800]
    have hP0 : 0 < P := Pstar_pos ha0
    have hPsl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
    have hPs_hi : Ps ≤ 21 / 20 * P := by
      have h1 := (abs_le.mp hPsP).2; rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1; linarith only [h1]
    have hP1 : 1 ≤ P := by linarith only [hPs_hi, hPsl]
    have hP2_pos : 0 < P ^ 2 := sq_pos_of_pos hP0
    have hβ_pos : 0 < β := F_asm.hβ
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ_pos _)
    have hPΔ_pos : 0 < P * Δ := mul_pos hP0 hΔ_pos
    have hμ0 : 0 < μ := F_asm.hμ.1
    have hQ0 : 0 ≤ Qcoef := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcut_nonneg : 0 ≤ 1 + (C.Kin * Real.log P - innerC0) / P := by
      have hlogPs_lo : a / 3 ≤ Real.log Ps := by
        have := Real.log_le_log (Real.exp_pos _) hDir.hPa.1; rwa [Real.log_exp] at this
      have hlogP_lo : a / 3 - 1 ≤ Real.log P := by
        have h1 : Ps ≤ 2 * P := by linarith only [hPs_hi, hP0]
        have h2 := Real.log_le_log hPs0 h1
        rw [Real.log_mul two_ne_zero hP0.ne'] at h2
        linarith only [h2, Real.log_le_sub_one_of_pos two_pos, hlogPs_lo]
      have ha40 : 40 + 10 * |innerC0| ≤ a := le_trans (le_max_right _ _) ha_ge
      have h1 : 0 ≤ C.Kin * Real.log P - innerC0 := by
        have hc := innerC0_bounds
        have hK1 : 1 ≤ C.Kin := by linarith only [hKin, C.hH]
        nlinarith only [hK1, hlogP_lo, ha40, hc.2, abs_nonneg innerC0]
      linarith only [div_nonneg h1 hP0.le]
    -- `Vu, Vv` are `C¹` on `ℝ`, hence `DVu, DVv` are continuous on `ℝ`
    obtain ⟨hF_c1, hT_c1⟩ := contDiff_one_FT_of_chartCtx hctx hF₀ hT₀ hs
    obtain ⟨hprofF_d, hprofF'_c, hprofW_d, hprofW'_c⟩ := profF_profW_hasDerivAt F_asm.ode hf'0 hw'0
    have hVu_d : ∀ x : ℝ, DifferentiableAt ℝ Vu x := by
      intro x
      have h1 : DifferentiableAt ℝ (fun t => χ (ys.lam ρ * t)) x :=
        (hχ.1.differentiable (by simp) _).comp x ((differentiableAt_id).const_mul _)
      have h2 : DifferentiableAt ℝ (ys.rawZu ν ρ F) x :=
        (((hF_c1.differentiable one_ne_zero _).comp x ((differentiableAt_id).const_mul _)).const_mul _).sub
          (hprofF_d x).differentiableAt
      exact h1.mul h2
    have hVv_d : ∀ x : ℝ, DifferentiableAt ℝ Vv x := by
      intro x
      have h1 : DifferentiableAt ℝ (fun t => χ (ys.lam ρ * t)) x :=
        (hχ.1.differentiable (by simp) _).comp x ((differentiableAt_id).const_mul _)
      have h2 : DifferentiableAt ℝ (ys.rawZv ν ρ T) x :=
        ((((((hT_c1.differentiable one_ne_zero _).comp x ((differentiableAt_id).const_mul _)).sub
          (differentiableAt_const _)).const_mul _).sub (hprofW_d x).differentiableAt).add (differentiableAt_const _))
      exact h1.mul h2
    have hVu_c1 : ContDiff ℝ 1 Vu := by
      have hF_sc : ContDiff ℝ 1 (fun t => ys.q * ν * F (y.τ s) (ys.lam ρ * t)) :=
        contDiff_const.mul (hF_c1.comp (contDiff_const.mul contDiff_id))
      have hpf : ContDiff ℝ 1 (profF ν β) :=
        contDiff_one_iff_deriv.mpr ⟨fun x => (hprofF_d x).differentiableAt,
          by convert hprofF'_c using 1; funext x; exact (hprofF_d x).deriv⟩
      exact ((hχ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.mul contDiff_id)).mul (hF_sc.sub hpf)
    have hVv_c1 : ContDiff ℝ 1 Vv := by
      have hT_sc : ContDiff ℝ 1 (fun t => ys.q * (T (y.τ s) (ys.lam ρ * t) - ys.Theta ρ)) :=
        contDiff_const.mul ((hT_c1.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
      have hpw : ContDiff ℝ 1 (profW ν β) :=
        contDiff_one_iff_deriv.mpr ⟨fun x => (hprofW_d x).differentiableAt,
          by convert hprofW'_c using 1; funext x; exact (hprofW_d x).deriv⟩
      exact ((hχ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.mul contDiff_id)).mul
        ((hT_sc.sub hpw).add contDiff_const)
    have hDVu_cont : Continuous DVu := (continuous_id.mul (hVu_c1.continuous_deriv le_rfl)).neg
    have hDVv_cont : Continuous DVv := (continuous_id.mul (hVv_c1.continuous_deriv le_rfl)).neg
    -- Exact pointwise linear combination identities for `W = V - qw χ_w - qa χ_a + d F_a` and `DW`
    have hWu_eq : ∀ x : ℝ, Wu x = Vu x + (-qw) * S.chiU .weak x + (-qa) * S.chiU .amp x + d * refFaU ν β x := by
      intro x
      have hW_def : Wu x = Vu x + ys.b * refFaU ν β x -
          qw * S.phiU .weak x - qa * S.phiU .amp x - ys.k * refFaU ν β x := rfl
      have hcw_def : S.chiU .weak x = S.phiU .weak x - S.pinCoeff .weak * refFaU ν β x := rfl
      have hca_def : S.chiU .amp x = S.phiU .amp x - S.pinCoeff .amp * refFaU ν β x := rfl
      have hd_eq : d = ys.b - ys.k - (S.pinCoeff .weak * qw + S.pinCoeff .amp * qa) := rfl
      rw [hW_def, hcw_def, hca_def, hd_eq]; ring
    have hWv_eq : ∀ x : ℝ, Wv x = Vv x + (-qw) * S.chiV .weak x + (-qa) * S.chiV .amp x + d * refFaV ν β x := by
      intro x
      have hW_def : Wv x = Vv x + ys.b * refFaV ν β x -
          qw * S.phiV .weak x - qa * S.phiV .amp x - ys.k * refFaV ν β x := rfl
      have hcw_def : S.chiV .weak x = S.phiV .weak x - S.pinCoeff .weak * refFaV ν β x := rfl
      have hca_def : S.chiV .amp x = S.phiV .amp x - S.pinCoeff .amp * refFaV ν β x := rfl
      have hd_eq : d = ys.b - ys.k - (S.pinCoeff .weak * qw + S.pinCoeff .amp * qa) := rfl
      rw [hW_def, hcw_def, hca_def, hd_eq]; ring
    obtain ⟨hchi_diff_all, hchi_cont_all⟩ := fiveMode_chi_diff_cont PF hβm hSteady hprofF'_c hprofW'_c
    have hchi_diff : ∀ i ∈ centralModes, ∀ x > 0,
        DifferentiableAt ℝ (S.chiU i) x ∧ DifferentiableAt ℝ (S.chiV i) x ∧
        DifferentiableAt ℝ (refFaU ν β) x ∧ DifferentiableAt ℝ (refFaV ν β) x :=
      fun i _ x hx => hchi_diff_all i x hx
    have hDW_eq : ∀ x ≥ 0,
        DWu x = DVu x + (-qw) * dilOp (S.chiU .weak) x + (-qa) * dilOp (S.chiU .amp) x + d * dilOp (refFaU ν β) x ∧
        DWv x = DVv x + (-qw) * dilOp (S.chiV .weak) x + (-qa) * dilOp (S.chiV .amp) x + d * dilOp (refFaV ν β) x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [DWu, DWv, DVu, DVv, dilOp]
      · obtain ⟨hcwU, hcwV, hFaU_d, hFaV_d⟩ := hchi_diff .weak (by simp [centralModes]) x hxpos
        obtain ⟨hcaU, hcaV, _, _⟩ := hchi_diff .amp (by simp [centralModes]) x hxpos
        have hWu_fun : Wu = fun t => Vu t + (-qw) * S.chiU .weak t + (-qa) * S.chiU .amp t + d * refFaU ν β t :=
          funext hWu_eq
        have hWv_fun : Wv = fun t => Vv t + (-qw) * S.chiV .weak t + (-qa) * S.chiV .amp t + d * refFaV ν β t :=
          funext hWv_eq
        have hdU : HasDerivAt Wu (deriv Vu x + (-qw) * deriv (S.chiU .weak) x +
            (-qa) * deriv (S.chiU .amp) x + d * deriv (refFaU ν β) x) x := by
          rw [hWu_fun]
          exact (((hVu_d x).hasDerivAt.add (hcwU.hasDerivAt.const_mul (-qw))).add
            (hcaU.hasDerivAt.const_mul (-qa))).add (hFaU_d.hasDerivAt.const_mul d)
        have hdV : HasDerivAt Wv (deriv Vv x + (-qw) * deriv (S.chiV .weak) x +
            (-qa) * deriv (S.chiV .amp) x + d * deriv (refFaV ν β) x) x := by
          rw [hWv_fun]
          exact (((hVv_d x).hasDerivAt.add (hcwV.hasDerivAt.const_mul (-qw))).add
            (hcaV.hasDerivAt.const_mul (-qa))).add (hFaV_d.hasDerivAt.const_mul d)
        constructor
        · unfold DWu DVu dilOp; rw [hdU.deriv]; ring
        · unfold DWv DVv dilOp; rw [hdV.deriv]; ring
    -- Scaled 4-term decomposition of `(gu, gv)` on `x ≥ 0`
    set cw := -qw / (P * Δ)
    set ca := -qa / (P * Δ)
    set cd := P * d / Δ
    set g_sumU : ℝ → ℝ := fun x => gVu x + cw * dilOp (S.chiU .weak) x + ca * dilOp (S.chiU .amp) x +
      cd * (dilOp (refFaU ν β) x / P ^ 2)
    set g_sumV : ℝ → ℝ := fun x => gVv x + cw * dilOp (S.chiV .weak) x + ca * dilOp (S.chiV .amp) x +
      cd * (dilOp (refFaV ν β) x / P ^ 2)
    have hgu_eq : ∀ x ≥ 0, gu x = g_sumU x ∧ gv x = g_sumV x := by
      intro x hx
      obtain ⟨eU, eV⟩ := hDW_eq x hx
      constructor
      · unfold gu g_sumU gVu cw ca cd; rw [eU]; field_simp [hP0.ne', hΔ_pos.ne']
      · unfold gv g_sumV gVv cw ca cd; rw [eV]; field_simp [hP0.ne', hΔ_pos.ne']
    have hcw_abs : |cw| = |qw| / (P * Δ) := by unfold cw; rw [abs_div, abs_neg, abs_of_pos hPΔ_pos]
    have hca_abs : |ca| = |qa| / (P * Δ) := by unfold ca; rw [abs_div, abs_neg, abs_of_pos hPΔ_pos]
    have hcd_abs : |cd| = P * |d| / Δ := by
      unfold cd; rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hΔ_pos]
    have hNbase_le : N_base.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [N_nu.eval_nonneg ha0.le]
    have hNnu_le : N_nu.eval a ≤ N_tot.eval a := by
      simp only [N_tot, PosPoly.eval_add]; linarith only [N_base.eval_nonneg ha0.le]
    have hNraw_le : N_raw.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_pin.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNpin_le : N_pin.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNcol_le : N_col.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_pin.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNres_le : N_res.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_pin.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_Fa.eval_nonneg ha0.le]
    have hNFa_le : N_Fa.eval a ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_add]
      linarith only [N_raw.eval_nonneg ha0.le, N_pin.eval_nonneg ha0.le, N_col.eval_nonneg ha0.le, N_res.eval_nonneg ha0.le]
    -- Normalize upstream hypotheses
    change prepFnNorm a P C.H C.Jsp C.Kin gVu gVv ≤ N_raw.eval a at hraw_prep
    change xNuMass a ν DVu ≤ N_raw.eval a * μ * P * Δ at hraw_mass
    change xNuNorm a ν DVu ≤ N_raw.eval a * √μ * P * Δ at hraw_norm
    change ∀ x ≥ 0, |gVu x| + |gVv x| ≤ N_raw.eval a * (1 + x) ^ 4 at hraw_env
    change x2Norm a (fun x => (1 + x) ^ q * gVu x) (fun x => (1 + x) ^ q * gVv x) ≤ Nq_raw.eval a / √P at hraw_momq
    change ∀ x ≥ 0, |Vu x| + |Vv x| ≤ N_res.eval a * P * Δ * (1 + x) ^ 2 at hres_env
    change x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ N_res.eval a * P * Δ at hres_x2xt
    change Qcoef ≤ N_res.eval a * P * Δ at hres_Q
    have hgVu_m : AEStronglyMeasurable gVu (volume.restrict (Ioi 0)) := (hDVu_cont.div_const _).aestronglyMeasurable
    have hgVv_m : AEStronglyMeasurable gVv (volume.restrict (Ioi 0)) := (hDVv_cont.div_const _).aestronglyMeasurable
    have hDw_mU : AEStronglyMeasurable (dilOp (S.chiU .weak)) (volume.restrict (Ioi 0)) := hDw_cU.aestronglyMeasurable measurableSet_Ioi
    have hDw_mV : AEStronglyMeasurable (dilOp (S.chiV .weak)) (volume.restrict (Ioi 0)) := hDw_cV.aestronglyMeasurable measurableSet_Ioi
    have hDa_mU : AEStronglyMeasurable (dilOp (S.chiU .amp)) (volume.restrict (Ioi 0)) := hDa_cU.aestronglyMeasurable measurableSet_Ioi
    have hDa_mV : AEStronglyMeasurable (dilOp (S.chiV .amp)) (volume.restrict (Ioi 0)) := hDa_cV.aestronglyMeasurable measurableSet_Ioi
    have hDFa_mU : AEStronglyMeasurable (fun x => dilOp (refFaU ν β) x / P ^ 2) (volume.restrict (Ioi 0)) :=
      (hDFa_cU.div_const _).aestronglyMeasurable
    have hDFa_mV : AEStronglyMeasurable (fun x => dilOp (refFaV ν β) x / P ^ 2) (volume.restrict (Ioi 0)) :=
      (hDFa_cV.div_const _).aestronglyMeasurable
    have hi_gV : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * gVu x) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * gVv x) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_raw.eval_nonneg ha0.le) hgVu_m
          (fun x hx => le_trans (by linarith only [abs_nonneg (gVv x)]) (hraw_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_raw.eval_nonneg ha0.le) hgVv_m
          (fun x hx => le_trans (by linarith only [abs_nonneg (gVu x)]) (hraw_env x hx))⟩
    have hi_Dw : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiU .weak) x) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiV .weak) x) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDw_mU
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiV .weak) x)]) (hDw_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDw_mV
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiU .weak) x)]) (hDw_env x hx))⟩
    have hi_Da : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiU .amp) x) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * dilOp (S.chiV .amp) x) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDa_mU
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiV .amp) x)]) (hDa_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_pin.eval_nonneg ha0.le) hDa_mV
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (S.chiU .amp) x)]) (hDa_env x hx))⟩
    have hi_DFa : ∀ k : ℕ, IntegrableOn (fun x => ((1 + x) ^ k * (dilOp (refFaU ν β) x / P ^ 2)) ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => ((1 + x) ^ k * (dilOp (refFaV ν β) x / P ^ 2)) ^ 2 * gw a x) (Ioi 0) := fun k =>
      ⟨integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_Fa.eval_nonneg ha0.le) hDFa_mU
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (refFaV ν β) x / P ^ 2)]) (hDFa_env x hx)),
       integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (N_Fa.eval_nonneg ha0.le) hDFa_mV
          (fun x hx => le_trans (by linarith only [abs_nonneg (dilOp (refFaU ν β) x / P ^ 2)]) (hDFa_env x hx))⟩
    have hDw_env4 : ∀ x ≥ 0, |dilOp (S.chiU .weak) x| + |dilOp (S.chiV .weak) x| ≤ N_pin.eval a * (1 + x) ^ 4 :=
      fun x hx => (hDw_env x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)) (N_pin.eval_nonneg ha0.le))
    have hDa_env4 : ∀ x ≥ 0, |dilOp (S.chiU .amp) x| + |dilOp (S.chiV .amp) x| ≤ N_pin.eval a * (1 + x) ^ 4 :=
      fun x hx => (hDa_env x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)) (N_pin.eval_nonneg ha0.le))
    have hDFa_env4 : ∀ x ≥ 0, |dilOp (refFaU ν β) x / P ^ 2| + |dilOp (refFaV ν β) x / P ^ 2| ≤ N_Fa.eval a * (1 + x) ^ 4 :=
      fun x hx => (hDFa_env x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)) (N_Fa.eval_nonneg ha0.le))
    -- Assertion 3: `(1 + x)^4` envelope for `gu, gv`
    have h3_env : ∀ x ≥ 0, |gu x| + |gv x| ≤ N_base.eval a * frakB * (1 + x) ^ 4 := by
      intro x hx
      obtain ⟨eU, eV⟩ := hgu_eq x hx
      rw [eU, eV]
      have h1 : |g_sumU x| + |g_sumV x| ≤ (|gVu x| + |gVv x|) +
          |cw| * (|dilOp (S.chiU .weak) x| + |dilOp (S.chiV .weak) x|) +
          |ca| * (|dilOp (S.chiU .amp) x| + |dilOp (S.chiV .amp) x|) +
          |cd| * (|dilOp (refFaU ν β) x / P ^ 2| + |dilOp (refFaV ν β) x / P ^ 2|) := by
        unfold g_sumU g_sumV
        have u1 := abs_add_le (gVu x + cw * dilOp (S.chiU .weak) x + ca * dilOp (S.chiU .amp) x) (cd * (dilOp (refFaU ν β) x / P ^ 2))
        have u2 := abs_add_le (gVu x + cw * dilOp (S.chiU .weak) x) (ca * dilOp (S.chiU .amp) x)
        have u3 := abs_add_le (gVu x) (cw * dilOp (S.chiU .weak) x)
        have v1 := abs_add_le (gVv x + cw * dilOp (S.chiV .weak) x + ca * dilOp (S.chiV .amp) x) (cd * (dilOp (refFaV ν β) x / P ^ 2))
        have v2 := abs_add_le (gVv x + cw * dilOp (S.chiV .weak) x) (ca * dilOp (S.chiV .amp) x)
        have v3 := abs_add_le (gVv x) (cw * dilOp (S.chiV .weak) x)
        rw [abs_mul] at u1 u2 u3 v1 v2 v3
        linarith only [u1, u2, u3, v1, v2, v3]
      have h2 := add_le_add (add_le_add (add_le_add (hraw_env x hx)
        (mul_le_mul_of_nonneg_left (hDw_env4 x hx) (abs_nonneg cw)))
        (mul_le_mul_of_nonneg_left (hDa_env4 x hx) (abs_nonneg ca)))
        (mul_le_mul_of_nonneg_left (hDFa_env4 x hx) (abs_nonneg cd))
      have h3 : N_raw.eval a + (|cw| + |ca|) * N_pin.eval a + |cd| * N_Fa.eval a ≤ N_base.eval a * frakB := by
        rw [hcw_abs, hca_abs, hcd_abs, ← add_div]
        exact transfer_norm_chain hP0 hΔ_pos hQ0 hNraw_le hNpin_le hNFa_le
      calc |g_sumU x| + |g_sumV x|
          ≤ (N_raw.eval a + (|cw| + |ca|) * N_pin.eval a + |cd| * N_Fa.eval a) * (1 + x) ^ 4 := by
            linarith only [h1, h2]
        _ ≤ N_base.eval a * frakB * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hprep_congr : prepFnNorm a P C.H C.Jsp C.Kin gu gv = prepFnNorm a P C.H C.Jsp C.Kin g_sumU g_sumV := by
      unfold prepFnNorm prepNorm
      have hI : ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x =
          ∫ x in Ioi (0 : ℝ), (g_sumU x ^ 2 + g_sumV x ^ 2) * gw a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          obtain ⟨e1, e2⟩ := hgu_eq x (mem_Ioi.mp hx).le; rw [e1, e2]
      have hS : (fun x => |gu x| + |gv x|) '' Icc 0 3 = (fun x => |g_sumU x| + |g_sumV x|) '' Icc 0 3 := by
        ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by dsimp only; obtain ⟨e1, e2⟩ := hgu_eq x hx.1; rw [e1, e2]⟩
      have hT : (fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kin * Real.log P - innerC0) / P) =
          (fun x => (1 + x) ^ (-C.Jsp) * |g_sumU x|) '' Ici (1 + (C.Kin * Real.log P - innerC0) / P) := by
        ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by dsimp only; obtain ⟨e1, _⟩ := hgu_eq x (hcut_nonneg.trans hx); rw [e1]⟩
      rw [hI, hS, hT]
    -- Assertion 1: `prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N_base.eval a * frakB`
    have h1_prep : prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N_base.eval a * frakB := by
      rw [hprep_congr]
      have hi0_V := hi_gV 0; simp only [pow_zero, one_mul] at hi0_V
      have hi0_w := hi_Dw 0; simp only [pow_zero, one_mul] at hi0_w
      have hi0_a := hi_Da 0; simp only [pow_zero, one_mul] at hi0_a
      have hi0_F := hi_DFa 0; simp only [pow_zero, one_mul] at hi0_F
      have htri := prepFnNorm_linComb4_le (H := C.H) hP0.le C.hJsp hcut_nonneg
        (N_raw.eval_nonneg ha0.le) (N_pin.eval_nonneg ha0.le) (N_pin.eval_nonneg ha0.le) (N_Fa.eval_nonneg ha0.le)
        hi0_V.1 hi0_V.2 hi0_w.1 hi0_w.2 hi0_a.1 hi0_a.2 hi0_F.1 hi0_F.2
        hgVu_m hgVv_m hDw_mU hDw_mV hDa_mU hDa_mV hDFa_mU hDFa_mV
        hraw_env hDw_env4 hDa_env4 hDFa_env4 (c2 := cw) (c3 := ca) (c4 := cd)
      have hcomb : prepFnNorm a P C.H C.Jsp C.Kin g_sumU g_sumV ≤
          N_raw.eval a + (|cw| + |ca|) * N_pin.eval a + |cd| * N_Fa.eval a := by
        have m1 := mul_le_mul_of_nonneg_left hDw_prep (abs_nonneg cw)
        have m2 := mul_le_mul_of_nonneg_left hDa_prep (abs_nonneg ca)
        have m3 := mul_le_mul_of_nonneg_left hDFa_prep (abs_nonneg cd)
        linarith only [htri, hraw_prep, m1, m2, m3]
      refine hcomb.trans ?_
      rw [hcw_abs, hca_abs, hcd_abs, ← add_div]
      exact transfer_norm_chain hP0 hΔ_pos hQ0 hNraw_le hNpin_le hNFa_le
    -- Assertion 2: `x2Norm a ((1+x)^q * gu) ((1+x)^q * gv) ≤ Nq_tot.eval a * frakB / √P`
    have h2_momq : x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
        Nq_tot.eval a * frakB / √P := by
      have hcongr : x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) =
          x2Norm a (fun x => (1 + x) ^ q * gVu x + cw * ((1 + x) ^ q * dilOp (S.chiU .weak) x) +
              ca * ((1 + x) ^ q * dilOp (S.chiU .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaU ν β) x / P ^ 2)))
            (fun x => (1 + x) ^ q * gVv x + cw * ((1 + x) ^ q * dilOp (S.chiV .weak) x) +
              ca * ((1 + x) ^ q * dilOp (S.chiV .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaV ν β) x / P ^ 2))) := by
        unfold x2Norm
        exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          obtain ⟨e1, e2⟩ := hgu_eq x (mem_Ioi.mp hx).le
          dsimp only; rw [e1, e2]; unfold g_sumU g_sumV; ring)
      rw [hcongr]
      have hm_poly : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ q) (volume.restrict (Ioi 0)) :=
        (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable
      have hiq_V := hi_gV q; have hiq_w := hi_Dw q; have hiq_a := hi_Da q; have hiq_F := hi_DFa q
      have htri := x2Norm_linComb4_le hiq_V.1 hiq_V.2 hiq_w.1 hiq_w.2 hiq_a.1 hiq_a.2 hiq_F.1 hiq_F.2
        (hm_poly.mul hgVu_m) (hm_poly.mul hgVv_m) (hm_poly.mul hDw_mU) (hm_poly.mul hDw_mV)
        (hm_poly.mul hDa_mU) (hm_poly.mul hDa_mV) (hm_poly.mul hDFa_mU) (hm_poly.mul hDFa_mV)
        (c2 := cw) (c3 := ca) (c4 := cd)
      have hcomb : x2Norm a (fun x => (1 + x) ^ q * gVu x + cw * ((1 + x) ^ q * dilOp (S.chiU .weak) x) +
            ca * ((1 + x) ^ q * dilOp (S.chiU .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaU ν β) x / P ^ 2)))
          (fun x => (1 + x) ^ q * gVv x + cw * ((1 + x) ^ q * dilOp (S.chiV .weak) x) +
            ca * ((1 + x) ^ q * dilOp (S.chiV .amp) x) + cd * ((1 + x) ^ q * (dilOp (refFaV ν β) x / P ^ 2))) ≤
          (Nq_raw.eval a + (|cw| + |ca|) * Nq_pin.eval a + |cd| * Nq_Fa.eval a) / √P := by
        have m1 := mul_le_mul_of_nonneg_left hDw_momq (abs_nonneg cw)
        have m2 := mul_le_mul_of_nonneg_left hDa_momq (abs_nonneg ca)
        have m3 := mul_le_mul_of_nonneg_left hDFa_momq (abs_nonneg cd)
        have hdiv : (Nq_raw.eval a + (|cw| + |ca|) * Nq_pin.eval a + |cd| * Nq_Fa.eval a) / √P =
            Nq_raw.eval a / √P + |cw| * (Nq_pin.eval a / √P) + |ca| * (Nq_pin.eval a / √P) +
              |cd| * (Nq_Fa.eval a / √P) := by ring
        linarith only [htri, hraw_momq, m1, m2, m3, hdiv]
      refine hcomb.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [hcw_abs, hca_abs, hcd_abs, ← add_div]
      have hl1 : Nq_raw.eval a ≤ Nq_tot.eval a := by
        simp only [Nq_tot, PosPoly.eval_add]; linarith only [Nq_pin.eval_nonneg ha0.le, Nq_Fa.eval_nonneg ha0.le]
      have hl2 : Nq_pin.eval a ≤ Nq_tot.eval a := by
        simp only [Nq_tot, PosPoly.eval_add]; linarith only [Nq_raw.eval_nonneg ha0.le, Nq_Fa.eval_nonneg ha0.le]
      have hl3 : Nq_Fa.eval a ≤ Nq_tot.eval a := by
        simp only [Nq_tot, PosPoly.eval_add]; linarith only [Nq_raw.eval_nonneg ha0.le, Nq_pin.eval_nonneg ha0.le]
      exact transfer_norm_chain hP0 hΔ_pos hQ0 hl1 hl2 hl3
    have hchi_cont : ∀ i ∈ centralModes, ContinuousOn (S.chiU i) (Ici 0) ∧ ContinuousOn (S.chiV i) (Ici 0) :=
      fun i _ => hchi_cont_all i
    have hFaU_cont : Continuous (refFaU ν β) := (continuous_id.mul hprofF'_c).neg
    have hFaV_cont : Continuous (refFaV ν β) := (continuous_id.mul hprofW'_c).neg.sub continuous_const
    have hVu_cont : Continuous Vu := hVu_c1.continuous
    have hVv_cont : Continuous Vv := hVv_c1.continuous
    -- Assertion 5: `|Wu x| + |Wv x| ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|) * (1 + x)^2`
    have h5_env : ∀ x ≥ 0, |Wu x| + |Wv x| ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|) * (1 + x) ^ 2 := by
      intro x hx
      rw [hWu_eq x, hWv_eq x]
      have h1x_le : √(1 + x) ≤ (1 + x) ^ 2 := by
        have h1 : 1 + x ≤ ((1 + x) ^ 2) ^ 2 := by
          have : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx])
          nlinarith only [this, hx]
        calc √(1 + x) ≤ √(((1 + x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1x1_le : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
      have htri : |Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x| +
          |Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x| ≤
          (|Vu x| + |Vv x|) + |qw| * (|S.chiU .weak x| + |S.chiV .weak x|) +
          |qa| * (|S.chiU .amp x| + |S.chiV .amp x|) + |d| * (|refFaU ν β x| + |refFaV ν β x|) := by
        have u1 := abs_add_le (Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x) (d * refFaU ν β x)
        have u2 := abs_add_le (Vu x + -qw * S.chiU .weak x) (-qa * S.chiU .amp x)
        have u3 := abs_add_le (Vu x) (-qw * S.chiU .weak x)
        have v1 := abs_add_le (Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x) (d * refFaV ν β x)
        have v2 := abs_add_le (Vv x + -qw * S.chiV .weak x) (-qa * S.chiV .amp x)
        have v3 := abs_add_le (Vv x) (-qw * S.chiV .weak x)
        rw [abs_mul, abs_neg] at u2 u3 v2 v3; rw [abs_mul] at u1 v1
        linarith only [u1, u2, u3, v1, v2, v3]
      have hw_e : |S.chiU .weak x| + |S.chiV .weak x| ≤ N_col.eval a * (1 + x) ^ 2 :=
        (hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left h1x_le (N_col.eval_nonneg ha0.le))
      have ha_e : |S.chiU .amp x| + |S.chiV .amp x| ≤ N_col.eval a * (1 + x) ^ 2 :=
        (hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left h1x_le (N_col.eval_nonneg ha0.le))
      have hFa_e : |refFaU ν β x| + |refFaV ν β x| ≤ N_col.eval a * P * (1 + x) ^ 2 :=
        (hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left h1x1_le (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))
      have hcomb := add_le_add (add_le_add (add_le_add (hres_env x hx)
        (mul_le_mul_of_nonneg_left hw_e (abs_nonneg qw)))
        (mul_le_mul_of_nonneg_left ha_e (abs_nonneg qa)))
        (mul_le_mul_of_nonneg_left hFa_e (abs_nonneg d))
      have hcoef : N_res.eval a * P * Δ + Qcoef * N_col.eval a + |d| * (N_col.eval a * P) ≤
          N_base.eval a * (P * Δ + Qcoef + P * |d|) := by
        have a1 := mul_le_mul_of_nonneg_right hNres_le hPΔ_pos.le
        have a2 := mul_le_mul_of_nonneg_left hNcol_le hQ0
        have a3 := mul_le_mul_of_nonneg_left hNcol_le (mul_nonneg hP0.le (abs_nonneg d))
        linarith only [a1, a2, a3]
      exact (htri.trans hcomb).trans (by
        have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (1 + x))
        linarith only [this])
    -- Assertion 4: `√(xTildeNorm a Wu ^ 2 + xTildeNorm a Wv ^ 2) ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|)`
    have h4_xt : √(xTildeNorm a Wu ^ 2 + xTildeNorm a Wv ^ 2) ≤ N_base.eval a * (P * Δ + Qcoef + P * |d|) := by
      have ha2 : 1 ≤ a / 2 := by linarith only [ha800]
      have hI_half : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
          (∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ 2) → IntegrableOn (fun x => f x ^ 2 * gw (a / 2) x) (Ioi 0) :=
        fun hM hm hpt => by
          have h := integrableOn_poly_sq_of_envelope ha2 hM (k := 0) hm hpt
          simpa only [pow_zero, one_mul] using h
      have hI_gwH : ∀ {f : ℝ → ℝ}, IntegrableOn (fun x => f x ^ 2 * gw (a / 2) x) (Ioi 0) →
          IntegrableOn (fun x => f x ^ 2 * gwHalf a x) (Ioi 0) := fun hf =>
        hf.congr_fun (fun x _ => by rw [gwHalf_eq_gw]) measurableSet_Ioi
      have h1x_le : ∀ x ≥ 0, √(1 + x) ≤ (1 + x) ^ 2 := fun x hx => by
        have h1 : 1 + x ≤ ((1 + x) ^ 2) ^ 2 := by have : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx]); nlinarith only [this, hx]
        calc √(1 + x) ≤ √(((1 + x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1x1_le : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ (1 + x) ^ 2 := fun x hx => le_self_pow₀ (by linarith only [hx]) (by norm_num)
      have mVu : AEStronglyMeasurable Vu (volume.restrict (Ioi 0)) := hVu_cont.aestronglyMeasurable
      have mVv : AEStronglyMeasurable Vv (volume.restrict (Ioi 0)) := hVv_cont.aestronglyMeasurable
      have mwu : AEStronglyMeasurable (S.chiU .weak) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .weak (by simp [centralModes])).1.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mwv : AEStronglyMeasurable (S.chiV .weak) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .weak (by simp [centralModes])).2.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mau : AEStronglyMeasurable (S.chiU .amp) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .amp (by simp [centralModes])).1.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mav : AEStronglyMeasurable (S.chiV .amp) (volume.restrict (Ioi 0)) :=
        ((hchi_cont .amp (by simp [centralModes])).2.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mFu : AEStronglyMeasurable (refFaU ν β) (volume.restrict (Ioi 0)) := hFaU_cont.aestronglyMeasurable
      have mFv : AEStronglyMeasurable (refFaV ν β) (volume.restrict (Ioi 0)) := hFaV_cont.aestronglyMeasurable
      have iVu := hI_half (mul_nonneg (mul_nonneg (N_res.eval_nonneg ha0.le) hP0.le) hΔ_pos.le) mVu
        (fun x hx => le_trans (by linarith only [abs_nonneg (Vv x)]) (hres_env x hx))
      have iVv := hI_half (mul_nonneg (mul_nonneg (N_res.eval_nonneg ha0.le) hP0.le) hΔ_pos.le) mVv
        (fun x hx => le_trans (by linarith only [abs_nonneg (Vu x)]) (hres_env x hx))
      have iwu := hI_half (N_col.eval_nonneg ha0.le) mwu (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .weak x)])
        ((hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iwv := hI_half (N_col.eval_nonneg ha0.le) mwv (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiU .weak x)])
        ((hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iau := hI_half (N_col.eval_nonneg ha0.le) mau (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .amp x)])
        ((hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iav := hI_half (N_col.eval_nonneg ha0.le) mav (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiU .amp x)])
        ((hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iFu := hI_half (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le) mFu (fun x hx =>
        le_trans (by linarith only [abs_nonneg (refFaV ν β x)])
          ((hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left (h1x1_le x hx) (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))))
      have iFv := hI_half (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le) mFv (fun x hx =>
        le_trans (by linarith only [abs_nonneg (refFaU ν β x)])
          ((hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left (h1x1_le x hx) (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))))
      have hWu_m : AEStronglyMeasurable Wu (volume.restrict (Ioi 0)) := by
        have : Wu = fun x => Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x := funext hWu_eq
        rw [this]; exact ((mVu.add (mwu.const_mul _)).add (mau.const_mul _)).add (mFu.const_mul _)
      have hWv_m : AEStronglyMeasurable Wv (volume.restrict (Ioi 0)) := by
        have : Wv = fun x => Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x := funext hWv_eq
        rw [this]; exact ((mVv.add (mwv.const_mul _)).add (mav.const_mul _)).add (mFv.const_mul _)
      have iWu := hI_half (mul_nonneg (N_base.eval_nonneg ha0.le)
          (add_nonneg (add_nonneg hPΔ_pos.le hQ0) (mul_nonneg hP0.le (abs_nonneg d)))) hWu_m
        (fun x hx => le_trans (by linarith only [abs_nonneg (Wv x)]) (h5_env x hx))
      have iWv := hI_half (mul_nonneg (N_base.eval_nonneg ha0.le)
          (add_nonneg (add_nonneg hPΔ_pos.le hQ0) (mul_nonneg hP0.le (abs_nonneg d)))) hWv_m
        (fun x hx => le_trans (by linarith only [abs_nonneg (Wu x)]) (h5_env x hx))
      rw [sqrt_xTildeNorm_sq_add_eq (hI_gwH iWu) (hI_gwH iWv)]
      have hW_fun : x2Norm (a / 2) Wu Wv =
          x2Norm (a / 2) (fun x => Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x)
            (fun x => Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x) := by
        rw [show Wu = _ from funext hWu_eq, show Wv = _ from funext hWv_eq]
      rw [hW_fun]
      have htri := x2Norm_linComb4_le iVu iVv iwu iwv iau iav iFu iFv mVu mVv mwu mwv mau mav mFu mFv
        (c2 := -qw) (c3 := -qa) (c4 := d)
      rw [abs_neg, abs_neg,
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iVu) (hI_gwH iVv),
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iwu) (hI_gwH iwv),
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iau) (hI_gwH iav),
        ← sqrt_xTildeNorm_sq_add_eq (hI_gwH iFu) (hI_gwH iFv)] at htri
      have hres_xt : √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ N_res.eval a * P * Δ := by
        linarith only [hres_x2xt, x2Norm_nonneg a Vu Vv]
      have m1 := mul_le_mul_of_nonneg_left hcol_wk_xt (abs_nonneg qw)
      have m2 := mul_le_mul_of_nonneg_left hcol_amp_xt (abs_nonneg qa)
      have m3 := mul_le_mul_of_nonneg_left hcol_Fa_xt (abs_nonneg d)
      have a1 := mul_le_mul_of_nonneg_right hNres_le hPΔ_pos.le
      have a2 := mul_le_mul_of_nonneg_left hNcol_le hQ0
      have a3 := mul_le_mul_of_nonneg_left hNcol_le (mul_nonneg hP0.le (abs_nonneg d))
      linarith only [htri, hres_xt, m1, m2, m3, a1, a2, a3]
    -- Assertion 6: `y0FnNorm a P C.M E Wu Wv ≤ y0FnNorm a P C.M E Vu Vv + N_base.eval a * Qcoef / P + N_base.eval a * P * |d|`
    have h6_y0 : y0FnNorm a P C.M (profEvalE ν β) Wu Wv ≤
        y0FnNorm a P C.M (profEvalE ν β) Vu Vv + N_base.eval a * Qcoef / P + N_base.eval a * P * |d| := by
      have hE_le : ∀ x ≥ 0, 0 ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ P ^ 2 := by
        intro x hx
        rw [profEvalE_eq_profE hx, ← D.hE_eq]
        obtain ⟨h0, hhi⟩ := hDir.hE x hx
        refine ⟨h0, hhi.trans ?_⟩
        have hsq : Ps ^ 2 ≤ (21 / 20 * P) ^ 2 := pow_le_pow_left₀ hPs0.le hPs_hi 2
        have hνPs : ν * Ps ^ 2 / 2 ≤ Ps ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hν2.le) (by norm_num)
        nlinarith only [hνPs, hsq, sq_nonneg P]
      have hE_cont : Continuous (fun x => √(profEvalE ν β x)) :=
        Real.continuous_sqrt.comp (Real.continuous_exp.comp
          (continuous_iff_continuousAt.mpr fun t => (hprofW_d t).continuousAt))
      have hI_E : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
          (∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ 2) →
          IntegrableOn (fun x => (√(profEvalE ν β x) * f x) ^ 2 * gw a x) (Ioi 0) ∧
          AEStronglyMeasurable (fun x => √(profEvalE ν β x) * f x) (volume.restrict (Ioi 0)) := by
        intro f M hM hm hpt
        have hmf : AEStronglyMeasurable (fun x => √(profEvalE ν β x) * f x) (volume.restrict (Ioi 0)) :=
          hE_cont.aestronglyMeasurable.mul hm
        refine ⟨?_, hmf⟩
        have h := integrableOn_poly_sq_of_envelope (by linarith only [ha800]) (mul_nonneg hP0.le hM) (k := 0) hmf
          (fun x hx => by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsE : √(profEvalE ν β x) ≤ P := by
              rw [← Real.sqrt_sq hP0.le]; exact Real.sqrt_le_sqrt (hE_le x hx).2
            calc √(profEvalE ν β x) * |f x| ≤ P * (M * (1 + x) ^ 2) := mul_le_mul hsE (hpt x hx) (abs_nonneg _) hP0.le
              _ = P * M * (1 + x) ^ 2 := by ring)
        simpa only [pow_zero, one_mul] using h
      have h1x_le : ∀ x ≥ 0, √(1 + x) ≤ (1 + x) ^ 2 := fun x hx => by
        have h1 : 1 + x ≤ ((1 + x) ^ 2) ^ 2 := by have : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith only [hx]); nlinarith only [this, hx]
        calc √(1 + x) ≤ √(((1 + x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (1 + x) ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have h1x1_le : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ (1 + x) ^ 2 := fun x hx => le_self_pow₀ (by linarith only [hx]) (by norm_num)
      have mVu : AEStronglyMeasurable Vu (volume.restrict (Ioi 0)) := hVu_cont.aestronglyMeasurable
      have cwu := (hchi_cont .weak (by simp [centralModes])).1; have cwv := (hchi_cont .weak (by simp [centralModes])).2
      have cau := (hchi_cont .amp (by simp [centralModes])).1; have cav := (hchi_cont .amp (by simp [centralModes])).2
      have mwu : AEStronglyMeasurable (S.chiU .weak) (volume.restrict (Ioi 0)) :=
        (cwu.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mau : AEStronglyMeasurable (S.chiU .amp) (volume.restrict (Ioi 0)) :=
        (cau.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      have mFu : AEStronglyMeasurable (refFaU ν β) (volume.restrict (Ioi 0)) := hFaU_cont.aestronglyMeasurable
      have iEV := hI_E (mul_nonneg (mul_nonneg (N_res.eval_nonneg ha0.le) hP0.le) hΔ_pos.le) mVu
        (fun x hx => le_trans (by linarith only [abs_nonneg (Vv x)]) (hres_env x hx))
      have iEw := hI_E (N_col.eval_nonneg ha0.le) mwu (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .weak x)])
        ((hcol_wk_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iEa := hI_E (N_col.eval_nonneg ha0.le) mau (fun x hx => le_trans (by linarith only [abs_nonneg (S.chiV .amp x)])
        ((hcol_amp_env x hx).trans (mul_le_mul_of_nonneg_left (h1x_le x hx) (N_col.eval_nonneg ha0.le))))
      have iEF := hI_E (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le) mFu (fun x hx =>
        le_trans (by linarith only [abs_nonneg (refFaV ν β x)])
          ((hcol_Fa_env x hx).trans (mul_le_mul_of_nonneg_left (h1x1_le x hx) (mul_nonneg (N_col.eval_nonneg ha0.le) hP0.le))))
      have hW_fun : y0FnNorm a P C.M (profEvalE ν β) Wu Wv =
          y0FnNorm a P C.M (profEvalE ν β)
            (fun x => Vu x + -qw * S.chiU .weak x + -qa * S.chiU .amp x + d * refFaU ν β x)
            (fun x => Vv x + -qw * S.chiV .weak x + -qa * S.chiV .amp x + d * refFaV ν β x) := by
        rw [show Wu = _ from funext hWu_eq, show Wv = _ from funext hWv_eq]
      rw [hW_fun]
      have htri := y0FnNorm_linComb4_le (M := C.M) ha0 hP0 hVu_cont.continuousOn hVv_cont.continuousOn
        cwu cwv cau cav hFaU_cont.continuousOn hFaV_cont.continuousOn
        iEV.1 iEw.1 iEa.1 iEF.1 iEV.2 iEw.2 iEa.2 iEF.2 (c2 := -qw) (c3 := -qa) (c4 := d)
      rw [abs_neg, abs_neg] at htri
      have m1 := mul_le_mul_of_nonneg_left hcol_wk_y0 (abs_nonneg qw)
      have m2 := mul_le_mul_of_nonneg_left hcol_amp_y0 (abs_nonneg qa)
      have m3 := mul_le_mul_of_nonneg_left hcol_Fa_y0 (abs_nonneg d)
      have h1 : |qw| * (N_col.eval a / P) + |qa| * (N_col.eval a / P) ≤ N_base.eval a * Qcoef / P := by
        have e : |qw| * (N_col.eval a / P) + |qa| * (N_col.eval a / P) = N_col.eval a * Qcoef / P := by
          simp only [Qcoef]; ring
        rw [e]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNcol_le hQ0) hP0.le
      have h2 : |d| * (N_col.eval a * P) ≤ N_base.eval a * P * |d| := by
        have := mul_le_mul_of_nonneg_right hNcol_le (mul_nonneg hP0.le (abs_nonneg d))
        linarith only [this]
      linarith only [htri, m1, m2, m3, h1, h2]
    -- Assertion 7: under `|d| ≤ Nd(a) * Δ / P`, `xNuMass` & `xNuNorm` of `DWu`
    have h7_nu : |d| ≤ Nd.eval a * Δ / P →
        xNuMass a ν DWu ≤ N_nu.eval a * μ * P * Δ ∧ xNuNorm a ν DWu ≤ N_nu.eval a * √μ * P * Δ := by
      intro hd_le
      have ha_nu : 1 ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith only [ha800, hν2]
      have hDVu_env : ∀ x ≥ 0, |DVu x| ≤ (N_raw.eval a * P * Δ) * (1 + x) ^ 4 := by
        intro x hx
        have h1 : |gVu x| ≤ N_raw.eval a * (1 + x) ^ 4 :=
          le_trans (le_add_of_nonneg_right (abs_nonneg (gVv x))) (hraw_env x hx)
        unfold gVu at h1; rw [abs_div, abs_of_pos hPΔ_pos, div_le_iff₀ hPΔ_pos] at h1
        linarith only [h1]
      have hNraw0 := N_raw.eval_nonneg ha0.le
      have hDVu_im : IntegrableOn (fun x => |DVu x| * gwNu a ν x) (Ioi 0) := by
        have hdom : IntegrableOn (fun x : ℝ => (N_raw.eval a * P * Δ) * ((1 + x) ^ 4 * gw 1 x)) (Ioi 0) := by
          let n : ℕ := 4
          have h := integrableOn_poly_gw' (r := (n : ℝ)) (b := 1) (Nat.cast_nonneg n) one_pos
          exact (h.congr_fun (fun x _ => by simp only [Real.rpow_natCast, n]) measurableSet_Ioi).const_mul _
        refine hdom.mono' ((continuous_abs.comp hDVu_cont).mul (by unfold gwNu; fun_prop)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have hgw_pos : 0 < gwNu a ν x := Real.exp_pos _
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hgw_pos.le)]
        have hgw : gwNu a ν x ≤ gw 1 x := by
          unfold gwNu gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, ha_nu]
        calc |DVu x| * gwNu a ν x ≤ ((N_raw.eval a * P * Δ) * (1 + x) ^ 4) * gw 1 x :=
              mul_le_mul (hDVu_env x hx0) hgw hgw_pos.le (by positivity)
          _ = (N_raw.eval a * P * Δ) * ((1 + x) ^ 4 * gw 1 x) := by ring
      have hDVu_in : IntegrableOn (fun x => DVu x ^ 2 * gwNu a ν x) (Ioi 0) := by
        have h := integrableOn_poly_sq_of_envelope ha_nu (by positivity : 0 ≤ N_raw.eval a * P * Δ)
          (k := 0) hDVu_cont.aestronglyMeasurable hDVu_env
        simpa only [pow_zero, one_mul, gwNu, gw] using h
      have mDVu : AEStronglyMeasurable DVu (volume.restrict (Ioi 0)) := hDVu_cont.aestronglyMeasurable
      have mDFa : AEStronglyMeasurable (dilOp (refFaU ν β)) (volume.restrict (Ioi 0)) := hDFa_cU.aestronglyMeasurable
      constructor
      · have hcongr : xNuMass a ν DWu = xNuMass a ν (fun x => DVu x + -qw * dilOp (S.chiU .weak) x +
            -qa * dilOp (S.chiU .amp) x + d * dilOp (refFaU ν β) x) := by
          unfold xNuMass; exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [(hDW_eq x (mem_Ioi.mp hx).le).1]
        rw [hcongr]
        have htri := xNuMass_linComb4_le hDVu_im hDw_im hDa_im hDFa_im mDVu hDw_mU hDa_mU mDFa
          (c2 := -qw) (c3 := -qa) (c4 := d)
        rw [abs_neg, abs_neg] at htri
        have m1 := mul_le_mul_of_nonneg_left hDw_mass (abs_nonneg qw)
        have m2 := mul_le_mul_of_nonneg_left hDa_mass (abs_nonneg qa)
        have m3 := mul_le_mul_of_nonneg_left hDFa_mass (abs_nonneg d)
        have hQ_term : Qcoef * (N_pin.eval a * μ) ≤ N_res.eval a * N_pin.eval a * μ * P * Δ := by
          have := mul_le_mul_of_nonneg_right hres_Q (mul_nonneg (N_pin.eval_nonneg ha0.le) hμ0.le)
          linarith only [this]
        have hd_term : |d| * (N_Fa.eval a * μ * P ^ 2) ≤ Nd.eval a * N_Fa.eval a * μ * P * Δ := by
          have h1 := mul_le_mul_of_nonneg_right hd_le
            (by have := N_Fa.eval_nonneg ha0.le; positivity : 0 ≤ N_Fa.eval a * μ * P ^ 2)
          have he : Nd.eval a * Δ / P * (N_Fa.eval a * μ * P ^ 2) = Nd.eval a * N_Fa.eval a * μ * P * Δ := by
            field_simp [hP0.ne']
          linarith only [h1, he]
        simp only [N_nu, PosPoly.eval_add, PosPoly.eval_mul]
        have hsum : (|qw| + |qa|) * (N_pin.eval a * μ) = Qcoef * (N_pin.eval a * μ) := rfl
        linarith only [htri, hraw_mass, m1, m2, m3, hQ_term, hd_term, hsum]
      · have hcongr : xNuNorm a ν DWu = xNuNorm a ν (fun x => DVu x + -qw * dilOp (S.chiU .weak) x +
            -qa * dilOp (S.chiU .amp) x + d * dilOp (refFaU ν β) x) := by
          rw [xNuNorm_eq_xNorm, xNuNorm_eq_xNorm]; unfold xNorm
          exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [(hDW_eq x (mem_Ioi.mp hx).le).1])
        rw [hcongr]
        have htri := xNorm_linComb4_le (b := a / ν) hDVu_in hDw_in hDa_in hDFa_in mDVu hDw_mU hDa_mU mDFa
          (c2 := -qw) (c3 := -qa) (c4 := d)
        simp only [abs_neg, ← xNuNorm_eq_xNorm] at htri
        have m1 := mul_le_mul_of_nonneg_left hDw_norm (abs_nonneg qw)
        have m2 := mul_le_mul_of_nonneg_left hDa_norm (abs_nonneg qa)
        have m3 := mul_le_mul_of_nonneg_left hDFa_norm (abs_nonneg d)
        have hQ_term : Qcoef * (N_pin.eval a * √μ) ≤ N_res.eval a * N_pin.eval a * √μ * P * Δ := by
          have := mul_le_mul_of_nonneg_right hres_Q (mul_nonneg (N_pin.eval_nonneg ha0.le) (Real.sqrt_nonneg μ))
          linarith only [this]
        have hd_term : |d| * (N_Fa.eval a * √μ * P ^ 2) ≤ Nd.eval a * N_Fa.eval a * √μ * P * Δ := by
          have h1 := mul_le_mul_of_nonneg_right hd_le
            (by have := N_Fa.eval_nonneg ha0.le; positivity : 0 ≤ N_Fa.eval a * √μ * P ^ 2)
          have he : Nd.eval a * Δ / P * (N_Fa.eval a * √μ * P ^ 2) = Nd.eval a * N_Fa.eval a * √μ * P * Δ := by
            field_simp [hP0.ne']
          linarith only [h1, he]
        simp only [N_nu, PosPoly.eval_add, PosPoly.eval_mul]
        have hsum : (|qw| + |qa|) * (N_pin.eval a * √μ) = Qcoef * (N_pin.eval a * √μ) := rfl
        linarith only [htri, hraw_norm, m1, m2, m3, hQ_term, hd_term, hsum]
    have hfrakB0 : 0 ≤ frakB := by simp only [frakB]; positivity
    refine ⟨h1_prep.trans (mul_le_mul_of_nonneg_right hNbase_le hfrakB0),
      h2_momq,
      fun x hx => (h3_env x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le hfrakB0) (by positivity)),
      h4_xt.trans (mul_le_mul_of_nonneg_right hNbase_le (by positivity)),
      fun x hx => (h5_env x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le (by positivity)) (sq_nonneg _)),
      h6_y0.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le hQ0) hP0.le))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le hP0.le) (abs_nonneg d))),
      fun hd => ?_⟩
    obtain ⟨hm, hn⟩ := h7_nu hd
    exact ⟨hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNnu_le hμ0.le) hP0.le) hΔ_pos.le),
      hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNnu_le (Real.sqrt_nonneg _)) hP0.le) hΔ_pos.le)⟩
  · refine ⟨PosPoly.const 1 one_pos, βmin, le_rfl, fun _ => ⟨PosPoly.const 1 one_pos,
      fun F₀ T₀ F T τmax y s₀ s₁ hctx => absurd (two_le_rho_of_chartCtx hctx) hρ2⟩⟩

/-- **C1 (`filteredprepv6:theorem`, SEAMS S1, paper line 24679)** — unconditional for `Φ.PF`. -/
theorem filteredprepv6_theorem_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    filteredprepv6_theorem_final_statement Φ.PF ρ C χ :=
  filteredprepv6_theorem_final_of Φ.PF ρ C χ (finalData_centralpinv4_theorem_all Φ)

end ThermoBlowup.Dyn.Final.C
