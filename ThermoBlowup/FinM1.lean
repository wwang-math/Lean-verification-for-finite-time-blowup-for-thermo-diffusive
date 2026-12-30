/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 1): Statement-Layer Dictionary, Mode Smoothness, Curve Lemma, and Sup-Norm Gauge Identity

For a `FinalData ν wPin` (`PF := Φ.PF`, `G := Φ.modes`, `Φ.modes_g : ∀ i β, G.g i β = 1`), this file proves:
1. **Dictionary (M1)**: exact identification of statement-layer `phiU/V`, `psiFn`, `reducedRes`, `phiDotU/V`,
   `projPhiDotU/V`, `psiDotFn`, `modeGamma`, `uc8Kappa`, `linOpDotPtU/V`, and `modeLdotSjR` with `SmoothModes`
   objects (`G.phi`, `G.psi`, `G.redS`, `G.phiDot`, `G.psiDot`, `G.gam`, `G.kapConn`, `opDot`).
2. **Smoothness**: `ContDiff ℝ ∞` on `ℝ` for `refFaU/V`, `refF0U`, and all five mode eigenfunctions
   `S.phiU i`, `S.phiV i`, together with the pointwise classical eigen-equations `linOpPtU/V = λ_i phiU/V` on `ℝ`.
3. **Parameter `C¹` & `psiDotFn` exact domain**:
   - Right-derivative trick: unconditional bounds `|psiDotFn PF β i u v| ≤ ‖G.psiDot i hβ‖ * x2Norm a u v`
     and `|sigmaDotFn PF β u v|` for ALL `MemLp ... 2 (ouMeasure a)`.
   - Two-sided `HasDerivAt` and `psiDotFn PF β i u v = (G.psiDot i hβ (toX2 a u v)).re` whenever
     `∃ b, 0 < b ∧ b < a ∧ MemLp u 2 (ouMeasure b) ∧ MemLp v 2 (ouMeasure b)` (and in particular under any
     polynomial envelope).
   - Explicit machine-checked S12 counterexample showing `β' ↦ (PF.five β' h).psiFn i u v` can fail to be
     differentiable when only `MemLp ... 2 (ouMeasure a)` is assumed (due to `refA'` > 0 and `R10.toLpOU`'s
     `0`-fallback for `β' < β`).
4. **Curve Lemma**: continuity on `Icc`, right-limit preservation on `𝓝[>] s₀`, and moving-row product rule
   `HasDerivAt` on `Ioo` for `t ↦ psiFn i (u t) (v t)`, `psiDotFn i (u t) (v t)`, and `modeLdotSjR j (Ru t) (Rv t)`
   under uniform polynomial envelopes.
5. **Sup-Norm `X`-Gauge Identity (Fermat's Theorem)**: exact sup-norm connection identity for `i ∈ {.weak, .fast}`
   where `max ‖φ_u‖ ‖φ_v‖ = 1` (zero extra term), plus the exact Hilbert identity with `+ refDot nSq β`.
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynStmtR5
import ThermoBlowup.ExactGaugeDeriv
import ThermoBlowup.ExactUnstable
import ThermoBlowup.ExactReact
import ThermoBlowup.SteadySmooth

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.DynCold
open ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.CentralCol ThermoBlowup.FastCol

/-! ### 1. Basic `FinalData` dictionary (`G.g = 1`) and `star`-invariance of `reducedRes` -/

/-- Opaque bundle of a `ProfileFamily` with its `IsNamed` eigenvalues and unit-normalized
`SmoothModes` (`G.g = 1`). Working over an opaque `SmoothPack` prevents Lean's `whnf`/`isDefEq`
from unfolding `FinalData.PF = signedPF ...` while remaining definitionally identical upon
instantiating `SmoothPack.ofFinal Φ`. -/
structure SmoothPack (ν : ℝ) (wPin : ℝ → ℝ) (βmin : ℝ) where
  PF : ProfileFamily ν wPin βmin
  lam : ModeIdx → ℝ → ℝ
  isNamed : IsNamed PF lam
  modes : SmoothModes PF lam
  modes_g : ∀ i β, modes.g i β = 1

/-- Instantiate a `SmoothPack` from `Φ : FinalData ν wPin`. -/
noncomputable def SmoothPack.ofFinal {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    SmoothPack ν wPin Φ.β₁ :=
  ⟨Φ.PF, Φ.lam, Φ.isNamed, Φ.modes, Φ.modes_g⟩

lemma ouW_eq_gw (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; congr 1; ring

lemma ae_Ioi_of_ae_ouMeasure {a : ℝ} {p : ℝ → Prop} (h : ∀ᵐ x ∂ouMeasure a, p x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  have hm : Measurable (fun x => ENNReal.ofReal (ouW a x)) :=
    ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable
  rw [ouMeasure, ae_withDensity_iff hm] at h
  filter_upwards [h] with x hx
  exact hx (ENNReal.ofReal_pos.mpr (ouW_pos a x)).ne'

section Dict

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

include Φ in
lemma hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.PF.hν1, Φ.PF.hν2.le⟩

include Φ in
lemma hν0 : 0 < ν := by linarith [Φ.PF.hν1]

lemma norm_toLpOU_real' {a : ℝ} {f : ℝ → ℝ} (h : MemLp (fun x => ((f x : ℝ) : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => ((f x : ℝ) : ℂ))‖ = √(∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x) := by
  have h1 := norm_toLpOU_sq h
  rw [integral_ouMeasure_real] at h1
  have h2 : (∫ x in Ioi (0 : ℝ), ouW a x * ‖((f x : ℝ) : ℂ)‖ ^ 2) =
      ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm, ouW_eq_gw]
  rw [h2] at h1
  have := congrArg Real.sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _)] at this

lemma phi_eq_self {β : ℝ} (hβ : βmin ≤ β) (hb : Φ.modes.βs < β) (i : ModeIdx) :
    Φ.modes.phi i hβ = ((Φ.PF.five β hβ).phi i : H2Space (refA ν β)) := by
  rw [Φ.modes.phi_eq i hβ hb, Φ.modes_g i β, Complex.ofReal_one, one_smul]

lemma phiD_eq_dom0OfDom {β : ℝ} (hβ : βmin ≤ β) (hb : Φ.modes.βs < β) (i : ModeIdx) :
    Φ.modes.phiD i hβ = dom0OfDom (Φ.PF.coupled β hβ).ha ((Φ.PF.five β hβ).phi i) := by
  apply dom0Incl_injective (Φ.PF.coupled β hβ).ha
  rw [dom0Incl_dom0OfDom]
  exact phi_eq_self Φ hβ hb i

lemma psi_eq_self {β : ℝ} (hβ : βmin ≤ β) (hb : Φ.modes.βs < β) (i : ModeIdx)
    (U : H2Space (refA ν β)) :
    Φ.modes.psi i hβ U = (Φ.PF.five β hβ).psi i U := by
  rw [Φ.modes.psi_eq i hβ hb, Φ.modes_g i β, Complex.ofReal_one, inv_one, one_mul]

lemma redS_eq_reducedRes {β : ℝ} (hβ : βmin ≤ β) (i : ModeIdx) :
    Φ.modes.redS i hβ = (Φ.PF.five β hβ).reducedRes i := rfl

lemma psiFn_eq_re {β : ℝ} (hβ : βmin ≤ β) (i : ModeIdx) (u v : ℝ → ℝ) :
    (Φ.PF.five β hβ).psiFn i u v = ((Φ.PF.five β hβ).psi i (toX2 (refA ν β) u v)).re := rfl

lemma psi_toX2_im_zero {β : ℝ} (hβ : βmin ≤ β) (i : ModeIdx) (u v : ℝ → ℝ) :
    ((Φ.PF.five β hβ).psi i (toX2 (refA ν β) u v)).im = 0 := by
  have h := psi_toX2_real (Φ.PF.five β hβ) i u v
  have := congrArg Complex.im h
  simpa using this

lemma psi_toX2_eq_ofReal {β : ℝ} (hβ : βmin ≤ β) (i : ModeIdx) (u v : ℝ → ℝ) :
    (Φ.PF.five β hβ).psi i (toX2 (refA ν β) u v) = (((Φ.PF.five β hβ).psiFn i u v : ℝ) : ℂ) :=
  psi_toX2_real (Φ.PF.five β hβ) i u v

/-- `S.phi i` is `star`-invariant in `H2Space a`. -/
lemma phi_star {β a : ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    star (S.phi i : H2Space a) = (S.phi i : H2Space a) := by
  have hdom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
    R10.pairFormDomain.of_ouDomain (S.phi i).2
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [Lp_star_ae (S.phi i : H2Space a).1, (ouRep_spec D.ha hdom.1).2.1,
      CentralCol.ae_pos_ouMeasure a] with x hst hrep hxpos
    change ((star (S.phi i : H2Space a).1 : HSpace a) : ℝ → ℂ) x = _
    rw [hst, hrep]
    exact Complex.conj_eq_iff_im.mpr (S.hphi_real i x hxpos.le).1
  · filter_upwards [Lp_star_ae (S.phi i : H2Space a).2, (ouRep_spec D.ha hdom.2).2.1,
      CentralCol.ae_pos_ouMeasure a] with x hst hrep hxpos
    change ((star (S.phi i : H2Space a).2 : HSpace a) : ℝ → ℂ) x = _
    rw [hst, hrep]
    exact Complex.conj_eq_iff_im.mpr (S.hphi_real i x hxpos.le).2

/-- For any `star`-invariant `U ∈ H2Space a`, `S.reducedRes i U` is also `star`-invariant and its
canonical `ouRep` is real-valued on `[0, ∞)`. -/
lemma reducedRes_star_real {β : ℝ} (hβ : βmin ≤ β) (i : ModeIdx) {U : H2Space (refA ν β)}
    (hU : star U = U) :
    let D := Φ.PF.coupled β hβ
    let S := Φ.PF.five β hβ
    let W := S.reducedRes i U
    star W = W ∧
      ∀ x ≥ 0, (ouRep D.ha W.1 x).im = 0 ∧ (ouRep D.ha W.2 x).im = 0 := by
  set D := Φ.PF.coupled β hβ
  set S := Φ.PF.five β hβ
  set W := S.reducedRes i U
  obtain ⟨hm, hEq⟩ := redS_eq Φ.modes i hβ U
  obtain ⟨hz1, _⟩ := redS_zero Φ.modes i hβ
  have hW_mem : W ∈ (ouDomain D.ha).prod (ouDomain D.ha) := hm
  have hW_eq : (S.eig i : ℂ) • W - D.linOp ⟨W, hW_mem⟩ = U - S.psi i U • (S.phi i : H2Space (refA ν β)) := hEq
  have hW_psi : S.psi i W = 0 := hz1 U
  have hLstar : ∀ w : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp (starProdDom D.ha w) = star (D.linOp w) := fun w =>
    coupledOp_star D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1])) w
  have hProd_sub : ∀ x y : H2Space (refA ν β), star (x - y) = star x - star y := fun x y => by
    have hneg : ∀ v : H2Space (refA ν β), star (-v) = -star v := fun v => by
      simpa using Prod_Lp_star_smul (a := refA ν β) (-1 : ℂ) v
    rw [sub_eq_add_neg, Prod_Lp_star_add, hneg, ← sub_eq_add_neg]
  -- `star W` satisfies the same inhomogeneous equation as `W`
  have hstar_psiU : conj (S.psi i U) = S.psi i U := by
    have h := psi_star S i U
    rw [hU] at h
    exact h.symm
  have hstar_eq : (S.eig i : ℂ) • (starProdDom D.ha ⟨W, hW_mem⟩ : H2Space (refA ν β)) -
      D.linOp (starProdDom D.ha ⟨W, hW_mem⟩) =
      U - S.psi i U • (S.phi i : H2Space (refA ν β)) := by
    have h1 := congrArg star hW_eq
    rw [hProd_sub, hProd_sub, Prod_Lp_star_smul, Complex.conj_ofReal, hU,
      Prod_Lp_star_smul, hstar_psiU, phi_star S i, ← hLstar ⟨W, hW_mem⟩] at h1
    exact h1
  -- Difference `Z = star W - W` is an eigenvector of `D.linOp` for `S.eig i` with `S.psi i Z = 0`
  let Z : (ouDomain D.ha).prod (ouDomain D.ha) := starProdDom D.ha ⟨W, hW_mem⟩ - ⟨W, hW_mem⟩
  have hZ_eig : D.linOp Z = (S.eig i : ℂ) • (Z : H2Space (refA ν β)) := by
    have hsub : (S.eig i : ℂ) • (Z : H2Space (refA ν β)) - D.linOp Z = 0 := by
      change (S.eig i : ℂ) • ((starProdDom D.ha ⟨W, hW_mem⟩ : H2Space (refA ν β)) - W) -
        D.linOp (starProdDom D.ha ⟨W, hW_mem⟩ - ⟨W, hW_mem⟩) = 0
      rw [smul_sub, map_sub]
      calc _ = ((S.eig i : ℂ) • (starProdDom D.ha ⟨W, hW_mem⟩ : H2Space (refA ν β)) -
              D.linOp (starProdDom D.ha ⟨W, hW_mem⟩)) -
            ((S.eig i : ℂ) • W - D.linOp ⟨W, hW_mem⟩) := by abel
        _ = 0 := by rw [hstar_eq, hW_eq, sub_self]
    exact (sub_eq_zero.mp hsub).symm
  have hZ_psi : S.psi i (Z : H2Space (refA ν β)) = 0 := by
    change S.psi i (star W - W) = 0
    rw [map_sub, psi_star S i W, hW_psi, map_zero, sub_self]
  have hZ_riesz : rieszP D.res (S.eig i : ℂ) (S.rad i) (Z : H2Space (refA ν β)) =
      (Z : H2Space (refA ν β)) :=
    rieszP_eigen_in D.hres (S.hrad_pos i).le (S.hcirc i)
      (D.hres_diff.continuousOn.mono (S.hcirc i)) Z hZ_eig (by rw [dist_self]; exact S.hrad_pos i)
  have hZ0 : (Z : H2Space (refA ν β)) = 0 := by
    rw [← hZ_riesz, S.hpsi_riesz i, hZ_psi, zero_smul]
  have hstarW : star W = W := sub_eq_zero.mp hZ0
  refine ⟨hstarW, fun x hx => ?_⟩
  exact ouRep_im_eq_zero_of_star_eq D.ha (u := ⟨W, hW_mem⟩) hstarW x hx

/-- For any real-valued `u ∈ ouDomain ha`, `ouRepD ha u x` is also real for `x > 0`, and
`deriv (fun z => (ouRep ha u |z|).re) x = (ouRepD ha u x).re` for `x > 0`. -/
lemma ouRep_re_hasDerivAt {a : ℝ} (ha : 0 < a) (u : ouDomain ha)
    (hreal : ∀ x ≥ 0, (ouRep ha (u : HSpace a) x).im = 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => (ouRep ha (u : HSpace a) |z|).re) (ouRepD ha (u : HSpace a) x).re x ∧
      (ouRepD ha (u : HSpace a) x).im = 0 := by
  have hd : HasDerivAt (ouRep ha (u : HSpace a)) (ouRepD ha (u : HSpace a) x) x :=
    (ouRep_domain ha u).2.2.1 x hx
  have hre : HasDerivAt (fun z => (ouRep ha (u : HSpace a) z).re) (ouRepD ha (u : HSpace a) x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have him : HasDerivAt (fun z => (ouRep ha (u : HSpace a) z).im) (ouRepD ha (u : HSpace a) x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  have him0 : HasDerivAt (fun z => (ouRep ha (u : HSpace a) z).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hx] with z hz
      exact hreal z hz.le)
  have hev : (fun z => (ouRep ha (u : HSpace a) |z|).re) =ᶠ[𝓝 x]
      fun z => (ouRep ha (u : HSpace a) z).re := by
    filter_upwards [lt_mem_nhds hx] with z hz
    rw [abs_of_pos hz]
  exact ⟨hre.congr_of_eventuallyEq hev, him.unique him0⟩

/-- On any real-valued element `w ∈ dom0Submodule D.ha`, `opDot D w` coincides with
`toX2 a (linOpDotPtU ν β wu wv) (linOpDotPtV ν β wu wv)` where `wu, wv` are the even real
extensions of the canonical `ouRep` of `w`. -/
theorem opDot_eq_toX2_linOpDotPt :
    ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      let a := refA ν β
      let D := Φ.PF.coupled β hβ
      ∀ (w : dom0Submodule D.ha),
        (∀ x ≥ 0, (ouRep D.ha (dom0Incl D.ha w).1 x).im = 0 ∧
          (ouRep D.ha (dom0Incl D.ha w).2 x).im = 0) →
        let wu : ℝ → ℝ := fun x => (ouRep D.ha (dom0Incl D.ha w).1 |x|).re
        let wv : ℝ → ℝ := fun x => (ouRep D.ha (dom0Incl D.ha w).2 |x|).re
        MemLp (fun x => (linOpDotPtU ν β wu wv x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (linOpDotPtV ν β wu wv x : ℂ)) 2 (ouMeasure a) ∧
        opDot D w = toX2 a (linOpDotPtU ν β wu wv) (linOpDotPtV ν β wu wv) := by
  have hνI' := hνI Φ
  have hν0' := hν0 Φ
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨-, -, -, hE, hR, -, hFW, hall⟩ := h1 ν hνI'
  refine ⟨max (β₁ + 1) 1, fun β hβ hb => ?_⟩
  simp only [max_le_iff] at hb
  have b1' : β₁ < β := by linarith [hb.1]
  have hnhds : Ici β₁ ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds b1') Ioi_subset_Ici_self
  have hEd : HasDerivAt (ProfileC1.refEBcf canonK canonK' ν)
      (deriv (ProfileC1.refEBcf canonK canonK' ν) β) β :=
    ((hE.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd : HasDerivAt (ProfileC1.refRBcf canonK canonK' ν)
      (deriv (ProfileC1.refRBcf canonK canonK' ν) β) β :=
    ((hR.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hvals : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ),
      ProfileC1.refEBcf canonK canonK' ν t ξ = ProfileC1.refE canonK canonK' ν t ξ ∧
      ProfileC1.refRBcf canonK canonK' ν t ξ = ProfileC1.refR canonK canonK' ν t ξ := fun t ht ξ =>
    (hall t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ
  -- Pointwise derivative values of `refEBcf` and `refRBcf` for `x ≥ 0`
  have hEpt : ∀ x : ℝ, ∀ hx : 0 ≤ x,
      β * deriv (ProfileC1.refEBcf canonK canonK' ν) β ⟨x, hx⟩ =
        refDot (fun β' => profEvalE ν β' x) β := by
    intro x hx
    let ξ : Ici (0 : ℝ) := ⟨x, hx⟩
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ ξ
    have d1 : HasDerivAt (fun t => ProfileC1.refEBcf canonK canonK' ν t ξ)
        (deriv (ProfileC1.refEBcf canonK canonK' ν) β ξ) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hEd
    have heq : (fun t => ProfileC1.refEBcf canonK canonK' ν t ξ) =ᶠ[𝓝 β]
        fun t => profEvalE ν t x := by
      filter_upwards [hnhds] with t ht
      rw [(hvals t ht ξ).1]
      unfold ProfileC1.refE profEvalE Dyn.profW
      rw [abs_of_nonneg hx]; rfl
    have e1 := (d1.congr_of_eventuallyEq heq.symm).deriv
    unfold refDot
    rw [← e1]
  have hRpt : ∀ x : ℝ, ∀ hx : 0 ≤ x,
      β * (ν * deriv (ProfileC1.refRBcf canonK canonK' ν) β ⟨x, hx⟩) =
        refDot (fun β' => profEvalE ν β' x * Dyn.profF ν β' x) β := by
    intro x hx
    let ξ : Ici (0 : ℝ) := ⟨x, hx⟩
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ ξ
    have d1 : HasDerivAt (fun t => ν * ProfileC1.refRBcf canonK canonK' ν t ξ)
        (ν * deriv (ProfileC1.refRBcf canonK canonK' ν) β ξ) β :=
      (ev.hasFDerivAt.comp_hasDerivAt β hRd).const_mul ν
    have heq : (fun t => ν * ProfileC1.refRBcf canonK canonK' ν t ξ) =ᶠ[𝓝 β]
        fun t => profEvalE ν t x * Dyn.profF ν t x := by
      filter_upwards [hnhds] with t ht
      rw [(hvals t ht ξ).2]
      unfold ProfileC1.refR profEvalE Dyn.profW Dyn.profF
      rw [abs_of_nonneg hx]
      have hνne : ν ≠ 0 := hν0'.ne'
      field_simp [hνne]
      rfl
    have e1 := (d1.congr_of_eventuallyEq heq.symm).deriv
    unfold refDot
    rw [← e1]
  dsimp only
  intro w hreal
  let a := refA ν β
  let D := Φ.PF.coupled β hβ
  let U := dom0Incl D.ha w
  let wu : ℝ → ℝ := fun x => (ouRep D.ha U.1 |x|).re
  let wv : ℝ → ℝ := fun x => (ouRep D.ha U.2 |x|).re
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (dom0ToDom D.ha w).2
  have s1 : (U.1 : ℝ → ℂ) =ᵐ[ouMeasure a] ouRep D.ha U.1 :=
    (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨U.1, p1⟩)).2.1
  have s2 : (U.2 : ℝ → ℂ) =ᵐ[ouMeasure a] ouRep D.ha U.2 :=
    (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨U.2, p2⟩)).2.1
  let E' := deriv (ProfileC1.refEBcf canonK canonK' ν) β
  let R' := deriv (ProfileC1.refRBcf canonK canonK' ν) β
  -- Expand `opDot D w` via `opDot_apply` and `block2x2L_apply`
  have hop : opDot D w =
      (-((β * deriv (refA ν) β : ℝ) : ℂ) • ThermoBlowup.dilOp D.ha ⟨U.1, p1⟩ +
        ((β : ℝ) : ℂ) • ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 -
          multOfBcfL D.ha E' U.1 + (-ν) • multOfBcfL D.ha R' U.2),
       -((β * deriv (refA ν) β : ℝ) : ℂ) • ThermoBlowup.dilOp D.ha ⟨U.2, p2⟩ +
        ((β : ℝ) : ℂ) • (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2)) := by
    rw [opDot_apply D w]
    have eM : physMultPertDeriv canonK canonK' ν D.ha β U =
        ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
            (-ν) • multOfBcfL D.ha R' U.2,
          ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2) := by
      unfold physMultPertDeriv
      exact block2x2L_apply _ _ _ _ _
    rw [eM]
    rfl
  -- Check a.e. equality for component 1
  have hae1 : (((opDot D w).1 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (linOpDotPtU ν β wu wv x : ℂ) := by
    rw [hop]
    dsimp only
    filter_upwards [CentralCol.ae_pos_ouMeasure a, s1, s2,
      dilOp_ae D.ha ⟨U.1, p1⟩,
      multOfBcf_ae D.ha E' U.1,
      multOfBcf_ae D.ha R' U.2,
      Lp.coeFn_add (-((β * deriv (refA ν) β : ℝ) : ℂ) • ThermoBlowup.dilOp D.ha ⟨U.1, p1⟩)
        (((β : ℝ) : ℂ) • ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 -
          multOfBcfL D.ha E' U.1 + (-ν) • multOfBcfL D.ha R' U.2)),
      Lp.coeFn_smul (-((β * deriv (refA ν) β : ℝ) : ℂ)) (ThermoBlowup.dilOp D.ha ⟨U.1, p1⟩),
      Lp.coeFn_smul ((β : ℝ) : ℂ) ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 -
          multOfBcfL D.ha E' U.1 + (-ν) • multOfBcfL D.ha R' U.2),
      Lp.coeFn_add ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1)
        ((-ν) • multOfBcfL D.ha R' U.2),
      Lp.coeFn_sub ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1) (multOfBcfL D.ha E' U.1),
      Lp.coeFn_smul (deriv (ProfileC1.refMu canonK canonK' ν) β) U.1,
      Lp.coeFn_smul (-ν) (multOfBcfL D.ha R' U.2)]
      with x hx hs1 hs2 hdil hME hMR hadd hsm1 hsm2 hadd2 hsub2 hsm3 hsm4
    obtain ⟨hdwu, him1⟩ := ouRep_re_hasDerivAt D.ha ⟨U.1, p1⟩ (fun z hz => (hreal z hz).1) hx
    have hu_eq : ouRep D.ha U.1 x = ((wu x : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [wu, abs_of_pos hx]
      · rw [Complex.ofReal_im]; exact (hreal x hx.le).1
    have hv_eq : ouRep D.ha U.2 x = ((wv x : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [wv, abs_of_pos hx]
      · rw [Complex.ofReal_im]; exact (hreal x hx.le).2
    have hd_eq : ouRepD D.ha U.1 x = ((deriv wu x : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]; exact hdwu.deriv.symm
      · rw [Complex.ofReal_im]; exact him1
    have hME' : ((multOfBcfL D.ha E' U.1 : HSpace a) : ℝ → ℂ) x =
        (E' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.1 : ℝ → ℂ) x := hME
    have hMR' : ((multOfBcfL D.ha R' U.2 : HSpace a) : ℝ → ℂ) x =
        (R' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.2 : ℝ → ℂ) x := hMR
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hadd2, Pi.add_apply,
      hsub2, Pi.sub_apply, hsm3, Pi.smul_apply, hsm4, Pi.smul_apply,
      hdil, hME', hMR', hs1, hs2, hu_eq, hv_eq, hd_eq]
    simp only [smul_eq_mul, Complex.real_smul, max_eq_left hx.le]
    have hE'x := hEpt x hx.le
    have hR'x := hRpt x hx.le
    have hmu' : deriv (ProfileC1.refMu canonK canonK' ν) β = deriv (refMu ν) β := rfl
    rw [hmu']
    unfold linOpDotPtU Dyn.dilOp
    rw [← hE'x, ← hR'x]
    unfold refDot
    push_cast
    ring
  -- Check a.e. equality for component 2
  have hae2 : (((opDot D w).2 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (linOpDotPtV ν β wu wv x : ℂ) := by
    rw [hop]
    dsimp only
    filter_upwards [CentralCol.ae_pos_ouMeasure a, s1, s2,
      dilOp_ae D.ha ⟨U.2, p2⟩,
      multOfBcf_ae D.ha E' U.1,
      multOfBcf_ae D.ha R' U.2,
      Lp.coeFn_add (-((β * deriv (refA ν) β : ℝ) : ℂ) • ThermoBlowup.dilOp D.ha ⟨U.2, p2⟩)
        (((β : ℝ) : ℂ) • (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2)),
      Lp.coeFn_smul (-((β * deriv (refA ν) β : ℝ) : ℂ)) (ThermoBlowup.dilOp D.ha ⟨U.2, p2⟩),
      Lp.coeFn_smul ((β : ℝ) : ℂ) (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2),
      Lp.coeFn_add (ν⁻¹ • multOfBcfL D.ha E' U.1) (multOfBcfL D.ha R' U.2),
      Lp.coeFn_smul ν⁻¹ (multOfBcfL D.ha E' U.1)]
      with x hx hs1 hs2 hdil hME hMR hadd hsm1 hsm2 hadd2 hsm3
    obtain ⟨hdwv, him2⟩ := ouRep_re_hasDerivAt D.ha ⟨U.2, p2⟩ (fun z hz => (hreal z hz).2) hx
    have hu_eq : ouRep D.ha U.1 x = ((wu x : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [wu, abs_of_pos hx]
      · rw [Complex.ofReal_im]; exact (hreal x hx.le).1
    have hv_eq : ouRep D.ha U.2 x = ((wv x : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [wv, abs_of_pos hx]
      · rw [Complex.ofReal_im]; exact (hreal x hx.le).2
    have hd_eq : ouRepD D.ha U.2 x = ((deriv wv x : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]; exact hdwv.deriv.symm
      · rw [Complex.ofReal_im]; exact him2
    have hME' : ((multOfBcfL D.ha E' U.1 : HSpace a) : ℝ → ℂ) x =
        (E' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.1 : ℝ → ℂ) x := hME
    have hMR' : ((multOfBcfL D.ha R' U.2 : HSpace a) : ℝ → ℂ) x =
        (R' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.2 : ℝ → ℂ) x := hMR
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hadd2, Pi.add_apply,
      hsm3, Pi.smul_apply, hdil, hME', hMR', hs1, hs2, hu_eq, hv_eq, hd_eq]
    simp only [smul_eq_mul, Complex.real_smul, max_eq_left hx.le]
    have hE'x := hEpt x hx.le
    have hR'x := hRpt x hx.le
    unfold linOpDotPtV Dyn.dilOp
    rw [← hE'x, ← hR'x]
    unfold refDot
    have hνne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0'.ne'
    push_cast
    field_simp [hνne]
    ring
  have hm1 : MemLp (fun x => (linOpDotPtU ν β wu wv x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (opDot D w).1).ae_eq hae1
  have hm2 : MemLp (fun x => (linOpDotPtV ν β wu wv x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (opDot D w).2).ae_eq hae2
  refine ⟨hm1, hm2, Prod.ext ?_ ?_⟩
  · change (opDot D w).1 = R10.toLpOU a (fun x => (linOpDotPtU ν β wu wv x : ℂ))
    rw [R10.toLpOU_eq_of_memLp hm1]
    exact Lp.ext (hae1.trans hm1.coeFn_toLp.symm)
  · change (opDot D w).2 = R10.toLpOU a (fun x => (linOpDotPtV ν β wu wv x : ℂ))
    rw [R10.toLpOU_eq_of_memLp hm2]
    exact Lp.ext (hae2.trans hm2.coeFn_toLp.symm)

/-- `modeLdotSjR` equals `(G.psi j (opDot D (G.redSD j R))).re` and also
`(G.psiDot j R + G.gam j * G.psi j R).re`. -/
theorem modeLdotSjR_eq :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β →
      ∀ (j : ModeIdx) (Ru Rv : ℝ → ℝ),
        let R := toX2 (refA ν β) Ru Rv
        modeLdotSjR Φ.PF β hβ j Ru Rv =
          (Φ.modes.psi j hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.redSD j hβ R))).re ∧
        modeLdotSjR Φ.PF β hβ j Ru Rv =
          (Φ.modes.psiDot j hβ R + Φ.modes.gam j hβ * Φ.modes.psi j hβ R).re := by
  obtain ⟨β₁, h1⟩ := opDot_eq_toX2_linOpDotPt Φ
  obtain ⟨β₂, hβ₂, h2⟩ := SmoothModes.deriv_formulas Φ.isNamed Φ.modes
  refine ⟨max β₁ β₂, hβ₂.trans (le_max_right _ _), fun β hβ hb j Ru Rv => ?_⟩
  have hb1 : β₁ ≤ β := (le_max_left β₁ β₂).trans hb.le
  have hb2 : β₂ < β := lt_of_le_of_lt (le_max_right β₁ β₂) hb
  have hbs : Φ.modes.βs < β := hβ₂.trans_lt hb2
  set R := toX2 (refA ν β) Ru Rv
  have hreal := (reducedRes_star_real Φ hβ j (star_toX2 (a := refA ν β) (u := Ru) (v := Rv))).2
  have hop := (h1 β hβ hb1 (Φ.modes.redSD j hβ R) hreal).2.2
  have heq : modeLdotSjR Φ.PF β hβ j Ru Rv =
      (Φ.modes.psi j hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.redSD j hβ R))).re := by
    rw [psi_eq_self Φ hβ hbs j, hop]
    rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  have hdf := (h2 β hβ hb2 j).1 R
  have hsum : Φ.modes.psi j hβ (opDot (Φ.PF.coupled β hβ) (Φ.modes.redSD j hβ R)) =
      Φ.modes.psiDot j hβ R + Φ.modes.gam j hβ * Φ.modes.psi j hβ R := by
    linear_combination -hdf
  rw [hsum]

/-! ### 2. Classical `ContDiff ℝ ∞` smoothness of reference columns and all five eigenfunctions -/

include Φ in
/-- `refFaU`, `refFaV`, `refF0U`, `profF`, `profW` are `ContDiff ℝ ∞` on `ℝ` for all large `β`. -/
theorem refCols_contDiff_infty :
    ∃ β₁ : ℝ, ∀ β ≥ β₁,
      ContDiff ℝ ∞ (Dyn.profF ν β) ∧ ContDiff ℝ ∞ (Dyn.profW ν β) ∧
      ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧
      ContDiff ℝ ∞ (refF0U ν β) := by
  obtain ⟨β₁, h1⟩ := refProfile_contDiff canonColdFamily
  refine ⟨β₁, fun β hβ => ?_⟩
  obtain ⟨hf, hf', hw, hw'⟩ := h1 β hβ ν (hνI Φ)
  have eF : Dyn.profF ν β = refF canonK canonK' ν β := rfl
  have eW : Dyn.profW ν β = refW canonK canonK' ν β := rfl
  have eF' : Dyn.profF' ν β = refF' canonK canonK' ν β := rfl
  have eW' : Dyn.profW' ν β = refW' canonK canonK' ν β := rfl
  refine ⟨eF ▸ hf, eW ▸ hw, ?_, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun x => -(x * Dyn.profF' ν β x))
    rw [eF']; exact (contDiff_id.mul hf').neg
  · show ContDiff ℝ ∞ (fun x => -(x * Dyn.profW' ν β x) - 2)
    rw [eW']; exact (contDiff_id.mul hw').neg.sub contDiff_const
  · show ContDiff ℝ ∞ (Dyn.profF ν β)
    rw [eF]; exact hf

set_option maxHeartbeats 1200000 in
/-- Helper: even extension of a `ClassicalNeumann` function solving a smooth 2nd-order linear ODE
is `ContDiff ℝ ∞` on all of `ℝ` and solves the ODE at every `x : ℝ`. -/
private lemma even_ode_contDiff_infty {a μ ν lam : ℝ} (hν0 : 0 < ν)
    {f w : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (hef : ∀ x, f (-x) = f x) (hew : ∀ x, w (-x) = w x)
    {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂)
    (heu : ∀ x, u (-x) = u x) (hev : ∀ x, v (-x) = v x)
    (hodeU : ∀ x > 0, ν * u₂ x - a * x * u₁ x + μ * u x - Real.exp (w x) * (u x + f x * v x) = lam * u x)
    (hodeV : ∀ x > 0, v₂ x - a * x * v₁ x + ν⁻¹ * Real.exp (w x) * (u x + f x * v x) = lam * v x) :
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
    (∀ x : ℝ, ν * deriv (deriv u) x - a * x * deriv u x + μ * u x -
        Real.exp (w x) * (u x + f x * v x) = lam * u x) ∧
    (∀ x : ℝ, deriv (deriv v) x - a * x * deriv v x +
        ν⁻¹ * Real.exp (w x) * (u x + f x * v x) = lam * v x) := by
  -- Helper: right derivative at `0` from `ContinuousOn g (Ici 0)`, `HasDerivAt g (g' z) z` for `z > 0`, and `Tendsto g' (𝓝[>] 0) (𝓝 L)`
  have right_deriv_zero : ∀ {g g' : ℝ → ℝ} {L : ℝ},
      ContinuousOn g (Ici 0) → (∀ z > 0, HasDerivAt g (g' z) z) →
      Tendsto g' (𝓝[>] 0) (𝓝 L) → HasDerivWithinAt g L (Ici 0) 0 := by
    intro g g' L hcg hdg hlim
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.mem_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
    obtain ⟨δ, hδ, h1⟩ := h1
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun t ⟨ht_ball, ht_set⟩ => ?_⟩
    have htpos : 0 < t := lt_of_le_of_ne ht_set.1 (Ne.symm ht_set.2)
    have hsub : Icc 0 t ⊆ Ici 0 := fun z hz => hz.1
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g g' htpos (hcg.mono hsub)
      (fun z hz => hdg z hz.1)
    have hcdist : c ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos] at ht_ball
      exact hc.2.trans ht_ball
    have hcl : dist (g' c) L < ε := h1 ⟨hcdist, hc.1⟩
    rw [sub_zero] at hmv
    change dist (slope g 0 t) L < ε
    rw [slope_def_field, sub_zero, ← hmv]
    exact hcl
  -- Define odd extensions of `u₁, v₁` and even extensions of `u₂, v₂`
  let U1 : ℝ → ℝ := ThermoBlowup.oddExt u₁
  let V1 : ℝ → ℝ := ThermoBlowup.oddExt v₁
  let U2 : ℝ → ℝ := fun x =>
    (a * x * U1 x + (lam - μ) * u x + Real.exp (w x) * (u x + f x * v x)) / ν
  let V2 : ℝ → ℝ := fun x =>
    a * x * V1 x + lam * v x - ν⁻¹ * Real.exp (w x) * (u x + f x * v x)
  have hu2_eq : ∀ x > 0, u₂ x = U2 x := fun x hx => by
    have h := hodeU x hx
    have h1 : U1 x = u₁ x := oddExt_of_nonneg hx.le
    dsimp only [U2]; rw [h1, eq_div_iff hν0.ne']; linarith
  have hv2_eq : ∀ x > 0, v₂ x = V2 x := fun x hx => by
    have h := hodeV x hx
    have h1 : V1 x = v₁ x := oddExt_of_nonneg hx.le
    dsimp only [V2]; rw [h1]; linarith
  -- First, show `HasDerivAt u (U1 x) x`, `HasDerivAt U1 (U2 x) x`, and same for `v, V1, V2` on all of `ℝ`
  have hasD_even : ∀ {g g₁ g₂ : ℝ → ℝ}, ClassicalNeumann g g₁ g₂ → (∀ x, g (-x) = g x) →
      ∀ x : ℝ, HasDerivAt g (ThermoBlowup.oddExt g₁ x) x := by
    intro g g₁ g₂ hg heg x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have h1 : HasDerivAt g (g₁ (-x)) (-x) := hg.deriv1 (-x) hpos
      have h2 := h1.comp x (hasDerivAt_neg x)
      have heq : g ∘ Neg.neg = g := funext heg
      rw [heq] at h2
      refine h2.congr_deriv ?_
      rw [oddExt_of_neg hx]; ring
    · have hr0 : HasDerivWithinAt g 0 (Ici 0) 0 := by
        have hr := right_deriv_zero hg.cont0 hg.deriv1
          ((hg.cont1 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
        rwa [hg.neumann] at hr
      have hl0 : HasDerivWithinAt g 0 (Iic 0) 0 := by
        have hcomp := hr0.comp (0 : ℝ) (hasDerivWithinAt_neg (0 : ℝ) (Iic 0)) (fun z hz => by
          simp only [mem_Iic] at hz; simp only [mem_Ici]; linarith)
        have heq : g ∘ Neg.neg = g := funext heg
        rw [heq] at hcomp
        simpa using hcomp
      have hboth := hl0.union hr0
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hboth
      refine hboth.congr_deriv ?_
      rw [oddExt_of_nonneg le_rfl, hg.neumann]
    · refine (hg.deriv1 x hx).congr_deriv ?_
      rw [oddExt_of_nonneg hx.le]
  have hdu : ∀ x, HasDerivAt u (U1 x) x := hasD_even hu heu
  have hdv : ∀ x, HasDerivAt v (V1 x) x := hasD_even hv hev
  have hU1_odd : ∀ x, U1 (-x) = -U1 x := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · dsimp only [U1]; rw [oddExt_of_nonneg (neg_pos.mpr hx).le, oddExt_of_neg hx, neg_neg]
    · dsimp only [U1]; rw [neg_zero, oddExt_of_nonneg le_rfl, hu.neumann, neg_zero]
    · dsimp only [U1]; rw [oddExt_of_neg (neg_lt_zero.mpr hx), oddExt_of_nonneg hx.le, neg_neg]
  have hV1_odd : ∀ x, V1 (-x) = -V1 x := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · dsimp only [V1]; rw [oddExt_of_nonneg (neg_pos.mpr hx).le, oddExt_of_neg hx, neg_neg]
    · dsimp only [V1]; rw [neg_zero, oddExt_of_nonneg le_rfl, hv.neumann, neg_zero]
    · dsimp only [V1]; rw [oddExt_of_neg (neg_lt_zero.mpr hx), oddExt_of_nonneg hx.le, neg_neg]
  have hU2_even : ∀ x, U2 (-x) = U2 x := fun x => by
    dsimp only [U2]; rw [hU1_odd, heu, hev, hef, hew]; ring
  have hV2_even : ∀ x, V2 (-x) = V2 x := fun x => by
    dsimp only [V2]; rw [hV1_odd, heu, hev, hef, hew]; ring
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hdu x).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hdv x).continuousAt
  have hcU1 : Continuous U1 := by
    have h1 : ContinuousOn U1 (Ici 0) := hu.cont1.congr fun x hx => oddExt_of_nonneg (mem_Ici.mp hx)
    have h2 : ContinuousOn U1 (Iic 0) := by
      have hcomp := (h1.comp continuous_neg.continuousOn (fun x hx => Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hx)))).neg
      exact hcomp.congr fun x _ => by rw [Pi.neg_apply, Function.comp_apply, hU1_odd, neg_neg]
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici
  have hcV1 : Continuous V1 := by
    have h1 : ContinuousOn V1 (Ici 0) := hv.cont1.congr fun x hx => oddExt_of_nonneg (mem_Ici.mp hx)
    have h2 : ContinuousOn V1 (Iic 0) := by
      have hcomp := (h1.comp continuous_neg.continuousOn (fun x hx => Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hx)))).neg
      exact hcomp.congr fun x _ => by rw [Pi.neg_apply, Function.comp_apply, hV1_odd, neg_neg]
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici
  have hcU2 : Continuous U2 :=
    ((((continuous_const.mul continuous_id).mul hcU1).add (continuous_const.mul hcu)).add
      ((Real.continuous_exp.comp hw.continuous).mul (hcu.add (hf.continuous.mul hcv)))).div_const ν
  have hcV2 : Continuous V2 :=
    (((continuous_const.mul continuous_id).mul hcV1).add (continuous_const.mul hcv)).sub
      ((continuous_const.mul (Real.continuous_exp.comp hw.continuous)).mul
        (hcu.add (hf.continuous.mul hcv)))
  have hasD_odd : ∀ {G1 G2 g₁ g₂ : ℝ → ℝ}, (∀ x > 0, HasDerivAt g₁ (g₂ x) x) →
      (∀ x > 0, G1 x = g₁ x) → (∀ x > 0, g₂ x = G2 x) →
      (∀ x, G1 (-x) = -G1 x) → (∀ x, G2 (-x) = G2 x) →
      Continuous G1 → Continuous G2 → ∀ x : ℝ, HasDerivAt G1 (G2 x) x := by
    intro G1 G2 g₁ g₂ hd1 hG1 hg2 hodd heven hC1 hC2 x
    have hpos_d : ∀ z > 0, HasDerivAt G1 (G2 z) z := fun z hz => by
      have h1 := (hd1 z hz).congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hz] with y hy; exact hG1 y hy)
      rwa [hg2 z hz] at h1
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 := (hpos_d (-x) (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)
      have h2 := h1.neg
      have heq : -(G1 ∘ Neg.neg) = G1 := funext fun z => by
        show -(G1 (-z)) = G1 z; rw [hodd z, neg_neg]
      rw [heq] at h2
      refine h2.congr_deriv ?_
      rw [heven x]; ring
    · have hr : HasDerivWithinAt G1 (G2 0) (Ici 0) 0 :=
        right_deriv_zero hC1.continuousOn hpos_d (hC2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have hl : HasDerivWithinAt G1 (G2 0) (Iic 0) 0 := by
        have hcomp := (hr.comp (0 : ℝ) (hasDerivWithinAt_neg (0 : ℝ) (Iic 0)) (fun z hz => by
          simp only [mem_Iic] at hz; simp only [mem_Ici]; linarith)).neg
        have heq : -(G1 ∘ Neg.neg) = G1 := funext fun z => by
          show -(G1 (-z)) = G1 z; rw [hodd z, neg_neg]
        rw [heq] at hcomp
        exact hcomp.congr_deriv (by ring)
      have hboth := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hboth
    · exact hpos_d x hx
  have hdU1 : ∀ x, HasDerivAt U1 (U2 x) x :=
    hasD_odd hu.deriv2 (fun x hx => oddExt_of_nonneg hx.le) hu2_eq hU1_odd hU2_even hcU1 hcU2
  have hdV1 : ∀ x, HasDerivAt V1 (V2 x) x :=
    hasD_odd hv.deriv2 (fun x hx => oddExt_of_nonneg hx.le) hv2_eq hV1_odd hV2_even hcV1 hcV2
  have e1 : deriv u = U1 := funext fun x => (hdu x).deriv
  have e2 : deriv U1 = U2 := funext fun x => (hdU1 x).deriv
  have e3 : deriv v = V1 := funext fun x => (hdv x).deriv
  have e4 : deriv V1 = V2 := funext fun x => (hdV1 x).deriv
  -- Bootstrap `ContDiff ℝ n` for all `n : ℕ`
  have hboot : ∀ n : ℕ, ContDiff ℝ n u ∧ ContDiff ℝ n U1 ∧ ContDiff ℝ n v ∧ ContDiff ℝ n V1 := by
    intro n
    induction n with
    | zero => exact ⟨contDiff_zero.mpr hcu, contDiff_zero.mpr hcU1, contDiff_zero.mpr hcv, contDiff_zero.mpr hcV1⟩
    | succ n ih =>
      obtain ⟨hu_n, hU1_n, hv_n, hV1_n⟩ := ih
      have hc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
      rw [hc]
      have hf_n : ContDiff ℝ n f := hf.of_le (by simp)
      have hw_n : ContDiff ℝ n w := hw.of_le (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [contDiff_succ_iff_deriv]
        exact ⟨fun x => (hdu x).differentiableAt, fun h => absurd h (by simp), by rw [e1]; exact hU1_n⟩
      · rw [contDiff_succ_iff_deriv]
        refine ⟨fun x => (hdU1 x).differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [e2]
        exact ((((contDiff_const.mul contDiff_id).mul hU1_n).add (contDiff_const.mul hu_n)).add
          (hw_n.exp.mul (hu_n.add (hf_n.mul hv_n)))).div_const ν
      · rw [contDiff_succ_iff_deriv]
        exact ⟨fun x => (hdv x).differentiableAt, fun h => absurd h (by simp), by rw [e3]; exact hV1_n⟩
      · rw [contDiff_succ_iff_deriv]
        refine ⟨fun x => (hdV1 x).differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [e4]
        exact (((contDiff_const.mul contDiff_id).mul hV1_n).add (contDiff_const.mul hv_n)).sub
          ((contDiff_const.mul hw_n.exp).mul (hu_n.add (hf_n.mul hv_n)))
  refine ⟨contDiff_infty.mpr fun n => (hboot n).1, contDiff_infty.mpr fun n => (hboot n).2.2.1,
    fun x => ?_, fun x => ?_⟩
  · rw [e1, e2]
    dsimp only [U2]
    have hνne : ν ≠ 0 := hν0.ne'
    field_simp [hνne]
    ring
  · rw [e3, e4]
    dsimp only [V2]
    ring

/-- **All five mode eigenfunctions are `ContDiff ℝ ∞` on `ℝ` and satisfy the classical pointwise
eigen-equations `linOpPtU/V = λ_i phiU/V` everywhere on `ℝ`.** -/
theorem modes_classical_infty :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      let S := Φ.PF.five β hβ
      ∀ i : ModeIdx,
        ContDiff ℝ ∞ (S.phiU i) ∧ ContDiff ℝ ∞ (S.phiV i) ∧
        ∀ x : ℝ,
          linOpPtU ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiU i x ∧
          linOpPtV ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiV i x := by
  obtain ⟨β₁, h1⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₂, h2⟩ := refCols_contDiff_infty Φ
  refine ⟨max βmin (max β₁ β₂), le_max_left _ _, fun β hβ hb i => ?_⟩
  have hb1 : β₁ ≤ β := (le_max_left β₁ β₂).trans ((le_max_right βmin _).trans hb)
  have hb2 : β₂ ≤ β := (le_max_right β₁ β₂).trans ((le_max_right βmin _).trans hb)
  obtain ⟨hu, hv⟩ := h1 β hβ hb1 i
  obtain ⟨hf, hw, -, -, -⟩ := h2 β hb2
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  -- From `linOp_classical` + `S.hphi_eig`, we get the pointwise ODE a.e. on `(0, ∞)`, hence everywhere on `(0, ∞)` by continuity
  obtain ⟨mU, mV, hm, hL⟩ := Exact.linOp_classical D hu hv
  have hphi_eq : toX2 (refA ν β) (S.phiU i) (S.phiV i) = (S.phi i : H2Space (refA ν β)) :=
    (phi_eq_toX2 S i).symm
  have hsub_eq : (⟨toX2 (refA ν β) (S.phiU i) (S.phiV i), hm⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      S.phi i := Subtype.ext hphi_eq
  have heig_X2 : toX2 (refA ν β) (linOpPtU ν β (S.phiU i) (S.phiV i))
      (linOpPtV ν β (S.phiU i) (S.phiV i)) =
      ((S.eig i : ℝ) : ℂ) • toX2 (refA ν β) (S.phiU i) (S.phiV i) := by
    rw [← hL, hsub_eq, S.hphi_eig i, hphi_eq]
  have hmu_u : MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_complex (hu.memLp0 D.ha)
  have hmu_v : MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_complex (hv.memLp0 D.ha)
  -- Extract a.e. equalities on `Ioi 0`
  have haeU : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ν * phiU2 S i x - refA ν β * x * phiU1 S i x + refMu ν β * S.phiU i x -
        Real.exp (Dyn.profW ν β x) * (S.phiU i x + Dyn.profF ν β x * S.phiV i x) =
      S.eig i * S.phiU i x := by
    have hLp := congrArg Prod.fst heig_X2
    have h1' : (R10.toLpOU (refA ν β) (fun x => (linOpPtU ν β (S.phiU i) (S.phiV i) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)]
        fun x => ((S.eig i * S.phiU i x : ℝ) : ℂ) := by
      change ((toX2 (refA ν β) (linOpPtU ν β (S.phiU i) (S.phiV i))
        (linOpPtV ν β (S.phiU i) (S.phiV i))).1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] _
      rw [hLp]
      dsimp only [toX2, Prod.smul_fst]
      filter_upwards [Lp.coeFn_smul ((S.eig i : ℝ) : ℂ) (R10.toLpOU (refA ν β) (fun x => (S.phiU i x : ℂ))),
        R10.toLpOU_coeFn_of_memLp hmu_u] with x hsm hco
      rw [hsm, Pi.smul_apply, hco, smul_eq_mul]; push_cast; rfl
    have h2' : ∀ᵐ x ∂(ouMeasure (refA ν β)),
        linOpPtU ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiU i x := by
      filter_upwards [R10.toLpOU_coeFn_of_memLp mU, h1'] with x hco1 hco2
      exact Complex.ofReal_injective (hco1.symm.trans hco2)
    have h3' := ae_Ioi_of_ae_ouMeasure h2'
    filter_upwards [h3', self_mem_ae_restrict measurableSet_Ioi] with x hx hpos
    obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq hu hpos
    unfold linOpPtU profEvalE at hx
    rw [d1, d2] at hx
    exact hx
  have haeV : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      phiV2 S i x - refA ν β * x * phiV1 S i x +
        ν⁻¹ * Real.exp (Dyn.profW ν β x) * (S.phiU i x + Dyn.profF ν β x * S.phiV i x) =
      S.eig i * S.phiV i x := by
    have hLp := congrArg Prod.snd heig_X2
    have h1' : (R10.toLpOU (refA ν β) (fun x => (linOpPtV ν β (S.phiU i) (S.phiV i) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)]
        fun x => ((S.eig i * S.phiV i x : ℝ) : ℂ) := by
      change ((toX2 (refA ν β) (linOpPtU ν β (S.phiU i) (S.phiV i))
        (linOpPtV ν β (S.phiU i) (S.phiV i))).2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] _
      rw [hLp]
      dsimp only [toX2, Prod.smul_snd]
      filter_upwards [Lp.coeFn_smul ((S.eig i : ℝ) : ℂ) (R10.toLpOU (refA ν β) (fun x => (S.phiV i x : ℂ))),
        R10.toLpOU_coeFn_of_memLp hmu_v] with x hsm hco
      rw [hsm, Pi.smul_apply, hco, smul_eq_mul]; push_cast; rfl
    have h2' : ∀ᵐ x ∂(ouMeasure (refA ν β)),
        linOpPtV ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiV i x := by
      filter_upwards [R10.toLpOU_coeFn_of_memLp mV, h1'] with x hco1 hco2
      exact Complex.ofReal_injective (hco1.symm.trans hco2)
    have h3' := ae_Ioi_of_ae_ouMeasure h2'
    filter_upwards [h3', self_mem_ae_restrict measurableSet_Ioi] with x hx hpos
    obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq hv hpos
    unfold linOpPtV profEvalE at hx
    rw [d1, d2] at hx
    exact hx
  -- Upgrade a.e. equality on `Ioi 0` to everywhere on `Ioi 0` by continuity
  have hcU_lhs : ContinuousOn (fun x => ν * phiU2 S i x - refA ν β * x * phiU1 S i x + refMu ν β * S.phiU i x -
      Real.exp (Dyn.profW ν β x) * (S.phiU i x + Dyn.profF ν β x * S.phiV i x)) (Ioi 0) :=
    (((continuousOn_const.mul (hu.cont2.mono Ioi_subset_Ici_self)).sub
      ((continuousOn_const.mul continuousOn_id).mul (hu.cont1.mono Ioi_subset_Ici_self))).add
      (continuousOn_const.mul (hu.cont0.mono Ioi_subset_Ici_self))).sub
      ((Real.continuous_exp.comp hw.continuous).continuousOn.mul
        ((hu.cont0.mono Ioi_subset_Ici_self).add
          (hf.continuous.continuousOn.mul (hv.cont0.mono Ioi_subset_Ici_self))))
  have hcU_rhs : ContinuousOn (fun x => S.eig i * S.phiU i x) (Ioi 0) :=
    continuousOn_const.mul (hu.cont0.mono Ioi_subset_Ici_self)
  have hcV_lhs : ContinuousOn (fun x => phiV2 S i x - refA ν β * x * phiV1 S i x +
      ν⁻¹ * Real.exp (Dyn.profW ν β x) * (S.phiU i x + Dyn.profF ν β x * S.phiV i x)) (Ioi 0) :=
    ((hv.cont2.mono Ioi_subset_Ici_self).sub
      ((continuousOn_const.mul continuousOn_id).mul (hv.cont1.mono Ioi_subset_Ici_self))).add
      ((continuousOn_const.mul (Real.continuous_exp.comp hw.continuous).continuousOn).mul
        ((hu.cont0.mono Ioi_subset_Ici_self).add
          (hf.continuous.continuousOn.mul (hv.cont0.mono Ioi_subset_Ici_self))))
  have hcV_rhs : ContinuousOn (fun x => S.eig i * S.phiV i x) (Ioi 0) :=
    continuousOn_const.mul (hv.cont0.mono Ioi_subset_Ici_self)
  have eq_of_ae_Ioi : ∀ {f g : ℝ → ℝ}, f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g →
      ContinuousOn f (Ioi 0) → ContinuousOn g (Ioi 0) → ∀ x > 0, f x = g x := by
    intro f g hae hcf hcg x hx
    by_contra hne
    have hcont : ContinuousAt (fun z => f z - g z) x :=
      (hcf.sub hcg).continuousAt (Ioi_mem_nhds hx)
    have hopen_nb : ∀ᶠ z in 𝓝 x, f z ≠ g z ∧ 0 < z :=
      (hcont.eventually_ne (sub_ne_zero.mpr hne)).and (Ioi_mem_nhds hx) |>.mono fun z ⟨h1, h2⟩ =>
        ⟨sub_ne_zero.mp h1, h2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen_nb
    have hsub : Ioo (x - δ) (x + δ) ⊆ {z | z ∈ Ioi (0 : ℝ) ∧ f z ≠ g z} := fun z hz => by
      have hdist : dist z x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
      exact ⟨(hball hdist).2, (hball hdist).1⟩
    have hzero : volume {z | z ∈ Ioi (0 : ℝ) ∧ f z ≠ g z} = 0 := by
      have h1 := ae_restrict_iff' measurableSet_Ioi |>.mp hae
      rw [ae_iff] at h1
      convert h1 using 2
      ext z; simp [not_imp]
    have hle := measure_mono (μ := volume) hsub
    rw [hzero, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have hodeU : ∀ x > 0, ν * phiU2 S i x - refA ν β * x * phiU1 S i x + refMu ν β * S.phiU i x -
      Real.exp (Dyn.profW ν β x) * (S.phiU i x + Dyn.profF ν β x * S.phiV i x) =
      S.eig i * S.phiU i x :=
    eq_of_ae_Ioi haeU hcU_lhs hcU_rhs
  have hodeV : ∀ x > 0, phiV2 S i x - refA ν β * x * phiV1 S i x +
      ν⁻¹ * Real.exp (Dyn.profW ν β x) * (S.phiU i x + Dyn.profF ν β x * S.phiV i x) =
      S.eig i * S.phiV i x :=
    eq_of_ae_Ioi haeV hcV_lhs hcV_rhs
  have heu : ∀ x, S.phiU i (-x) = S.phiU i x := fun x => by unfold FiveModeData.phiU; rw [abs_neg]
  have hev : ∀ x, S.phiV i (-x) = S.phiV i x := fun x => by unfold FiveModeData.phiV; rw [abs_neg]
  have hef : ∀ x, Dyn.profF ν β (-x) = Dyn.profF ν β x := fun x => by unfold Dyn.profF; rw [abs_neg]
  have hew : ∀ x, Dyn.profW ν β (-x) = Dyn.profW ν β x := fun x => by unfold Dyn.profW; rw [abs_neg]
  obtain ⟨cU, cV, eU, eV⟩ := even_ode_contDiff_infty (hν0 Φ) hf hw hef hew hu hv heu hev hodeU hodeV
  exact ⟨cU, cV, fun x => ⟨eU x, eV x⟩⟩

/-! ### 3. Parameter `C¹` of `phiU/V`, `phiDotU/V`, `projPhiDotU/V`, `modeGamma`, `uc8Kappa`, `pinCoeff` -/

/-- Joint continuity of `(w, x) ↦ ouRep ha₀ (dom0Incl ha₀ w).1 x` on `dom0Submodule ha₀ × [0, ∞)`. -/
lemma continuousOn_ouRep_dom0U {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (fun p : dom0Submodule ha₀ × ℝ => ouRep ha₀ (dom0Incl ha₀ p.1).1 p.2)
      (univ ×ˢ Ici (0 : ℝ)) := by
  intro ⟨w₀, x₀⟩ ⟨_, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_x : ContinuousWithinAt (ouRep ha₀ (dom0Incl ha₀ w₀).1) (Ici 0) x₀ :=
    (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀
      ⟨(dom0Incl ha₀ w₀).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₀).2).1⟩)).1 x₀ hx₀
  obtain ⟨δ₁, hδ₁, hx_close⟩ := Metric.continuousWithinAt_iff.mp hcont_x (ε / 2) (half_pos hε)
  let C : ℝ := 9 * Real.exp (a₀ * (x₀ + 2) ^ 2 / 4)
  have hC : 0 < C := by positivity
  refine ⟨min (min δ₁ 1) (ε / (2 * C)), by positivity, ?_⟩
  rintro ⟨w, x⟩ ⟨_, hx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hw_lt : dist w w₀ < ε / (2 * C) := lt_of_lt_of_le hdist.1 (min_le_right _ _)
  have hx_lt1 : dist x x₀ < δ₁ := lt_of_lt_of_le hdist.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hx_lt2 : dist x x₀ < 1 := lt_of_lt_of_le hdist.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hx_le : x + 1 ≤ x₀ + 2 := by
    rw [Real.dist_eq, abs_lt] at hx_lt2; linarith
  have h1 : ‖ouRep ha₀ (dom0Incl ha₀ w).1 x - ouRep ha₀ (dom0Incl ha₀ w₀).1 x‖ < ε / 2 := by
    have hsub : ouRep ha₀ (dom0Incl ha₀ w).1 x - ouRep ha₀ (dom0Incl ha₀ w₀).1 x =
        dom0EvU ha₀ hx (w - w₀) := by
      rw [map_sub, dom0EvU_apply, dom0EvU_apply]
    rw [hsub]
    have hbd : ‖dom0EvU ha₀ hx (w - w₀)‖ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * ‖w - w₀‖ := by
      refine norm_ouRep_le_graph ha₀
        ⟨(dom0Incl ha₀ (w - w₀)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - w₀)).2).1⟩ hx
        ((norm_fst_le _).trans (norm_dom0Incl_le ha₀ _)) ?_
      have hg : ouGen ha₀ ⟨(dom0Incl ha₀ (w - w₀)).1,
          (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - w₀)).2).1⟩ = (dom0Gen ha₀ (w - w₀)).1 :=
        (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ _)).symm
      rw [hg]
      exact (norm_fst_le _).trans (norm_dom0Gen_le ha₀ _)
    have hexp : 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ C := by
      dsimp only [C]
      gcongr
      nlinarith [mem_Ici.mp hx, mem_Ici.mp hx₀]
    calc ‖dom0EvU ha₀ hx (w - w₀)‖ ≤ C * ‖w - w₀‖ :=
          hbd.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
      _ = C * dist w w₀ := by rw [dist_eq_norm]
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hw_lt hC
      _ = ε / 2 := by field_simp [hC.ne']
  have h2 : dist (ouRep ha₀ (dom0Incl ha₀ w₀).1 x) (ouRep ha₀ (dom0Incl ha₀ w₀).1 x₀) < ε / 2 :=
    hx_close hx hx_lt1
  calc dist (ouRep ha₀ (dom0Incl ha₀ w).1 x) (ouRep ha₀ (dom0Incl ha₀ w₀).1 x₀)
      ≤ dist (ouRep ha₀ (dom0Incl ha₀ w).1 x) (ouRep ha₀ (dom0Incl ha₀ w₀).1 x) +
        dist (ouRep ha₀ (dom0Incl ha₀ w₀).1 x) (ouRep ha₀ (dom0Incl ha₀ w₀).1 x₀) :=
        dist_triangle _ _ _
    _ = ‖ouRep ha₀ (dom0Incl ha₀ w).1 x - ouRep ha₀ (dom0Incl ha₀ w₀).1 x‖ +
        dist (ouRep ha₀ (dom0Incl ha₀ w₀).1 x) (ouRep ha₀ (dom0Incl ha₀ w₀).1 x₀) := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Joint continuity of `(w, x) ↦ ouRep ha₀ (dom0Incl ha₀ w).2 x` on `dom0Submodule ha₀ × [0, ∞)`. -/
lemma continuousOn_ouRep_dom0V {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (fun p : dom0Submodule ha₀ × ℝ => ouRep ha₀ (dom0Incl ha₀ p.1).2 p.2)
      (univ ×ˢ Ici (0 : ℝ)) := by
  intro ⟨w₀, x₀⟩ ⟨_, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_x : ContinuousWithinAt (ouRep ha₀ (dom0Incl ha₀ w₀).2) (Ici 0) x₀ :=
    (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀
      ⟨(dom0Incl ha₀ w₀).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₀).2).2⟩)).1 x₀ hx₀
  obtain ⟨δ₁, hδ₁, hx_close⟩ := Metric.continuousWithinAt_iff.mp hcont_x (ε / 2) (half_pos hε)
  let C : ℝ := 9 * Real.exp (a₀ * (x₀ + 2) ^ 2 / 4)
  have hC : 0 < C := by positivity
  refine ⟨min (min δ₁ 1) (ε / (2 * C)), by positivity, ?_⟩
  rintro ⟨w, x⟩ ⟨_, hx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hw_lt : dist w w₀ < ε / (2 * C) := lt_of_lt_of_le hdist.1 (min_le_right _ _)
  have hx_lt1 : dist x x₀ < δ₁ := lt_of_lt_of_le hdist.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hx_lt2 : dist x x₀ < 1 := lt_of_lt_of_le hdist.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hx_le : x + 1 ≤ x₀ + 2 := by
    rw [Real.dist_eq, abs_lt] at hx_lt2; linarith
  have h1 : ‖ouRep ha₀ (dom0Incl ha₀ w).2 x - ouRep ha₀ (dom0Incl ha₀ w₀).2 x‖ < ε / 2 := by
    have hsub : ouRep ha₀ (dom0Incl ha₀ w).2 x - ouRep ha₀ (dom0Incl ha₀ w₀).2 x =
        dom0EvV ha₀ hx (w - w₀) := by
      rw [map_sub, dom0EvV_apply, dom0EvV_apply]
    rw [hsub]
    have hbd : ‖dom0EvV ha₀ hx (w - w₀)‖ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * ‖w - w₀‖ := by
      refine norm_ouRep_le_graph ha₀
        ⟨(dom0Incl ha₀ (w - w₀)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - w₀)).2).2⟩ hx
        ((norm_snd_le _).trans (norm_dom0Incl_le ha₀ _)) ?_
      have hg : ouGen ha₀ ⟨(dom0Incl ha₀ (w - w₀)).2,
          (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - w₀)).2).2⟩ = (dom0Gen ha₀ (w - w₀)).2 :=
        (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ _)).symm
      rw [hg]
      exact (norm_snd_le _).trans (norm_dom0Gen_le ha₀ _)
    have hexp : 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ C := by
      dsimp only [C]
      gcongr
      nlinarith [mem_Ici.mp hx, mem_Ici.mp hx₀]
    calc ‖dom0EvV ha₀ hx (w - w₀)‖ ≤ C * ‖w - w₀‖ :=
          hbd.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
      _ = C * dist w w₀ := by rw [dist_eq_norm]
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hw_lt hC
      _ = ε / 2 := by field_simp [hC.ne']
  have h2 : dist (ouRep ha₀ (dom0Incl ha₀ w₀).2 x) (ouRep ha₀ (dom0Incl ha₀ w₀).2 x₀) < ε / 2 :=
    hx_close hx hx_lt1
  calc dist (ouRep ha₀ (dom0Incl ha₀ w).2 x) (ouRep ha₀ (dom0Incl ha₀ w₀).2 x₀)
      ≤ dist (ouRep ha₀ (dom0Incl ha₀ w).2 x) (ouRep ha₀ (dom0Incl ha₀ w₀).2 x) +
        dist (ouRep ha₀ (dom0Incl ha₀ w₀).2 x) (ouRep ha₀ (dom0Incl ha₀ w₀).2 x₀) :=
        dist_triangle _ _ _
    _ = ‖ouRep ha₀ (dom0Incl ha₀ w).2 x - ouRep ha₀ (dom0Incl ha₀ w₀).2 x‖ +
        dist (ouRep ha₀ (dom0Incl ha₀ w₀).2 x) (ouRep ha₀ (dom0Incl ha₀ w₀).2 x₀) := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Master local-`C¹` mode dictionary: near every `β₀ > β₁`, `(PF.five β h).phiU/V i x` equals
`(dom0EvU/V ha₀ |x| (G.Φ i β₀ h₀ β)).re`, is `C¹` in `β` with `phiDotU/V` equal to the real
`ouRep` of `(β : ℂ) • deriv (G.Φ i β₀ h₀) β`, and `toX2 a₀ (phiDotU β) (phiDotV β) = dom0Incl ha₀ ((β : ℂ) • deriv (G.Φ i β₀ h₀) β)`. -/
theorem phi_local_C1 :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i : ModeIdx,
      let ha₀ := (Φ.PF.coupled β₀ h₀).ha
      ∀ᶠ β in 𝓝 β₀, ∀ (hβ : βmin ≤ β),
        (∀ x : ℝ,
          ((Φ.PF.five β hβ).phiU i x : ℂ) = dom0EvU ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β) ∧
          ((Φ.PF.five β hβ).phiV i x : ℂ) = dom0EvV ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β)) ∧
        (∀ x : ℝ,
          HasDerivAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiU i x else 0)
            ((dom0EvU ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)).re) β ∧
          HasDerivAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiV i x else 0)
            ((dom0EvV ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)).re) β ∧
          (phiDotU Φ.PF β i x : ℂ) =
            dom0EvU ha₀ (abs_nonneg x) (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β) ∧
          (phiDotV Φ.PF β i x : ℂ) =
            dom0EvV ha₀ (abs_nonneg x) (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β)) ∧
        MemLp (fun x => (phiDotU Φ.PF β i x : ℂ)) 2 (ouMeasure (refA ν β₀)) ∧
        MemLp (fun x => (phiDotV Φ.PF β i x : ℂ)) 2 (ouMeasure (refA ν β₀)) ∧
        toX2 (refA ν β₀) (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) =
          dom0Incl ha₀ (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β) := by
  obtain ⟨β₂, h2⟩ := Φ.isNamed.columns_classical
  refine ⟨max Φ.modes.βs β₂, le_max_left _ _, fun β₀ h₀ hβ₀ i => ?_⟩
  have hb : Φ.modes.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  have hb2 : β₂ < β₀ := (le_max_right _ _).trans_lt hβ₀
  have ha₀ := (Φ.PF.coupled β₀ h₀).ha
  -- `G.Φ i β₀ h₀` is `C¹` on a neighborhood of `β₀`
  have hΦ_diff : ∀ᶠ β in 𝓝 β₀, HasDerivAt (Φ.modes.Φ i β₀ h₀) (deriv (Φ.modes.Φ i β₀ h₀) β) β := by
    have hcd := (Φ.modes.Φ_C1 i β₀ h₀ hb).eventually (by simp)
    filter_upwards [hcd] with β hβ
    exact (hβ.differentiableAt one_ne_zero).hasDerivAt
  -- Eventual pointwise equality `dom0EvU/V = phiU/V`
  have hev_rep : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∀ x : ℝ,
      ((Φ.PF.five β hβ).phiU i x : ℂ) = dom0EvU ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β) ∧
      ((Φ.PF.five β hβ).phiV i x : ℂ) = dom0EvV ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β) := by
    filter_upwards [Φ.modes.Φ_rep i β₀ h₀ hb, Ioi_mem_nhds hb2] with β q1 q2 hβ x
    obtain ⟨c1, c2⟩ := h2 β hβ q2.le i
    obtain ⟨r1, r2⟩ := ouRep_smul_colIn (Φ.PF.five β hβ) i ha₀ c1 c2 (1 : ℂ) |x| (abs_nonneg x)
    have hq : dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β) = (1 : ℂ) • colIn (Φ.PF.five β hβ) i (refA ν β₀) := by
      rw [q1 hβ, Φ.modes_g i β, Complex.ofReal_one]
    rw [dom0EvU_apply, dom0EvV_apply, hq, r1, r2, one_mul, one_mul]
    have eU : (Φ.PF.five β hβ).phiU i |x| = (Φ.PF.five β hβ).phiU i x := by
      unfold FiveModeData.phiU; rw [abs_abs]
    have eV : (Φ.PF.five β hβ).phiV i |x| = (Φ.PF.five β hβ).phiV i x := by
      unfold FiveModeData.phiV; rw [abs_abs]
    rw [eU, eV]
    exact ⟨rfl, rfl⟩
  filter_upwards [eventually_eventually_nhds.mpr hev_rep,
    eventually_eventually_nhds.mpr (Ioi_mem_nhds hb), hΦ_diff, hev_rep] with β hev_β hβ_open hhd hrep hβ
  have hder : ∀ x : ℝ,
      HasDerivAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiU i x else 0)
        ((dom0EvU ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)).re) β ∧
      HasDerivAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiV i x else 0)
        ((dom0EvV ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)).re) β ∧
      (phiDotU Φ.PF β i x : ℂ) =
        dom0EvU ha₀ (abs_nonneg x) (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β) ∧
      (phiDotV Φ.PF β i x : ℂ) =
        dom0EvV ha₀ (abs_nonneg x) (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β) := by
    intro x
    have dU_c : HasDerivAt (fun β' => dom0EvU ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β'))
        (dom0EvU ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)) β :=
      hasDerivAt_clm_const (T := dom0EvU ha₀ (abs_nonneg x)) hhd
    have dV_c : HasDerivAt (fun β' => dom0EvV ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β'))
        (dom0EvV ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)) β :=
      hasDerivAt_clm_const (T := dom0EvV ha₀ (abs_nonneg x)) hhd
    have hreU_ev : (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiU i x else 0) =ᶠ[𝓝 β]
        fun β' => (dom0EvU ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β')).re := by
      filter_upwards [hev_β, hβ_open] with β' q1 q2
      have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
      rw [dite_eq_left hβ', ← (q1 hβ' x).1, Complex.ofReal_re]
    have hreV_ev : (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiV i x else 0) =ᶠ[𝓝 β]
        fun β' => (dom0EvV ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β')).re := by
      filter_upwards [hev_β, hβ_open] with β' q1 q2
      have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
      rw [dite_eq_left hβ', ← (q1 hβ' x).2, Complex.ofReal_re]
    have himU_ev : (fun β' => (dom0EvU ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β')).im) =ᶠ[𝓝 β]
        fun _ => (0 : ℝ) := by
      filter_upwards [hev_β, hβ_open] with β' q1 q2
      have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
      rw [← (q1 hβ' x).1, Complex.ofReal_im]
    have himV_ev : (fun β' => (dom0EvV ha₀ (abs_nonneg x) (Φ.modes.Φ i β₀ h₀ β')).im) =ᶠ[𝓝 β]
        fun _ => (0 : ℝ) := by
      filter_upwards [hev_β, hβ_open] with β' q1 q2
      have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
      rw [← (q1 hβ' x).2, Complex.ofReal_im]
    have dU := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β dU_c).congr_of_eventuallyEq hreU_ev
    have dV := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β dV_c).congr_of_eventuallyEq hreV_ev
    have himU : (dom0EvU ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)).im = 0 :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt β dU_c).congr_of_eventuallyEq himU_ev.symm).unique
        (hasDerivAt_const β (0 : ℝ))
    have himV : (dom0EvV ha₀ (abs_nonneg x) (deriv (Φ.modes.Φ i β₀ h₀) β)).im = 0 :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt β dV_c).congr_of_eventuallyEq himV_ev.symm).unique
        (hasDerivAt_const β (0 : ℝ))
    refine ⟨dU, dV, ?_, ?_⟩
    · unfold phiDotU refDot
      rw [dU.deriv, map_smul, smul_eq_mul]
      apply Complex.ext
      · simp
      · simp [himU]
    · unfold phiDotV refDot
      rw [dV.deriv, map_smul, smul_eq_mul]
      apply Complex.ext
      · simp
      · simp [himV]
  -- `toX2 (refA ν β₀) phiDotU phiDotV = dom0Incl ha₀ ((β : ℂ) • deriv Φ β)`
  let W := ((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (dom0ToDom ha₀ W).2
  have haeU : ((dom0Incl ha₀ W).1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β₀)]
      fun x => (phiDotU Φ.PF β i x : ℂ) := by
    filter_upwards [(ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, p1⟩)).2.1,
      CentralCol.ae_pos_ouMeasure (refA ν β₀)] with x hrep hx
    change ((dom0ToDom ha₀ W : H2Space (refA ν β₀)).1 : ℝ → ℂ) x = _
    rw [hrep, (hder x).2.2.1, dom0EvU_apply, abs_of_pos hx]; rfl
  have haeV : ((dom0Incl ha₀ W).2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β₀)]
      fun x => (phiDotV Φ.PF β i x : ℂ) := by
    filter_upwards [(ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, p2⟩)).2.1,
      CentralCol.ae_pos_ouMeasure (refA ν β₀)] with x hrep hx
    change ((dom0ToDom ha₀ W : H2Space (refA ν β₀)).2 : ℝ → ℂ) x = _
    rw [hrep, (hder x).2.2.2, dom0EvV_apply, abs_of_pos hx]; rfl
  have hmU : MemLp (fun x => (phiDotU Φ.PF β i x : ℂ)) 2 (ouMeasure (refA ν β₀)) :=
    (Lp.memLp (dom0Incl ha₀ W).1).ae_eq haeU
  have hmV : MemLp (fun x => (phiDotV Φ.PF β i x : ℂ)) 2 (ouMeasure (refA ν β₀)) :=
    (Lp.memLp (dom0Incl ha₀ W).2).ae_eq haeV
  refine ⟨hrep hβ, hder, hmU, hmV, Prod.ext ?_ ?_⟩
  · change R10.toLpOU (refA ν β₀) (fun x => (phiDotU Φ.PF β i x : ℂ)) = _
    rw [R10.toLpOU_eq_of_memLp hmU]
    exact Lp.ext (hmU.coeFn_toLp.trans haeU.symm)
  · change R10.toLpOU (refA ν β₀) (fun x => (phiDotV Φ.PF β i x : ℂ)) = _
    rw [R10.toLpOU_eq_of_memLp hmV]
    exact Lp.ext (hmV.coeFn_toLp.trans haeV.symm)

/-- Specialization of `phi_local_C1` at `β = β₀`: `phiU/V` are differentiable in `β`, `phiDotU/V`
lie in `L²(ouMeasure a)` with `toX2 a (phiDotU β) (phiDotV β) = dom0Incl ha (G.phiDot i hβ)`,
and `modeGamma PF β i = (G.gam i hβ).re` with `(G.gam i hβ).im = 0`. -/
theorem phiDot_spec :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β → ∀ i : ModeIdx,
      let a := refA ν β
      let ha := (Φ.PF.coupled β hβ).ha
      (∀ x : ℝ,
        DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiU i x else 0) β ∧
        DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).phiV i x else 0) β ∧
        (phiDotU Φ.PF β i x : ℂ) = dom0EvU ha (abs_nonneg x) (Φ.modes.phiDot i hβ) ∧
        (phiDotV Φ.PF β i x : ℂ) = dom0EvV ha (abs_nonneg x) (Φ.modes.phiDot i hβ)) ∧
      MemLp (fun x => (phiDotU Φ.PF β i x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (phiDotV Φ.PF β i x : ℂ)) 2 (ouMeasure a) ∧
      toX2 a (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) = dom0Incl ha (Φ.modes.phiDot i hβ) ∧
      modeGamma Φ.PF β i = (Φ.modes.gam i hβ).re ∧
      (Φ.modes.gam i hβ).im = 0 := by
  obtain ⟨β₁, hβ₁, h1⟩ := phi_local_C1 Φ
  refine ⟨β₁, hβ₁, fun β hβ hb i => ?_⟩
  have hbs : Φ.modes.βs < β := hβ₁.trans_lt hb
  obtain ⟨_, hder, hmU, hmV, htoX2⟩ := (h1 β hβ hb i).self_of_nhds hβ
  have hgam : Φ.modes.gam i hβ = (Φ.PF.five β hβ).psi i (toX2 (refA ν β) (phiDotU Φ.PF β i) (phiDotV Φ.PF β i)) := by
    unfold SmoothModes.gam SmoothModes.phiDot
    rw [psi_eq_self Φ hβ hbs i, ← htoX2]
  refine ⟨fun x => ⟨(hder x).1.differentiableAt, (hder x).2.1.differentiableAt,
    (hder x).2.2.1, (hder x).2.2.2⟩, hmU, hmV, htoX2, ?_, ?_⟩
  · unfold modeGamma
    rw [dite_eq_left hβ, hgam]
    rfl
  · rw [hgam]
    exact psi_toX2_im_zero Φ hβ i _ _

set_option maxHeartbeats 1200000 in
/-- `pinCoeff i` is `ContDiffOn ℝ 1` on `Ioi β₁` for every `i : ModeIdx`. -/
theorem pinCoeff_contDiffOn :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ i : ModeIdx,
      ContDiffOn ℝ 1 (fun β => if h : βmin ≤ β then (Φ.PF.five β h).pinCoeff i else 0) (Ioi β₁) := by
  obtain ⟨β₁, h1⟩ := pinH_C1 (hνI Φ) Φ.PF.hwPin
  obtain ⟨β₂, h2⟩ := Φ.isNamed.columns_classical
  refine ⟨max Φ.modes.βs (max β₁ β₂), le_max_left _ _, fun i β₀ hβ₀ => ?_⟩
  have hbs : Φ.modes.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  have hb1 : β₁ < β₀ := (le_max_left β₁ β₂).trans_lt ((le_max_right _ _).trans_lt hβ₀)
  have hb2 : β₂ < β₀ := (le_max_right β₁ β₂).trans_lt ((le_max_right _ _).trans_lt hβ₀)
  have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
  have ha₀ := (Φ.PF.coupled β₀ h₀).ha
  have hpin_c1 : ContDiffAt ℝ 1 (fun β => pinH wPin ν β (refA ν β₀)) β₀ := (h1 β₀ hb1).2 _ ha₀
  have hΦ_c1 : ContDiffAt ℝ 1 (fun β => dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β)) β₀ :=
    ((dom0Incl ha₀).restrictScalars ℝ).contDiff.contDiffAt.comp β₀ (Φ.modes.Φ_C1 i β₀ h₀ hbs)
  have happ_c1 : ContDiffAt ℝ 1
      (fun β => pinH wPin ν β (refA ν β₀) (dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β))) β₀ :=
    (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H2Space (refA ν β₀)) (F := ℂ)).contDiff.restrict_scalars ℝ).contDiffAt).comp
      β₀ (hpin_c1.prodMk hΦ_c1)
  have hprod : ContDiffAt ℝ 1 (fun β => (pinH wPin ν β (refA ν β₀) (dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β))).re) β₀ :=
    Complex.reCLM.contDiff.contDiffAt.comp β₀ happ_c1
  refine (hprod.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Φ.modes.Φ_rep i β₀ h₀ hbs, Ioi_mem_nhds hbs, Ioi_mem_nhds hb1, Ioi_mem_nhds hb2]
    with β q1 q2 q3 q4
  have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
  rw [dite_eq_left hβ, q1 hβ, Φ.modes_g i β, Complex.ofReal_one, one_smul]
  obtain ⟨c1, c2⟩ := h2 β hβ q4.le i
  have hPβ : 0 < Dyn.refP ν β := (h1 β q3).1
  have hpin_eq : pinH wPin ν β (refA ν β₀) (colIn (Φ.PF.five β hβ) i (refA ν β₀)) =
      R10.pinX (Φ.PF.coupled β hβ).ha wPin (Dyn.refP ν β) (Dyn.profW' ν β)
        ((Φ.PF.five β hβ).phi i : H2Space (refA ν β)) := by
    have hcond : 0 < Dyn.refP ν β ∧ Continuous wPin ∧ ∀ η, 1 ≤ |η| → wPin η = 0 :=
      ⟨hPβ, Φ.PF.hwPin.1.continuous, Φ.PF.hwPin.2.1⟩
    unfold pinH
    rw [dite_eq_left hcond]
    have hf2 : (colIn (Φ.PF.five β hβ) i (refA ν β₀)).2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀
        ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom (Φ.PF.five β hβ) i ha₀ c1 c2)).2⟩
    rw [← R10.pinX_eq_pinCLM (ha := ha₀) hcond.1 hcond.2.1 hcond.2.2 hf2]
    have q4 : R10.pinRawX ha₀ wPin (Dyn.refP ν β) (colIn (Φ.PF.five β hβ) i (refA ν β₀)) =
        R10.pinRawX (Φ.PF.coupled β hβ).ha wPin (Dyn.refP ν β)
          ((Φ.PF.five β hβ).phi i : H2Space (refA ν β)) :=
      pinRawC_congr fun x hx => by
        rw [(ouRep_colIn (Φ.PF.five β hβ) i ha₀ c1 c2 x hx.le).2,
          (ouRep_phi (Φ.PF.five β hβ) i hx.le).2]
    unfold R10.pinX
    rw [q4]
  rw [hpin_eq]
  rfl

/-- Frame normalization identity: for `j ∈ frameModes`, `uc8Kappa PF β hβ j = (G.kapConn j hβ).re = -modeGamma PF β j`. -/
theorem uc8Kappa_eq_neg_modeGamma :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β → ∀ j ∈ frameModes,
      uc8Kappa Φ.PF β hβ j = (Φ.modes.kapConn j hβ).re ∧
      uc8Kappa Φ.PF β hβ j = -modeGamma Φ.PF β j := by
  obtain ⟨β₁, h1⟩ := opDot_eq_toX2_linOpDotPt Φ
  obtain ⟨β₂, hβ₂, h2⟩ := SmoothModes.deriv_formulas Φ.isNamed Φ.modes
  obtain ⟨β₃, h3⟩ := pinH_C1 (hνI Φ) Φ.PF.hwPin
  obtain ⟨β₄, h4⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₅, hβ₅, h5⟩ := phiDot_spec Φ
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)),
    hβ₂.trans ((le_max_right _ _).trans (le_max_left _ _)), fun β hβ hb j hj => ?_⟩
  simp only [max_lt_iff] at hb
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hb
  have hbs : Φ.modes.βs < β := hβ₂.trans_lt b2
  have ha := (Φ.PF.coupled β hβ).ha
  have hj' : j = .frame1 ∨ j = .frame2 := by unfold frameModes at hj; simpa using hj
  set D := Φ.PF.coupled β hβ
  set S := Φ.PF.five β hβ
  -- `pinCoeff j = 1` and `pinH ... (G.phi j) = 1`
  have hpin1 : R10.pinX D.ha wPin (Dyn.refP ν β) (Dyn.profW' ν β) (S.phi j : H2Space (refA ν β)) = 1 :=
    pin_frame S hj'
  have hpinC1 : S.pinCoeff j = 1 := by unfold FiveModeData.pinCoeff; rw [hpin1, Complex.one_re]
  have hcond : 0 < Dyn.refP ν β ∧ Continuous wPin ∧ ∀ η, 1 ≤ |η| → wPin η = 0 :=
    ⟨(h3 β b3).1, Φ.PF.hwPin.1.continuous, Φ.PF.hwPin.2.1⟩
  have hpinH_eq : ∀ U : H2Space (refA ν β), U.2 ∈ formDomain ha →
      pinH wPin ν β (refA ν β) U = R10.pinX D.ha wPin (Dyn.refP ν β) (Dyn.profW' ν β) U := fun U hU2 => by
    unfold pinH; rw [dite_eq_left hcond]
    exact (R10.pinX_eq_pinCLM (ha := ha) hcond.1 hcond.2.1 hcond.2.2 hU2).symm
  have hpinH_phi : pinH wPin ν β (refA ν β) (Φ.modes.phi j hβ) = 1 := by
    have hphi2 : (Φ.modes.phi j hβ).2 ∈ formDomain ha := by
      rw [phi_eq_self Φ hβ hbs j]
      exact mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (S.phi j).2).2⟩
    rw [hpinH_eq _ hphi2, phi_eq_self Φ hβ hbs j, hpin1]
  -- `opDot D (G.phiD j) = toX2 a (linOpDotPtU phiU phiV) (linOpDotPtV phiU phiV)`
  have hop_phi : opDot D (Φ.modes.phiD j hβ) =
      toX2 (refA ν β) (linOpDotPtU ν β (S.phiU j) (S.phiV j))
        (linOpDotPtV ν β (S.phiU j) (S.phiV j)) := by
    have hreal : ∀ x ≥ 0, (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD j hβ)).1 x).im = 0 ∧
        (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD j hβ)).2 x).im = 0 := by
      intro x hx
      have he : dom0Incl D.ha (Φ.modes.phiD j hβ) = (S.phi j : H2Space (refA ν β)) :=
        phi_eq_self Φ hβ hbs j
      rw [he]; exact S.hphi_real j x hx
    have hraw := (h1 β hβ b1.le (Φ.modes.phiD j hβ) hreal).2.2
    have eU : (fun x => (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD j hβ)).1 |x|).re) = S.phiU j := by
      funext x
      have he : dom0Incl D.ha (Φ.modes.phiD j hβ) = (S.phi j : H2Space (refA ν β)) :=
        phi_eq_self Φ hβ hbs j
      rw [he]; rfl
    have eV : (fun x => (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD j hβ)).2 |x|).re) = S.phiV j := by
      funext x
      have he : dom0Incl D.ha (Φ.modes.phiD j hβ) = (S.phi j : H2Space (refA ν β)) :=
        phi_eq_self Φ hβ hbs j
      rw [he]; rfl
    rw [eU, eV] at hraw
    exact hraw
  -- `ellDot wPin ν β (G.phi j) = refDot (pinFnAt wPin ν · (S.phiU j) (S.phiV j)) β`
  have hdEll : (ellDot wPin ν β (Φ.modes.phi j hβ)).re =
      refDot (fun β' => pinFnAt wPin ν β' (S.phiU j) (S.phiV j)) β := by
    have dpinH : HasDerivAt (fun β' => pinH wPin ν β' (refA ν β))
        (deriv (fun β' => pinH wPin ν β' (refA ν β)) β) β :=
      (((h3 β b3).2 (refA ν β) ha).differentiableAt one_ne_zero).hasDerivAt
    have d1 : HasDerivAt (fun β' => (pinH wPin ν β' (refA ν β) (Φ.modes.phi j hβ)).re)
        ((deriv (fun β' => pinH wPin ν β' (refA ν β)) β (Φ.modes.phi j hβ)).re) β :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β
        (hasDerivAt_clm_apply dpinH (hasDerivAt_const β (Φ.modes.phi j hβ)) |>.congr_deriv (by simp))
    have hev : (fun β' => pinFnAt wPin ν β' (S.phiU j) (S.phiV j)) =ᶠ[𝓝 β]
        fun β' => (pinH wPin ν β' (refA ν β) (Φ.modes.phi j hβ)).re := by
      obtain ⟨c1, c2⟩ := h4 β hβ b4.le j
      filter_upwards [Ioi_mem_nhds b3] with β' hβ'
      have hP' : 0 < Dyn.refP ν β' := (h3 β' hβ').1
      have hcond' : 0 < Dyn.refP ν β' ∧ Continuous wPin ∧ ∀ η, 1 ≤ |η| → wPin η = 0 :=
        ⟨hP', Φ.PF.hwPin.1.continuous, Φ.PF.hwPin.2.1⟩
      unfold pinH
      rw [dite_eq_left hcond', phi_eq_self Φ hβ hbs j]
      have hf2 : ((S.phi j : H2Space (refA ν β)).2) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (S.phi j).2).2⟩
      rw [← R10.pinX_eq_pinCLM (ha := ha) hcond'.1 hcond'.2.1 hcond'.2.2 hf2]
      unfold R10.pinX R10.pinRawX pinFnAt
      have hr : R10.pinRawC wPin (Dyn.refP ν β') (ouRep ha (S.phi j : H2Space (refA ν β)).2) =
          (pinRaw wPin (Dyn.refP ν β') (S.phiV j) : ℂ) := by
        rw [← R10.pinRawC_ofReal]
        exact pinRawC_congr fun x hx => (ouRep_phi S j hx.le).2
      rw [hr, ← Complex.ofReal_div, Complex.ofReal_re]
    have d2 := d1.congr_of_eventuallyEq hev
    unfold ellDot refDot
    rw [d2.deriv]
    show (((β : ℝ) : ℂ) * deriv (fun β' => pinH wPin ν β' (refA ν β)) β (Φ.modes.phi j hβ)).re = _
    rw [Complex.re_ofReal_mul]
  -- Hence `uc8Kappa = (G.kapConn j hβ).re`
  have hkap_eq : uc8Kappa Φ.PF β hβ j = (Φ.modes.kapConn j hβ).re := by
    unfold uc8Kappa SmoothModes.kapConn
    dsimp only
    have hred_fd : (Φ.modes.redS j hβ (opDot D (Φ.modes.phiD j hβ))).2 ∈ formDomain ha := by
      have hm := (redS_eq Φ.modes j hβ (opDot D (Φ.modes.phiD j hβ))).choose
      exact mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hm).2⟩
    rw [hpinC1, div_one, hpinH_phi, div_one, Complex.add_re, hdEll, hpinH_eq _ hred_fd, hop_phi]
    rfl
  refine ⟨hkap_eq, ?_⟩
  -- Differentiate `pinH wPin ν β' (refA ν β) (dom0Incl ha (G.Φ j β hβ β')) = 1` at `β' = β`:
  -- `ellDot (G.phi j) + pinH (G.phiDot j) = 0`.
  -- Substituting `G.phiDot j = G.redS j (opDot (G.phiD j)) + G.gam j • G.phi j` gives
  -- `ellDot (G.phi j) + pinH (G.redS j (opDot (G.phiD j))) + G.gam j * 1 = 0`, i.e., `kapConn j = -gam j`!
  have hconst : (fun β' => pinH wPin ν β' (refA ν β) (dom0Incl ha (Φ.modes.Φ j β hβ β'))) =ᶠ[𝓝 β]
      fun _ => (1 : ℂ) := by
    filter_upwards [Φ.modes.Φ_rep j β hβ hbs, Ioi_mem_nhds hbs, Ioi_mem_nhds b3, Ioi_mem_nhds b4]
      with β' q1 q2 q3 q4
    have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
    obtain ⟨c1, c2⟩ := h4 β' hβ' q4.le j
    rw [q1 hβ', Φ.modes_g j β', Complex.ofReal_one, one_smul]
    exact pinH_colIn (Φ.PF.five β' hβ') hj' ha c1 c2 (h3 β' q3).1
      Φ.PF.hwPin.1.continuous Φ.PF.hwPin.2.1
  have dpinH : HasDerivAt (fun β' => pinH wPin ν β' (refA ν β))
      (deriv (fun β' => pinH wPin ν β' (refA ν β)) β) β :=
    (((h3 β b3).2 (refA ν β) ha).differentiableAt one_ne_zero).hasDerivAt
  have dΦ : HasDerivAt (fun β' => dom0Incl ha (Φ.modes.Φ j β hβ β'))
      (dom0Incl ha (deriv (Φ.modes.Φ j β hβ) β)) β :=
    hasDerivAt_clm_const (T := dom0Incl ha) (Φ.modes.hasDerivAt_Φ j hβ hbs)
  have dzero : deriv (fun β' => pinH wPin ν β' (refA ν β)) β (Φ.modes.phi j hβ) +
      pinH wPin ν β (refA ν β) (dom0Incl ha (deriv (Φ.modes.Φ j β hβ) β)) = 0 :=
    (hasDerivAt_clm_apply dpinH dΦ).unique ((hasDerivAt_const β (1 : ℂ)).congr_of_eventuallyEq hconst)
  have hsum0 : ellDot wPin ν β (Φ.modes.phi j hβ) +
      pinH wPin ν β (refA ν β) (dom0Incl ha (Φ.modes.phiDot j hβ)) = 0 := by
    unfold ellDot SmoothModes.phiDot
    rw [map_smul, map_smul]
    show ((β : ℝ) : ℂ) * deriv (fun β' => pinH wPin ν β' (refA ν β)) β (Φ.modes.phi j hβ) +
      ((β : ℝ) : ℂ) * pinH wPin ν β (refA ν β) (dom0Incl ha (deriv (Φ.modes.Φ j β hβ) β)) = 0
    rw [← mul_add, dzero, mul_zero]
  rw [(h2 β hβ b2 j).2, map_add, map_smul, smul_eq_mul, hpinH_phi, mul_one] at hsum0
  have hkapC : Φ.modes.kapConn j hβ = -Φ.modes.gam j hβ := by
    unfold SmoothModes.kapConn
    rw [hpinH_phi, div_one]
    linear_combination hsum0
  rw [hkap_eq, hkapC, Complex.neg_re, (h5 β hβ b5 j).2.2.2.2.1]

private lemma continuousAt_ouRep_dom0U_comp {a : ℝ} (ha : 0 < a) {f : ℝ → dom0Submodule ha} {β₀ x₀ : ℝ}
    (hf : ContinuousAt f β₀) :
    ContinuousAt (fun p : ℝ × ℝ => (ouRep ha (dom0Incl ha (f p.1)).1 |p.2|).re) (β₀, x₀) := by
  have hmap : ContinuousAt (fun p : ℝ × ℝ => (f p.1, |p.2|)) (β₀, x₀) :=
    (hf.comp continuous_fst.continuousAt).prodMk (continuous_abs.comp continuous_snd).continuousAt
  have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => ouRep ha (dom0Incl ha (f p.1)).1 |p.2|) univ (β₀, x₀) :=
    ContinuousWithinAt.comp (g := fun p : dom0Submodule ha × ℝ => ouRep ha (dom0Incl ha p.1).1 p.2)
      (f := fun p : ℝ × ℝ => (f p.1, |p.2|))
      (continuousOn_ouRep_dom0U ha (f β₀, |x₀|) ⟨trivial, abs_nonneg x₀⟩) hmap.continuousWithinAt
      (fun p _ => ⟨trivial, abs_nonneg p.2⟩)
  exact Complex.continuous_re.continuousAt.comp (h2.continuousAt Filter.univ_mem)

private lemma continuousAt_ouRep_dom0V_comp {a : ℝ} (ha : 0 < a) {f : ℝ → dom0Submodule ha} {β₀ x₀ : ℝ}
    (hf : ContinuousAt f β₀) :
    ContinuousAt (fun p : ℝ × ℝ => (ouRep ha (dom0Incl ha (f p.1)).2 |p.2|).re) (β₀, x₀) := by
  have hmap : ContinuousAt (fun p : ℝ × ℝ => (f p.1, |p.2|)) (β₀, x₀) :=
    (hf.comp continuous_fst.continuousAt).prodMk (continuous_abs.comp continuous_snd).continuousAt
  have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => ouRep ha (dom0Incl ha (f p.1)).2 |p.2|) univ (β₀, x₀) :=
    ContinuousWithinAt.comp (g := fun p : dom0Submodule ha × ℝ => ouRep ha (dom0Incl ha p.1).2 p.2)
      (f := fun p : ℝ × ℝ => (f p.1, |p.2|))
      (continuousOn_ouRep_dom0V ha (f β₀, |x₀|) ⟨trivial, abs_nonneg x₀⟩) hmap.continuousWithinAt
      (fun p _ => ⟨trivial, abs_nonneg p.2⟩)
  exact Complex.continuous_re.continuousAt.comp (h2.continuousAt Filter.univ_mem)

set_option maxHeartbeats 800000 in
/-- Joint `(β, x)` continuity of `phiU/V`, `phiDotU/V`, `projPhiDotU/V`, and continuity of `eig`,
`modeGamma`, `uc8Kappa`, and `psiFn j (phiDotU i) (phiDotV i)` on `(β₁, ∞)`. -/
theorem modes_continuity :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧
      (∀ i : ModeIdx,
        ContinuousOn (fun β => if h : βmin ≤ β then (Φ.PF.five β h).eig i else 0) (Ioi β₁) ∧
        ContinuousOn (fun β => modeGamma Φ.PF β i) (Ioi β₁) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiU i p.2 else 0)
          (Ioi β₁ ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiV i p.2 else 0)
          (Ioi β₁ ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => phiDotU Φ.PF p.1 i p.2) (Ioi β₁ ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => phiDotV Φ.PF p.1 i p.2) (Ioi β₁ ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then projPhiDotU Φ.PF p.1 h i p.2 else 0)
          (Ioi β₁ ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then projPhiDotV Φ.PF p.1 h i p.2 else 0)
          (Ioi β₁ ×ˢ univ) ∧
        ∀ j : ModeIdx,
          ContinuousOn (fun β => if h : βmin ≤ β then
            (Φ.PF.five β h).psiFn j (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) else 0) (Ioi β₁)) ∧
      (∀ j ∈ frameModes,
        ContinuousOn (fun β => if h : βmin ≤ β then uc8Kappa Φ.PF β h j else 0) (Ioi β₁)) := by
  obtain ⟨β₁, hβ₁, hloc⟩ := phi_local_C1 Φ
  obtain ⟨β₂, hβ₂, hkap⟩ := uc8Kappa_eq_neg_modeGamma Φ
  obtain ⟨β₃, hβ₃, hpd⟩ := phiDot_spec Φ
  refine ⟨max (max β₁ β₂) β₃, hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun i => ?_, fun j hj β₀ hβ₀ => ?_⟩
  · have hsub1 : ∀ β, max (max β₁ β₂) β₃ < β → β₁ < β ∧ Φ.modes.βs < β ∧ β₃ < β := fun β h => by
      simp only [max_lt_iff] at h
      exact ⟨h.1.1, hβ₁.trans_lt h.1.1, h.2⟩
    -- 1. `eig i`
    have heig : ContinuousOn (fun β => if h : βmin ≤ β then (Φ.PF.five β h).eig i else 0)
        (Ioi (max (max β₁ β₂) β₃)) := by
      intro β₀ hβ₀
      have hbs := (hsub1 β₀ hβ₀).2.1
      have hc : ContinuousAt (Φ.lam i) β₀ := (Φ.modes.lam_C1 i β₀ hbs).continuousAt
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hbs] with β hβ
      have hβ' : βmin ≤ β := Φ.modes.hβs.trans hβ.le
      rw [dite_eq_left hβ', Φ.isNamed.eig_eq β hβ' i]
    -- 2. Joint continuity of `phiU k`, `phiV k` (for all `k`), and `phiDotU i`, `phiDotV i`
    have hphiU_all : ∀ k : ModeIdx, ContinuousOn
        (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiU k p.2 else 0)
        (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
      intro k ⟨β₀, x₀⟩ ⟨hβ₀, _⟩
      obtain ⟨hb1, hbs, _⟩ := hsub1 β₀ hβ₀
      have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
      have ha₀ := (Φ.PF.coupled β₀ h₀).ha
      have hc_ev := continuousAt_ouRep_dom0U_comp ha₀ (x₀ := x₀) (Φ.modes.Φ_C1 k β₀ h₀ hbs).continuousAt
      refine (hc_ev.congr ?_).continuousWithinAt
      have hnb := (hloc β₀ h₀ hb1 k).and (Ioi_mem_nhds hbs)
      filter_upwards [continuous_fst.continuousAt.eventually hnb] with ⟨β, x⟩ ⟨q1, q2⟩
      have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
      dsimp only
      rw [dite_eq_left hβ]
      have hre := congrArg Complex.re ((q1 hβ).1 x).1
      rw [Complex.ofReal_re, dom0EvU_apply] at hre
      exact hre.symm
    have hphiV_all : ∀ k : ModeIdx, ContinuousOn
        (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiV k p.2 else 0)
        (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
      intro k ⟨β₀, x₀⟩ ⟨hβ₀, _⟩
      obtain ⟨hb1, hbs, _⟩ := hsub1 β₀ hβ₀
      have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
      have ha₀ := (Φ.PF.coupled β₀ h₀).ha
      have hc_ev := continuousAt_ouRep_dom0V_comp ha₀ (x₀ := x₀) (Φ.modes.Φ_C1 k β₀ h₀ hbs).continuousAt
      refine (hc_ev.congr ?_).continuousWithinAt
      have hnb := (hloc β₀ h₀ hb1 k).and (Ioi_mem_nhds hbs)
      filter_upwards [continuous_fst.continuousAt.eventually hnb] with ⟨β, x⟩ ⟨q1, q2⟩
      have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
      dsimp only
      rw [dite_eq_left hβ]
      have hre := congrArg Complex.re ((q1 hβ).1 x).2
      rw [Complex.ofReal_re, dom0EvV_apply] at hre
      exact hre.symm
    have hphiU := hphiU_all i
    have hphiV := hphiV_all i
    have hphiDotU : ContinuousOn (fun p : ℝ × ℝ => phiDotU Φ.PF p.1 i p.2)
        (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
      intro ⟨β₀, x₀⟩ ⟨hβ₀, _⟩
      obtain ⟨hb1, hbs, _⟩ := hsub1 β₀ hβ₀
      have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
      have ha₀ := (Φ.PF.coupled β₀ h₀).ha
      have hcW : ContinuousAt (fun β => ((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β) β₀ :=
        (Complex.continuous_ofReal.continuousAt).smul
          (eventually_of_contDiffAt_one (Φ.modes.Φ_C1 i β₀ h₀ hbs)).self_of_nhds.2
      have hc_ev := continuousAt_ouRep_dom0U_comp ha₀ (x₀ := x₀) hcW
      refine (hc_ev.congr ?_).continuousWithinAt
      have hnb := (hloc β₀ h₀ hb1 i).and (Ioi_mem_nhds hbs)
      filter_upwards [continuous_fst.continuousAt.eventually hnb] with ⟨β, x⟩ ⟨q1, q2⟩
      have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
      have hre := congrArg Complex.re ((q1 hβ).2.1 x).2.2.1
      rw [Complex.ofReal_re, dom0EvU_apply] at hre
      exact hre.symm
    have hphiDotV : ContinuousOn (fun p : ℝ × ℝ => phiDotV Φ.PF p.1 i p.2)
        (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
      intro ⟨β₀, x₀⟩ ⟨hβ₀, _⟩
      obtain ⟨hb1, hbs, _⟩ := hsub1 β₀ hβ₀
      have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
      have ha₀ := (Φ.PF.coupled β₀ h₀).ha
      have hcW : ContinuousAt (fun β => ((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β) β₀ :=
        (Complex.continuous_ofReal.continuousAt).smul
          (eventually_of_contDiffAt_one (Φ.modes.Φ_C1 i β₀ h₀ hbs)).self_of_nhds.2
      have hc_ev := continuousAt_ouRep_dom0V_comp ha₀ (x₀ := x₀) hcW
      refine (hc_ev.congr ?_).continuousWithinAt
      have hnb := (hloc β₀ h₀ hb1 i).and (Ioi_mem_nhds hbs)
      filter_upwards [continuous_fst.continuousAt.eventually hnb] with ⟨β, x⟩ ⟨q1, q2⟩
      have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
      have hre := congrArg Complex.re ((q1 hβ).2.1 x).2.2.2
      rw [Complex.ofReal_re, dom0EvV_apply] at hre
      exact hre.symm
    -- 3. `β ↦ psiFn j (phiDotU i) (phiDotV i)` is continuous on `Ioi ...`
    have hpsi_phiDot : ∀ j : ModeIdx,
        ContinuousOn (fun β => if h : βmin ≤ β then
          (Φ.PF.five β h).psiFn j (phiDotU Φ.PF β i) (phiDotV Φ.PF β i) else 0)
          (Ioi (max (max β₁ β₂) β₃)) := by
      intro j β₀ hβ₀
      obtain ⟨hb1, hbs, hb3⟩ := hsub1 β₀ hβ₀
      have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
      have ha₀ := (Φ.PF.coupled β₀ h₀).ha
      have hcΨ : ContinuousAt (Φ.modes.Ψ j β₀ h₀) β₀ := (Φ.modes.Ψ_C1 j β₀ h₀ hbs).continuousAt
      have hcW : ContinuousAt (fun β => dom0Incl ha₀ (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β)) β₀ :=
        (dom0Incl ha₀).continuous.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.smul
            (eventually_of_contDiffAt_one (Φ.modes.Φ_C1 i β₀ h₀ hbs)).self_of_nhds.2)
      have hc_app : ContinuousAt (fun β =>
          (Φ.modes.Ψ j β₀ h₀ β (dom0Incl ha₀ (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ i β₀ h₀) β))).re) β₀ :=
        Complex.continuous_re.continuousAt.comp (hcΨ.clm_apply hcW)
      refine (hc_app.congr ?_).continuousWithinAt
      filter_upwards [Φ.modes.Ψ_rep j β₀ h₀ hbs, hloc β₀ h₀ hb1 i, Ioi_mem_nhds hbs, Ioi_mem_nhds hb3]
        with β qΨ qloc q2 q3
      have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
      obtain ⟨_, _, hmU0, hmV0, htoX20⟩ := qloc hβ
      obtain ⟨_, hmUb, hmVb, _, _, _⟩ := hpd β hβ q3 i
      have hsame := sameFn_toX2 hmU0 hmV0 hmUb hmVb
      have hrep := qΨ hβ _ _ hsame
      rw [Φ.modes_g j β, Complex.ofReal_one, inv_one, one_mul, htoX20] at hrep
      rw [dite_eq_left hβ, hrep]
      rfl
    -- 4. `modeGamma PF β i` is continuous
    have hgam : ContinuousOn (fun β => modeGamma Φ.PF β i) (Ioi (max (max β₁ β₂) β₃)) :=
      hpsi_phiDot i
    -- 5. `projPhiDotU/V` are jointly continuous
    have hprojU : ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then projPhiDotU Φ.PF p.1 h i p.2 else 0)
        (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
      have hterm : ∀ k : ModeIdx, ContinuousOn (fun p : ℝ × ℝ =>
          (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).psiFn k (phiDotU Φ.PF p.1 i) (phiDotV Φ.PF p.1 i) else 0) *
          (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiU k p.2 else 0))
          (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := fun k =>
        ((hpsi_phiDot k).comp (continuous_fst.continuousOn (s := Ioi (max (max β₁ β₂) β₃) ×ˢ univ))
          (fun p hp => hp.1)).mul (hphiU_all k)
      have hsum : ContinuousOn (fun p : ℝ × ℝ =>
          phiDotU Φ.PF p.1 i p.2 - ∑ k ∈ centralModes,
            (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).psiFn k (phiDotU Φ.PF p.1 i) (phiDotV Φ.PF p.1 i) else 0) *
            (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiU k p.2 else 0))
          (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
        simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
        exact hphiDotU.sub ((hterm .weak).add (hterm .amp))
      refine hsum.congr fun ⟨β, x⟩ ⟨hβ, _⟩ => ?_
      have hβ' : βmin ≤ β := Φ.modes.hβs.trans (hsub1 β hβ).2.1.le
      simp only [hβ', ↓reduceDIte, projPhiDotU]
    have hprojV : ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then projPhiDotV Φ.PF p.1 h i p.2 else 0)
        (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
      have hterm : ∀ k : ModeIdx, ContinuousOn (fun p : ℝ × ℝ =>
          (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).psiFn k (phiDotU Φ.PF p.1 i) (phiDotV Φ.PF p.1 i) else 0) *
          (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiV k p.2 else 0))
          (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := fun k =>
        ((hpsi_phiDot k).comp (continuous_fst.continuousOn (s := Ioi (max (max β₁ β₂) β₃) ×ˢ univ))
          (fun p hp => hp.1)).mul (hphiV_all k)
      have hsum : ContinuousOn (fun p : ℝ × ℝ =>
          phiDotV Φ.PF p.1 i p.2 - ∑ k ∈ centralModes,
            (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).psiFn k (phiDotU Φ.PF p.1 i) (phiDotV Φ.PF p.1 i) else 0) *
            (if h : βmin ≤ p.1 then (Φ.PF.five p.1 h).phiV k p.2 else 0))
          (Ioi (max (max β₁ β₂) β₃) ×ˢ univ) := by
        simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
        exact hphiDotV.sub ((hterm .weak).add (hterm .amp))
      refine hsum.congr fun ⟨β, x⟩ ⟨hβ, _⟩ => ?_
      have hβ' : βmin ≤ β := Φ.modes.hβs.trans (hsub1 β hβ).2.1.le
      simp only [hβ', ↓reduceDIte, projPhiDotV]
    exact ⟨heig, hgam, hphiU, hphiV, hphiDotU, hphiDotV, hprojU, hprojV, hpsi_phiDot⟩
  · -- Continuity of `uc8Kappa` for `j ∈ frameModes` via `uc8Kappa = -modeGamma`
    have hb2 : β₂ < β₀ := lt_of_le_of_lt ((le_max_right β₁ β₂).trans (le_max_left _ _)) hβ₀
    have hbs : Φ.modes.βs < β₀ := hβ₂.trans_lt hb2
    -- Use `modeGamma` continuity via the same local proof
    have hb1 : β₁ < β₀ := lt_of_le_of_lt ((le_max_left β₁ β₂).trans (le_max_left _ _)) hβ₀
    have hb3 : β₃ < β₀ := lt_of_le_of_lt (le_max_right _ _) hβ₀
    have h₀ : βmin ≤ β₀ := Φ.modes.hβs.trans hbs.le
    have ha₀ := (Φ.PF.coupled β₀ h₀).ha
    have hc_gam : ContinuousAt (fun β => -(Φ.modes.Ψ j β₀ h₀ β
        (dom0Incl ha₀ (((β : ℝ) : ℂ) • deriv (Φ.modes.Φ j β₀ h₀) β))).re) β₀ :=
      (Complex.continuous_re.continuousAt.comp
        ((Φ.modes.Ψ_C1 j β₀ h₀ hbs).continuousAt.clm_apply
          ((dom0Incl ha₀).continuous.continuousAt.comp
            (Complex.continuous_ofReal.continuousAt.smul
              (eventually_of_contDiffAt_one (Φ.modes.Φ_C1 j β₀ h₀ hbs)).self_of_nhds.2)))).neg
    refine (hc_gam.congr ?_).continuousWithinAt
    filter_upwards [Φ.modes.Ψ_rep j β₀ h₀ hbs, hloc β₀ h₀ hb1 j, Ioi_mem_nhds hbs,
      Ioi_mem_nhds hb2, Ioi_mem_nhds hb3] with β qΨ qloc q2 q2' q3
    have hβ : βmin ≤ β := Φ.modes.hβs.trans q2.le
    obtain ⟨_, _, hmU0, hmV0, htoX20⟩ := qloc hβ
    obtain ⟨_, hmUb, hmVb, _, _, _⟩ := hpd β hβ q3 j
    have hrep := qΨ hβ _ _ (sameFn_toX2 hmU0 hmV0 hmUb hmVb)
    rw [Φ.modes_g j β, Complex.ofReal_one, inv_one, one_mul, htoX20] at hrep
    rw [dite_eq_left hβ, (hkap β hβ q2' j hj).2]
    unfold modeGamma
    rw [dite_eq_left hβ, hrep]
    rfl

/-! ### 4. `psiDotFn` Dictionary: Right-Derivative Trick, Strict-`b < a` Two-Sided Formula, and S12 Counterexample -/

/-- `‖toX2 a u v‖ ≤ x2Norm a u v` whenever `u, v ∈ L²(ouMeasure a)`. -/
lemma norm_toX2_le_x2Norm {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    ‖toX2 a u v‖ ≤ x2Norm a u v := by
  have hint_of : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) := fun {f} hf => by
    have h1 := integrableOn_ouW_mul ha (hf.integrable_norm_pow (by norm_num))
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show ouW a x * ‖(f x : ℂ)‖ ^ 2 = f x ^ 2 * gw a x
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm, ouW_eq_gw]
  have hiu := hint_of hmu
  have hiv := hint_of hmv
  have hsum : (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) + (∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x) =
      ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x := by
    rw [← integral_add hiu hiv]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hnn_u : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hnn_v : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  show max ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ≤ x2Norm a u v
  rw [norm_toLpOU_real' hmu, norm_toLpOU_real' hmv]
  unfold x2Norm
  rw [← hsum]
  exact max_le (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))

set_option maxHeartbeats 1200000 in
/-- Right-derivative trick: because `refA ν` is strictly increasing for large `β`, for ANY `u, v`
with `MemLp ... 2 (ouMeasure (refA ν β))`, `β' ↦ (PF.five β' h).psiFn i u v` has RIGHT derivative
`(deriv (G.Ψ i β hβ) β (toX2 a u v)).re` on `Ici β`. Consequently:
- `|psiDotFn PF β i u v| ≤ ‖G.psiDot i hβ‖ * ‖toX2 a u v‖` holds UNCONDITIONALLY for ALL `MemLp a`!
- `psiDotFn PF β i (c • u) (c • v) = c * psiDotFn PF β i u v` holds UNCONDITIONALLY for ALL `MemLp a`! -/
theorem psiDotFn_right_deriv :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β → ∀ (i : ModeIdx) (u v : ℝ → ℝ),
      let a := refA ν β
      MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
      HasDerivWithinAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0)
        ((deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re) (Ici β) β ∧
      |psiDotFn Φ.PF β i u v| ≤ ‖Φ.modes.psiDot i hβ‖ * ‖toX2 a u v‖ ∧
      (∀ c : ℝ, psiDotFn Φ.PF β i (fun x => c * u x) (fun x => c * v x) =
        c * psiDotFn Φ.PF β i u v) := by
  obtain ⟨βs, hA, -, -, hA_pos, -, -⟩ := scalars_C1 (hνI Φ)
  refine ⟨max Φ.modes.βs (max βs 1), le_max_left _ _, fun β hβ hb i u v hmu hmv => ?_⟩
  have hbs : Φ.modes.βs < β := (le_max_left _ _).trans_lt hb
  have hbA : βs < β := (le_max_left βs 1).trans_lt ((le_max_right _ _).trans_lt hb)
  have hβpos : 0 < β := by linarith [(le_max_right βs 1).trans_lt ((le_max_right _ _).trans_lt hb)]
  let a := refA ν β
  -- `refA ν` is monotone on `Ioi βs` since `deriv (refA ν) > 0` on `Ioi βs`
  have hA_mono : MonotoneOn (refA ν) (Ioi βs) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi βs) hA.continuousOn
      (by rw [isOpen_Ioi.interior_eq]; exact hA.differentiableOn one_ne_zero)
      (fun x hx => (hA_pos x (by rwa [isOpen_Ioi.interior_eq] at hx)).le)
  -- For `β' ≥ β` near `β`, `a ≤ refA ν β'`, so `u, v ∈ L²(ouMeasure (refA ν β'))`
  have hev_Ici : (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) =ᶠ[𝓝[Ici β] β]
      fun β' => (Φ.modes.Ψ i β hβ β' (toX2 a u v)).re := by
    have hnb : ∀ᶠ β' in 𝓝 β, (∀ hβ' : βmin ≤ β', ∀ U₀ U, SameFn U₀ U →
        Φ.modes.Ψ i β hβ β' U₀ = (Φ.modes.g i β' : ℂ)⁻¹ * (Φ.PF.five β' hβ').psi i U) ∧
        Φ.modes.βs < β' := (Φ.modes.Ψ_rep i β hβ hbs).and (Ioi_mem_nhds hbs)
    filter_upwards [nhdsWithin_le_nhds hnb, self_mem_nhdsWithin] with β' ⟨qΨ, q2⟩ hge
    have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
    have hale : a ≤ refA ν β' := hA_mono hbA (hbA.trans_le hge) hge
    have hmu' : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β')) :=
      hmu.mono_measure (ouMeasure_anti hale)
    have hmv' : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β')) :=
      hmv.mono_measure (ouMeasure_anti hale)
    have hrep := qΨ hβ' _ _ (sameFn_toX2 hmu hmv hmu' hmv')
    rw [Φ.modes_g i β', Complex.ofReal_one, inv_one, one_mul] at hrep
    rw [dite_eq_left hβ', hrep]
    rfl
  have hd_Psi : HasDerivAt (fun β' => (Φ.modes.Ψ i β hβ β' (toX2 a u v)).re)
      ((deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re) β :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt β
      ((hasDerivAt_clm_apply (Φ.modes.hasDerivAt_Ψ i hβ hbs) (hasDerivAt_const β (toX2 a u v))).congr_deriv (by simp))
  have hd_Ici : HasDerivWithinAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0)
      ((deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re) (Ici β) β :=
    hd_Psi.hasDerivWithinAt.congr_of_eventuallyEq hev_Ici (by
      rw [dite_eq_left hβ, show Φ.modes.Ψ i β hβ β = Φ.modes.psi i hβ from rfl,
        psi_eq_self Φ hβ hbs i]; rfl)
  refine ⟨hd_Ici, ?_, ?_⟩
  · -- Unconditional bound on `|psiDotFn PF β i u v|`
    let f : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0
    by_cases hdiff : DifferentiableAt ℝ f β
    · have hdeq : deriv f β = (deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re := by
        have h1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici β)
        exact (h1.derivWithin (uniqueDiffWithinAt_Ici β)).symm.trans
          (hd_Ici.derivWithin (uniqueDiffWithinAt_Ici β))
      have hpd_eq : psiDotFn Φ.PF β i u v = (Φ.modes.psiDot i hβ (toX2 a u v)).re := by
        unfold psiDotFn refDot SmoothModes.psiDot
        show β * deriv f β = (((β : ℝ) : ℂ) * deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re
        rw [hdeq, Complex.re_ofReal_mul]
      rw [hpd_eq]
      exact (Complex.abs_re_le_norm _).trans (ContinuousLinearMap.le_opNorm _ _)
    · have hzero : psiDotFn Φ.PF β i u v = 0 := by
        unfold psiDotFn refDot
        rw [deriv_zero_of_not_differentiableAt hdiff, mul_zero]
      rw [hzero, abs_zero]
      positivity
  · -- Unconditional scalar homogeneity of `psiDotFn`
    intro c
    have hfun : (fun β' => if h : βmin ≤ β' then
        (Φ.PF.five β' h).psiFn i (fun x => c * u x) (fun x => c * v x) else 0) =
        fun β' => c * (if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) := by
      funext β'
      split_ifs with hβ'
      · by_cases hc : c = 0
        · subst hc
          have h0 : toX2 (refA ν β') (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) = 0 := by
            refine Prod.ext ?_ ?_ <;> (
              have hz : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure (refA ν β')) := by
                simp only [Complex.ofReal_zero]; exact MemLp.zero'
              show R10.toLpOU _ _ = 0
              rw [R10.toLpOU_eq_of_memLp hz]
              simp only [Complex.ofReal_zero]; exact MemLp.toLp_zero _)
          simp only [zero_mul, psiFn_eq_re, h0, map_zero, Complex.zero_re]
        · have hscale : ∀ g : ℝ → ℝ, R10.toLpOU (refA ν β') (fun x => ((c * g x : ℝ) : ℂ)) =
              (c : ℂ) • R10.toLpOU (refA ν β') (fun x => (g x : ℂ)) := fun g => by
            by_cases hm : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure (refA ν β'))
            · have hm' : MemLp (fun x => ((c * g x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β')) := by
                simp only [Complex.ofReal_mul]; exact hm.const_mul (c : ℂ)
              rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hm']
              apply Lp.ext
              filter_upwards [hm'.coeFn_toLp, Lp.coeFn_smul (c : ℂ) (hm.toLp _), hm.coeFn_toLp]
                with x h1 h2 h3
              rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, Complex.ofReal_mul]
            · have hm' : ¬ MemLp (fun x => ((c * g x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β')) := by
                intro h6; apply hm
                have h7 := h6.const_mul ((c : ℂ)⁻¹)
                refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h7
                have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
                show (c : ℂ)⁻¹ * ((c * g x : ℝ) : ℂ) = (g x : ℂ)
                push_cast; field_simp [hc']
              unfold R10.toLpOU
              rw [dite_eq_right hm, dite_eq_right hm', smul_zero]
          have hX2 : toX2 (refA ν β') (fun x => c * u x) (fun x => c * v x) =
              (c : ℂ) • toX2 (refA ν β') u v := Prod.ext (hscale u) (hscale v)
          show ((Φ.PF.five β' hβ').psi i (toX2 (refA ν β') (fun x => c * u x) (fun x => c * v x))).re =
            c * ((Φ.PF.five β' hβ').psi i (toX2 (refA ν β') u v)).re
          rw [hX2, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      · ring
    unfold psiDotFn refDot
    rw [hfun, deriv_const_mul_field]
    ring

set_option maxHeartbeats 1200000 in
/-- **Strict-`b < a` two-sided differentiability and exact `psiDotFn` dictionary**:
whenever `∃ b, 0 < b ∧ b < refA ν β ∧ MemLp u 2 (ouMeasure b) ∧ MemLp v 2 (ouMeasure b)`,
`β' ↦ (PF.five β' h).psiFn i u v` is genuinely `C¹` (two-sided differentiable) at `β`, and
`psiDotFn PF β i u v = (G.psiDot i hβ (toX2 a u v)).re`. -/
theorem psiDotFn_eq_of_memLp_lt :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β → ∀ (i : ModeIdx) (u v : ℝ → ℝ),
      let a := refA ν β
      (∃ b : ℝ, 0 < b ∧ b < a ∧
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
      HasDerivAt (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0)
        ((deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re) β ∧
      psiDotFn Φ.PF β i u v = (Φ.modes.psiDot i hβ (toX2 a u v)).re := by
  obtain ⟨βs, hA, -⟩ := scalars_C1 (hνI Φ)
  refine ⟨max Φ.modes.βs βs, le_max_left _ _, fun β hβ hb i u v ⟨b, hb0, hba, hmu, hmv⟩ => ?_⟩
  have hbs : Φ.modes.βs < β := (le_max_left _ _).trans_lt hb
  have hbA : βs < β := (le_max_right _ _).trans_lt hb
  let a := refA ν β
  have hcA : ContinuousAt (refA ν) β := (hA.contDiffAt (Ioi_mem_nhds hbA)).continuousAt
  have hmu_a : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := hmu.mono_measure (ouMeasure_anti hba.le)
  have hmv_a : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) := hmv.mono_measure (ouMeasure_anti hba.le)
  have hev : (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) =ᶠ[𝓝 β]
      fun β' => (Φ.modes.Ψ i β hβ β' (toX2 a u v)).re := by
    filter_upwards [Φ.modes.Ψ_rep i β hβ hbs, Ioi_mem_nhds hbs,
      hcA.eventually (lt_mem_nhds hba)] with β' qΨ q2 qlt
    have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
    have hmu' : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β')) :=
      hmu.mono_measure (ouMeasure_anti qlt.le)
    have hmv' : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β')) :=
      hmv.mono_measure (ouMeasure_anti qlt.le)
    have hrep := qΨ hβ' _ _ (sameFn_toX2 hmu_a hmv_a hmu' hmv')
    rw [Φ.modes_g i β', Complex.ofReal_one, inv_one, one_mul] at hrep
    rw [dite_eq_left hβ', hrep]
    rfl
  have hd_Psi : HasDerivAt (fun β' => (Φ.modes.Ψ i β hβ β' (toX2 a u v)).re)
      ((deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re) β :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt β
      ((hasDerivAt_clm_apply (Φ.modes.hasDerivAt_Ψ i hβ hbs) (hasDerivAt_const β (toX2 a u v))).congr_deriv (by simp))
  have hd := hd_Psi.congr_of_eventuallyEq hev
  refine ⟨hd, ?_⟩
  unfold psiDotFn refDot SmoothModes.psiDot
  rw [hd.deriv]
  show β * (deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re =
    (((β : ℝ) : ℂ) * deriv (Φ.modes.Ψ i β hβ) β (toX2 a u v)).re
  rw [Complex.re_ofReal_mul]

/-- Any measurable real function with polynomial growth `|f x| ≤ M * (1 + x)^k` on `[0, ∞)` lies
in `L²(ouMeasure b)` for every `b > 0`. -/
lemma memLp_of_poly_meas {b M : ℝ} (hb : 0 < b) (k : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) (hbd : ∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b) := by
  have hM : 0 ≤ M := by
    have := hbd 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hsq : IntegrableOn (fun x : ℝ => (M * (1 + x) ^ k) ^ 2 * gw b x) (Ioi 0) := by
    have hrew : (fun x : ℝ => (M * (1 + x) ^ k) ^ 2 * gw b x) =
        fun x => M ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw b x) := by
      funext x; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2]; ring
    rw [hrew]
    exact (integrableOn_poly_gw' (Nat.cast_nonneg (2 * k)) hb).const_mul (M ^ 2)
  have haesm : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure b) :=
    (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat]
  have hle : (∫⁻ x, ‖(f x : ℂ)‖ₑ ^ (2 : ℝ) ∂ouMeasure b) ≤
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((M * (1 + x) ^ k) ^ 2 * gw b x) := by
    have hm_w : AEMeasurable (fun x => ENNReal.ofReal (ouW b x)) (volume.restrict (Ioi (0 : ℝ))) :=
      (ENNReal.measurable_ofReal.comp (continuous_ouW b).measurable).aemeasurable
    have hm_f : AEMeasurable (fun x => ‖(f x : ℂ)‖ₑ ^ (2 : ℝ)) (volume.restrict (Ioi (0 : ℝ))) :=
      ((Complex.continuous_ofReal.measurable.comp hf).eNorm.pow_const _).aemeasurable
    rw [ouMeasure, lintegral_withDensity_eq_lintegral_mul₀ hm_w hm_f]
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    filter_upwards with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [Pi.mul_apply,
      show ‖(f x : ℂ)‖ₑ = ENNReal.ofReal |f x| by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs],
      show (ENNReal.ofReal |f x|) ^ (2 : ℝ) = ENNReal.ofReal (|f x| ^ 2) by
        rw [ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)],
      ← ENNReal.ofReal_mul (ouW_pos b x).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |f x| ^ 2 ≤ (M * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx0) 2
    rw [ouW_eq_gw, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (gw_pos b x).le
  exact lt_of_le_of_lt hle (hsq.lintegral_lt_top)

/-- Corollary: any measurable pair with polynomial growth lies in `L²(ouMeasure b)` for `b = a / 2 < a`,
so `psiDotFn` equals `(G.psiDot i hβ (toX2 a u v)).re`. -/
lemma memLp_lt_of_poly {a M : ℝ} (ha : 0 < a) (k : ℕ) {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hbd : ∀ x ≥ 0, |u x| + |v x| ≤ M * (1 + x) ^ k) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧
      MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b) :=
  ⟨a / 2, half_pos ha, half_lt_self ha,
    memLp_of_poly_meas (half_pos ha) k hu fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd x hx),
    memLp_of_poly_meas (half_pos ha) k hv fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd x hx)⟩

/-- Moving biorthogonality `psiDotFn PF β i (S.phiU j) (S.phiV j) = -S.psiFn i (phiDotU PF β j) (phiDotV PF β j)`
and strict-`b < a` additivity and differentiated eigen-relation of `psiDotFn`. -/
theorem psiDotFn_algebra :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β →
      let a := refA ν β
      let S := Φ.PF.five β hβ
      ∀ i : ModeIdx,
        (∀ j : ModeIdx,
          psiDotFn Φ.PF β i (S.phiU j) (S.phiV j) =
            -(S.psiFn i (phiDotU Φ.PF β j) (phiDotV Φ.PF β j))) ∧
        (∀ u₁ v₁ u₂ v₂ : ℝ → ℝ,
          (∃ b, 0 < b ∧ b < a ∧ MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure b) ∧ MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure b)) →
          (∃ b, 0 < b ∧ b < a ∧ MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure b) ∧ MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure b)) →
          psiDotFn Φ.PF β i (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
            psiDotFn Φ.PF β i u₁ v₁ + psiDotFn Φ.PF β i u₂ v₂) ∧
        (∀ u v : ℝ → ℝ,
          (∃ b, 0 < b ∧ b < a ∧ MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧ MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
          psiDotFn Φ.PF β i (fun x => -(u x - S.psiFn i u v * S.phiU i x))
            (fun x => -(v x - S.psiFn i u v * S.phiV i x)) =
            -(modeLdotSjR Φ.PF β hβ i u v)) := by
  obtain ⟨β₁, hβ₁, hpd⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨β₂, hβ₂, hbio⟩ := SmoothModes.biorth_dot Φ.isNamed Φ.modes
  obtain ⟨β₃, hβ₃, hphiD⟩ := phiDot_spec Φ
  obtain ⟨β₄, hβ₄, hLdot⟩ := modeLdotSjR_eq Φ
  obtain ⟨β₅, h5⟩ := Φ.isNamed.columns_classical
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)),
    hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun β hβ hb i => ?_⟩
  simp only [max_lt_iff] at hb
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hb
  have hbs : Φ.modes.βs < β := hβ₁.trans_lt b1
  let a := refA ν β
  have ha : 0 < a := (Φ.PF.coupled β hβ).ha
  set S := Φ.PF.five β hβ
  have hphi_lt : ∀ j : ModeIdx, ∃ b, 0 < b ∧ b < a ∧
      MemLp (fun x => (S.phiU j x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (S.phiV j x : ℂ)) 2 (ouMeasure b) := fun j => by
    obtain ⟨c1, c2⟩ := h5 β hβ b5.le j
    exact ⟨a / 2, half_pos ha, half_lt_self ha,
      memLp_complex (c1.memLp0 (half_pos ha)), memLp_complex (c2.memLp0 (half_pos ha))⟩
  refine ⟨fun j => ?_, fun u₁ v₁ u₂ v₂ h1 h2 => ?_, fun u v huv => ?_⟩
  · -- Biorthogonality
    rw [(hpd β hβ b1 i _ _ (hphi_lt j)).2]
    have ephi : toX2 a (S.phiU j) (S.phiV j) = Φ.modes.phi j hβ := by
      rw [phi_eq_self Φ hβ hbs j, phi_eq_toX2 S j]
    have ephiD := (hphiD β hβ b3 j).2.2.2.1
    have hbi := hbio β hβ b2 i j
    rw [ephi]
    have h1' : Φ.modes.psiDot i hβ (Φ.modes.phi j hβ) =
        -Φ.modes.psi i hβ (dom0Incl (Φ.PF.coupled β hβ).ha (Φ.modes.phiDot j hβ)) :=
      eq_neg_of_add_eq_zero_left hbi
    rw [h1', Complex.neg_re, psi_eq_self Φ hβ hbs i, ← ephiD]
    rfl
  · -- Additivity under `∃ b < a, MemLp b`
    obtain ⟨b₁', hb10, hb1a, hu1, hv1⟩ := h1
    obtain ⟨b₂', hb20, hb2a, hu2, hv2⟩ := h2
    let b' := max b₁' b₂'
    have hb'0 : 0 < b' := lt_of_lt_of_le hb10 (le_max_left _ _)
    have hb'a : b' < a := max_lt hb1a hb2a
    have hu1' := hu1.mono_measure (ouMeasure_anti (le_max_left b₁' b₂'))
    have hv1' := hv1.mono_measure (ouMeasure_anti (le_max_left b₁' b₂'))
    have hu2' := hu2.mono_measure (ouMeasure_anti (le_max_right b₁' b₂'))
    have hv2' := hv2.mono_measure (ouMeasure_anti (le_max_right b₁' b₂'))
    have hsum_lt : ∃ b, 0 < b ∧ b < a ∧
        MemLp (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) 2 (ouMeasure b) := by
      refine ⟨b', hb'0, hb'a, ?_, ?_⟩
      · exact (hu1'.add hu2').ae_eq (ae_of_all _ fun x => by simp [Pi.add_apply])
      · exact (hv1'.add hv2').ae_eq (ae_of_all _ fun x => by simp [Pi.add_apply])
    rw [(hpd β hβ b1 i _ _ hsum_lt).2,
      (hpd β hβ b1 i _ _ ⟨b₁', hb10, hb1a, hu1, hv1⟩).2,
      (hpd β hβ b1 i _ _ ⟨b₂', hb20, hb2a, hu2, hv2⟩).2]
    have hu1a := hu1.mono_measure (ouMeasure_anti hb1a.le)
    have hv1a := hv1.mono_measure (ouMeasure_anti hb1a.le)
    have hu2a := hu2.mono_measure (ouMeasure_anti hb2a.le)
    have hv2a := hv2.mono_measure (ouMeasure_anti hb2a.le)
    have hX2_add : toX2 a (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
        toX2 a u₁ v₁ + toX2 a u₂ v₂ := by
      have h := toX2_add_smul (b := a) 1 hu1a hv1a hu2a hv2a
      simpa using h
    rw [hX2_add, map_add, Complex.add_re]
  · -- Differentiated eigen-relation under `∃ b < a, MemLp b`
    obtain ⟨b₁', hb10, hb1a, hu1, hv1⟩ := huv
    obtain ⟨b₂', hb20, hb2a, hpu, hpv⟩ := hphi_lt i
    let b' := max b₁' b₂'
    have hb'0 : 0 < b' := lt_of_lt_of_le hb10 (le_max_left _ _)
    have hb'a : b' < a := max_lt hb1a hb2a
    set c := S.psiFn i u v
    have hlin_lt : ∃ b, 0 < b ∧ b < a ∧
        MemLp (fun x => ((-(u x - c * S.phiU i x) : ℝ) : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((-(v x - c * S.phiV i x) : ℝ) : ℂ)) 2 (ouMeasure b) := by
      refine ⟨b', hb'0, hb'a, ?_, ?_⟩
      · have h1 := (hu1.mono_measure (ouMeasure_anti (le_max_left b₁' b₂'))).sub
          ((hpu.mono_measure (ouMeasure_anti (le_max_right b₁' b₂'))).const_mul (c : ℂ))
        exact h1.neg.ae_eq (ae_of_all _ fun x => by simp [Pi.neg_apply, Pi.sub_apply])
      · have h2 := (hv1.mono_measure (ouMeasure_anti (le_max_left b₁' b₂'))).sub
          ((hpv.mono_measure (ouMeasure_anti (le_max_right b₁' b₂'))).const_mul (c : ℂ))
        exact h2.neg.ae_eq (ae_of_all _ fun x => by simp [Pi.neg_apply, Pi.sub_apply])
    rw [(hpd β hβ b1 i _ _ hlin_lt).2, (hLdot β hβ b4 i u v).2]
    have hua := hu1.mono_measure (ouMeasure_anti hb1a.le)
    have hva := hv1.mono_measure (ouMeasure_anti hb1a.le)
    have hpua := hpu.mono_measure (ouMeasure_anti hb2a.le)
    have hpva := hpv.mono_measure (ouMeasure_anti hb2a.le)
    have hX2 : toX2 a (fun x => -(u x - c * S.phiU i x)) (fun x => -(v x - c * S.phiV i x)) =
        -(toX2 a u v - (c : ℂ) • Φ.modes.phi i hβ) := by
      have h1 := toX2_add_smul (b := a) (-c) hua hva hpua hpva
      have ephi : toX2 a (S.phiU i) (S.phiV i) = Φ.modes.phi i hβ := by
        rw [phi_eq_self Φ hβ hbs i, phi_eq_toX2 S i]
      rw [ephi] at h1
      have hneg : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
          toX2 a (fun x => -(f x)) (fun x => -(g x)) = -(toX2 a f g) := fun f g hf hg => by
        have hz : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
          simp only [Complex.ofReal_zero]; exact MemLp.zero'
        have h0 := toX2_add_smul (b := a) (-1) hz hz hf hg
        have e0 : toX2 a (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = 0 := by
          refine Prod.ext ?_ ?_ <;> (show R10.toLpOU _ _ = 0; rw [R10.toLpOU_eq_of_memLp hz]; simp only [Complex.ofReal_zero]; exact MemLp.toLp_zero _)
        rw [e0, zero_add] at h0
        simpa using h0
      have hm1 := memLp_add_mul (-c) hua hpua
      have hm2 := memLp_add_mul (-c) hva hpva
      calc toX2 a (fun x => -(u x - c * S.phiU i x)) (fun x => -(v x - c * S.phiV i x))
          = toX2 a (fun x => -(u x + -c * S.phiU i x)) (fun x => -(v x + -c * S.phiV i x)) := by
              congr 1 <;> (funext x; ring)
        _ = -(toX2 a (fun x => u x + -c * S.phiU i x) (fun x => v x + -c * S.phiV i x)) :=
              hneg _ _ hm1 hm2
        _ = -(toX2 a u v - (c : ℂ) • Φ.modes.phi i hβ) := by
              rw [h1, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
    rw [hX2, map_neg, map_sub, map_smul, smul_eq_mul]
    have hbi := eq_neg_of_add_eq_zero_left (hbio β hβ b2 i i)
    have hgam_eq : Φ.modes.psiDot i hβ (Φ.modes.phi i hβ) = -Φ.modes.gam i hβ := hbi
    have hc_eq : (c : ℂ) = Φ.modes.psi i hβ (toX2 a u v) := by
      rw [psi_eq_self Φ hβ hbs i, ← psi_toX2_eq_ofReal Φ hβ i u v]
    rw [hgam_eq, hc_eq, Complex.neg_re]
    congr 1; congr 1; ring

/-- **Machine-checked S12 Counterexample**:
for every large `β` and every mode `i`, there exist `u, v : ℝ → ℝ` with
`MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β))` and
`MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β))` such that
`β' ↦ if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0` is **NOT** differentiable at `β`! -/
theorem s12_counterexample_not_differentiableAt :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (_hβ : βmin ≤ β), β₁ < β → ∀ i : ModeIdx,
      let a := refA ν β
      ∃ u v : ℝ → ℝ,
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) ∧
        ¬ DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) β := by
  obtain ⟨βs, hA, -, -, hA_pos, -, -⟩ := scalars_C1 (hνI Φ)
  obtain ⟨β₂, h2⟩ := Φ.isNamed.columns_classical
  refine ⟨max Φ.modes.βs (max βs β₂), le_max_left _ _, fun β hβ hb i => ?_⟩
  have hbs : Φ.modes.βs < β := (le_max_left _ _).trans_lt hb
  have hbA : βs < β := (le_max_left βs β₂).trans_lt ((le_max_right _ _).trans_lt hb)
  have hb2 : β₂ < β := (le_max_right βs β₂).trans_lt ((le_max_right _ _).trans_lt hb)
  let a := refA ν β
  have ha : 0 < a := (Φ.PF.coupled β hβ).ha
  set S := Φ.PF.five β hβ
  -- Threshold function `e₀(x) = exp(a x² / 4) / (1 + |x|)`: in `L²(ouMeasure a)` but in NO `L²(ouMeasure a')` for `a' < a`!
  let e₀ : ℝ → ℝ := fun x => Real.exp (a * x ^ 2 / 4) / (1 + |x|)
  have he₀_meas : Measurable e₀ :=
    ((Real.continuous_exp.comp (by fun_prop)).div (by fun_prop) (fun x => by positivity)).measurable
  have he₀_mem : MemLp (fun x => (e₀ x : ℂ)) 2 (ouMeasure a) := by
    have haesm : AEStronglyMeasurable (fun x => (e₀ x : ℂ)) (ouMeasure a) :=
      (Complex.continuous_ofReal.measurable.comp he₀_meas).aestronglyMeasurable
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) ENNReal.ofNat_ne_top haesm]
    simp only [ENNReal.toReal_ofNat]
    have hint : IntegrableOn (fun x : ℝ => (1 + x) ^ (-2 : ℝ)) (Ioi 0) := by
      have h1 : Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos)
      have h2 := h1.comp_add_left 1
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine h2.congr (ae_of_all _ fun x => ?_)
      by_cases hx : 0 < x
      · have hx1 : 1 < 1 + x := by linarith
        simp [Set.indicator_of_mem, mem_Ioi, hx, hx1]
      · have hx1 : ¬ (1 < 1 + x) := by linarith
        simp [Set.indicator_of_notMem, mem_Ioi, hx, hx1]
    have hle : (∫⁻ x, ‖(e₀ x : ℂ)‖ₑ ^ (2 : ℝ) ∂ouMeasure a) ≤
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 + x) ^ (-2 : ℝ)) := by
      have hm_w : AEMeasurable (fun x => ENNReal.ofReal (ouW a x)) (volume.restrict (Ioi (0 : ℝ))) :=
        (ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable).aemeasurable
      have hm_f : AEMeasurable (fun x => ‖(e₀ x : ℂ)‖ₑ ^ (2 : ℝ)) (volume.restrict (Ioi (0 : ℝ))) :=
        ((Complex.continuous_ofReal.measurable.comp he₀_meas).eNorm.pow_const _).aemeasurable
      rw [ouMeasure, lintegral_withDensity_eq_lintegral_mul₀ hm_w hm_f]
      refine setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Pi.mul_apply,
        show ‖(e₀ x : ℂ)‖ₑ = ENNReal.ofReal |e₀ x| by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs],
        show (ENNReal.ofReal |e₀ x|) ^ (2 : ℝ) = ENNReal.ofReal (|e₀ x| ^ 2) by
          rw [ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)],
        ← ENNReal.ofReal_mul (ouW_pos a x).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have he0_pos : 0 < e₀ x := by unfold e₀; positivity
      rw [abs_of_pos he0_pos]
      have hcalc : ouW a x * e₀ x ^ 2 = (1 + x) ^ (-2 : ℝ) := by
        unfold ouW e₀
        rw [abs_of_pos hx0, div_pow, ← Real.exp_nat_mul, Real.rpow_neg (by linarith), Real.rpow_two]
        rw [← mul_div_assoc, ← Real.exp_add]
        have hex : -(a * x ^ 2 / 2) + (2 : ℕ) * (a * x ^ 2 / 4) = 0 := by push_cast; ring
        rw [hex, Real.exp_zero, one_div]
      rw [hcalc]
    exact lt_of_le_of_lt hle hint.lintegral_lt_top
  -- For any `a' < a`, `e₀` is NOT in `L²(ouMeasure a')` (integrand ≥ 1 for large `x`)
  have he₀_not_mem : ∀ {a' : ℝ}, 0 < a' → a' < a →
      ¬ MemLp (fun x => (e₀ x : ℂ)) 2 (ouMeasure a') := by
    intro a' ha' hlt hmem
    have hint := hmem.integrable_norm_pow (by norm_num)
    have hint_Ioi : IntegrableOn (fun x => ouW a' x * e₀ x ^ 2) (Ioi 0) := by
      have h1 := integrableOn_ouW_mul ha' hint
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
      show ouW a' x * ‖(e₀ x : ℂ)‖ ^ 2 = ouW a' x * e₀ x ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    -- Show `1 ≤ ouW a' x * e₀ x ^ 2` for `x ≥ R` where `(a - a') * x² / 2 ≥ 2 * (1 + x)`
    let d := (a - a') / 2
    have hd : 0 < d := by dsimp only [d]; linarith
    let R := max 1 (4 / d)
    have hge1 : ∀ x ∈ Ioi R, (1 : ℝ) ≤ ouW a' x * e₀ x ^ 2 := fun x hx => by
      have hxR : R < x := mem_Ioi.mp hx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hxR
      have hx4 : 4 / d < x := lt_of_le_of_lt (le_max_right _ _) hxR
      have hdx : 4 < d * x := by have := (div_lt_iff₀ hd).mp hx4; linarith
      have hexp_ge : (1 + x) ^ 2 ≤ Real.exp (d * x ^ 2) := by
        have hhalf : 1 + d * x ^ 2 / 2 ≤ Real.exp (d * x ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (d * x ^ 2 / 2)]
        have hsq_exp : (1 + d * x ^ 2 / 2) ^ 2 ≤ Real.exp (d * x ^ 2) := by
          have he2 : Real.exp (d * x ^ 2 / 2) ^ 2 = Real.exp (d * x ^ 2) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [← he2]
          exact pow_le_pow_left₀ (by positivity) hhalf 2
        have h2 : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
        have h3 : 4 * x ^ 2 ≤ (d * x ^ 2 / 2) ^ 2 := by
          have : 16 ≤ (d * x) ^ 2 := by nlinarith
          have : 4 * x ^ 2 ≤ ((d * x) ^ 2 / 4) * x ^ 2 := by nlinarith
          linarith
        nlinarith [sq_nonneg (d * x ^ 2 / 2)]
      unfold ouW e₀
      rw [abs_of_pos (by linarith), div_pow, ← Real.exp_nat_mul, ← mul_div_assoc, ← Real.exp_add]
      have hex : -(a' * x ^ 2 / 2) + (2 : ℕ) * (a * x ^ 2 / 4) = d * x ^ 2 := by
        dsimp only [d]; push_cast; ring
      rw [hex, one_le_div (by positivity)]
      exact hexp_ge
    have hint_R : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi R) :=
      (hint_Ioi.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R))).mono'
        aestronglyMeasurable_const
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
            rw [Real.norm_eq_abs, abs_one]; exact hge1 x hx)
    have hvol : volume (Ioi R) < ⊤ := by
      simpa [HasFiniteIntegral] using hint_R.hasFiniteIntegral
    rw [Real.volume_Ioi] at hvol
    exact lt_irrefl _ hvol
  -- Choose `c ∈ {0, 1}` so that `(u, v) = (phiU i + e₀, phiV i + e₀)` or `(e₀, e₀)` has `S.psiFn i u v ≠ 0`
  obtain ⟨c1, c2⟩ := h2 β hβ hb2.le i
  have hphiU_mem : ∀ b > 0, MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure b) := fun b hb0 =>
    memLp_complex (c1.memLp0 hb0)
  have hphiV_mem : ∀ b > 0, MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure b) := fun b hb0 =>
    memLp_complex (c2.memLp0 hb0)
  have hval_phi : S.psiFn i (S.phiU i) (S.phiV i) = 1 := by
    rw [psiFn_eq_re, ← phi_eq_toX2 S i, S.hbiorth i i, ite_eq_left rfl, Complex.one_re]
  -- Pick either `(e₀, e₀)` if `S.psiFn i e₀ e₀ ≠ 0`, else `(phiU i + e₀, phiV i + e₀)` (where `psiFn = 1 ≠ 0`)!
  have hchoice : ∃ (k : ℝ),
      let u := fun x => k * S.phiU i x + e₀ x
      let v := fun x => k * S.phiV i x + e₀ x
      S.psiFn i u v ≠ 0 := by
    by_cases h0 : S.psiFn i e₀ e₀ = 0
    · refine ⟨1, ?_⟩
      dsimp only
      have hX2 := toX2_add_smul (b := a) 1 (hphiU_mem a ha) (hphiV_mem a ha) he₀_mem he₀_mem
      have hrew : toX2 a (fun x => 1 * S.phiU i x + e₀ x) (fun x => 1 * S.phiV i x + e₀ x) =
          toX2 a (S.phiU i) (S.phiV i) + toX2 a e₀ e₀ := by
        simpa using hX2
      rw [psiFn_eq_re, hrew, map_add, Complex.add_re]
      change S.psiFn i (S.phiU i) (S.phiV i) + S.psiFn i e₀ e₀ ≠ 0
      rw [hval_phi, h0, add_zero]; exact one_ne_zero
    · refine ⟨0, ?_⟩
      simpa using h0
  obtain ⟨k, hk_ne⟩ := hchoice
  let u := fun x => k * S.phiU i x + e₀ x
  let v := fun x => k * S.phiV i x + e₀ x
  have hu_mem : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := by
    have h := memLp_add_mul (b := a) k he₀_mem (hphiU_mem a ha)
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h
    show ((e₀ x + k * S.phiU i x : ℝ) : ℂ) = ((u x : ℝ) : ℂ)
    dsimp only [u]; ring_nf
  have hv_mem : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) := by
    have h := memLp_add_mul (b := a) k he₀_mem (hphiV_mem a ha)
    refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h
    show ((e₀ x + k * S.phiV i x : ℝ) : ℂ) = ((v x : ℝ) : ℂ)
    dsimp only [v]; ring_nf
  refine ⟨u, v, hu_mem, hv_mem, fun hdiff => ?_⟩
  -- For `β' < β` near `β`, `refA ν β' < a` (since `deriv (refA ν) β > 0`), so `u, v ∉ L²(ouMeasure (refA ν β'))`,
  -- hence `toLpOU (refA ν β') u = 0`, `toLpOU (refA ν β') v = 0`, and `psiFn i u v = 0`!
  have hA_deriv : HasDerivAt (refA ν) (deriv (refA ν) β) β :=
    ((hA.contDiffAt (Ioi_mem_nhds hbA)).differentiableAt one_ne_zero).hasDerivAt
  have hA_lt : ∀ᶠ β' in 𝓝[<] β, refA ν β' < a := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hA_deriv
    have hpos := hA_pos β hbA
    have hlt := (hslope.mono_left (nhdsWithin_mono β (fun x hx => ne_of_lt (mem_Iio.mp hx)))).eventually
      (lt_mem_nhds hpos)
    filter_upwards [hlt, self_mem_nhdsWithin] with β' h1 h2
    rw [slope_def_field] at h1
    have hneg : β' - β < 0 := sub_neg.mpr (mem_Iio.mp h2)
    have hnum : refA ν β' - refA ν β < 0 := by
      by_contra hnn; push Not at hnn
      exact not_le_of_gt h1 (div_nonpos_of_nonneg_of_nonpos hnn hneg.le)
    linarith
  have hf_zero_left : ∀ᶠ β' in 𝓝[<] β,
      (if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) = 0 := by
    filter_upwards [hA_lt, nhdsWithin_le_nhds (Ioi_mem_nhds hbs)] with β' hlt q2
    have hβ' : βmin ≤ β' := Φ.modes.hβs.trans q2.le
    have ha' : 0 < refA ν β' := (Φ.PF.coupled β' hβ').ha
    have hnot_u : ¬ MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β')) := fun hmu' => by
      apply he₀_not_mem ha' hlt
      have h1 := memLp_add_mul (b := refA ν β') (-k) hmu' (hphiU_mem (refA ν β') ha')
      refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h1
      show ((u x + -k * S.phiU i x : ℝ) : ℂ) = ((e₀ x : ℝ) : ℂ)
      dsimp only [u]; ring_nf
    have hnot_v : ¬ MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β')) := fun hmv' => by
      apply he₀_not_mem ha' hlt
      have h1 := memLp_add_mul (b := refA ν β') (-k) hmv' (hphiV_mem (refA ν β') ha')
      refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h1
      show ((v x + -k * S.phiV i x : ℝ) : ℂ) = ((e₀ x : ℝ) : ℂ)
      dsimp only [v]; ring_nf
    rw [dite_eq_left hβ', psiFn_eq_re]
    have h0 : toX2 (refA ν β') u v = 0 := by
      refine Prod.ext ?_ ?_
      · show R10.toLpOU (refA ν β') (fun x => (u x : ℂ)) = 0
        unfold R10.toLpOU; rw [dite_eq_right hnot_u]
      · show R10.toLpOU (refA ν β') (fun x => (v x : ℂ)) = 0
        unfold R10.toLpOU; rw [dite_eq_right hnot_v]
    rw [h0, map_zero, Complex.zero_re]
  -- Continuity at `β` forces value at `β` to equal `0`, contradicting `hk_ne`!
  have hcont := hdiff.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio β))
  have hlim0 : Tendsto (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0)
      (𝓝[<] β) (𝓝 0) := tendsto_const_nhds.congr' (hf_zero_left.mono fun _ h => h.symm)
  have hval0 := tendsto_nhds_unique hcont hlim0
  rw [dite_eq_left hβ] at hval0
  exact hk_ne hval0

/-! ### 5. The General Curve Lemma (Continuity, Product Rule, Right Limits) -/

set_option maxHeartbeats 1200000 in
/-- Dominated convergence in `H2Space b` along a filter `l` for measurable families with a common
polynomial envelope. -/
lemma toX2_tendsto_of_poly {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {b M : ℝ} (hb : 0 < b) (k : ℕ)
    {u v : α → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hmeas : ∀ᶠ t in l, Measurable (u t) ∧ Measurable (v t))
    (hmeas0 : Measurable u₀ ∧ Measurable v₀)
    (hpt : ∀ x ≥ 0, Tendsto (fun t => u t x) l (𝓝 (u₀ x)) ∧ Tendsto (fun t => v t x) l (𝓝 (v₀ x)))
    (henv : ∀ᶠ t in l, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k)
    (henv0 : ∀ x ≥ 0, |u₀ x| + |v₀ x| ≤ M * (1 + x) ^ k) :
    Tendsto (fun t => toX2 b (u t) (v t)) l (𝓝 (toX2 b u₀ v₀)) := by
  have h1D : ∀ {f : α → ℝ → ℝ} {f₀ : ℝ → ℝ},
      (∀ᶠ t in l, Measurable (f t)) → Measurable f₀ →
      (∀ x ≥ 0, Tendsto (fun t => f t x) l (𝓝 (f₀ x))) →
      (∀ᶠ t in l, ∀ x ≥ 0, |f t x| ≤ M * (1 + x) ^ k) →
      (∀ x ≥ 0, |f₀ x| ≤ M * (1 + x) ^ k) →
      Tendsto (fun t => R10.toLpOU b (fun x => (f t x : ℂ))) l
        (𝓝 (R10.toLpOU b (fun x => (f₀ x : ℂ)))) := by
    intro f f₀ hmf hmf0 hptf henvf henvf0
    have hM : 0 ≤ M := by
      have := henvf0 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
    have hm0 : MemLp (fun x => (f₀ x : ℂ)) 2 (ouMeasure b) :=
      memLp_of_poly_meas hb k hmf0 henvf0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Dominated convergence for `∫ |f t x - f₀ x|² ouW b x → 0`
    have hint_dom : IntegrableOn (fun x : ℝ => (2 * M * (1 + x) ^ k) ^ 2 * ouW b x) (Ioi 0) := by
      have hrew : (fun x : ℝ => (2 * M * (1 + x) ^ k) ^ 2 * ouW b x) =
          fun x => (2 * M) ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw b x) := by
        funext x; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2, ouW_eq_gw]; ring
      rw [hrew]
      exact (integrableOn_poly_gw' (Nat.cast_nonneg (2 * k)) hb).const_mul _
    have hsq_lim : Tendsto (fun t => ∫ x in Ioi (0 : ℝ), (f t x - f₀ x) ^ 2 * ouW b x) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) by rw [← h0]]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (2 * M * (1 + x) ^ k) ^ 2 * ouW b x) ?_ ?_ hint_dom ?_
      · filter_upwards [hmf] with t ht
        exact (((ht.sub hmf0).pow_const 2).mul (continuous_ouW b).measurable).aestronglyMeasurable
      · filter_upwards [henvf] with t ht
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos b x).le)]
        refine mul_le_mul_of_nonneg_right ?_ (ouW_pos b x).le
        have habs : |f t x - f₀ x| ≤ 2 * M * (1 + x) ^ k := by
          calc |f t x - f₀ x| ≤ |f t x| + |f₀ x| := abs_sub _ _
            _ ≤ M * (1 + x) ^ k + M * (1 + x) ^ k := add_le_add (ht x hx0) (henvf0 x hx0)
            _ = _ := by ring
        rw [← sq_abs (f t x - f₀ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have h1 := ((hptf x hx0).sub (tendsto_const_nhds (x := f₀ x))).pow 2 |>.mul
          (tendsto_const_nhds (x := ouW b x))
        simpa using h1
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hmf, henvf] with t hmt het
    have hmt_Lp : MemLp (fun x => (f t x : ℂ)) 2 (ouMeasure b) := memLp_of_poly_meas hb k hmt het
    have hsub_Lp : MemLp (fun x => ((f t x - f₀ x : ℝ) : ℂ)) 2 (ouMeasure b) :=
      (hmt_Lp.sub hm0).ae_eq (ae_of_all _ fun x => by simp [Pi.sub_apply])
    have hsub_eq : R10.toLpOU b (fun x => (f t x : ℂ)) - R10.toLpOU b (fun x => (f₀ x : ℂ)) =
        R10.toLpOU b (fun x => ((f t x - f₀ x : ℝ) : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hmt_Lp, R10.toLpOU_eq_of_memLp hm0, R10.toLpOU_eq_of_memLp hsub_Lp]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (hmt_Lp.toLp _) (hm0.toLp _), hmt_Lp.coeFn_toLp, hm0.coeFn_toLp,
        hsub_Lp.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Complex.ofReal_sub]
    rw [hsub_eq, norm_toLpOU_real' hsub_Lp]
    dsimp only [Function.comp_apply]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]
  exact (h1D (hmeas.mono fun _ h => h.1) hmeas0.1 (fun x hx => (hpt x hx).1)
      (henv.mono fun _ h x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx))
      (fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (henv0 x hx))).prodMk_nhds
    (h1D (hmeas.mono fun _ h => h.2) hmeas0.2 (fun x hx => (hpt x hx).2)
      (henv.mono fun _ h x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (h x hx))
      (fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (henv0 x hx)))

set_option maxHeartbeats 1200000 in
/-- Dominated differentiation in `H2Space b` for measurable families with a uniform polynomial
envelope on `u, v, du, dv` on `[s - δ, s + δ]`. -/
lemma toX2_hasDerivAt_of_poly {b s δ M : ℝ} (hb : 0 < b) (hδ : 0 < δ) (k : ℕ)
    {u v du dv : ℝ → ℝ → ℝ}
    (hmeas : ∀ t ∈ Icc (s - δ) (s + δ), Measurable (u t) ∧ Measurable (v t))
    (hmeas_d : Measurable (du s) ∧ Measurable (dv s))
    (hder : ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
      HasDerivAt (fun τ => u τ x) (du t x) t ∧ HasDerivAt (fun τ => v τ x) (dv t x) t)
    (henv : ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
      |u t x| + |v t x| + |du t x| + |dv t x| ≤ M * (1 + x) ^ k) :
    HasDerivAt (fun t => toX2 b (u t) (v t)) (toX2 b (du s) (dv s)) s := by
  have hs_mem : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have h1D : ∀ {f df : ℝ → ℝ → ℝ},
      (∀ t ∈ Icc (s - δ) (s + δ), Measurable (f t)) → Measurable (df s) →
      (∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0, HasDerivAt (fun τ => f τ x) (df t x) t) →
      (∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0, |f t x| + |df t x| ≤ M * (1 + x) ^ k) →
      HasDerivAt (fun t => R10.toLpOU b (fun x => (f t x : ℂ)))
        (R10.toLpOU b (fun x => (df s x : ℂ))) s := by
    intro f df hmf hmdf hderf henvf
    rw [hasDerivAt_iff_tendsto_slope]
    have hM : 0 ≤ M := by
      have := henvf s hs_mem 0 le_rfl; simp at this
      exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans this
    have hms : MemLp (fun x => (f s x : ℂ)) 2 (ouMeasure b) :=
      memLp_of_poly_meas hb k (hmf s hs_mem) fun x hx =>
        (le_add_of_nonneg_right (abs_nonneg _)).trans (henvf s hs_mem x hx)
    have hmd : MemLp (fun x => (df s x : ℂ)) 2 (ouMeasure b) :=
      memLp_of_poly_meas hb k hmdf fun x hx =>
        (le_add_of_nonneg_left (abs_nonneg _)).trans (henvf s hs_mem x hx)
    -- Use `toX2_tendsto_of_poly`-style dominated convergence on the slope!
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hint_dom : IntegrableOn (fun x : ℝ => (2 * M * (1 + x) ^ k) ^ 2 * ouW b x) (Ioi 0) := by
      have hrew : (fun x : ℝ => (2 * M * (1 + x) ^ k) ^ 2 * ouW b x) =
          fun x => (2 * M) ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw b x) := by
        funext x; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2, ouW_eq_gw]; ring
      rw [hrew]
      exact (integrableOn_poly_gw' (Nat.cast_nonneg (2 * k)) hb).const_mul _
    have hsq_lim : Tendsto (fun t => ∫ x in Ioi (0 : ℝ),
        (slope (fun τ => f τ x) s t - df s x) ^ 2 * ouW b x) (𝓝[≠] s) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) by rw [← h0]]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (2 * M * (1 + x) ^ k) ^ 2 * ouW b x) ?_ ?_ hint_dom ?_
      · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : s - δ < s) (by linarith : s < s + δ))]
          with t ht
        have hm_sl : Measurable (fun x => (t - s)⁻¹ * (f t x - f s x)) :=
          measurable_const.mul ((hmf t ht).sub (hmf s hs_mem))
        exact (((hm_sl.sub hmdf).pow_const 2).mul (continuous_ouW b).measurable).aestronglyMeasurable
      · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : s - δ < s) (by linarith : s < s + δ)),
          self_mem_nhdsWithin] with t ht hne
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos b x).le)]
        refine mul_le_mul_of_nonneg_right ?_ (ouW_pos b x).le
        -- MVT gives `|slope (f · x) s t| ≤ M * (1 + x)^k`
        have hsl_bd : |slope (fun τ => f τ x) s t| ≤ M * (1 + x) ^ k := by
          have hsub_uIcc : uIcc s t ⊆ Icc (s - δ) (s + δ) :=
            uIcc_subset_Icc hs_mem ht
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun τ => f τ x) (f' := fun τ => df τ x) (s := Icc (s - δ) (s + δ))
            (C := M * (1 + x) ^ k)
            (fun τ hτ => (hderf τ hτ x hx0).hasDerivWithinAt)
            (fun τ hτ => by
              rw [Real.norm_eq_abs]
              exact (le_add_of_nonneg_left (abs_nonneg _)).trans (henvf τ hτ x hx0))
            (convex_Icc _ _) hs_mem ht
          rw [slope_def_field, abs_div]
          have hts : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
          rw [div_le_iff₀ hts]
          simpa [Real.norm_eq_abs] using hmv
        have habs : |slope (fun τ => f τ x) s t - df s x| ≤ 2 * M * (1 + x) ^ k := by
          calc |slope (fun τ => f τ x) s t - df s x|
              ≤ |slope (fun τ => f τ x) s t| + |df s x| := abs_sub _ _
            _ ≤ M * (1 + x) ^ k + M * (1 + x) ^ k :=
                add_le_add hsl_bd ((le_add_of_nonneg_left (abs_nonneg _)).trans (henvf s hs_mem x hx0))
            _ = _ := by ring
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have h1 := ((hasDerivAt_iff_tendsto_slope.mp (hderf s hs_mem x (mem_Ioi.mp hx).le)).sub
          (tendsto_const_nhds (x := df s x))).pow 2 |>.mul (tendsto_const_nhds (x := ouW b x))
        simpa using h1
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : s - δ < s) (by linarith : s < s + δ))]
      with t ht
    have hmt : MemLp (fun x => (f t x : ℂ)) 2 (ouMeasure b) :=
      memLp_of_poly_meas hb k (hmf t ht) fun x hx =>
        (le_add_of_nonneg_right (abs_nonneg _)).trans (henvf t ht x hx)
    have hdiff_Lp : MemLp (fun x => ((slope (fun τ => f τ x) s t - df s x : ℝ) : ℂ)) 2 (ouMeasure b) :=
      (((hmt.sub hms).const_mul (((t - s)⁻¹ : ℝ) : ℂ)).sub hmd).ae_eq (ae_of_all _ fun x => by
        simp [Pi.sub_apply, slope_def_field, div_eq_inv_mul])
    have heq : slope (fun τ => R10.toLpOU b (fun x => (f τ x : ℂ))) s t -
        R10.toLpOU b (fun x => (df s x : ℂ)) =
        R10.toLpOU b (fun x => ((slope (fun τ => f τ x) s t - df s x : ℝ) : ℂ)) := by
      rw [slope_def_module, R10.toLpOU_eq_of_memLp hmt, R10.toLpOU_eq_of_memLp hms,
        R10.toLpOU_eq_of_memLp hmd, R10.toLpOU_eq_of_memLp hdiff_Lp]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((t - s)⁻¹ • (hmt.toLp _ - hms.toLp _)) (hmd.toLp _),
        Lp.coeFn_smul (t - s)⁻¹ (hmt.toLp _ - hms.toLp _),
        Lp.coeFn_sub (hmt.toLp _) (hms.toLp _), hmt.coeFn_toLp, hms.coeFn_toLp,
        hmd.coeFn_toLp, hdiff_Lp.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7,
        Complex.real_smul, slope_def_field, div_eq_inv_mul]
      push_cast; ring
    rw [heq, norm_toLpOU_real' hdiff_Lp]
    dsimp only [Function.comp_apply]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]
  exact (h1D (fun t ht => (hmeas t ht).1) hmeas_d.1 (fun t ht x hx => (hder t ht x hx).1)
      (fun t ht x hx => by have := henv t ht x hx; linarith [abs_nonneg (v t x), abs_nonneg (dv t x)])).prodMk
    (h1D (fun t ht => (hmeas t ht).2) hmeas_d.2 (fun t ht x hx => (hder t ht x hx).2)
      (fun t ht x hx => by have := henv t ht x hx; linarith [abs_nonneg (u t x), abs_nonneg (du t x)]))

set_option maxHeartbeats 800000 in
/-- **Master Curve Lemma (M1)**: for any continuous parameter curve `β(t) > β₁` and measurable
`(u(t), v(t))` with a uniform polynomial envelope:
1. Continuity on `Icc s₀ S` of `t ↦ psiFn i (u t) (v t)` and `t ↦ psiDotFn i (u t) (v t)`.
2. Moving-row product rule `HasDerivAt` at interior `s ∈ Ioo s₀ S` with `β'(s) = β(s) * e`.
3. Right-limit preservation on `𝓝[>] s₀` for `psiFn i`, `psiDotFn i`, and `modeLdotSjR i`. -/
theorem curve_lemma :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧
      -- (1) Continuity on `Icc s₀ S`
      (∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, β₁ < β t) →
        ∀ (u v : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
          (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S)) →
          (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
          ∀ i : ModeIdx,
            ContinuousOn (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (u t) (v t) else 0)
              (Icc s₀ S) ∧
            ContinuousOn (fun t => psiDotFn Φ.PF (β t) i (u t) (v t)) (Icc s₀ S)) ∧
      -- (2) Product rule at interior `s ∈ Ioo s₀ S`
      (∀ (s₀ S s e δ : ℝ) (β : ℝ → ℝ) (u v du dv : ℝ → ℝ → ℝ),
        s₀ < S → ContinuousOn β (Icc s₀ S) → (∀ t ∈ Icc s₀ S, β₁ < β t) →
        s ∈ Ioo s₀ S → 0 < δ → Icc (s - δ) (s + δ) ⊆ Ioo s₀ S →
        HasDerivAt β (β s * e) s →
        (∀ t ∈ Icc (s - δ) (s + δ), Measurable (u t) ∧ Measurable (v t)) →
        Measurable (du s) → Measurable (dv s) →
        (∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
          HasDerivAt (fun τ => u τ x) (du t x) t ∧ HasDerivAt (fun τ => v τ x) (dv t x) t) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
          |u t x| + |v t x| + |du t x| + |dv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ : βmin ≤ β s) (i : ModeIdx),
          HasDerivAt (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (u t) (v t) else 0)
            ((Φ.PF.five (β s) hβ).psiFn i (du s) (dv s) + e * psiDotFn Φ.PF (β s) i (u s) (v s)) s) ∧
      -- (3) Right-limit preservation at `s₀` for `psiFn`, `psiDotFn`, and `modeLdotSjR`
      (∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, β₁ < β t) →
        ∀ (gu gv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
          (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
            Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
          (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
            ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
          ∀ (hβ₀ : βmin ≤ β s₀) (i : ModeIdx),
            Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (gu t) (gv t) else 0)
              (𝓝[>] s₀) (𝓝 ((Φ.PF.five (β s₀) hβ₀).psiFn i (gu s₀) (gv s₀))) ∧
            Tendsto (fun t => psiDotFn Φ.PF (β t) i (gu t) (gv t))
              (𝓝[>] s₀) (𝓝 (psiDotFn Φ.PF (β s₀) i (gu s₀) (gv s₀))) ∧
            Tendsto (fun t => if ht : βmin ≤ β t then modeLdotSjR Φ.PF (β t) ht i (gu t) (gv t) else 0)
              (𝓝[>] s₀) (𝓝 (modeLdotSjR Φ.PF (β s₀) hβ₀ i (gu s₀) (gv s₀)))) := by
  obtain ⟨β₁, hβ₁, hpd⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨β₂, hβ₂, hLdot⟩ := modeLdotSjR_eq Φ
  obtain ⟨β₃, hβ₃, hcontM, -⟩ := modes_continuity Φ
  obtain ⟨β₄, hβ₄, hphiD⟩ := phiDot_spec Φ
  obtain ⟨βs, hA, -⟩ := scalars_C1 (hνI Φ)
  set B := max (max β₁ β₂) (max β₃ (max β₄ βs))
  have hB_s : Φ.modes.βs ≤ B := hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  -- Core local helper: near `β₀ > B`, for any polynomial-envelope `(u, v)`, both `psiFn` and `psiDotFn`
  -- agree with `G.Ψ i β₀ h₀` and `β' * deriv (G.Ψ i β₀ h₀) β'` applied to `toX2 (refA ν β₀) u v`!
  have hlocal_eval : ∀ β₀ (h₀ : βmin ≤ β₀), B < β₀ → ∀ i : ModeIdx,
      ∀ᶠ β' in 𝓝 β₀, ∀ (hβ' : βmin ≤ β') (M : ℝ) (k : ℕ) (u v : ℝ → ℝ),
        Measurable u → Measurable v → (∀ x ≥ 0, |u x| + |v x| ≤ M * (1 + x) ^ k) →
        (Φ.PF.five β' hβ').psiFn i u v =
          (Φ.modes.Ψ i β₀ h₀ β' (toX2 (refA ν β₀) u v)).re ∧
        psiDotFn Φ.PF β' i u v =
          β' * (deriv (Φ.modes.Ψ i β₀ h₀) β' (toX2 (refA ν β₀) u v)).re := by
    intro β₀ h₀ hβ₀ i
    have hbs : Φ.modes.βs < β₀ := hB_s.trans_lt hβ₀
    have ha₀ := (Φ.PF.coupled β₀ h₀).ha
    have hΨ_diff : ∀ᶠ β' in 𝓝 β₀, HasDerivAt (Φ.modes.Ψ i β₀ h₀) (deriv (Φ.modes.Ψ i β₀ h₀) β') β' := by
      filter_upwards [(Φ.modes.Ψ_C1 i β₀ h₀ hbs).eventually (by simp)] with β' hβ'
      exact (hβ'.differentiableAt one_ne_zero).hasDerivAt
    filter_upwards [Φ.modes.Ψ_rep i β₀ h₀ hbs,
      eventually_eventually_nhds.mpr (Φ.modes.Ψ_rep i β₀ h₀ hbs),
      eventually_eventually_nhds.mpr (Ioi_mem_nhds hbs),
      hΨ_diff] with β' qΨ hqΨ_ev hq2_ev hdΨ hβ' M k u v hmu hmv henv
    have hm0u := memLp_of_poly_meas ha₀ k hmu fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (henv x hx)
    have hm0v := memLp_of_poly_meas ha₀ k hmv fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (henv x hx)
    have ha' := (Φ.PF.coupled β' hβ').ha
    have hm'u := memLp_of_poly_meas ha' k hmu fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (henv x hx)
    have hm'v := memLp_of_poly_meas ha' k hmv fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (henv x hx)
    have hrep := qΨ hβ' _ _ (sameFn_toX2 hm0u hm0v hm'u hm'v)
    rw [Φ.modes_g i β', Complex.ofReal_one, inv_one, one_mul] at hrep
    refine ⟨by rw [psiFn_eq_re, ← hrep], ?_⟩
    -- Differentiate the eventually equal function at `β'`
    have hev : (fun t => if h : βmin ≤ t then (Φ.PF.five t h).psiFn i u v else 0) =ᶠ[𝓝 β']
        fun t => (Φ.modes.Ψ i β₀ h₀ t (toX2 (refA ν β₀) u v)).re := by
      filter_upwards [hqΨ_ev, hq2_ev] with t qt q2
      have ht : βmin ≤ t := Φ.modes.hβs.trans q2.le
      have hat := (Φ.PF.coupled t ht).ha
      have htu := memLp_of_poly_meas hat k hmu fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (henv x hx)
      have htv := memLp_of_poly_meas hat k hmv fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (henv x hx)
      have hr := qt ht _ _ (sameFn_toX2 hm0u hm0v htu htv)
      rw [Φ.modes_g i t, Complex.ofReal_one, inv_one, one_mul] at hr
      rw [dite_eq_left ht, psiFn_eq_re, ← hr]
    have hd1 : HasDerivAt (fun t => (Φ.modes.Ψ i β₀ h₀ t (toX2 (refA ν β₀) u v)).re)
        ((deriv (Φ.modes.Ψ i β₀ h₀) β' (toX2 (refA ν β₀) u v)).re) β' :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β'
        ((hasDerivAt_clm_apply hdΨ (hasDerivAt_const β' (toX2 (refA ν β₀) u v))).congr_deriv (by simp))
    unfold psiDotFn refDot
    rw [(hd1.congr_of_eventuallyEq hev).deriv]
  refine ⟨B, hB_s, ?_, ?_, ?_⟩
  · -- (1) Continuity on `Icc s₀ S`
    intro s₀ S β _ hβ_cont hβ_gt u v hmeas hpt ⟨M, k, henv⟩ i
    have hcont_at : ∀ t₀ ∈ Icc s₀ S,
        ContinuousWithinAt (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (u t) (v t) else 0)
          (Icc s₀ S) t₀ ∧
        ContinuousWithinAt (fun t => psiDotFn Φ.PF (β t) i (u t) (v t)) (Icc s₀ S) t₀ := by
      intro t₀ ht₀
      have hB0 : B < β t₀ := hβ_gt t₀ ht₀
      have hbs : Φ.modes.βs < β t₀ := hB_s.trans_lt hB0
      have h₀ : βmin ≤ β t₀ := Φ.modes.hβs.trans hbs.le
      have ha₀ := (Φ.PF.coupled (β t₀) h₀).ha
      have hX2_lim : Tendsto (fun t => toX2 (refA ν (β t₀)) (u t) (v t)) (𝓝[Icc s₀ S] t₀)
          (𝓝 (toX2 (refA ν (β t₀)) (u t₀) (v t₀))) :=
        toX2_tendsto_of_poly ha₀ k (eventually_of_mem self_mem_nhdsWithin hmeas) (hmeas t₀ ht₀)
          (fun x hx => ⟨(hpt x hx).1 t₀ ht₀, (hpt x hx).2 t₀ ht₀⟩)
          (eventually_of_mem self_mem_nhdsWithin henv) (henv t₀ ht₀)
      have hβ_lim : Tendsto β (𝓝[Icc s₀ S] t₀) (𝓝 (β t₀)) := hβ_cont t₀ ht₀
      have hΨ_lim : Tendsto (fun t => Φ.modes.Ψ i (β t₀) h₀ (β t)) (𝓝[Icc s₀ S] t₀)
          (𝓝 (Φ.modes.Ψ i (β t₀) h₀ (β t₀))) :=
        (Φ.modes.Ψ_C1 i (β t₀) h₀ hbs).continuousAt.tendsto.comp hβ_lim
      have hdΨ_lim : Tendsto (fun t => deriv (Φ.modes.Ψ i (β t₀) h₀) (β t)) (𝓝[Icc s₀ S] t₀)
          (𝓝 (deriv (Φ.modes.Ψ i (β t₀) h₀) (β t₀))) :=
        (eventually_of_contDiffAt_one (Φ.modes.Ψ_C1 i (β t₀) h₀ hbs)).self_of_nhds.2.tendsto.comp hβ_lim
      have h1 : Tendsto (fun t => (Φ.modes.Ψ i (β t₀) h₀ (β t) (toX2 (refA ν (β t₀)) (u t) (v t))).re)
          (𝓝[Icc s₀ S] t₀) (𝓝 ((Φ.modes.Ψ i (β t₀) h₀ (β t₀) (toX2 (refA ν (β t₀)) (u t₀) (v t₀))).re)) :=
        (Complex.continuous_re.tendsto _).comp
          (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H2Space (refA ν (β t₀))) (F := ℂ)).continuous.tendsto _).comp
            (hΨ_lim.prodMk_nhds hX2_lim))
      have h2 : Tendsto (fun t => β t * (deriv (Φ.modes.Ψ i (β t₀) h₀) (β t) (toX2 (refA ν (β t₀)) (u t) (v t))).re)
          (𝓝[Icc s₀ S] t₀)
          (𝓝 (β t₀ * (deriv (Φ.modes.Ψ i (β t₀) h₀) (β t₀) (toX2 (refA ν (β t₀)) (u t₀) (v t₀))).re)) :=
        hβ_lim.mul ((Complex.continuous_re.tendsto _).comp
          (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H2Space (refA ν (β t₀))) (F := ℂ)).continuous.tendsto _).comp
            (hdΨ_lim.prodMk_nhds hX2_lim)))
      have hloc_ev := hβ_lim.eventually (hlocal_eval (β t₀) h₀ hB0 i)
      have hloc_self := (hlocal_eval (β t₀) h₀ hB0 i).self_of_nhds h₀ M k (u t₀) (v t₀)
        (hmeas t₀ ht₀).1 (hmeas t₀ ht₀).2 (henv t₀ ht₀)
      constructor
      · rw [ContinuousWithinAt, dite_eq_left h₀, hloc_self.1]
        refine h1.congr' ?_
        filter_upwards [hloc_ev, self_mem_nhdsWithin] with t qt ht
        have htβ : βmin ≤ β t := Φ.modes.hβs.trans (hB_s.trans_lt (hβ_gt t ht)).le
        rw [dite_eq_left htβ, (qt htβ M k (u t) (v t) (hmeas t ht).1 (hmeas t ht).2 (henv t ht)).1]
      · rw [ContinuousWithinAt, hloc_self.2]
        refine h2.congr' ?_
        filter_upwards [hloc_ev, self_mem_nhdsWithin] with t qt ht
        have htβ : βmin ≤ β t := Φ.modes.hβs.trans (hB_s.trans_lt (hβ_gt t ht)).le
        rw [(qt htβ M k (u t) (v t) (hmeas t ht).1 (hmeas t ht).2 (henv t ht)).2]
    exact ⟨fun t ht => (hcont_at t ht).1, fun t ht => (hcont_at t ht).2⟩
  · -- (2) Product rule at interior `s ∈ Ioo s₀ S`
    intro s₀ S s e δ β u v du dv _ hβ_cont hβ_gt hs hδ hsub hdβ hmeas hmd_u hmd_v hder ⟨M, k, henv⟩ hβ i
    have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
    have hB0 : B < β s := hβ_gt s hs_cc
    have hbs : Φ.modes.βs < β s := hB_s.trans_lt hB0
    have ha₀ := (Φ.PF.coupled (β s) hβ).ha
    have dX2 : HasDerivAt (fun t => toX2 (refA ν (β s)) (u t) (v t))
        (toX2 (refA ν (β s)) (du s) (dv s)) s :=
      toX2_hasDerivAt_of_poly ha₀ hδ k hmeas ⟨hmd_u, hmd_v⟩ hder henv
    have dΨ : HasDerivAt (fun t => Φ.modes.Ψ i (β s) hβ (β t))
        ((β s * e) • deriv (Φ.modes.Ψ i (β s) hβ) (β s)) s :=
      HasDerivAt.scomp s (Φ.modes.hasDerivAt_Ψ i hβ hbs) hdβ
    have dapp : HasDerivAt (fun t => (Φ.modes.Ψ i (β s) hβ (β t) (toX2 (refA ν (β s)) (u t) (v t))).re)
        (((β s * e) • deriv (Φ.modes.Ψ i (β s) hβ) (β s) (toX2 (refA ν (β s)) (u s) (v s)) +
          Φ.modes.Ψ i (β s) hβ (β s) (toX2 (refA ν (β s)) (du s) (dv s))).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_clm_apply dΨ dX2)
    have hev : (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (u t) (v t) else 0) =ᶠ[𝓝 s]
        fun t => (Φ.modes.Ψ i (β s) hβ (β t) (toX2 (refA ν (β s)) (u t) (v t))).re := by
      have hnb_Icc : Icc (s - δ) (s + δ) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
      filter_upwards [hdβ.continuousAt.eventually (hlocal_eval (β s) hβ hB0 i), hnb_Icc] with t qt ht
      have ht_cc : t ∈ Icc s₀ S := Ioo_subset_Icc_self (hsub ht)
      have htβ : βmin ≤ β t := Φ.modes.hβs.trans (hB_s.trans_lt (hβ_gt t ht_cc)).le
      have henv_t : ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k := fun x hx => by
        have := henv t ht x hx; linarith [abs_nonneg (du t x), abs_nonneg (dv t x)]
      rw [dite_eq_left htβ, (qt htβ M k (u t) (v t) (hmeas t ht).1 (hmeas t ht).2 henv_t).1]
    have hpd_s : psiDotFn Φ.PF (β s) i (u s) (v s) =
        β s * (deriv (Φ.modes.Ψ i (β s) hβ) (β s) (toX2 (refA ν (β s)) (u s) (v s))).re := by
      have hs_loc : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
      exact ((hlocal_eval (β s) hβ hB0 i).self_of_nhds hβ M k (u s) (v s) (hmeas s hs_loc).1
        (hmeas s hs_loc).2 (fun x hx => by
          have := henv s hs_loc x hx; linarith [abs_nonneg (du s x), abs_nonneg (dv s x)])).2
    refine (dapp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Complex.add_re, hpd_s]
    have h1 : ((β s * e) • (deriv (Φ.modes.Ψ i (β s) hβ) (β s) (toX2 (refA ν (β s)) (u s) (v s)))).re =
        e * (β s * (deriv (Φ.modes.Ψ i (β s) hβ) (β s) (toX2 (refA ν (β s)) (u s) (v s))).re) := by
      rw [Complex.real_smul, Complex.re_ofReal_mul]; ring
    have h2 : (Φ.modes.Ψ i (β s) hβ (β s) (toX2 (refA ν (β s)) (du s) (dv s))).re =
        (Φ.PF.five (β s) hβ).psiFn i (du s) (dv s) := by
      show (Φ.modes.psi i hβ (toX2 (refA ν (β s)) (du s) (dv s))).re = _
      rw [psi_eq_self Φ hβ hbs i]; rfl
    rw [h1, h2, add_comm]
  · -- (3) Right-limit preservation on `𝓝[>] s₀`
    intro s₀ S β hlt hβ_cont hβ_gt gu gv hmeas hpt ⟨δ, M, k, hδ, hδS, henv⟩ hβ₀ i
    have hs₀_cc : s₀ ∈ Icc s₀ S := ⟨le_rfl, hlt.le⟩
    have hB0 : B < β s₀ := hβ_gt s₀ hs₀_cc
    have hbs : Φ.modes.βs < β s₀ := hB_s.trans_lt hB0
    have ha₀ := (Φ.PF.coupled (β s₀) hβ₀).ha
    have hI_mem : Icc s₀ (s₀ + δ) ∈ 𝓝[>] s₀ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : s₀ < s₀ + δ))
        fun t ht => ⟨ht.1.le, ht.2.le⟩
    have hI_sub : Icc s₀ (s₀ + δ) ⊆ Icc s₀ S := fun t ht => ⟨ht.1, ht.2.trans hδS⟩
    have hX2_lim : Tendsto (fun t => toX2 (refA ν (β s₀)) (gu t) (gv t)) (𝓝[>] s₀)
        (𝓝 (toX2 (refA ν (β s₀)) (gu s₀) (gv s₀))) :=
      toX2_tendsto_of_poly ha₀ k
        (Filter.mem_of_superset hI_mem fun t ht => hmeas t (hI_sub ht)) (hmeas s₀ hs₀_cc) hpt
        (Filter.mem_of_superset hI_mem henv) (henv s₀ ⟨le_rfl, by linarith⟩)
    have hβ_lim : Tendsto β (𝓝[>] s₀) (𝓝 (β s₀)) :=
      (hβ_cont s₀ hs₀_cc).mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) fun t ht => ⟨ht.1.le, ht.2.le⟩))
    have hΨ_lim : Tendsto (fun t => Φ.modes.Ψ i (β s₀) hβ₀ (β t)) (𝓝[>] s₀)
        (𝓝 (Φ.modes.Ψ i (β s₀) hβ₀ (β s₀))) :=
      (Φ.modes.Ψ_C1 i (β s₀) hβ₀ hbs).continuousAt.tendsto.comp hβ_lim
    have hdΨ_lim : Tendsto (fun t => deriv (Φ.modes.Ψ i (β s₀) hβ₀) (β t)) (𝓝[>] s₀)
        (𝓝 (deriv (Φ.modes.Ψ i (β s₀) hβ₀) (β s₀))) :=
      (eventually_of_contDiffAt_one (Φ.modes.Ψ_C1 i (β s₀) hβ₀ hbs)).self_of_nhds.2.tendsto.comp hβ_lim
    have hloc_ev := hβ_lim.eventually (hlocal_eval (β s₀) hβ₀ hB0 i)
    have hloc_self := (hlocal_eval (β s₀) hβ₀ hB0 i).self_of_nhds hβ₀ M k (gu s₀) (gv s₀)
      (hmeas s₀ hs₀_cc).1 (hmeas s₀ hs₀_cc).2 (henv s₀ ⟨le_rfl, by linarith⟩)
    have hlim_psi : Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (gu t) (gv t) else 0)
        (𝓝[>] s₀) (𝓝 ((Φ.PF.five (β s₀) hβ₀).psiFn i (gu s₀) (gv s₀))) := by
      rw [hloc_self.1]
      refine ((Complex.continuous_re.tendsto _).comp
        ((isBoundedBilinearMap_apply (𝕜 := ℂ).continuous.tendsto _).comp (hΨ_lim.prodMk_nhds hX2_lim))).congr' ?_
      filter_upwards [hloc_ev, hI_mem] with t qt ht
      have htβ : βmin ≤ β t := Φ.modes.hβs.trans (hB_s.trans_lt (hβ_gt t (hI_sub ht))).le
      rw [dite_eq_left htβ, (qt htβ M k (gu t) (gv t) (hmeas t (hI_sub ht)).1 (hmeas t (hI_sub ht)).2 (henv t ht)).1]
      rfl
    have hlim_psiDot : Tendsto (fun t => psiDotFn Φ.PF (β t) i (gu t) (gv t))
        (𝓝[>] s₀) (𝓝 (psiDotFn Φ.PF (β s₀) i (gu s₀) (gv s₀))) := by
      rw [hloc_self.2]
      refine (hβ_lim.mul ((Complex.continuous_re.tendsto _).comp
        ((isBoundedBilinearMap_apply (𝕜 := ℂ).continuous.tendsto _).comp (hdΨ_lim.prodMk_nhds hX2_lim)))).congr' ?_
      filter_upwards [hloc_ev, hI_mem] with t qt ht
      have htβ : βmin ≤ β t := Φ.modes.hβs.trans (hB_s.trans_lt (hβ_gt t (hI_sub ht))).le
      rw [(qt htβ M k (gu t) (gv t) (hmeas t (hI_sub ht)).1 (hmeas t (hI_sub ht)).2 (henv t ht)).2]
      rfl
    refine ⟨hlim_psi, hlim_psiDot, ?_⟩
    -- Right limit of `modeLdotSjR` via `modeLdotSjR = psiDotFn + modeGamma * psiFn`!
    have hβ3 : β₃ < β s₀ := lt_of_le_of_lt ((le_max_left β₃ _).trans (le_max_right _ _)) hB0
    have hlim_gam : Tendsto (fun t => modeGamma Φ.PF (β t) i) (𝓝[>] s₀) (𝓝 (modeGamma Φ.PF (β s₀) i)) :=
      ((hcontM i).2.1.continuousAt (Ioi_mem_nhds hβ3)).tendsto.comp hβ_lim
    have hLdot_eq : ∀ t ∈ Icc s₀ (s₀ + δ), ∀ ht : βmin ≤ β t,
        modeLdotSjR Φ.PF (β t) ht i (gu t) (gv t) =
          psiDotFn Φ.PF (β t) i (gu t) (gv t) + modeGamma Φ.PF (β t) i * (Φ.PF.five (β t) ht).psiFn i (gu t) (gv t) := by
      intro t ht htβ
      have hBt : B < β t := hβ_gt t (hI_sub ht)
      have hb1t : β₁ < β t := lt_of_le_of_lt ((le_max_left β₁ β₂).trans (le_max_left _ _)) hBt
      have hb2t : β₂ < β t := lt_of_le_of_lt ((le_max_right β₁ β₂).trans (le_max_left _ _)) hBt
      have hb4t : β₄ < β t := lt_of_le_of_lt ((le_max_left β₄ βs).trans ((le_max_right β₃ _).trans (le_max_right _ _))) hBt
      have hbst : Φ.modes.βs < β t := hB_s.trans_lt hBt
      have hat := (Φ.PF.coupled (β t) htβ).ha
      have hlt_t := memLp_lt_of_poly hat k (hmeas t (hI_sub ht)).1 (hmeas t (hI_sub ht)).2 (henv t ht)
      rw [(hLdot (β t) htβ hb2t i (gu t) (gv t)).2, Complex.add_re,
        ← (hpd (β t) htβ hb1t i (gu t) (gv t) hlt_t).2]
      have hpsi_re : Φ.modes.psi i htβ (toX2 (refA ν (β t)) (gu t) (gv t)) =
          (((Φ.PF.five (β t) htβ).psiFn i (gu t) (gv t) : ℝ) : ℂ) := by
        rw [psi_eq_self Φ htβ hbst i]; exact psi_toX2_eq_ofReal Φ htβ i (gu t) (gv t)
      rw [hpsi_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        ← (hphiD (β t) htβ hb4t i).2.2.2.2.1]
    rw [hLdot_eq s₀ ⟨le_rfl, by linarith⟩ hβ₀]
    refine (hlim_psiDot.add (hlim_gam.mul hlim_psi)).congr' ?_
    filter_upwards [hI_mem] with t ht
    have htβ : βmin ≤ β t := Φ.modes.hβs.trans (hB_s.trans_lt (hβ_gt t (hI_sub ht))).le
    rw [dite_eq_left htβ, dite_eq_left htβ, hLdot_eq t ht htβ]

/-! ### 6. Sup-Norm `X`-Gauge Identity (Fermat's Theorem) & Hilbert Identity with `+ refDot nSq β` -/

set_option maxHeartbeats 1600000 in
/-- **Sup-Norm `X`-Gauge Connection Identity & Exact Hilbert Identity** for `i ∈ {.weak, .fast}`
(where `Φ.PF` normalizes `‖(S.phi i : H2Space a)‖ = max ‖φ_u‖ ‖φ_v‖ = 1` with `G.g = 1`):
1. Componentwise derivatives of `f₁(β) = ‖φ_u(β)‖²_{X_β}` and `f₂(β) = ‖φ_v(β)‖²_{X_β}` exist and equal
   `2 Re⟨φ_u, ∂_β φ_u⟩ - (a'/2) ‖x φ_u‖²` and `2 Re⟨φ_v, ∂_β φ_v⟩ - (a'/2) ‖x φ_v‖²`.
2. **Sup-norm identity (zero extra term, via Fermat's theorem at local max)**:
   either `‖φ_u‖ = 1` and `2 (Re⟨φ_u, (S_i 𝓛̇ φ)_u⟩ + γ_i) = (ȧ/2) ‖x φ_u‖²`,
   or `‖φ_v‖ = 1` and `2 (Re⟨φ_v, (S_i 𝓛̇ φ)_v⟩ + γ_i) = (ȧ/2) ‖x φ_v‖²`.
3. **Exact Hilbert identity**:
   `2 (Re⟨φ_u, (S_i 𝓛̇ φ)_u⟩ + Re⟨φ_v, (S_i 𝓛̇ φ)_v⟩ + γ_i nSq) = (ȧ/2) ‖x φ‖²_{X²} + refDot nSq β`. -/
theorem supNorm_and_hilbert_gauge_identity :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧ ∀ β (hβ : βmin ≤ β), β₁ < β →
      ∀ i : ModeIdx, (i = .weak ∨ i = .fast) →
        let a := refA ν β
        let S := Φ.PF.five β hβ
        let LdotPhi : H2Space a :=
          toX2 a (linOpDotPtU ν β (S.phiU i) (S.phiV i)) (linOpDotPtV ν β (S.phiU i) (S.phiV i))
        let nSqFn : ℝ → ℝ := fun β' =>
          if h : βmin ≤ β' then
            ‖((Φ.PF.five β' h).phi i : H2Space (refA ν β')).1‖ ^ 2 +
            ‖((Φ.PF.five β' h).phi i : H2Space (refA ν β')).2‖ ^ 2
          else 0
        -- (1) Sup-norm `X`-gauge identity (Fermat's theorem, ZERO extra term!)
        ((‖(S.phi i : H2Space a).1‖ = 1 ∧
          2 * ((inner ℂ (S.phi i : H2Space a).1 (S.reducedRes i LdotPhi).1).re +
            modeGamma Φ.PF β i) =
            (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiU i x) ^ 2) ∨
         (‖(S.phi i : H2Space a).2‖ = 1 ∧
          2 * ((inner ℂ (S.phi i : H2Space a).2 (S.reducedRes i LdotPhi).2).re +
            modeGamma Φ.PF β i) =
            (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiV i x) ^ 2)) ∧
        -- (2) Exact Hilbert identity with `+ refDot nSqFn β`
        (DifferentiableAt ℝ nSqFn β ∧
         2 * ((inner ℂ (S.phi i : H2Space a).1 (S.reducedRes i LdotPhi).1 +
               inner ℂ (S.phi i : H2Space a).2 (S.reducedRes i LdotPhi).2).re +
              modeGamma Φ.PF β i * nSqFn β) =
           (refDot (refA ν) β / 2) *
             x2Norm a (fun x => x * S.phiU i x) (fun x => x * S.phiV i x) ^ 2 +
           refDot nSqFn β) := by
  have hνI' := hνI Φ
  obtain ⟨Cb, nb, β₁, hCb, h1⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₂, h2⟩ := Φ.isNamed.columns_transfer
  obtain ⟨β₃, ⟨hA, -, -⟩, h3⟩ := scale_locally_bounded hνI'
  obtain ⟨β₄, h4⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₅, hβ₅, h5⟩ := SmoothModes.deriv_formulas Φ.isNamed Φ.modes
  obtain ⟨β₆, h6⟩ := opDot_eq_toX2_linOpDotPt Φ
  obtain ⟨β₇, hβ₇, h7⟩ := phiDot_spec Φ
  let B := max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) β₇)
  have hB_s : Φ.modes.βs ≤ B := hβ₅.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨B, hB_s, fun β₀ h₀ hβ₀ i hi => ?_⟩
  have hb : Φ.modes.βs < β₀ := hB_s.trans_lt hβ₀
  have b1 : β₁ < β₀ := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hβ₀
  have b2 : β₂ < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hβ₀
  have b3 : β₃ < β₀ := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hβ₀
  have b4 : β₄ < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hβ₀
  have b5 : β₅ < β₀ := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hβ₀
  have b6 : β₆ < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hβ₀
  have b7 : β₇ < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβ₀
  let a₀ := refA ν β₀
  have ha₀ := (Φ.PF.coupled β₀ h₀).ha
  have da : HasDerivAt (refA ν) (deriv (refA ν) β₀) β₀ :=
    ((hA.contDiffAt (Ici_mem_nhds b3)).differentiableAt one_ne_zero).hasDerivAt
  -- Component functions `fu β x = phiU i x`, `fv β x = phiV i x`
  let fu : ℝ → ℝ → ℝ := fun β x => if hβ : βmin ≤ β then (Φ.PF.five β hβ).phiU i x else 0
  let fv : ℝ → ℝ → ℝ := fun β x => if hβ : βmin ≤ β then (Φ.PF.five β hβ).phiV i x else 0
  let f₁ : ℝ → ℝ := fun β => if hβ : βmin ≤ β then ‖((Φ.PF.five β hβ).phi i : H2Space (refA ν β)).1‖ ^ 2 else 0
  let f₂ : ℝ → ℝ := fun β => if hβ : βmin ≤ β then ‖((Φ.PF.five β hβ).phi i : H2Space (refA ν β)).2‖ ^ 2 else 0
  have hnear : ∀ᶠ β in 𝓝 β₀, βmin ≤ β ∧ β₁ < β ∧ β₂ < β ∧ β₄ < β := by
    filter_upwards [lt_mem_nhds hb, lt_mem_nhds b1, lt_mem_nhds b2, lt_mem_nhds b4] with β q0 q1 q2 q4
    exact ⟨Φ.modes.hβs.trans q0.le, q1, q2, q4⟩
  obtain ⟨A', hA'0, hA'⟩ := h3 β₀ b3 Cb nb 1
  have henv : ∀ᶠ β in 𝓝 β₀, (ContinuousOn (fu β) (Ici 0) ∧ ∀ x, 0 < x → |fu β x| ≤ A' * (1 + x) ^ 1) ∧
      (ContinuousOn (fv β) (Ici 0) ∧ ∀ x, 0 < x → |fv β x| ≤ A' * (1 + x) ^ 1) := by
    filter_upwards [hnear, hA'] with β ⟨q0, q1, _, q4⟩ r2
    obtain ⟨c1, c2⟩ := h4 β q0 q4.le i
    have hbd : ∀ x, 0 < x → |(Φ.PF.five β q0).phiU i x| ≤ A' * (1 + x) ∧
        |(Φ.PF.five β q0).phiV i x| ≤ A' * (1 + x) := fun x hx => by
      have hbd0 := (h1 β q0 q1.le i x hx.le).1
      rw [pow_one] at r2
      have hmul : Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) ≤ A' * (1 + x) :=
        mul_le_mul_of_nonneg_right r2 (by linarith)
      exact ⟨by linarith [abs_nonneg ((Φ.PF.five β q0).phiV i x)],
        by linarith [abs_nonneg ((Φ.PF.five β q0).phiU i x)]⟩
    refine ⟨⟨c1.cont0.congr fun x _ => by dsimp only [fu]; rw [dite_eq_left q0], fun x hx => ?_⟩,
      ⟨c2.cont0.congr fun x _ => by dsimp only [fv]; rw [dite_eq_left q0], fun x hx => ?_⟩⟩
    · dsimp only [fu]; rw [dite_eq_left q0, pow_one]; exact (hbd x hx).1
    · dsimp only [fv]; rw [dite_eq_left q0, pow_one]; exact (hbd x hx).2
  -- Curve `W β = dom0Incl ha₀ (G.Φ i β₀ h₀ β)` in fixed space `H2Space a₀`
  let W : ℝ → H2Space a₀ := fun β => dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β)
  have hWe : ∀ᶠ β in 𝓝 β₀, W β = toX2 a₀ (fu β) (fv β) := by
    filter_upwards [Φ.modes.Φ_rep i β₀ h₀ hb, hnear] with β q ⟨q0, _, _, _⟩
    dsimp only [W]
    rw [q q0, Φ.modes_g i β, Complex.ofReal_one, one_smul]
    unfold colIn
    have hu_eq : (Φ.PF.five β q0).phiU i = fu β := funext fun x => by dsimp only [fu]; rw [dite_eq_left q0]
    have hv_eq : (Φ.PF.five β q0).phiV i = fv β := funext fun x => by dsimp only [fv]; rw [dite_eq_left q0]
    rw [hu_eq, hv_eq]
  have dW : HasDerivAt W (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)) β₀ :=
    hasDerivAt_clm_const (T := dom0Incl ha₀) (Φ.modes.hasDerivAt_Φ i h₀ hb)
  have dW1 : HasDerivAt (fun β => (W β).1) (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1 β₀ :=
    hasDerivAt_clm_const (T := ContinuousLinearMap.fst ℂ (HSpace a₀) (HSpace a₀)) dW
  have dW2 : HasDerivAt (fun β => (W β).2) (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2 β₀ :=
    hasDerivAt_clm_const (T := ContinuousLinearMap.snd ℂ (HSpace a₀) (HSpace a₀)) dW
  have nsq : ∀ {w : ℝ → HSpace a₀} {w' : HSpace a₀}, HasDerivAt w w' β₀ →
      HasDerivAt (fun β => ‖w β‖ ^ 2) (2 * (inner ℂ (w β₀) w').re) β₀ := by
    intro w w' hw
    have h6 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ (HasDerivAt.inner ℂ hw hw)
    have e1 : (fun β => ‖w β‖ ^ 2) = fun β => Complex.reCLM (inner ℂ (w β) (w β)) := by
      funext β; show ‖w β‖ ^ 2 = (inner ℂ (w β) (w β)).re; rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    rw [e1]
    refine h6.congr_deriv ?_
    show (inner ℂ (w β₀) w' + inner ℂ w' (w β₀)).re = _
    rw [Complex.add_re, ← inner_conj_symm w' (w β₀), Complex.conj_re]; ring
  have dN1 := nsq dW1
  have dN2 := nsq dW2
  -- Pointwise continuity of `fu, fv` at `β₀`
  have hcW : ∀ x, 0 < x → ContinuousAt (fun β => fu β x) β₀ ∧ ContinuousAt (fun β => fv β x) β₀ := by
    intro x hx
    have cΦ : ContinuousAt (Φ.modes.Φ i β₀ h₀) β₀ := (Φ.modes.Φ_C1 i β₀ h₀ hb).continuousAt
    have key : ∀ᶠ β in 𝓝 β₀, fu β x = (dom0EvU ha₀ hx.le (Φ.modes.Φ i β₀ h₀ β)).re ∧
        fv β x = (dom0EvV ha₀ hx.le (Φ.modes.Φ i β₀ h₀ β)).re := by
      filter_upwards [Φ.modes.Φ_rep i β₀ h₀ hb, hnear] with β q ⟨q0, _, _, q4⟩
      obtain ⟨c1, c2⟩ := h4 β q0 q4.le i
      obtain ⟨r1, r2⟩ := ouRep_smul_colIn (Φ.PF.five β q0) i ha₀ c1 c2 (1 : ℂ) x hx.le
      have hq : dom0Incl ha₀ (Φ.modes.Φ i β₀ h₀ β) = (1 : ℂ) • colIn (Φ.PF.five β q0) i a₀ := by
        rw [q q0, Φ.modes_g i β, Complex.ofReal_one]
      rw [dom0EvU_apply, dom0EvV_apply, hq, r1, r2, one_mul, one_mul]
      dsimp only [fu, fv]; rw [dite_eq_left q0, dite_eq_left q0]
      exact ⟨(Complex.ofReal_re _).symm, (Complex.ofReal_re _).symm⟩
    exact ⟨(Complex.continuous_re.continuousAt.comp
        ((dom0EvU ha₀ hx.le).continuous.continuousAt.comp cΦ)).congr (key.mono fun _ h => h.1.symm),
      (Complex.continuous_re.continuousAt.comp
        ((dom0EvV ha₀ hx.le).continuous.continuousAt.comp cΦ)).congr (key.mono fun _ h => h.2.symm)⟩
  -- Weight defect derivatives for component 1 and component 2 separately
  have g1 := weight_deriv ha₀ da rfl (henv.mono fun β q => q.1) (fun x hx => (hcW x hx).1)
  have g2 := weight_deriv ha₀ da rfl (henv.mono fun β q => q.2) (fun x hx => (hcW x hx).2)
  -- Express `f₁(β) = ‖(W β).1‖² - weight_defect_u(β)` and `f₂(β) = ‖(W β).2‖² - weight_defect_v(β)` near `β₀`!
  have hf1_ev : f₁ =ᶠ[𝓝 β₀] fun β => ‖(W β).1‖ ^ 2 -
      ∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (refA ν β) x) * fu β x ^ 2 := by
    filter_upwards [hWe, henv, hnear] with β q1 ⟨⟨c1, r1⟩, _⟩ ⟨q0, _, _, _⟩
    have haβ := (Φ.PF.coupled β q0).ha
    obtain ⟨i1, n1⟩ := sq_int ha₀ c1 r1
    obtain ⟨i3, n3⟩ := sq_int haβ c1 r1
    have eW1 : (W β).1 = R10.toLpOU a₀ (fun x => (fu β x : ℂ)) := by rw [q1]; rfl
    have ef1 : f₁ β = ‖R10.toLpOU (refA ν β) (fun x => (fu β x : ℂ))‖ ^ 2 := by
      dsimp only [f₁]
      rw [dite_eq_left q0, phi_eq_toX2 (Φ.PF.five β q0) i]
      have hu_eq : (Φ.PF.five β q0).phiU i = fu β := funext fun x => by dsimp only [fu]; rw [dite_eq_left q0]
      rw [hu_eq]; rfl
    have s1 : (∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (refA ν β) x) * fu β x ^ 2) =
        (∫ x in Ioi (0 : ℝ), ouW a₀ x * fu β x ^ 2) - ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fu β x ^ 2 := by
      rw [← integral_sub i1 i3]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [ef1, eW1, n1, n3, s1]; ring
  have hf2_ev : f₂ =ᶠ[𝓝 β₀] fun β => ‖(W β).2‖ ^ 2 -
      ∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (refA ν β) x) * fv β x ^ 2 := by
    filter_upwards [hWe, henv, hnear] with β q1 ⟨_, ⟨c2, r2⟩⟩ ⟨q0, _, _, _⟩
    have haβ := (Φ.PF.coupled β q0).ha
    obtain ⟨i2, n2⟩ := sq_int ha₀ c2 r2
    obtain ⟨i4, n4⟩ := sq_int haβ c2 r2
    have eW2 : (W β).2 = R10.toLpOU a₀ (fun x => (fv β x : ℂ)) := by rw [q1]; rfl
    have ef2 : f₂ β = ‖R10.toLpOU (refA ν β) (fun x => (fv β x : ℂ))‖ ^ 2 := by
      dsimp only [f₂]
      rw [dite_eq_left q0, phi_eq_toX2 (Φ.PF.five β q0) i]
      have hv_eq : (Φ.PF.five β q0).phiV i = fv β := funext fun x => by dsimp only [fv]; rw [dite_eq_left q0]
      rw [hv_eq]; rfl
    have s2 : (∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (refA ν β) x) * fv β x ^ 2) =
        (∫ x in Ioi (0 : ℝ), ouW a₀ x * fv β x ^ 2) - ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fv β x ^ 2 := by
      rw [← integral_sub i2 i4]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [ef2, eW2, n2, n4, s2]; ring
  have df1 : HasDerivAt f₁
      (2 * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re -
        deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fu β₀ x ^ 2)) β₀ :=
    (dN1.sub g1).congr_of_eventuallyEq hf1_ev
  have df2 : HasDerivAt f₂
      (2 * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re -
        deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fv β₀ x ^ 2)) β₀ :=
    (dN2.sub g2).congr_of_eventuallyEq hf2_ev
  -- Rewrite the `x²` integrals in terms of `xNorm a₀ (x * phiU/V i x)^2`
  have hxNormU : (∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fu β₀ x ^ 2)) =
      xNorm a₀ (fun x => x * (Φ.PF.five β₀ h₀).phiU i x) ^ 2 := by
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * (Φ.PF.five β₀ h₀).phiU i x) ^ 2 * gw a₀ x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a₀ x).le
    unfold xNorm
    rw [Real.sq_sqrt hnn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp only [fu]; rw [dite_eq_left h₀, ouW_eq_gw]; ring
  have hxNormV : (∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fv β₀ x ^ 2)) =
      xNorm a₀ (fun x => x * (Φ.PF.five β₀ h₀).phiV i x) ^ 2 := by
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * (Φ.PF.five β₀ h₀).phiV i x) ^ 2 * gw a₀ x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a₀ x).le
    unfold xNorm
    rw [Real.sq_sqrt hnn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp only [fv]; rw [dite_eq_left h₀, ouW_eq_gw]; ring
  -- Rewrite `β₀ * 2 * Re⟨(W β₀).k, (dom0Incl ha₀ (deriv Φ β₀)).k⟩` via `G.phiDot = S_i 𝓛̇ φ + γ_i φ`
  let S := Φ.PF.five β₀ h₀
  let D := Φ.PF.coupled β₀ h₀
  let LdotPhi : H2Space a₀ :=
    toX2 a₀ (linOpDotPtU ν β₀ (S.phiU i) (S.phiV i)) (linOpDotPtV ν β₀ (S.phiU i) (S.phiV i))
  have hop_eq : opDot D (Φ.modes.phiD i h₀) = LdotPhi := by
    have hreal : ∀ x ≥ 0, (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD i h₀)).1 x).im = 0 ∧
        (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD i h₀)).2 x).im = 0 := fun x hx => by
      have he : dom0Incl D.ha (Φ.modes.phiD i h₀) = (S.phi i : H2Space a₀) := phi_eq_self Φ h₀ hb i
      rw [he]; exact S.hphi_real i x hx
    have hraw := (h6 β₀ h₀ b6.le (Φ.modes.phiD i h₀) hreal).2.2
    have eU : (fun x => (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD i h₀)).1 |x|).re) = S.phiU i := by
      funext x; have he : dom0Incl D.ha (Φ.modes.phiD i h₀) = (S.phi i : H2Space a₀) := phi_eq_self Φ h₀ hb i
      rw [he]; rfl
    have eV : (fun x => (ouRep D.ha (dom0Incl D.ha (Φ.modes.phiD i h₀)).2 |x|).re) = S.phiV i := by
      funext x; have he : dom0Incl D.ha (Φ.modes.phiD i h₀) = (S.phi i : H2Space a₀) := phi_eq_self Φ h₀ hb i
      rw [he]; rfl
    rw [eU, eV] at hraw
    exact hraw
  have hphiDot_split : dom0Incl ha₀ (Φ.modes.phiDot i h₀) =
      S.reducedRes i LdotPhi + ((modeGamma Φ.PF β₀ i : ℝ) : ℂ) • (S.phi i : H2Space a₀) := by
    have hsplit := (h5 β₀ h₀ b5 i).2
    have hgamC : Φ.modes.gam i h₀ = ((modeGamma Φ.PF β₀ i : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [(h7 β₀ h₀ b7 i).2.2.2.2.1]
      · simp [(h7 β₀ h₀ b7 i).2.2.2.2.2]
    rw [hsplit, hop_eq, hgamC, phi_eq_self Φ h₀ hb i]
    rfl
  have hW0 : W β₀ = (S.phi i : H2Space a₀) := phi_eq_self Φ h₀ hb i
  have hcomp1 : β₀ * (2 * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re) =
      2 * ((inner ℂ (S.phi i : H2Space a₀).1 (S.reducedRes i LdotPhi).1).re +
        modeGamma Φ.PF β₀ i * ‖(S.phi i : H2Space a₀).1‖ ^ 2) := by
    have h1 : β₀ * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re =
        (inner ℂ (W β₀).1 (dom0Incl ha₀ (Φ.modes.phiDot i h₀)).1).re := by
      unfold SmoothModes.phiDot
      rw [map_smul, Prod.smul_fst, inner_smul_right, Complex.re_ofReal_mul]
    rw [show β₀ * (2 * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re) =
        2 * (β₀ * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re) by ring,
      h1, hW0, hphiDot_split, Prod.fst_add, Prod.smul_fst, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hcomp2 : β₀ * (2 * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re) =
      2 * ((inner ℂ (S.phi i : H2Space a₀).2 (S.reducedRes i LdotPhi).2).re +
        modeGamma Φ.PF β₀ i * ‖(S.phi i : H2Space a₀).2‖ ^ 2) := by
    have h1 : β₀ * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re =
        (inner ℂ (W β₀).2 (dom0Incl ha₀ (Φ.modes.phiDot i h₀)).2).re := by
      unfold SmoothModes.phiDot
      rw [map_smul, Prod.smul_snd, inner_smul_right, Complex.re_ofReal_mul]
    rw [show β₀ * (2 * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re) =
        2 * (β₀ * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re) by ring,
      h1, hW0, hphiDot_split, Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  -- Sup-norm constraint: `f₁ β ≤ 1`, `f₂ β ≤ 1`, and `max (f₁ β) (f₂ β) = 1` for all `β ≥ βmin`
  have hnorm_one : ∀ β (hβ : βmin ≤ β), ‖((Φ.PF.five β hβ).phi i : H2Space (refA ν β))‖ = 1 := by
    intro β hβ
    rcases hi with rfl | rfl
    · exact (Φ.PF.five β hβ).hnorm_weak
    · exact (Φ.PF.five β hβ).hnorm_fast
  have hf1_le : ∀ᶠ β in 𝓝 β₀, f₁ β ≤ 1 := by
    filter_upwards [hnear] with β ⟨q0, _, _, _⟩
    dsimp only [f₁]; rw [dite_eq_left q0]
    have hle : ‖((Φ.PF.five β q0).phi i : H2Space (refA ν β)).1‖ ≤ 1 := by
      rw [← hnorm_one β q0]; exact norm_fst_le _
    nlinarith [norm_nonneg ((Φ.PF.five β q0).phi i : H2Space (refA ν β)).1]
  have hf2_le : ∀ᶠ β in 𝓝 β₀, f₂ β ≤ 1 := by
    filter_upwards [hnear] with β ⟨q0, _, _, _⟩
    dsimp only [f₂]; rw [dite_eq_left q0]
    have hle : ‖((Φ.PF.five β q0).phi i : H2Space (refA ν β)).2‖ ≤ 1 := by
      rw [← hnorm_one β q0]; exact norm_snd_le _
    nlinarith [norm_nonneg ((Φ.PF.five β q0).phi i : H2Space (refA ν β)).2]
  have hmax0 : ‖(S.phi i : H2Space a₀).1‖ = 1 ∨ ‖(S.phi i : H2Space a₀).2‖ = 1 := by
    have h1 := hnorm_one β₀ h₀
    rw [Prod.norm_def] at h1
    rcases max_choice ‖(S.phi i : H2Space a₀).1‖ ‖(S.phi i : H2Space a₀).2‖ with hm | hm
    · left; linarith
    · right; linarith
  constructor
  · -- Part (1): Fermat's theorem on whichever component achieves `‖·‖ = 1`!
    rcases hmax0 with h1 | h2
    · left
      refine ⟨h1, ?_⟩
      have hmax : IsLocalMax f₁ β₀ := by
        show ∀ᶠ β in 𝓝 β₀, f₁ β ≤ f₁ β₀
        filter_upwards [hf1_le] with β hle
        have hval : f₁ β₀ = 1 := by dsimp only [f₁]; rw [dite_eq_left h₀, h1, one_pow]
        linarith
      have hzero : 2 * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re -
          deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fu β₀ x ^ 2) = 0 :=
        hmax.hasDerivAt_eq_zero df1
      have hmul := congrArg (β₀ * ·) hzero
      rw [mul_zero, mul_sub, hcomp1, h1, one_pow, mul_one, hxNormU] at hmul
      unfold refDot
      linarith
    · right
      refine ⟨h2, ?_⟩
      have hmax : IsLocalMax f₂ β₀ := by
        show ∀ᶠ β in 𝓝 β₀, f₂ β ≤ f₂ β₀
        filter_upwards [hf2_le] with β hle
        have hval : f₂ β₀ = 1 := by dsimp only [f₂]; rw [dite_eq_left h₀, h2, one_pow]
        linarith
      have hzero : 2 * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re -
          deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fv β₀ x ^ 2) = 0 :=
        hmax.hasDerivAt_eq_zero df2
      have hmul := congrArg (β₀ * ·) hzero
      rw [mul_zero, mul_sub, hcomp2, h2, one_pow, mul_one, hxNormV] at hmul
      unfold refDot
      linarith
  · -- Part (2): Exact Hilbert identity with `+ refDot nSqFn β₀`
    have hnSq_eq : (fun β => if h : βmin ≤ β then
          ‖((Φ.PF.five β h).phi i : H2Space (refA ν β)).1‖ ^ 2 +
          ‖((Φ.PF.five β h).phi i : H2Space (refA ν β)).2‖ ^ 2
        else 0) = f₁ + f₂ := by
      funext β; dsimp only [Pi.add_apply, f₁, f₂]; split_ifs <;> ring
    have dnSq := df1.add df2
    rw [← hnSq_eq] at dnSq
    refine ⟨dnSq.differentiableAt, ?_⟩
    have hderiv_eq : deriv (fun β => if h : βmin ≤ β then
          ‖((Φ.PF.five β h).phi i : H2Space (refA ν β)).1‖ ^ 2 +
          ‖((Φ.PF.five β h).phi i : H2Space (refA ν β)).2‖ ^ 2
        else 0) β₀ = _ := dnSq.deriv
    have hx2 : x2Norm a₀ (fun x => x * S.phiU i x) (fun x => x * S.phiV i x) ^ 2 =
        xNorm a₀ (fun x => x * S.phiU i x) ^ 2 + xNorm a₀ (fun x => x * S.phiV i x) ^ 2 := by
      obtain ⟨⟨c1, r1⟩, ⟨c2, r2⟩⟩ := henv.self_of_nhds
      have i1 : IntegrableOn (fun x => (x * S.phiU i x) ^ 2 * gw a₀ x) (Ioi 0) := by
        have h := (sq_int ha₀ (g := fun x => x * fu β₀ x) (A := A') (k := 2)
          (continuousOn_id.mul c1) fun x hx => by
            rw [abs_mul, abs_of_pos hx, pow_succ]
            calc x * |fu β₀ x| ≤ (1 + x) * (A' * (1 + x) ^ 1) :=
                  mul_le_mul (by linarith) (r1 x hx) (abs_nonneg _) (by linarith)
              _ = _ := by ring).1
        refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only [fu]; rw [dite_eq_left h₀, ouW_eq_gw]; ring
      have i2 : IntegrableOn (fun x => (x * S.phiV i x) ^ 2 * gw a₀ x) (Ioi 0) := by
        have h := (sq_int ha₀ (g := fun x => x * fv β₀ x) (A := A') (k := 2)
          (continuousOn_id.mul c2) fun x hx => by
            rw [abs_mul, abs_of_pos hx, pow_succ]
            calc x * |fv β₀ x| ≤ (1 + x) * (A' * (1 + x) ^ 1) :=
                  mul_le_mul (by linarith) (r2 x hx) (abs_nonneg _) (by linarith)
              _ = _ := by ring).1
        refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only [fv]; rw [dite_eq_left h₀, ouW_eq_gw]; ring
      have hnn1 : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * S.phiU i x) ^ 2 * gw a₀ x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a₀ x).le
      have hnn2 : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * S.phiV i x) ^ 2 * gw a₀ x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a₀ x).le
      have hnn12 : 0 ≤ ∫ x in Ioi (0 : ℝ), ((x * S.phiU i x) ^ 2 + (x * S.phiV i x) ^ 2) * gw a₀ x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ =>
          mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le
      unfold x2Norm xNorm
      rw [Real.sq_sqrt hnn12, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, ← integral_add i1 i2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    unfold refDot
    dsimp only
    rw [hderiv_eq, dite_eq_left h₀, hx2, Complex.add_re]
    have hmul : β₀ * ((2 * (inner ℂ (W β₀).1 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).1).re -
          deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fu β₀ x ^ 2)) +
        (2 * (inner ℂ (W β₀).2 (dom0Incl ha₀ (deriv (Φ.modes.Φ i β₀ h₀) β₀)).2).re -
          deriv (refA ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * fv β₀ x ^ 2))) =
        (2 * ((inner ℂ (S.phi i : H2Space a₀).1 (S.reducedRes i LdotPhi).1).re +
            modeGamma Φ.PF β₀ i * ‖(S.phi i : H2Space a₀).1‖ ^ 2) -
          β₀ * deriv (refA ν) β₀ / 2 * xNorm a₀ (fun x => x * S.phiU i x) ^ 2) +
        (2 * ((inner ℂ (S.phi i : H2Space a₀).2 (S.reducedRes i LdotPhi).2).re +
            modeGamma Φ.PF β₀ i * ‖(S.phi i : H2Space a₀).2‖ ^ 2) -
          β₀ * deriv (refA ν) β₀ / 2 * xNorm a₀ (fun x => x * S.phiV i x) ^ 2) := by
      rw [mul_add, mul_sub, mul_sub, hcomp1, hcomp2, hxNormU, hxNormV]; ring
    linarith

end Dict

end ThermoBlowup.Dyn.Final.M
