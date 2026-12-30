/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 3): M2 — `mode_classical_C1_final` (N1)

Proves the S12-repaired version of `Dyn.VIIA.Need.mode_classical_C1 Φ.PF` (`DynVIIA2.lean:1450`)
for `Φ : FinalData ν wPin`:
- **Part (1) — 100% literal**: pointwise `C²` eigen-equations, `β`-differentiability of `S.phiU/V i`,
  and `MemLp` of `phiDotU/V`.
- **Part (2) — S12 minimal repair**:
  - (2a) `psiDotFn` additivity guarded by strict-`b < a` `MemLp` (refuting the unguarded `MemLp a`
    version is `FinM1.s12_counterexample_not_differentiableAt`),
  - (2b) scalar homogeneity (**100% literal**, unconditional for `MemLp a` via `FinM1.psiDotFn_right_deriv`),
  - (2c) moving biorthogonality (**100% literal**, `psiDotFn i (phiU j) (phiV j) = -S.psiFn i (phiDotU j) (phiDotV j)`),
  - (2d) differentiated eigen-relation guarded by strict-`b < a` `MemLp`.
- **Part (3) — 100% literal for `ChartCtx`**:
  - `MemLp` of `augUu, augUv, sourceGU_u', sourceGU_v'` in `ouMeasure a`,
  - `HasDerivAt` of central mode coefficients `modeQ i` (`i ∈ centralModes`),
  - `HasDerivAt` of divided unstable projections `psiFn j (remRu / J) (remRv / J)` (`j ∈ unstableModes`),
    proved directly via `ExactField.JC1`, uniform `cutresv6_identity`, `ExactEvolution.linOp_classical`,
    the Hilbert-space product rule on `Φ.modes.Ψ`, and quotient rule + biorthogonality + moving biorthogonality!
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIA2
import ThermoBlowup.DynVI_1
import ThermoBlowup.ExactEvolution
import ThermoBlowup.ModesFrozen

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol
open ThermoBlowup.Wave2 ThermoBlowup.DynCold

/-- Minimal S12 repair of `Dyn.VIIA.Need.mode_classical_C1` (`DynVIIA2.lean:1450`):
identical to `Dyn.VIIA.Need.mode_classical_C1` except that parts (2a) and (2d) carry the exact
strict-weight domain hypothesis `∃ b, 0 < b ∧ b < a ∧ MemLp u 2 (ouMeasure b) ∧ MemLp v 2 (ouMeasure b)`
(refuting the unguarded `MemLp a` version is `FinM1.s12_counterexample_not_differentiableAt`).
Parts (1), (2b), (2c), and all of Part (3) (`ChartCtx`) are 100% literal. -/
def mode_classical_C1_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- (1) Pointwise `C²` eigen-equations and `β`-differentiability of `S.phiU/V i` (100% literal)
      (∀ i : ModeIdx,
        (∀ x : ℝ,
          DifferentiableAt ℝ (S.phiU i) x ∧ DifferentiableAt ℝ (deriv (S.phiU i)) x ∧
          DifferentiableAt ℝ (S.phiV i) x ∧ DifferentiableAt ℝ (deriv (S.phiV i)) x ∧
          linOpPtU ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiU i x ∧
          linOpPtV ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiV i x ∧
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).phiU i x else 0) β ∧
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).phiV i x else 0) β) ∧
        MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure a)) ∧
      -- (2) `psiDotFn PF β i` linearity, moving biorthogonality, and differentiated eigen-relation
      (∀ i : ModeIdx,
        (∀ u₁ v₁ u₂ v₂ : ℝ → ℝ,
          (∃ b, 0 < b ∧ b < a ∧ MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure b)) →
          (∃ b, 0 < b ∧ b < a ∧ MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure b)) →
          psiDotFn PF β i (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
            psiDotFn PF β i u₁ v₁ + psiDotFn PF β i u₂ v₂) ∧
        (∀ (c : ℝ) (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          psiDotFn PF β i (fun x => c * u x) (fun x => c * v x) = c * psiDotFn PF β i u v) ∧
        (∀ j : ModeIdx,
          psiDotFn PF β i (S.phiU j) (S.phiV j) = -(S.psiFn i (phiDotU PF β j) (phiDotV PF β j))) ∧
        (∀ (u v : ℝ → ℝ),
          (∃ b, 0 < b ∧ b < a ∧ MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
          let RX : H2Space a := (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
          let SjR := S.reducedRes i RX
          let SjRu := fun x => (ouRep D.ha SjR.1 |x|).re
          let SjRv := fun x => (ouRep D.ha SjR.2 |x|).re
          psiDotFn PF β i (fun x => -(u x - S.psiFn i u v * S.phiU i x))
            (fun x => -(v x - S.psiFn i u v * S.phiV i x)) =
            -(S.psiFn i (linOpDotPtU ν β SjRu SjRv) (linOpDotPtV ν β SjRu SjRv)))) ∧
      -- (3) Product rule and left-eigenrow action along any `ChartCtx` classical trajectory (100% literal)
      (∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ S₁ s : ℝ},
        2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S₁ →
        (∀ t ∈ Icc s₀ S₁, β₀ ≤ y.β t) →
        s ∈ Ioo s₀ S₁ → ∀ (hβeq : y.β s = β),
        let hβs : βmin ≤ y.β s := hβeq.symm ▸ hβ
        let ys := y.state s
        let Uu := ys.augUu ν ρ χ F
        let Uv := ys.augUv ν ρ χ T
        let gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S₁) s
        let gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S₁) s
        MemLp (fun x => (Uu x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (Uv x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) ∧
        (∀ i ∈ centralModes,
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0)
            ((S.eig i + ys.eps ν ρ) * ys.modeQ PF ρ χ F T hβs i +
              S.psiFn i gu gv + ys.speedE ν ρ * psiDotFn PF β i Uu Uv) s) ∧
        (∀ j ∈ unstableModes,
          let Js := y.factorJ ν ρ s₀ s
          let barRu := fun x => ys.remRu PF ρ χ F T hβs x / Js
          let barRv := fun x => ys.remRv PF ρ χ F T hβs x / Js
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then
              (PF.five (y.β t) ht).psiFn j
                (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
                (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
              else 0)
            (S.eig j * S.psiFn j barRu barRv +
              S.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S₁) s₀ s hβs)
                (dividedH_v' PF ρ χ F T y (Icc s₀ S₁) s₀ s hβs) +
              ys.speedE ν ρ * psiDotFn PF β j barRu barRv) s))

/-! ### Helper 1: Uniform-in-`(ρ, R, χ)` localized PDE identity `cutresv6_identity_uniform` -/

private lemma hasDerivAt_cut_spatial_loc {χ Z : ℝ → ℝ} {lam x : ℝ}
    (hχ : ContDiff ℝ ∞ χ)
    (hZ1 : ∀ y, HasDerivAt Z (deriv Z y) y)
    (hZ2 : HasDerivAt (deriv Z) (deriv (deriv Z) x) x) :
    let V := fun y => χ (lam * y) * Z y
    HasDerivAt V (lam * deriv χ (lam * x) * Z x + χ (lam * x) * deriv Z x) x ∧
    HasDerivAt (deriv V)
      (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x +
        χ (lam * x) * deriv (deriv Z) x) x := by
  intro V
  have hχ1 : ∀ y, HasDerivAt (fun w => χ (lam * w)) (deriv χ (lam * y) * lam) y := fun y => by
    have hd := (hχ.differentiable (by norm_num) (lam * y)).hasDerivAt
    exact hd.comp y ((hasDerivAt_id' y).const_mul lam |>.congr_deriv (by ring))
  have hχ2 : HasDerivAt (fun y => deriv χ (lam * y) * lam)
      (deriv (deriv χ) (lam * x) * lam * lam) x := by
    have hχ' : ContDiff ℝ 1 (deriv χ) :=
      (contDiff_succ_iff_deriv.mp (hχ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    have hd := (hχ'.differentiable one_ne_zero (lam * x)).hasDerivAt
    exact (hd.comp x ((hasDerivAt_id' x).const_mul lam |>.congr_deriv (by ring))).mul_const lam
  have hV1_all : ∀ y, HasDerivAt V (deriv χ (lam * y) * lam * Z y + χ (lam * y) * deriv Z y) y :=
    fun y => (hχ1 y).mul (hZ1 y)
  have hderivV : deriv V = fun y => deriv χ (lam * y) * lam * Z y + χ (lam * y) * deriv Z y :=
    funext fun y => (hV1_all y).deriv
  have hV1 : HasDerivAt V (lam * deriv χ (lam * x) * Z x + χ (lam * x) * deriv Z x) x :=
    (hV1_all x).congr_deriv (by ring)
  have hV2 : HasDerivAt (deriv V)
      (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x +
        χ (lam * x) * deriv (deriv Z) x) x := by
    rw [hderivV]
    exact ((hχ2.mul (hZ1 x)).add ((hχ1 x).mul hZ2)).congr_deriv (by ring)
  exact ⟨hV1, hV2⟩

private lemma linOpPt_add_smul_loc {ν β b x : ℝ} {Vu Vv FaU FaV : ℝ → ℝ}
    (hVu1 : ∀ y, HasDerivAt Vu (deriv Vu y) y)
    (hVu2 : HasDerivAt (deriv Vu) (deriv (deriv Vu) x) x)
    (hVv1 : ∀ y, HasDerivAt Vv (deriv Vv y) y)
    (hVv2 : HasDerivAt (deriv Vv) (deriv (deriv Vv) x) x)
    (hFaU1 : ∀ y, HasDerivAt FaU (deriv FaU y) y)
    (hFaU2 : HasDerivAt (deriv FaU) (deriv (deriv FaU) x) x)
    (hFaV1 : ∀ y, HasDerivAt FaV (deriv FaV y) y)
    (hFaV2 : HasDerivAt (deriv FaV) (deriv (deriv FaV) x) x) :
    let Uu := fun y => Vu y + b * FaU y
    let Uv := fun y => Vv y + b * FaV y
    linOpPtU ν β Uu Uv x = linOpPtU ν β Vu Vv x + b * linOpPtU ν β FaU FaV x ∧
    linOpPtV ν β Uu Uv x = linOpPtV ν β Vu Vv x + b * linOpPtV ν β FaU FaV x := by
  intro Uu Uv
  have hUu1 : ∀ y, HasDerivAt Uu (deriv Vu y + b * deriv FaU y) y :=
    fun y => (hVu1 y).add ((hFaU1 y).const_mul b)
  have hUv1 : ∀ y, HasDerivAt Uv (deriv Vv y + b * deriv FaV y) y :=
    fun y => (hVv1 y).add ((hFaV1 y).const_mul b)
  have hdUu : deriv Uu = fun y => deriv Vu y + b * deriv FaU y := funext fun y => (hUu1 y).deriv
  have hdUv : deriv Uv = fun y => deriv Vv y + b * deriv FaV y := funext fun y => (hUv1 y).deriv
  have hUu2 : HasDerivAt (deriv Uu) (deriv (deriv Vu) x + b * deriv (deriv FaU) x) x := by
    rw [hdUu]; exact hVu2.add (hFaU2.const_mul b)
  have hUv2 : HasDerivAt (deriv Uv) (deriv (deriv Vv) x + b * deriv (deriv FaV) x) x := by
    rw [hdUv]; exact hVv2.add (hFaV2.const_mul b)
  constructor
  · unfold linOpPtU; rw [(hUu1 x).deriv, hUu2.deriv]; dsimp only [Uu, Uv]; ring
  · unfold linOpPtV; rw [(hUv1 x).deriv, hUv2.deriv]; dsimp only [Uu, Uv]; ring

/-- Uniform-in-`(ρ, R, χ)` version of `DynVI_1.cutresv6_identity_proved`: the threshold `βstar`
depends only on `ν`, not on `ρ`, `R`, or `χ`. -/
private lemma cutresv6_identity_uniform {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
        {y : ChartTraj} {s₀ S : ℝ},
        2 ≤ ρ → IsPhysCutoff R χ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        (∀ t ∈ Icc s₀ S, βstar ≤ y.β t) →
        ∀ s ∈ Ioo s₀ S, ∀ x : ℝ,
          HasDerivAt (fun t => (y.state t).augUu ν ρ χ F x)
            (linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
              (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x +
              y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x) s ∧
          HasDerivAt (fun t => (y.state t).augUv ν ρ χ T x)
            (linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
              (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x +
              y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x) s := by
  have hν_pos : 0 < ν := by linarith [hν.1]
  obtain ⟨β₁, hβ₁, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨β₂, hst_fam⟩ := steady_profile_family canonColdFamily
  obtain ⟨β₃, hβ₃, hparam⟩ := Dyn.VI.refFa_param_hasDerivAt
  refine ⟨max β₁ (max β₂ β₃), lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro ρ R χ F₀ T₀ F T τmax y s₀ S hρ hχ hctx hβ_ge s hs x
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs : max β₁ (max β₂ β₃) ≤ y.β s := hβ_ge s hs_cc
  have hβ₁_le : β₁ ≤ y.β s := le_trans (le_max_left _ _) hβs
  have hβ₂_le : β₂ ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs)
  have hβ₃_le : β₃ ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs)
  have hraw_all := fun y' : ℝ => hraw hν hρ hctx s hs hβ₁_le y'
  have hS_st := hst_fam (y.β s) hβ₂_le ν hν
  have hFa_all := fun y' : ℝ => Dyn.VI.refFa_linOpPt_eq hν_pos hS_st y'
  obtain ⟨hFaU_β, hFaV_β⟩ := hparam (y.β s) hβ₃_le ν hν x
  have hdβ := hctx.hasDerivAt_β hs
  have hdh := hctx.hasDerivAt_h hs
  have hdlam := hctx.hasDerivAt_lam hρ hs
  set ys := y.state s
  set lam := ys.lam ρ
  set c := y.cVelWithin ν s₀ S s
  set aeff := y.aEffWithin ν s₀ S s
  set hs' := derivWithin y.h (Icc s₀ S) s
  set Zu := ys.rawZu ν ρ F
  set Zv := ys.rawZv ν ρ T
  set Vu := ys.cutVu ν ρ χ F
  set Vv := ys.cutVv ν ρ χ T
  have hχ_deriv : ∀ z, HasDerivAt χ (deriv χ z) z :=
    fun z => (hχ.1.differentiable (by norm_num) z).hasDerivAt
  obtain ⟨hdχs, _⟩ := cutoff_transport hχ_deriv hdlam rfl (aeff := aeff) (x := x)
  have hdb : HasDerivAt (fun t => (y.state t).b) ((1 + 2 * ys.b) * hs') s := by
    have h2h : HasDerivAt (fun t => 2 * y.h t) (2 * hs') s := hdh.const_mul 2
    refine ((h2h.exp.sub_const 1).div_const 2).congr_deriv ?_
    change Real.exp (2 * y.h s) * (2 * hs') / 2 = (1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)) * hs'
    ring
  have hdFaU_t : HasDerivAt (fun t => refFaU ν (y.β t) x)
      (ys.speedE ν ρ * refFaDotU ν (y.β s) x) s := by
    refine (hFaU_β.comp s hdβ).congr_deriv ?_
    unfold refFaDotU refDot; ring
  have hdFaV_t : HasDerivAt (fun t => refFaV ν (y.β t) x)
      (ys.speedE ν ρ * refFaDotV ν (y.β s) x) s := by
    refine (hFaV_β.comp s hdβ).congr_deriv ?_
    unfold refFaDotV refDot; ring
  have hdbFaU := hdb.mul hdFaU_t
  have hdbFaV := hdb.mul hdFaV_t
  have hVu_eq : Vu = fun z => χ (lam * z) * Zu z := rfl
  have hVv_eq : Vv = fun z => χ (lam * z) * Zv z := rfl
  have hVu_sp : ∀ y', HasDerivAt Vu (deriv Vu y') y' := fun y' => by
    rw [hVu_eq]
    exact ((hasDerivAt_cut_spatial_loc (lam := lam) hχ.1 (fun z => (hraw_all z).2.1.1)
      (hraw_all y').2.1.2.1).1).differentiableAt.hasDerivAt
  have hVv_sp : ∀ y', HasDerivAt Vv (deriv Vv y') y' := fun y' => by
    rw [hVv_eq]
    exact ((hasDerivAt_cut_spatial_loc (lam := lam) hχ.1 (fun z => (hraw_all z).2.2.1.1)
      (hraw_all y').2.2.1.2.1).1).differentiableAt.hasDerivAt
  obtain ⟨hVu1, hVu2⟩ :
      HasDerivAt Vu (lam * deriv χ (lam * x) * Zu x + χ (lam * x) * deriv Zu x) x ∧
      HasDerivAt (deriv Vu)
        (lam ^ 2 * deriv (deriv χ) (lam * x) * Zu x +
          2 * lam * deriv χ (lam * x) * deriv Zu x +
          χ (lam * x) * deriv (deriv Zu) x) x := by
    rw [hVu_eq]
    exact hasDerivAt_cut_spatial_loc (lam := lam) hχ.1 (fun z => (hraw_all z).2.1.1)
      (hraw_all x).2.1.2.1
  obtain ⟨hVv1, hVv2⟩ :
      HasDerivAt Vv (lam * deriv χ (lam * x) * Zv x + χ (lam * x) * deriv Zv x) x ∧
      HasDerivAt (deriv Vv)
        (lam ^ 2 * deriv (deriv χ) (lam * x) * Zv x +
          2 * lam * deriv χ (lam * x) * deriv Zv x +
          χ (lam * x) * deriv (deriv Zv) x) x := by
    rw [hVv_eq]
    exact hasDerivAt_cut_spatial_loc (lam := lam) hχ.1 (fun z => (hraw_all z).2.2.1.1)
      (hraw_all x).2.2.1.2.1
  obtain ⟨hlinU, hlinV⟩ := linOpPt_add_smul_loc (ν := ν) (β := y.β s) (b := ys.b) (x := x)
    hVu_sp (by rw [hVu2.deriv]; exact hVu2)
    hVv_sp (by rw [hVv2.deriv]; exact hVv2)
    (fun z => (hFa_all z).1) (hFa_all x).2.1
    (fun z => (hFa_all z).2.2.1) (hFa_all x).2.2.2.1
  have hremU : χ (lam * x) * rawReactRem ν ρ F T ys x =
      profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x) -
        nonlinExpU ν ρ χ F T ys x := by
    rw [← chi_mul_nonlin_eq_nonlinExpU, nonlinExpOnlyU_add_lawRemLhU]
    unfold rawReactRem
    have hVux : Vu x = χ (lam * x) * Zu x := rfl
    have hVvx : Vv x = χ (lam * x) * Zv x := rfl
    rw [hVux, hVvx]
    change χ (lam * x) * (profEvalE ν (y.β s) x *
        ((profF ν (y.β s) x + Zu x) *
          Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) - profF ν (y.β s) x)) =
      profEvalE ν (y.β s) x * (χ (lam * x) * Zu x + profF ν (y.β s) x * (χ (lam * x) * Zv x)) -
        χ (lam * x) * -(profEvalE ν (y.β s) x *
          ((profF ν (y.β s) x + Zu x) *
            Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) -
            profF ν (y.β s) x - Zu x - profF ν (y.β s) x * Zv x))
    ring
  have hremV : χ (lam * x) * (ν⁻¹ * rawReactRem ν ρ F T ys x) =
      ν⁻¹ * profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x) +
        nonlinExpV ν ρ χ F T ys x := by
    rw [← chi_mul_nonlin_eq_nonlinExpV, nonlinExpOnlyV_add_lawRemLhV]
    unfold rawReactRem
    have hVux : Vu x = χ (lam * x) * Zu x := rfl
    have hVvx : Vv x = χ (lam * x) * Zv x := rfl
    rw [hVux, hVvx]
    change χ (lam * x) * (ν⁻¹ * (profEvalE ν (y.β s) x *
        ((profF ν (y.β s) x + Zu x) *
          Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) - profF ν (y.β s) x))) =
      ν⁻¹ * profEvalE ν (y.β s) x * (χ (lam * x) * Zu x + profF ν (y.β s) x * (χ (lam * x) * Zv x)) +
        χ (lam * x) * (ν⁻¹ * profEvalE ν (y.β s) x *
          ((profF ν (y.β s) x + Zu x) *
            Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) -
            profF ν (y.β s) x - Zu x - profF ν (y.β s) x * Zv x))
    ring
  have haeff_eq : aeff = refA ν (y.β s) + c := rfl
  have hc_eq : c = 2 * refA ν (y.β s) * ys.b - hs' := rfl
  have hFa_c := Fa_coefficient hc_eq rfl (ε := ys.eps ν ρ)
  constructor
  · have hdUu_t := (hdχs.mul (hraw_all x).2.1.2.2).add hdbFaU
    refine hdUu_t.congr_deriv ?_
    change deriv χ (lam * x) * (-(aeff * lam) * x) * Zu x +
      χ (lam * x) * (ν * deriv (deriv Zu) x - aeff * x * deriv Zu x + ys.eps ν ρ * Zu x +
        ys.speedE ν ρ * (profF ν (y.β s) x - refSdotU ν (y.β s) x) +
        2 * ys.mu ν * ys.b * profF ν (y.β s) x + c * refFaU ν (y.β s) x -
        rawReactRem ν ρ F T ys x) +
      ((1 + 2 * ys.b) * hs' * refFaU ν (y.β s) x +
        ys.b * (ys.speedE ν ρ * refFaDotU ν (y.β s) x)) =
      linOpPtU ν (y.β s) (fun yx => Vu yx + ys.b * refFaU ν (y.β s) yx)
        (fun yx => Vv yx + ys.b * refFaV ν (y.β s) yx) x +
      ys.eps ν ρ * (Vu x + ys.b * refFaU ν (y.β s) x) +
      y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x
    rw [hlinU, (hFa_all x).2.2.2.2.1, y.sourceGU_u'_eq_nonlinExpU]
    change _ = (ν * deriv (deriv Vu) x - refA ν (y.β s) * x * deriv Vu x + refMu ν (y.β s) * Vu x -
        profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x)) +
      ys.b * (2 * refA ν (y.β s) * refFaU ν (y.β s) x + 2 * refMu ν (y.β s) * refF0U ν (y.β s) x) +
      ys.eps ν ρ * (Vu x + ys.b * refFaU ν (y.β s) x) +
      (c * -(x * deriv Vu x) + nonlinExpU ν ρ χ F T ys x +
        ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
        ys.mu ν * Vu x + ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
        ys.b * (2 * hs' - ys.eps ν ρ) * refFaU ν (y.β s) x -
        ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * Zu x +
          2 * lam * deriv χ (lam * x) * deriv Zu x) -
        (1 - χ (lam * x)) * (c * refFaU ν (y.β s) x +
          2 * ys.mu ν * ys.b * refF0U ν (y.β s) x +
          ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)))
    rw [hVu1.deriv, hVu2.deriv]
    have hVu_def : Vu x = χ (lam * x) * Zu x := rfl
    have hF0U_def : refF0U ν (y.β s) x = profF ν (y.β s) x := rfl
    have hmu_def : ys.mu ν = refMu ν (y.β s) := rfl
    rw [hF0U_def, hmu_def]
    linear_combination -hremU -
      (χ (lam * x) * x * deriv Zu x + lam * x * deriv χ (lam * x) * Zu x) * haeff_eq +
      refFaU ν (y.β s) x * hFa_c - ys.eps ν ρ * hVu_def
  · have hdUv_t := (hdχs.mul (hraw_all x).2.2.1.2.2).add hdbFaV
    refine hdUv_t.congr_deriv ?_
    change deriv χ (lam * x) * (-(aeff * lam) * x) * Zv x +
      χ (lam * x) * (deriv (deriv Zv) x - aeff * x * deriv Zv x + ys.eps ν ρ * Zv x +
        c * refFaV ν (y.β s) x + ys.eps ν ρ * ys.yh ν x -
        ys.speedE ν ρ * refSdotV ν (y.β s) x +
        ν⁻¹ * rawReactRem ν ρ F T ys x) +
      ((1 + 2 * ys.b) * hs' * refFaV ν (y.β s) x +
        ys.b * (ys.speedE ν ρ * refFaDotV ν (y.β s) x)) =
      linOpPtV ν (y.β s) (fun yx => Vu yx + ys.b * refFaU ν (y.β s) yx)
        (fun yx => Vv yx + ys.b * refFaV ν (y.β s) yx) x +
      ys.eps ν ρ * (Vv x + ys.b * refFaV ν (y.β s) x) +
      y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x
    rw [hlinV, (hFa_all x).2.2.2.2.2, y.sourceGU_v'_eq_nonlinExpV]
    change _ = (deriv (deriv Vv) x - refA ν (y.β s) * x * deriv Vv x +
        ν⁻¹ * profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x)) +
      ys.b * (2 * refA ν (y.β s) * refFaV ν (y.β s) x) +
      ys.eps ν ρ * (Vv x + ys.b * refFaV ν (y.β s) x) +
      (c * -(x * deriv Vv x) + nonlinExpV ν ρ χ F T ys x +
        ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x +
        ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
        ys.b * (2 * hs' - ys.eps ν ρ) * refFaV ν (y.β s) x -
        (lam ^ 2 * deriv (deriv χ) (lam * x) * Zv x +
          2 * lam * deriv χ (lam * x) * deriv Zv x) -
        (1 - χ (lam * x)) * (c * refFaV ν (y.β s) x +
          ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x))
    rw [hVv1.deriv, hVv2.deriv]
    have hVv_def : Vv x = χ (lam * x) * Zv x := rfl
    linear_combination hremV -
      (χ (lam * x) * x * deriv Zv x + lam * x * deriv χ (lam * x) * Zv x) * haeff_eq +
      refFaV ν (y.β s) x * hFa_c - ys.eps ν ρ * hVv_def

/-! ### Helper 2: `JC1` cut-field regularity & `H2Space` curve differentiability from `ChartCtx` -/

/-- Continuity of `speedE`, `eps`, `lam`, `lam'`, `q`, `Theta`, `calWdot`, `h'` on `ChartCtx`
(requiring only `hctx.denom_pos`, NOT `2 * calWdot ≤ p * B`). -/
private lemma chart_scalars_of_chartCtx {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, 2 ≤ ρ →
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).lam ρ) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => -(y.aEffWithin ν s₀ s₁ t * (y.state t).lam ρ)) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).q) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).Theta ρ) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => calWdot (y.β t)) (Ioo s₀ s₁) ∧
      ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Ioo s₀ s₁) := by
  obtain ⟨βs, hA_c1, hμ_c1, -⟩ := scalars_C1 hν
  refine ⟨max βs 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right βs 2), ?_⟩
  intro ρ F₀ T₀ τmax F T y s₀ s₁ hρ hctx hβ
  have hβ_s : ∀ t ∈ Icc s₀ s₁, βs < y.β t := fun t ht => (le_max_left βs 2).trans_lt (hβ t ht)
  have hβ_1 : ∀ t ∈ Icc s₀ s₁, 1 < y.β t := fun t ht =>
    lt_trans (by norm_num : (1 : ℝ) < 2) ((le_max_right βs 2).trans_lt (hβ t ht))
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    linarith
  have hA_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) :=
    hA_c1.continuousOn.comp hctx.cont_β hβ_s
  have hμ_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁) :=
    hμ_c1.continuousOn.comp hctx.cont_β hβ_s
  have hA_exp : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.cont_h)
  have hB_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
    unfold ChartState.B chartB
    have hdiv : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
      hctx.cont_β.div (continuousOn_const.mul hctx.cont_K) fun t ht =>
        (mul_pos hρ_pos (hctx.K_pos t ht)).ne'
    refine hdiv.rpow_const fun t ht => Or.inl ?_
    exact (div_pos (lt_trans zero_lt_one (hβ_1 t ht)) (mul_pos hρ_pos (hctx.K_pos t ht))).ne'
  have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ s₁) :=
    hctx.cont_β.log fun t ht => (lt_trans zero_lt_one (hβ_1 t ht)).ne'
  have hWdot : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁) := by
    unfold calWdot
    exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht =>
      (Real.log_pos (hβ_1 t ht)).ne')
  have hW : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
    unfold calW
    exact (continuousOn_const.mul hlogβ).add
      (continuousOn_const.mul (hlogβ.log fun t ht => (Real.log_pos (hβ_1 t ht)).ne'))
  have hcE : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) := by
    unfold ChartState.speedE chartSpeed ChartState.a ChartState.mu
    refine (hA_exp.mul ((continuousOn_const.mul hA_cont).sub
      ((continuousOn_const.mul hB_cont).mul hμ_cont))).div
      ((continuousOn_const.mul hB_cont).sub hWdot) fun t ht => ?_
    exact (sub_pos.mpr (hctx.denom_pos t ht)).ne'
  have hcε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    hcE.add (hA_exp.mul hμ_cont)
  have hsub : Ioo s₀ s₁ ⊆ Icc s₀ s₁ := Ioo_subset_Icc_self
  have hdh : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Ioo s₀ s₁) :=
    hctx.continuousOn_hDeriv.mono hsub
  have hclam : ContinuousOn (fun t => (y.state t).lam ρ) (Ioo s₀ s₁) := by
    unfold ChartState.lam
    exact (Real.continuous_exp.comp_continuousOn
      (((hW.sub hB_cont).div_const 2).add hctx.cont_h)).mono hsub
  have haEff : ContinuousOn (fun t => y.aEffWithin ν s₀ s₁ t) (Ioo s₀ s₁) := by
    unfold ChartTraj.aEffWithin ChartTraj.aEffOn ChartTraj.cVelOn ChartState.b
    have hb_c : ContinuousOn (fun t => (Real.exp (2 * y.h t) - 1) / 2) (Icc s₀ s₁) :=
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.cont_h)).sub
        continuousOn_const).div_const 2
    exact (hA_cont.mono hsub).add
      (((continuousOn_const.mul (hA_cont.mono hsub)).mul (hb_c.mono hsub)).sub hdh)
  have hcq : ContinuousOn (fun t => (y.state t).q) (Ioo s₀ s₁) := by
    unfold ChartState.q
    exact (hctx.cont_β.div hctx.cont_K fun t ht => (hctx.K_pos t ht).ne').mono hsub
  have hcΘ : ContinuousOn (fun t => (y.state t).Theta ρ) (Ioo s₀ s₁) := by
    unfold ChartState.Theta
    have hdiv : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
      hctx.cont_β.div (continuousOn_const.mul hctx.cont_K) fun t ht =>
        (mul_pos hρ_pos (hctx.K_pos t ht)).ne'
    refine (hdiv.rpow_const fun t ht => Or.inl ?_).mono hsub
    exact (div_pos (lt_trans zero_lt_one (hβ_1 t ht)) (mul_pos hρ_pos (hctx.K_pos t ht))).ne'
  exact ⟨hcE, hcε, hclam, (haEff.mul hclam).neg, hcq, hcΘ, hWdot.mono hsub, hdh⟩

set_option maxHeartbeats 1200000 in
/-- `augUu/augUv` as a differentiable curve in `H2Space b` (for EVERY `b > 0`) directly from
`Dyn.ChartCtx` (NO `2 * calWdot ≤ p * B` assumption, and threshold independent of `ρ, R, χ`!),
identifying its time derivative with `linOpPt + ε U + sourceGU'`. -/
private lemma aug_curve_of_chartCtx {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
      {y : ChartTraj} {s₀ s₁ : ℝ}, 2 ≤ ρ → IsPhysCutoff R χ →
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) ∧
      ∀ s ∈ Ioo s₀ s₁,
        (∀ b : ℝ, 0 < b →
          let ys := y.state s
          let Uu := ys.augUu ν ρ χ F
          let Uv := ys.augUv ν ρ χ T
          let du := fun x => linOpPtU ν (y.β s) Uu Uv x + ys.eps ν ρ * Uu x +
            y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s x
          let dv := fun x => linOpPtV ν (y.β s) Uu Uv x + ys.eps ν ρ * Uv x +
            y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s x
          HasDerivAt (fun t => toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
            (toX2 b du dv) s ∧
          MemLp (fun x => (Uu x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => (Uv x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => (du x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => (dv x : ℂ)) 2 (ouMeasure b)) ∧
        (∀ᶠ t in 𝓝 s, ∀ b : ℝ, 0 < b →
          MemLp (fun x => ((y.state t).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => ((y.state t).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure b)) := by
  obtain ⟨β₁, hβ₁, hsc⟩ := chart_scalars_of_chartCtx hν
  obtain ⟨β₂, hf_j, -, hw_j, -⟩ := profile_joint hν
  obtain ⟨_, β₃, -, -, c2, c3, c4⟩ := scaling_column_C1 hν
  obtain ⟨β₄, hFa_m⟩ := refFa_memLp hν
  obtain ⟨β₅, _, hcut⟩ := cutresv6_identity_uniform hν
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)),
    lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro ρ R χ F₀ T₀ F T τmax y s₀ s₁ hρ hχ hctx hβ_gt
  have hB : ∀ t ∈ Icc s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t) ∧ β₃ < y.β t ∧ β₄ < y.β t ∧ β₅ < y.β t :=
    fun t ht => by
      have h := hβ_gt t ht
      simp only [max_lt_iff] at h
      exact h
  obtain ⟨cE_cc, cε_cc, cl, cl', cq, cΘ, cW, ch'⟩ :=
    hsc hρ hctx fun t ht => (hB t ht).1.1
  refine ⟨cε_cc, ?_⟩
  have hsub : Ioo s₀ s₁ ⊆ Icc s₀ s₁ := Ioo_subset_Icc_self
  have cβ := hctx.cont_β.mono hsub
  have cE := cE_cc.mono hsub
  have cε := cε_cc.mono hsub
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have hτm : ∀ t ∈ Ioo s₀ s₁, y.τ t ∈ Ioo 0 τmax := fun t ht => hctx.τ_mem_Ioo ht
  have cτ' : ContinuousOn (fun t => (y.state t).lam ρ ^ 2) (Ioo s₀ s₁) := cl.pow 2
  have hdβ' : ∀ t ∈ Ioo s₀ s₁, HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := fun t ht =>
    (hctx.hasDerivAt_β ht).congr_deriv (mul_comm _ _)
  have hdWh : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (fun r => (y.state r).Wh)
      (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) t) t := fun t ht =>
    (hctx.hasDerivAt_calW ht).add ((hctx.hasDerivAt_h ht).const_mul 2)
  have hdb : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (fun r => (y.state r).b)
      ((y.state t).A * derivWithin y.h (Icc s₀ s₁) t) t := fun t ht => by
    have h1 := ((hctx.hasDerivAt_h ht).const_mul 2).exp
    refine ((h1.sub_const 1).div_const 2).congr_deriv ?_
    change Real.exp (2 * y.h t) * (2 * derivWithin y.h (Icc s₀ s₁) t) / 2 =
      Real.exp (2 * y.h t) * derivWithin y.h (Icc s₀ s₁) t
    ring
  have sol := hctx.sol
  have jχ := JC1.cut hχ1 (I := Ioo s₀ s₁) (fun t ht => hctx.hasDerivAt_lam hρ ht) cl'
  have jF := JC1.phys (I := Ioo s₀ s₁) sol.diffTime_F sol.contDiffSpace_F sol.cont_F
    sol.contDeriv_F.1 sol.contDeriv_F.2.1 (fun t ht => hctx.hasDerivAt_τ ht) cτ'
    (fun t ht => hctx.hasDerivAt_lam hρ ht) cl' hτm
  have jT := JC1.phys (I := Ioo s₀ s₁) sol.diffTime_T sol.contDiffSpace_T sol.cont_T
    sol.contDeriv_T.1 sol.contDeriv_T.2.1 (fun t ht => hctx.hasDerivAt_τ ht) cτ'
    (fun t ht => hctx.hasDerivAt_lam hρ ht) cl' hτm
  have jq := JC1.time (I := Ioo s₀ s₁) (fun t ht => hctx.hasDerivAt_q ht) (cε.mul cq)
  have jν := JC1.time (I := Ioo s₀ s₁) (r := fun _ => ν) (r' := fun _ => 0)
    (fun t _ => hasDerivAt_const t ν) continuousOn_const
  have jΘ := JC1.time (I := Ioo s₀ s₁) (fun t ht => hctx.hasDerivAt_Theta hρ ht)
    ((cε.div_const ((ρ : ℝ) - 1)).mul cΘ)
  have jW := JC1.time (I := Ioo s₀ s₁) hdWh ((cW.mul cE).add (continuousOn_const.mul ch'))
  have jf := JC1.param hf_j (I := Ioo s₀ s₁) hdβ' (cβ.mul cE) fun t ht => (hB t (hsub ht)).1.2
  have jw := JC1.param hw_j (I := Ioo s₀ s₁) hdβ' (cβ.mul cE) fun t ht => (hB t (hsub ht)).1.2
  have jFU := JC1.param c2 (I := Ioo s₀ s₁) hdβ' (cβ.mul cE) fun t ht => (hB t (hsub ht)).2.1
  have jFV := JC1.param c3 (I := Ioo s₀ s₁) hdβ' (cβ.mul cE) fun t ht => (hB t (hsub ht)).2.1
  have hJC1_pair : ∃ (Vu Vv : ℝ → ℝ → ℝ),
      JC1 (Ioo s₀ s₁) (fun t x => (y.state t).cutVu ν ρ χ F x) Vu ∧
      JC1 (Ioo s₀ s₁) (fun t x => (y.state t).cutVv ν ρ χ T x) Vv ∧
      ∀ s ∈ Ioo s₀ s₁, ∀ᶠ t in 𝓝 s, ∀ x, 4 * |R| / (y.state s).lam ρ < x →
        (((y.state t).cutVu ν ρ χ F x = 0 ∧ Vu t x = 0) ∧
          (y.state t).cutVv ν ρ χ T x = 0 ∧ Vv t x = 0) := by
    refine ⟨_, _, jχ.mul (((jq.mul jν).mul jF).sub jf), jχ.mul (((jq.mul (jT.sub jΘ)).sub jw).add jW),
      fun s hs => ?_⟩
    have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
    have hcl_at : ContinuousAt (fun t => (y.state t).lam ρ) s :=
      (hctx.hasDerivAt_lam hρ hs).continuousAt
    filter_upwards [hcl_at.eventually (lt_mem_nhds (show (y.state s).lam ρ / 2 < (y.state s).lam ρ by linarith))]
      with t ht x hx
    have hx' : 2 * |R| < (y.state t).lam ρ * x := by
      rw [div_lt_iff₀ hl0] at hx
      have hx0 : 0 < x := by
        by_contra h0
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hl0.le
        linarith [abs_nonneg R]
      have := mul_lt_mul_of_pos_right ht hx0
      linarith
    obtain ⟨z1, z2⟩ := cutoff_far hχ hx'
    have e1 : (y.state t).cutVu ν ρ χ F x = 0 := by show χ ((y.state t).lam ρ * x) * _ = 0; rw [z1, zero_mul]
    have e2 : (y.state t).cutVv ν ρ χ T x = 0 := by show χ ((y.state t).lam ρ * x) * _ = 0; rw [z1, zero_mul]
    exact ⟨⟨e1, by rw [z1, z2]; ring⟩, e2, by rw [z1, z2]; ring⟩
  obtain ⟨Vu, Vv, jU, jV, hsupp_all⟩ := hJC1_pair
  intro s hs
  have hnb : Ioo s₀ s₁ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hsupp := hsupp_all s hs
  have hmem_near : ∀ᶠ t in 𝓝 s, ∀ b : ℝ, 0 < b →
      MemLp (fun x => ((y.state t).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => ((y.state t).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure b) := by
    filter_upwards [hsupp, hnb] with t ht hI b hb
    have hV1 := (jU.memLp hI (fun x hx => (ht x hx).1) hb).1
    have hV2 := (jV.memLp hI (fun x hx => (ht x hx).2) hb).1
    obtain ⟨n1, n2, -, -⟩ := hFa_m (y.β t) (hB t (hsub hI)).2.2.1 b hb
    exact ⟨memLp_add_mul (y.state t).b hV1 n1, memLp_add_mul (y.state t).b hV2 n2⟩
  refine ⟨fun b hb => ?_, hmem_near⟩
  -- For this fixed `b > 0`, differentiate `t ↦ toX2 b (augUu t) (augUv t)` at `s`
  have dV1 := (jU.curve isOpen_Ioo hs (hsupp.mono fun t ht x hx => (ht x hx).1) hb).1
  have dV2 := (jV.curve isOpen_Ioo hs (hsupp.mono fun t ht x hx => (ht x hx).2) hb).1
  have dV := hasDerivAt_toX2 dV1 dV2
  have dbs := hdb s hs
  have hβ0 : 0 < y.β s := by linarith [(hB s (hsub hs)).1.1]
  have dF : HasDerivAt (fun t => toX2 b (refFaU ν (y.β t)) (refFaV ν (y.β t)))
      ((y.β s * (y.state s).speedE ν ρ) • (((y.β s)⁻¹ : ℝ) •
        toX2 b (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)))) s :=
    HasDerivAt.scomp (g₁ := fun t => refColAt ν t b) s (c4 b hb (y.β s) (hB s (hsub hs)).2.1).1
      (hdβ' s hs)
  have dU := dV.add (hasDerivAt_ofReal_smul dbs dF)
  have hVu_m := (jU.memLp hs (fun x hx => (hsupp.self_of_nhds x hx).1) hb).1
  have hVv_m := (jV.memLp hs (fun x hx => (hsupp.self_of_nhds x hx).2) hb).1
  have hVu'_m := (jU.memLp hs (fun x hx => (hsupp.self_of_nhds x hx).1) hb).2
  have hVv'_m := (jV.memLp hs (fun x hx => (hsupp.self_of_nhds x hx).2) hb).2
  obtain ⟨m1, m2, m3, m4⟩ := hFa_m (y.β s) (hB s (hsub hs)).2.2.1 b hb
  have hUu_m : MemLp (fun x => ((y.state s).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure b) :=
    memLp_add_mul (y.state s).b hVu_m m1
  have hUv_m : MemLp (fun x => ((y.state s).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure b) :=
    memLp_add_mul (y.state s).b hVv_m m2
  let e := (y.state s).speedE ν ρ
  let b' := (y.state s).A * derivWithin y.h (Icc s₀ s₁) s
  let b₀ := (y.state s).b
  have mU1 := memLp_add_mul b' hVu'_m m1
  have mU2 := memLp_add_mul b' hVv'_m m2
  have mU3 := memLp_add_mul (b₀ * e) mU1 m3
  have mU4 := memLp_add_mul (b₀ * e) mU2 m4
  have hcut_s := fun x => hcut hρ hχ hctx (fun t ht => (hB t ht).2.2.2.le) s hs x
  have eU : ∀ᵐ x ∂(ouMeasure b),
      ((((Vu s x + b' * refFaU ν (y.β s) x) + (b₀ * e) * refFaDotU ν (y.β s) x : ℝ) : ℂ)) =
      ((linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
        (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x +
        y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s x : ℝ) : ℂ) := by
    refine (PF.ae_pos_ouMeasure b).mono fun x hx => ?_
    congr 1
    have h1 := ((jU.der s hs x hx.le).add (dbs.mul (jFU.der s hs x hx.le))).unique (hcut_s x).1
    dsimp only [b', b₀, e, refFaDotU, refDot]
    linarith
  have eV : ∀ᵐ x ∂(ouMeasure b),
      ((((Vv s x + b' * refFaV ν (y.β s) x) + (b₀ * e) * refFaDotV ν (y.β s) x : ℝ) : ℂ)) =
      ((linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
        (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x +
        y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s x : ℝ) : ℂ) := by
    refine (PF.ae_pos_ouMeasure b).mono fun x hx => ?_
    congr 1
    have h1 := ((jV.der s hs x hx.le).add (dbs.mul (jFV.der s hs x hx.le))).unique (hcut_s x).2
    dsimp only [b', b₀, e, refFaDotV, refDot]
    linarith
  have mdu : MemLp (fun x => ((linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
      (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x +
      y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s x : ℝ) : ℂ)) 2 (ouMeasure b) :=
    (memLp_congr_ae eU).mp mU3
  have mdv : MemLp (fun x => ((linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
      (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x +
      y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s x : ℝ) : ℂ)) 2 (ouMeasure b) :=
    (memLp_congr_ae eV).mp mU4
  refine ⟨?_, hUu_m, hUv_m, mdu, mdv⟩
  have eD : toX2 b
      (fun x => linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
        (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x + y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s x)
      (fun x => linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
        (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x + y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s x) =
      toX2 b (fun x => (Vu s x + b' * refFaU ν (y.β s) x) + (b₀ * e) * refFaDotU ν (y.β s) x)
        (fun x => (Vv s x + b' * refFaV ν (y.β s) x) + (b₀ * e) * refFaDotV ν (y.β s) x) :=
    Prod.ext (FimiRed.toLpOU_congr (eU.mono fun x hx => hx.symm))
      (FimiRed.toLpOU_congr (eV.mono fun x hx => hx.symm))
  rw [eD, toX2_add_smul (b₀ * e) mU1 mU2 m3 m4, toX2_add_smul b' hVu'_m hVv'_m m1 m2]
  refine (dU.congr_deriv ?_).congr_of_eventuallyEq ?_
  · let X := toX2 b (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s))
    have e1 : (y.β s * e) • (((y.β s)⁻¹ : ℝ) • X) = (e : ℂ) • X := by
      rw [smul_smul, show y.β s * e * (y.β s)⁻¹ = e by field_simp]
      exact (Complex.coe_smul e X).symm
    change toX2 b (Vu s) (Vv s) + (((b₀ : ℝ) : ℂ) • ((y.β s * e) • (((y.β s)⁻¹ : ℝ) • X)) +
      ((b' : ℝ) : ℂ) • toX2 b (refFaU ν (y.β s)) (refFaV ν (y.β s))) =
      toX2 b (Vu s) (Vv s) + ((b' : ℝ) : ℂ) • toX2 b (refFaU ν (y.β s)) (refFaV ν (y.β s)) +
      (((b₀ * e : ℝ) : ℂ) • X)
    rw [e1, smul_smul]; push_cast; abel
  · filter_upwards [hsupp, hnb] with t ht hI
    have hV1 := (jU.memLp hI (fun x hx => (ht x hx).1) hb).1
    have hV2 := (jV.memLp hI (fun x hx => (ht x hx).2) hb).1
    obtain ⟨n1, n2, -, -⟩ := hFa_m (y.β t) (hB t (hsub hI)).2.2.1 b hb
    exact toX2_add_smul (y.state t).b hV1 hV2 n1 n2

/-- `augUu / augUv` are `ClassicalNeumann` functions on any `Dyn.ChartCtx` (counterpart of
`Exact.aug_classical` for `Dyn.ChartCtx` instead of `DynCold.ChartCtx`). -/
private lemma aug_classical_of_chartCtx :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s →
        (∃ u₁ u₂, ClassicalNeumann ((y.state s).augUu ν ρ χ F) u₁ u₂) ∧
          ∃ v₁ v₂, ClassicalNeumann ((y.state s).augUv ν ρ χ T) v₁ v₂ := by
  obtain ⟨β₁, h1⟩ := Exact.prof_contDiff
  obtain ⟨β₂, h2⟩ := Exact.refFa_classical
  refine ⟨max β₁ β₂, fun ν hν R χ hχ ρ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ => ?_⟩
  obtain ⟨cf, cw⟩ := h1 (y.β s) ((le_max_left _ _).trans hβ) ν hν
  obtain ⟨⟨u₁, u₂, d1⟩, v₁, v₂, d2⟩ := h2 (y.β s) ((le_max_right _ _).trans hβ) ν hν
  have hτ : y.τ s ∈ Ioo 0 τmax := hctx.τ_mem_Ioo hs
  have hτ' := Ioo_subset_Ico_self hτ
  have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have cl : ContDiff ℝ 2 (fun x : ℝ => (y.state s).lam ρ * x) := contDiff_const.mul contDiff_id
  have cF := (hctx.sol.contDiffSpace_F (y.τ s) hτ).comp cl
  have cT := (hctx.sol.contDiffSpace_T (y.τ s) hτ).comp cl
  have ef : ∀ x, Dyn.profF ν (y.β s) (-x) = Dyn.profF ν (y.β s) x := fun x => by
    unfold Dyn.profF; rw [abs_neg]
  have ew : ∀ x, Dyn.profW ν (y.β s) (-x) = Dyn.profW ν (y.β s) x := fun x => by
    unfold Dyn.profW; rw [abs_neg]
  have hfar : ∀ x, 2 * |R| / (y.state s).lam ρ < x → χ ((y.state s).lam ρ * x) = 0 := by
    intro x hx; rw [div_lt_iff₀ hl0] at hx; exact (cutoff_far hχ (by linarith)).1
  have c1 : ClassicalNeumann ((y.state s).cutVu ν ρ χ F) (deriv ((y.state s).cutVu ν ρ χ F))
      (deriv (deriv ((y.state s).cutVu ν ρ χ F))) := by
    refine Exact.classicalNeumann_of_even (X₀ := 2 * |R| / (y.state s).lam ρ)
      ((cχ.comp cl).mul ((contDiff_const.mul cF).sub cf)) (fun x => ?_) fun x hx => ?_
    · show χ ((y.state s).lam ρ * -x) * ((y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * -x) -
        Dyn.profF ν (y.β s) (-x)) = χ ((y.state s).lam ρ * x) * ((y.state s).q * ν *
          F (y.τ s) ((y.state s).lam ρ * x) - Dyn.profF ν (y.β s) x)
      rw [mul_neg, hχ.2.1, hctx.even_F _ hτ', ef]
    · show χ ((y.state s).lam ρ * x) * _ = 0; rw [hfar x hx, zero_mul]
  have c2 : ClassicalNeumann ((y.state s).cutVv ν ρ χ T) (deriv ((y.state s).cutVv ν ρ χ T))
      (deriv (deriv ((y.state s).cutVv ν ρ χ T))) := by
    refine Exact.classicalNeumann_of_even (X₀ := 2 * |R| / (y.state s).lam ρ)
      ((cχ.comp cl).mul (((contDiff_const.mul (cT.sub contDiff_const)).sub cw).add contDiff_const))
      (fun x => ?_) fun x hx => ?_
    · show χ ((y.state s).lam ρ * -x) * ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * -x) -
        (y.state s).Theta ρ) - Dyn.profW ν (y.β s) (-x) + (y.state s).Wh) =
          χ ((y.state s).lam ρ * x) * ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) -
            (y.state s).Theta ρ) - Dyn.profW ν (y.β s) x + (y.state s).Wh)
      rw [mul_neg, hχ.2.1, hctx.even_T _ hτ', ew]
    · show χ ((y.state s).lam ρ * x) * _ = 0; rw [hfar x hx, zero_mul]
  exact ⟨⟨_, _, ClassicalNeumann.add_mul c1 d1 (y.state s).b⟩,
    _, _, ClassicalNeumann.add_mul c2 d2 (y.state s).b⟩

/-! ### Helper 3: `psiFn` linearity helpers for `FiveModeData` -/

private lemma psiFn_add_smul {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) {u₁ v₁ u₂ v₂ : ℝ → ℝ} (c : ℝ)
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn j (fun x => u₁ x + c * u₂ x) (fun x => v₁ x + c * v₂ x) =
      S.psiFn j u₁ v₁ + c * S.psiFn j u₂ v₂ := by
  change (S.psi j (toX2 a (fun x => u₁ x + c * u₂ x) (fun x => v₁ x + c * v₂ x))).re = _
  rw [toX2_add_smul c hu₁ hv₁ hu₂ hv₂, map_add, map_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]
  rfl

private lemma psiFn_smul {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) {u v : ℝ → ℝ} (c : ℝ)
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn j (fun x => c * u x) (fun x => c * v x) = c * S.psiFn j u v := by
  have h0 : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a) := MemLp.zero
  have h0' : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert h0 using 1
  have h := psiFn_add_smul S j c h0' h0' hu hv
  have hz : S.psiFn j (fun _ => 0) (fun _ => 0) = 0 := by
    change (S.psi j (toX2 a (fun _ => 0) (fun _ => 0))).re = 0
    have e0 : toX2 a (fun _ => 0) (fun _ => 0) = 0 := by
      refine Prod.ext ?_ ?_
      · show R10.toLpOU a (0 : ℝ → ℂ) = 0
        rw [R10.toLpOU_eq_of_memLp h0]; exact MemLp.toLp_zero h0
      · show R10.toLpOU a (0 : ℝ → ℂ) = 0
        rw [R10.toLpOU_eq_of_memLp h0]; exact MemLp.toLp_zero h0
    rw [e0, map_zero, Complex.zero_re]
  simpa [hz] using h

private lemma psiFn_phi_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j i : ModeIdx) :
    S.psiFn j (S.phiU i) (S.phiV i) = if j = i then 1 else 0 := by
  change (S.psi j (toX2 a (S.phiU i) (S.phiV i))).re = _
  rw [← phi_eq_toX2 S i, S.hbiorth j i]
  split_ifs <;> simp

/-! ### Main Proof of `mode_classical_C1_final` on `SmoothPack` and `FinalData` -/

set_option maxHeartbeats 2000000 in
/-- **M2 (N1) on opaque `SmoothPack`**: full proof of `mode_classical_C1_final Φ.PF`. -/
theorem mode_classical_C1_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    mode_classical_C1_final Φ.PF := by
  obtain ⟨β₁, hβ₁, hcls⟩ := modes_classical_infty Φ
  obtain ⟨β₃, hβ₃, hphiD⟩ := phiDot_spec Φ
  obtain ⟨β₄, hβ₄, hpd_alg⟩ := psiDotFn_algebra Φ
  obtain ⟨β₅, hβ₅, hpd_rt⟩ := psiDotFn_right_deriv Φ
  obtain ⟨β₆, hβ₆, hpd_lt⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨β₇, _, hcurve⟩ := aug_curve_of_chartCtx (hνI Φ)
  obtain ⟨β₈, haug_cl⟩ := aug_classical_of_chartCtx
  obtain ⟨β₉, hcol_cl⟩ := Φ.isNamed.columns_classical
  let Bmax := max (max β₁ (max β₃ β₄)) (max (max β₅ β₆) (max (max β₇ β₈) β₉))
  let β₀ := Bmax + 1
  have hβ₀_min : βmin ≤ β₀ := by
    have hle1 : β₁ ≤ Bmax := (le_max_left β₁ (max β₃ β₄)).trans (le_max_left _ _)
    exact hβ₁.trans (by linarith)
  refine ⟨β₀, hβ₀_min, fun β hβ hβge => ?_⟩
  have hmax : Bmax < β := by linarith
  simp only [Bmax, max_lt_iff] at hmax
  obtain ⟨⟨b1lt, b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8lt⟩, b9lt⟩ := hmax
  have b1 : β₁ ≤ β := b1lt.le
  have b8 : β₈ ≤ β := b8lt.le
  have b9 : β₉ ≤ β := b9lt.le
  have hbs : Φ.modes.βs < β := hβ₃.trans_lt b3
  let a := refA ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have ha : 0 < a := D.ha
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Pointwise `C²` eigen-equations, `β`-differentiability of `S.phiU/V`, `MemLp` of `phiDotU/V`
    intro i
    obtain ⟨hcu, hcv, heq⟩ := hcls β hβ b1 i
    have hdu : ContDiff ℝ 1 (deriv (S.phiU i)) :=
      (contDiff_succ_iff_deriv.mp (hcu.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    have hdv : ContDiff ℝ 1 (deriv (S.phiV i)) :=
      (contDiff_succ_iff_deriv.mp (hcv.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    obtain ⟨hder_all, hmU, hmV, -, -, -⟩ := hphiD β hβ b3 i
    refine ⟨fun x => ?_, hmU, hmV⟩
    exact ⟨hcu.differentiable (by norm_num) x, hdu.differentiable one_ne_zero x,
      hcv.differentiable (by norm_num) x, hdv.differentiable one_ne_zero x,
      (heq x).1, (heq x).2, (hder_all x).1, (hder_all x).2.1⟩
  · -- Part (2): `psiDotFn` additivity (strict `b < a`), homogeneity (unconditional), moving biorth, diff eigen-rel
    intro i
    obtain ⟨hbio, hadd, heig⟩ := hpd_alg β hβ b4 i
    refine ⟨hadd, fun c u v hu hv => (hpd_rt β hβ b5 i u v hu hv).2.2 c, hbio, heig⟩
  · -- Part (3): 100% literal `ChartCtx` trajectory evolution of central `modeQ` and unstable `remR / J`
    intro ρ R χ F₀ T₀ F T τmax y s₀ S₁ s hρ hR hχ hctx hβ_all hs hβeq
    have hβ7_le : β₇ ≤ Bmax :=
      (le_max_left β₇ β₈).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hβ9_le : β₉ ≤ Bmax :=
      (le_max_right (max β₇ β₈) β₉).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hβ7_all : ∀ t ∈ Icc s₀ S₁, β₇ < y.β t := fun t ht => by linarith [hβ_all t ht]
    obtain ⟨hcε_cc, hcurve_all⟩ := hcurve hρ hχ hctx hβ7_all
    obtain ⟨hcurve_b, hmem_near⟩ := hcurve_all s hs
    have hβs : βmin ≤ y.β s := hβeq.symm ▸ hβ
    let ys := y.state s
    let Uu := ys.augUu ν ρ χ F
    let Uv := ys.augUv ν ρ χ T
    let gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S₁) s
    let gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S₁) s
    let du := fun x => linOpPtU ν (y.β s) Uu Uv x + ys.eps ν ρ * Uu x + gu x
    let dv := fun x => linOpPtV ν (y.β s) Uu Uv x + ys.eps ν ρ * Uv x + gv x
    obtain ⟨⟨u₁, u₂, hcU⟩, v₁, v₂, hcV⟩ := haug_cl ν (hνI Φ) hχ hctx s hs (hβeq.symm ▸ b8)
    subst hβeq
    obtain ⟨hcur_a, hUu_a, hUv_a, hdu_a, hdv_a⟩ := hcurve_b a ha
    obtain ⟨_, hUu_half, hUv_half, _, _⟩ := hcurve_b (a / 2) (half_pos ha)
    obtain ⟨mLU, mLV, hmDom, hLinOp⟩ := Exact.linOp_classical D hcU hcV
    have hgu_a : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) := by
      have k1 := memLp_add_mul (ys.eps ν ρ) mLU hUu_a
      refine (memLp_add_mul (-1) hdu_a k1).ae_eq (ae_of_all _ fun x => ?_)
      congr 1; ring
    have hgv_a : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) := by
      have k2 := memLp_add_mul (ys.eps ν ρ) mLV hUv_a
      refine (memLp_add_mul (-1) hdv_a k2).ae_eq (ae_of_all _ fun x => ?_)
      congr 1; ring
    -- First, prove the `HasDerivAt` of `t ↦ (PF.five (y.β t) ht).psiFn k (augUu t) (augUv t)` for ALL `k : ModeIdx`!
    have hderiv_all : ∀ k : ModeIdx,
        HasDerivAt (fun t => if ht : βmin ≤ y.β t then
            (Φ.PF.five (y.β t) ht).psiFn k ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)
          else 0)
          ((S.eig k + ys.eps ν ρ) * S.psiFn k Uu Uv +
            S.psiFn k gu gv + ys.speedE ν ρ * psiDotFn Φ.PF (y.β s) k Uu Uv) s := by
      intro k
      have hdβ_s : HasDerivAt y.β (y.β s * ys.speedE ν ρ) s :=
        (hctx.hasDerivAt_β hs).congr_deriv (mul_comm _ _)
      have dΨ : HasDerivAt (fun t => Φ.modes.Ψ k (y.β s) hβ (y.β t))
          ((y.β s * ys.speedE ν ρ) • deriv (Φ.modes.Ψ k (y.β s) hβ) (y.β s)) s :=
        HasDerivAt.scomp s (Φ.modes.hasDerivAt_Ψ k hβ hbs) hdβ_s
      have dapp : HasDerivAt
          (fun t => (Φ.modes.Ψ k (y.β s) hβ (y.β t) (toX2 a ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))).re)
          (((y.β s * ys.speedE ν ρ) • deriv (Φ.modes.Ψ k (y.β s) hβ) (y.β s) (toX2 a Uu Uv) +
            Φ.modes.Ψ k (y.β s) hβ (y.β s) (toX2 a du dv)).re) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_clm_apply dΨ hcur_a)
      have hev : (fun t => if ht : βmin ≤ y.β t then
            (Φ.PF.five (y.β t) ht).psiFn k ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)
          else 0) =ᶠ[𝓝 s]
          fun t => (Φ.modes.Ψ k (y.β s) hβ (y.β t) (toX2 a ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))).re := by
        have hnb_Icc : Icc s₀ S₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        filter_upwards [hdβ_s.continuousAt.eventually (Φ.modes.Ψ_rep k (y.β s) hβ hbs),
          hmem_near, hnb_Icc] with t qt hm_t ht_cc
        have htβ : βmin ≤ y.β t := hβ₀_min.trans (hβ_all t ht_cc)
        have hat : 0 < refA ν (y.β t) := (Φ.PF.coupled (y.β t) htβ).ha
        obtain ⟨hUta, hVta⟩ := hm_t a ha
        obtain ⟨hUt', hVt'⟩ := hm_t (refA ν (y.β t)) hat
        have hrep := qt htβ _ _ (sameFn_toX2 hUta hVta hUt' hVt')
        rw [Φ.modes_g k (y.β t), Complex.ofReal_one, inv_one, one_mul] at hrep
        rw [dite_eq_left htβ, psiFn_eq_re, ← hrep]
      -- Identify the derivative using `linOp_classical`, `Exact.psi_linOp`, and `psiDotFn_eq_of_memLp_lt`!
      have hX2_du : toX2 a du dv =
          D.linOp ⟨toX2 a Uu Uv, hmDom⟩ + ((ys.eps ν ρ : ℝ) : ℂ) • toX2 a Uu Uv + toX2 a gu gv := by
        have k1 := memLp_add_mul (ys.eps ν ρ) mLU hUu_a
        have k2 := memLp_add_mul (ys.eps ν ρ) mLV hUv_a
        have hsum := toX2_add_smul 1 k1 k2 hgu_a hgv_a
        rw [Complex.ofReal_one, one_smul] at hsum
        rw [hLinOp, ← toX2_add_smul (ys.eps ν ρ) mLU mLV hUu_a hUv_a, ← hsum]
        simp only [one_mul]; rfl
      have hterm2 : (Φ.modes.Ψ k (y.β s) hβ (y.β s) (toX2 a du dv)).re =
          (S.eig k + ys.eps ν ρ) * S.psiFn k Uu Uv + S.psiFn k gu gv := by
        show (Φ.modes.psi k hβ (toX2 a du dv)).re = _
        rw [psi_eq_self Φ hβ hbs k, hX2_du, map_add, map_add, map_smul,
          Modes.psi_linOp S k ⟨toX2 a Uu Uv, hmDom⟩]
        simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
        show S.eig k * S.psiFn k Uu Uv + ys.eps ν ρ * S.psiFn k Uu Uv + S.psiFn k gu gv = _
        ring
      have hterm1 : (((y.β s * ys.speedE ν ρ) • deriv (Φ.modes.Ψ k (y.β s) hβ) (y.β s) (toX2 a Uu Uv))).re =
          ys.speedE ν ρ * psiDotFn Φ.PF (y.β s) k Uu Uv := by
        have hpd := (hpd_lt (y.β s) hβ b6 k Uu Uv ⟨a / 2, half_pos ha, half_lt_self ha, hUu_half, hUv_half⟩).2
        rw [hpd]
        unfold SmoothModes.psiDot
        simp only [smul_apply, smul_eq_mul, Complex.real_smul, Complex.re_ofReal_mul]
        ring
      refine (dapp.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [Complex.add_re, hterm1, hterm2]
      ring
    refine ⟨hUu_a, hUv_a, hgu_a, hgv_a, fun i _ => hderiv_all i, ?_⟩
    -- Unstable modes `j ∈ unstableModes`: quotient rule on `psiFn j (Uu, Uv) / J` + biorthogonality
    intro j hj
    have hj_ne_weak : j ≠ .weak := by
      fin_cases j <;> simp [unstableModes] at hj ⊢
    have hj_ne_amp : j ≠ .amp := by
      fin_cases j <;> simp [unstableModes] at hj ⊢
    -- Derivative of `factorJ`
    have hdJ : HasDerivAt (y.factorJ ν ρ s₀) (ys.eps ν ρ * y.factorJ ν ρ s₀ s) s := by
      have hint : IntervalIntegrable (fun r => (y.state r).eps ν ρ) volume s₀ s :=
        (hcε_cc.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le
      have hcontAt : ContinuousAt (fun r => (y.state r).eps ν ρ) s :=
        hcε_cc.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hsm : StronglyMeasurableAtFilter (fun r => (y.state r).eps ν ρ) (𝓝 s) volume :=
        (hcε_cc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      have hI := intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt
      exact (hI.exp).congr_deriv (mul_comm _ _)
    have hJs_pos : 0 < y.factorJ ν ρ s₀ s := Real.exp_pos _
    have hJs_ne : y.factorJ ν ρ s₀ s ≠ 0 := hJs_pos.ne'
    -- `S_t.psiFn j (remR t / J t) = S_t.psiFn j (U t) / J t` for all `t` near `s`!
    have hpsi_rem_eq : ∀ t (ht : βmin ≤ y.β t), β₉ ≤ y.β t →
        MemLp (fun x => ((y.state t).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) →
        MemLp (fun x => ((y.state t).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) →
        (Φ.PF.five (y.β t) ht).psiFn j
          (fun x => (y.state t).remRu Φ.PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
          (fun x => (y.state t).remRv Φ.PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
        (Φ.PF.five (y.β t) ht).psiFn j ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) /
          y.factorJ ν ρ s₀ t := by
      intro t ht hbt9 hUta hVta
      let St := Φ.PF.five (y.β t) ht
      let at' := refA ν (y.β t)
      have hat' : 0 < at' := (Φ.PF.coupled (y.β t) ht).ha
      obtain ⟨cwu, cwv⟩ := hcol_cl (y.β t) ht hbt9 .weak
      obtain ⟨cau, cav⟩ := hcol_cl (y.β t) ht hbt9 .amp
      have hwu : MemLp (fun x => (St.phiU .weak x : ℂ)) 2 (ouMeasure at') := memLp_complex (cwu.memLp0 hat')
      have hwv : MemLp (fun x => (St.phiV .weak x : ℂ)) 2 (ouMeasure at') := memLp_complex (cwv.memLp0 hat')
      have hau : MemLp (fun x => (St.phiU .amp x : ℂ)) 2 (ouMeasure at') := memLp_complex (cau.memLp0 hat')
      have hav : MemLp (fun x => (St.phiV .amp x : ℂ)) 2 (ouMeasure at') := memLp_complex (cav.memLp0 hat')
      let qw := (y.state t).modeQ Φ.PF ρ χ F T ht .weak
      let qa := (y.state t).modeQ Φ.PF ρ χ F T ht .amp
      have h1u : MemLp (fun x => (((y.state t).augUu ν ρ χ F x + (-qw) * St.phiU .weak x : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_add_mul (-qw) hUta hwu
      have h1v : MemLp (fun x => (((y.state t).augUv ν ρ χ T x + (-qw) * St.phiV .weak x : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_add_mul (-qw) hVta hwv
      have hru_eq : (y.state t).remRu Φ.PF ρ χ F T ht =
          fun x => ((y.state t).augUu ν ρ χ F x + (-qw) * St.phiU .weak x) + (-qa) * St.phiU .amp x := by
        funext x; unfold ChartState.remRu; dsimp only [St, qw, qa, ChartTraj.state]; ring
      have hrv_eq : (y.state t).remRv Φ.PF ρ χ F T ht =
          fun x => ((y.state t).augUv ν ρ χ T x + (-qw) * St.phiV .weak x) + (-qa) * St.phiV .amp x := by
        funext x; unfold ChartState.remRv; dsimp only [St, qw, qa, ChartTraj.state]; ring
      have hremu : MemLp (fun x => ((y.state t).remRu Φ.PF ρ χ F T ht x : ℂ)) 2 (ouMeasure at') := by
        rw [hru_eq]; exact memLp_add_mul (-qa) h1u hau
      have hremv : MemLp (fun x => ((y.state t).remRv Φ.PF ρ χ F T ht x : ℂ)) 2 (ouMeasure at') := by
        rw [hrv_eq]; exact memLp_add_mul (-qa) h1v hav
      have hdiv_eq : (fun x => (y.state t).remRu Φ.PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
          fun x => (y.factorJ ν ρ s₀ t)⁻¹ * (y.state t).remRu Φ.PF ρ χ F T ht x := by
        funext x; rw [div_eq_inv_mul]
      have hdiv_eq' : (fun x => (y.state t).remRv Φ.PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
          fun x => (y.factorJ ν ρ s₀ t)⁻¹ * (y.state t).remRv Φ.PF ρ χ F T ht x := by
        funext x; rw [div_eq_inv_mul]
      rw [hdiv_eq, hdiv_eq', psiFn_smul St j _ hremu hremv, hru_eq, hrv_eq,
        psiFn_add_smul St j (-qa) h1u h1v hau hav,
        psiFn_add_smul St j (-qw) hUta hVta hwu hwv,
        psiFn_phi_eq St j .weak, psiFn_phi_eq St j .amp,
        ite_eq_right hj_ne_weak, ite_eq_right hj_ne_amp]
      ring
    -- Apply quotient rule to `psiFn j (U t) / J t`
    have hd_quot := (hderiv_all j).div hdJ hJs_ne
    have hev_rem : (fun t => if ht : βmin ≤ y.β t then
          (Φ.PF.five (y.β t) ht).psiFn j
            (fun x => (y.state t).remRu Φ.PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).remRv Φ.PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
        else 0) =ᶠ[𝓝 s]
        fun t => (if ht : βmin ≤ y.β t then
            (Φ.PF.five (y.β t) ht).psiFn j ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)
          else 0) / y.factorJ ν ρ s₀ t := by
      filter_upwards [hmem_near, Icc_mem_nhds hs.1 hs.2] with t hm_t ht_cc
      have htβ : βmin ≤ y.β t := hβ₀_min.trans (hβ_all t ht_cc)
      have hbt9 : β₉ ≤ y.β t := by linarith [hβ_all t ht_cc]
      have hat : 0 < refA ν (y.β t) := (Φ.PF.coupled (y.β t) htβ).ha
      obtain ⟨hUt', hVt'⟩ := hm_t (refA ν (y.β t)) hat
      rw [dite_eq_left htβ, dite_eq_left htβ, hpsi_rem_eq t htβ hbt9 hUt' hVt']
    -- Now match the derivative value to the literal RHS!
    refine (hd_quot.congr_of_eventuallyEq hev_rem).congr_deriv ?_
    rw [dite_eq_left hβ]
    let Js := y.factorJ ν ρ s₀ s
    let barRu := fun x => ys.remRu Φ.PF ρ χ F T hβ x / Js
    let barRv := fun x => ys.remRv Φ.PF ρ χ F T hβ x / Js
    -- (a) `S.psiFn j barRu barRv = S.psiFn j Uu Uv / Js`
    have hbar_psi : S.psiFn j barRu barRv = S.psiFn j Uu Uv / Js :=
      hpsi_rem_eq s hβ b9 hUu_a hUv_a
    -- (b) `S.psiFn j dividedH_u' dividedH_v' = Js⁻¹ * (S.psiFn j gu gv - e * (q_w * S.psiFn j φ̇_w + q_a * S.psiFn j φ̇_a))`
    obtain ⟨cwu, cwv⟩ := hcol_cl (y.β s) hβ b9 .weak
    obtain ⟨cau, cav⟩ := hcol_cl (y.β s) hβ b9 .amp
    have hwu_a : MemLp (fun x => (S.phiU .weak x : ℂ)) 2 (ouMeasure a) := memLp_complex (cwu.memLp0 ha)
    have hwv_a : MemLp (fun x => (S.phiV .weak x : ℂ)) 2 (ouMeasure a) := memLp_complex (cwv.memLp0 ha)
    have hau_a : MemLp (fun x => (S.phiU .amp x : ℂ)) 2 (ouMeasure a) := memLp_complex (cau.memLp0 ha)
    have hav_a : MemLp (fun x => (S.phiV .amp x : ℂ)) 2 (ouMeasure a) := memLp_complex (cav.memLp0 ha)
    have hwu_h : MemLp (fun x => (S.phiU .weak x : ℂ)) 2 (ouMeasure (a / 2)) := memLp_complex (cwu.memLp0 (half_pos ha))
    have hwv_h : MemLp (fun x => (S.phiV .weak x : ℂ)) 2 (ouMeasure (a / 2)) := memLp_complex (cwv.memLp0 (half_pos ha))
    have hau_h : MemLp (fun x => (S.phiU .amp x : ℂ)) 2 (ouMeasure (a / 2)) := memLp_complex (cau.memLp0 (half_pos ha))
    have hav_h : MemLp (fun x => (S.phiV .amp x : ℂ)) 2 (ouMeasure (a / 2)) := memLp_complex (cav.memLp0 (half_pos ha))
    obtain ⟨-, hpd_wu, hpd_wv, -, -, -⟩ := hphiD (y.β s) hβ b3 .weak
    obtain ⟨-, hpd_au, hpd_av, -, -, -⟩ := hphiD (y.β s) hβ b3 .amp
    have hH_psi : S.psiFn j (dividedH_u' Φ.PF ρ χ F T y (Icc s₀ S₁) s₀ s hβ)
        (dividedH_v' Φ.PF ρ χ F T y (Icc s₀ S₁) s₀ s hβ) =
        Js⁻¹ * (S.psiFn j gu gv -
          ys.speedE ν ρ * (ys.modeQ Φ.PF ρ χ F T hβ .weak *
              S.psiFn j (phiDotU Φ.PF (y.β s) .weak) (phiDotV Φ.PF (y.β s) .weak) +
            ys.modeQ Φ.PF ρ χ F T hβ .amp *
              S.psiFn j (phiDotU Φ.PF (y.β s) .amp) (phiDotV Φ.PF (y.β s) .amp))) := by
      -- Unfold `centralModes = {.weak, .amp}` cleanly into linear combinations of `MemLp a` functions!
      have hpair_sum : ∀ (f : ModeIdx → ℝ), ∑ i ∈ centralModes, f i = f .weak + f .amp := fun f => by
        rw [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      let e := ys.speedE ν ρ
      let qw := ys.modeQ Φ.PF ρ χ F T hβ .weak
      let qa := ys.modeQ Φ.PF ρ χ F T hβ .amp
      let c1w := S.psiFn .weak gu gv + e * psiDotFn Φ.PF (y.β s) .weak (ys.remRu Φ.PF ρ χ F T hβ) (ys.remRv Φ.PF ρ χ F T hβ) -
        e * (qw * S.psiFn .weak (phiDotU Φ.PF (y.β s) .weak) (phiDotV Φ.PF (y.β s) .weak) +
             qa * S.psiFn .weak (phiDotU Φ.PF (y.β s) .amp) (phiDotV Φ.PF (y.β s) .amp))
      let c1a := S.psiFn .amp gu gv + e * psiDotFn Φ.PF (y.β s) .amp (ys.remRu Φ.PF ρ χ F T hβ) (ys.remRv Φ.PF ρ χ F T hβ) -
        e * (qw * S.psiFn .amp (phiDotU Φ.PF (y.β s) .weak) (phiDotV Φ.PF (y.β s) .weak) +
             qa * S.psiFn .amp (phiDotU Φ.PF (y.β s) .amp) (phiDotV Φ.PF (y.β s) .amp))
      have hHu_rw : dividedH_u' Φ.PF ρ χ F T y (Icc s₀ S₁) s₀ s hβ =
          fun x => Js⁻¹ * ((((gu x + (-e * qw) * phiDotU Φ.PF (y.β s) .weak x) +
              (-e * qa) * phiDotU Φ.PF (y.β s) .amp x) + (-c1w) * S.phiU .weak x) +
              (-c1a) * S.phiU .amp x) := by
        funext x
        unfold dividedH_u' projPhiDotU
        simp only [hpair_sum]
        dsimp only [Js, e, qw, qa, c1w, c1a, gu, gv, ys, S]
        ring
      have hHv_rw : dividedH_v' Φ.PF ρ χ F T y (Icc s₀ S₁) s₀ s hβ =
          fun x => Js⁻¹ * ((((gv x + (-e * qw) * phiDotV Φ.PF (y.β s) .weak x) +
              (-e * qa) * phiDotV Φ.PF (y.β s) .amp x) + (-c1w) * S.phiV .weak x) +
              (-c1a) * S.phiV .amp x) := by
        funext x
        unfold dividedH_v' projPhiDotV
        simp only [hpair_sum]
        dsimp only [Js, e, qw, qa, c1w, c1a, gu, gv, ys, S]
        ring
      have m1u := memLp_add_mul (-e * qw) hgu_a hpd_wu
      have m1v := memLp_add_mul (-e * qw) hgv_a hpd_wv
      have m2u := memLp_add_mul (-e * qa) m1u hpd_au
      have m2v := memLp_add_mul (-e * qa) m1v hpd_av
      have m3u := memLp_add_mul (-c1w) m2u hwu_a
      have m3v := memLp_add_mul (-c1w) m2v hwv_a
      have m4u := memLp_add_mul (-c1a) m3u hau_a
      have m4v := memLp_add_mul (-c1a) m3v hav_a
      rw [hHu_rw, hHv_rw, psiFn_smul S j Js⁻¹ m4u m4v,
        psiFn_add_smul S j (-c1a) m3u m3v hau_a hav_a,
        psiFn_add_smul S j (-c1w) m2u m2v hwu_a hwv_a,
        psiFn_add_smul S j (-e * qa) m1u m1v hpd_au hpd_av,
        psiFn_add_smul S j (-e * qw) hgu_a hgv_a hpd_wu hpd_wv,
        psiFn_phi_eq S j .weak, psiFn_phi_eq S j .amp,
        ite_eq_right hj_ne_weak, ite_eq_right hj_ne_amp]
      ring
    -- (c) `psiDotFn j barRu barRv` via strict-`a / 2 < a` linearity + moving biorthogonality!
    have hbar_pdot : psiDotFn Φ.PF (y.β s) j barRu barRv =
        Js⁻¹ * (psiDotFn Φ.PF (y.β s) j Uu Uv +
          ys.modeQ Φ.PF ρ χ F T hβ .weak *
            S.psiFn j (phiDotU Φ.PF (y.β s) .weak) (phiDotV Φ.PF (y.β s) .weak) +
          ys.modeQ Φ.PF ρ χ F T hβ .amp *
            S.psiFn j (phiDotU Φ.PF (y.β s) .amp) (phiDotV Φ.PF (y.β s) .amp)) := by
      let qw := ys.modeQ Φ.PF ρ χ F T hβ .weak
      let qa := ys.modeQ Φ.PF ρ χ F T hβ .amp
      have hbar_u_eq : barRu = fun x => Js⁻¹ * ((Uu x + (-qw) * S.phiU .weak x) + (-qa) * S.phiU .amp x) := by
        funext x; dsimp only [barRu, Uu, S, qw, qa, Js, ys]; unfold ChartState.remRu; dsimp only [ChartTraj.state]; rw [div_eq_inv_mul]; ring
      have hbar_v_eq : barRv = fun x => Js⁻¹ * ((Uv x + (-qw) * S.phiV .weak x) + (-qa) * S.phiV .amp x) := by
        funext x; dsimp only [barRv, Uv, S, qw, qa, Js, ys]; unfold ChartState.remRv; dsimp only [ChartTraj.state]; rw [div_eq_inv_mul]; ring
      have m_uw_h := memLp_add_mul (-qw) hUu_half hwu_h
      have m_vw_h := memLp_add_mul (-qw) hUv_half hwv_h
      have m_ru_h := memLp_add_mul (-qa) m_uw_h hau_h
      have m_rv_h := memLp_add_mul (-qa) m_vw_h hav_h
      have m_bu_h : MemLp (fun x => (barRu x : ℂ)) 2 (ouMeasure (a / 2)) := by
        rw [hbar_u_eq]
        exact (m_ru_h.const_mul (Js⁻¹ : ℂ)).ae_eq (ae_of_all _ fun x => by push_cast; rfl)
      have m_bv_h : MemLp (fun x => (barRv x : ℂ)) 2 (ouMeasure (a / 2)) := by
        rw [hbar_v_eq]
        exact (m_rv_h.const_mul (Js⁻¹ : ℂ)).ae_eq (ae_of_all _ fun x => by push_cast; rfl)
      have m_uw_a := memLp_add_mul (-qw) hUu_a hwu_a
      have m_vw_a := memLp_add_mul (-qw) hUv_a hwv_a
      have m_ru_a := memLp_add_mul (-qa) m_uw_a hau_a
      have m_rv_a := memLp_add_mul (-qa) m_vw_a hav_a
      have hX2_bar : toX2 a barRu barRv =
          (Js⁻¹ : ℂ) • (toX2 a Uu Uv + ((-qw : ℝ) : ℂ) • toX2 a (S.phiU .weak) (S.phiV .weak) +
            ((-qa : ℝ) : ℂ) • toX2 a (S.phiU .amp) (S.phiV .amp)) := by
        have h0a : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a) := MemLp.zero
        have h0a' : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
          convert h0a using 1
        have hsm := toX2_add_smul Js⁻¹ h0a' h0a' m_ru_a m_rv_a
        have hz : toX2 a (fun _ => 0) (fun _ => 0) = 0 :=
          Prod.ext (by show R10.toLpOU a (0 : ℝ → ℂ) = 0; rw [R10.toLpOU_eq_of_memLp h0a]; exact MemLp.toLp_zero h0a)
            (by show R10.toLpOU a (0 : ℝ → ℂ) = 0; rw [R10.toLpOU_eq_of_memLp h0a]; exact MemLp.toLp_zero h0a)
        rw [hz, zero_add] at hsm
        have hsm' : toX2 a barRu barRv = (Js⁻¹ : ℂ) • toX2 a
            (fun x => (Uu x + (-qw) * S.phiU .weak x) + (-qa) * S.phiU .amp x)
            (fun x => (Uv x + (-qw) * S.phiV .weak x) + (-qa) * S.phiV .amp x) := by
          rw [hbar_u_eq, hbar_v_eq]; simpa using hsm
        rw [hsm', toX2_add_smul (-qa) m_uw_a m_vw_a hau_a hav_a,
          toX2_add_smul (-qw) hUu_a hUv_a hwu_a hwv_a]
      have hpd_bar := (hpd_lt (y.β s) hβ b6 j barRu barRv ⟨a / 2, half_pos ha, half_lt_self ha, m_bu_h, m_bv_h⟩).2
      have hpd_U := (hpd_lt (y.β s) hβ b6 j Uu Uv ⟨a / 2, half_pos ha, half_lt_self ha, hUu_half, hUv_half⟩).2
      have hpd_w := (hpd_lt (y.β s) hβ b6 j (S.phiU .weak) (S.phiV .weak) ⟨a / 2, half_pos ha, half_lt_self ha, hwu_h, hwv_h⟩).2
      have hpd_a := (hpd_lt (y.β s) hβ b6 j (S.phiU .amp) (S.phiV .amp) ⟨a / 2, half_pos ha, half_lt_self ha, hau_h, hav_h⟩).2
      have hbio_w := (hpd_alg (y.β s) hβ b4 j).1 .weak
      have hbio_a := (hpd_alg (y.β s) hβ b4 j).1 .amp
      rw [hpd_bar, hX2_bar, map_smul, map_add, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have e1 : ((Φ.modes.psiDot j hβ) (toX2 a Uu Uv)).re = psiDotFn Φ.PF (y.β s) j Uu Uv := hpd_U.symm
      have e2 : ((Φ.modes.psiDot j hβ) (toX2 a (S.phiU .weak) (S.phiV .weak))).re =
          -S.psiFn j (phiDotU Φ.PF (y.β s) .weak) (phiDotV Φ.PF (y.β s) .weak) := hpd_w.symm.trans hbio_w
      have e3 : ((Φ.modes.psiDot j hβ) (toX2 a (S.phiU .amp) (S.phiV .amp))).re =
          -S.psiFn j (phiDotU Φ.PF (y.β s) .amp) (phiDotV Φ.PF (y.β s) .amp) := hpd_a.symm.trans hbio_a
      rw [e1, e2, e3]
      dsimp only [qw, qa]
      ring
    -- Final algebraic identity: `ε * q_j` cancels in the quotient rule, `e * q_i * ψ_j(φ̇_i)` cancels between `H` and `ψ̇_j`!
    rw [hbar_psi, hH_psi, hbar_pdot]
    dsimp only [Js]
    field_simp [hJs_ne]
    ring

/-- **Headline M2 theorem (N1)**: S12-repaired `mode_classical_C1_final Φ.PF` for `Φ : FinalData ν wPin`. -/
theorem mode_classical_C1_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    mode_classical_C1_final Φ.PF :=
  mode_classical_C1_pack (SmoothPack.ofFinal Φ)

end ThermoBlowup.Dyn.Final.M
