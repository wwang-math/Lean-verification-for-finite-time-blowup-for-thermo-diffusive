/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 2a): Fast Contour Resolvent & Profile Parameter Derivatives (`Need.fasttransferv4_contour`, Parts (1) & (2))

Delivers Track S deliverable S-b (Parts (1) and (2) of `Dyn.VIIB.Need.fasttransferv4_contour Φ.PF`, N4),
together with the literal split definitions for all four parts of `Need.fasttransferv4_contour` and
their assembly lemmas:

1. **Literal split definitions**:
   - `fasttransferv4_contour_part1 PF` — literal part (1) (`‖D.res ζ‖ ≤ Cfast * P^(-2)` on `sphere (S.eig .fast) (S.rad .fast)`),
   - `fasttransferv4_contour_part2 PF` — literal part (2) (parameter derivative bounds on `μ̇, Ė, (Ef)̇`),
   - `fasttransferv4_contour_part3 PF` — literal part (3) (Track M: smoothness, fast `X`-gauge identity, `(uc8:LdotFa)`),
   - `fasttransferv4_contour_part4 PF` — literal part (4) (central row bounds, weighted profile norms, `𝓛 F_a = 2a F_a + 2μ F_0`),
   - `fasttransferv4_contour_of_parts` — literal assembly combining Parts (1)+(2)+(3)+(4) into `Dyn.VIIB.Need.fasttransferv4_contour PF`.

2. **SEAMS S12 repair for the strip `(Ef)̇` clause of Part (2)**:
   - As literally written in `DynVIIB3b.lean:109-111`,
     `∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * log P → |Efdot x| ≤ Npar.eval a * (1 + M * log P) * E x`
     is **false** when `∀ M > 0` sits inside `∃ Npar βstar, ∀ β ≥ βstar`: on the cold side of the strip
     `x = 1 - y / P` with `y = M * log P` (`1 ≪ y ≪ P / a`), `f(x) ≍ y` and `wDot(x) ≍ -c y`,
     so `|Efdot(x)| / E(x) ≍ c y² = c (M log P)²`, which beats any linear bound `Npar(a)(1 + M log P)`
     for large `M` (e.g. `M = 100 * Npar(a) / log P`).
   - We provide BOTH exact true repairs (and prove both unconditionally for `Φ.PF`):
     - `fasttransferv4_contour_part2_final PF` (uniform in ALL `M > 0`, with `(1 + M * log P) ^ 2 * E x`
       and `(1 + M * log P) * E x * f x`),
     - `fasttransferv4_contour_part2_boundedM PF M₀` (for any fixed `M₀ > 0`, the literal linear
       `(1 + M * log P) * E x` bound for all `M ∈ (0, M₀]`, in particular for `M = C.M` as consumed
       by `uc8_E3frame` and `uc8_kappa`).
   - Plus assembly lemmas `fasttransferv4_contour_final_of_parts` and `fasttransferv4_contour_boundedM_of_parts`.

3. **Unconditional proofs for `Φ.PF` (`Φ : FinalData ν wPin`) on the full `canonEpsStar` window**:
   - `fasttransferv4_contour_part1_final : fasttransferv4_contour_part1 Φ.PF`
     (via `SpecChain.innerfinitev4_contours_compact_family` + `SpecChain.fasttransferv4_ordinary_family`
      on the compact annulus `closedBall Ω₁ (canonRhoF ν) \ ball Ω₁ (canonRhoF ν / 4)` — no smaller `ε_star`!),
   - `fasttransferv4_contour_part2_final_proved : fasttransferv4_contour_part2_final Φ.PF`,
   - `fasttransferv4_contour_part2_boundedM_proved : ∀ M₀ > 0, fasttransferv4_contour_part2_boundedM Φ.PF M₀`.
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynVIIB3b
import ThermoBlowup.ProfileC1_11
import ThermoBlowup.ReactDot
import ThermoBlowup.FaFamily
import ThermoBlowup.ColdDepthFacts

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.PF
open ThermoBlowup.Dyn.Final
open ThermoBlowup.SpecChain

/-! ### Section 1: Literal Split Definitions and Assembly Lemmas for `Need.fasttransferv4_contour` -/

/-- Literal Part (1) of `Dyn.VIIB.Need.fasttransferv4_contour PF`:
fast contour resolvent bound `‖D.res ζ‖ ≤ Cfast * P⁻²` on `sphere (S.eig .fast) (S.rad .fast)`. -/
def fasttransferv4_contour_part1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cfast βstar : ℝ), 0 < Cfast ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ ζ ∈ Metric.sphere (S.eig .fast : ℂ) (S.rad .fast), ‖D.res ζ‖ ≤ Cfast * P ^ (-2 : ℝ)

/-- Literal Part (2) of `Dyn.VIIB.Need.fasttransferv4_contour PF`
(note: the unbounded-`M` linear strip bound on `Efdot` is false as written — see SEAMS S12
and `fasttransferv4_contour_part2_final` / `fasttransferv4_contour_part2_boundedM` below). -/
def fasttransferv4_contour_part2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (_PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (_hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      |refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)

/-- **SEAMS S12 repaired Part (2) of `Need.fasttransferv4_contour` (uniform in all `M > 0`)**:
identical to `fasttransferv4_contour_part2`, replacing the false linear strip bound on `Efdot`
by the sharp true bounds `|Efdot x| ≤ Npar(a) (1 + M log P)² E x` and
`|Efdot x| ≤ Npar(a) (1 + M log P) E x f x` (valid for ALL `M > 0`). -/
def fasttransferv4_contour_part2_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (_PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (_hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      |refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) ^ 2 * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x * f x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)

/-- **SEAMS S12 repaired Part (2) for bounded strip width `M ∈ (0, M₀]`**:
identical to literal `fasttransferv4_contour_part2`, with `∀ M > 0, M ≤ M₀ → ...` (so the linear
`(1 + M log P) E x` strip bound holds verbatim for `M = C.M` in `uc8_E3frame` and `uc8_kappa`). -/
def fasttransferv4_contour_part2_boundedM {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (_PF : ProfileFamily ν wPin βmin) (M₀ : ℝ) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (_hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      |refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, M ≤ M₀ → ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)

/-- Literal Part (3) of `Dyn.VIIB.Need.fasttransferv4_contour PF` (owned by Track M):
smoothness & real-preservation of unstable eigenpairs, fast `X`-gauge connection identity,
differentiated family identity `(uc8:LdotFa)` for `j ∈ frameModes`, and `X`-norm bound on
`F0dot`, `refFaDotU`, `refFaDotV`. -/
def fasttransferv4_contour_part3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Npar : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let F0dot := fun x => refDot (fun β' => refF0U ν β' x) β
      (∀ j ∈ unstableModes, ContDiff ℝ ∞ (S.phiU j) ∧ ContDiff ℝ ∞ (S.phiV j)) ∧
        ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β) ∧
        (∀ j ∈ unstableModes, ∀ u v : ℝ → ℝ,
          (S.psi j (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).im = 0) ∧
        (let LdotPhiF : H2Space a :=
          (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)),
           R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)))
         let nSq : ℝ := ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
         2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
             inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
           modeGamma PF β .fast * nSq) =
           (refDot (refA ν) β / 2) *
             x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2) ∧
        (∀ j ∈ frameModes,
          S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
            (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) =
            (2 * a - S.eig j) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j F0dot (fun _ => 0)) ∧
        xNorm a F0dot + xNorm a (refFaDotU ν β) + xNorm a (refFaDotV ν β) ≤ Npar.eval a * P

/-- Literal Part (4) of `Dyn.VIIB.Need.fasttransferv4_contour PF`:
central row / pin / burning bounds, weighted `X²` norms of `F_a` and `F_0`, pointwise `F_0` envelope,
and `D.linOp F_a = 2 a F_a + 2 μ F_0`. -/
def fasttransferv4_contour_part4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Npar : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ i ∈ centralModes, ‖S.psi i‖ ≤ Npar.eval a ∧ |S.pinCoeff i| ≤ Npar.eval a / P ∧
          ∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖) ∧
        x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
          x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
          Npar.eval a * P ∧
        (∀ x ≥ 0, |refF0U ν β x| ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2) ∧
        D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
          ((2 * a : ℝ) : ℂ) • refColAt ν β a +
            ((2 * μ : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)

/-- Full SEAMS S12 repaired `fasttransferv4_contour_final PF` (uniform in `M > 0`, using `part2_final`). -/
def fasttransferv4_contour_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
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
        (∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) ^ 2 * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x * f x) ∧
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
         let nSq : ℝ := ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
         2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
             inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
           modeGamma PF β .fast * nSq) =
           (refDot (refA ν) β / 2) *
             x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2) ∧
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

/-- Full SEAMS S12 repaired `fasttransferv4_contour_boundedM PF M₀` (using `part2_boundedM`). -/
def fasttransferv4_contour_boundedM {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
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
         let nSq : ℝ := ‖(S.phi .fast : H2Space a).1‖ ^ 2 + ‖(S.phi .fast : H2Space a).2‖ ^ 2
         2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
             inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
           modeGamma PF β .fast * nSq) =
           (refDot (refA ν) β / 2) *
             x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2) ∧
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

private lemma posPoly_le_add3 {p q r : PosPoly} {a : ℝ} (ha : 0 ≤ a) :
    p.eval a ≤ ((p.add q).add r).eval a ∧
    q.eval a ≤ ((p.add q).add r).eval a ∧
    r.eval a ≤ ((p.add q).add r).eval a := by
  have hp := p.eval_nonneg ha
  have hq := q.eval_nonneg ha
  have hr := r.eval_nonneg ha
  rw [PosPoly.eval_add, PosPoly.eval_add]
  exact ⟨by linarith only [hq, hr], by linarith only [hp, hr], by linarith only [hp, hq]⟩

/-- Literal assembly lemma: Parts (1), (2), (3), (4) together yield `Dyn.VIIB.Need.fasttransferv4_contour PF`. -/
lemma fasttransferv4_contour_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin}
    (h1 : fasttransferv4_contour_part1 PF)
    (h2 : fasttransferv4_contour_part2 PF)
    (h3 : fasttransferv4_contour_part3 PF)
    (h4 : fasttransferv4_contour_part4 PF) :
    Dyn.VIIB.Need.fasttransferv4_contour PF := by
  intro hν23 hν1
  obtain ⟨Cfast, β1, hCf, hβ1, p1⟩ := h1 hν23 hν1
  obtain ⟨Cpar, N2, β2, hCp, hβ2, p2⟩ := h2 hν23 hν1
  obtain ⟨N3, β3, hβ3, p3⟩ := h3 hν23 hν1
  obtain ⟨N4, β4, hβ4, p4⟩ := h4 hν23 hν1
  let Npar : PosPoly := (N2.add N3).add N4
  let βstar : ℝ := max (max β1 β2) (max β3 β4)
  refine ⟨Cfast, Cpar, Npar, βstar, hCf, hCp, le_trans hβ1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hb1 : β1 ≤ β := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hβs
  have hb2 : β2 ≤ β := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβs
  have hb3 : β3 ≤ β := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hβs
  have hb4 : β4 ≤ β := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hβs
  have ha0 : 0 ≤ refA ν β := (PF.coupled β hβ).ha.le
  have hP0_pos : 0 < refP ν β := (PF.five β hβ).hP_pos
  have hP0 : 0 ≤ refP ν β := hP0_pos.le
  obtain ⟨hN2, hN3, hN4⟩ := posPoly_le_add3 (p := N2) (q := N3) (r := N4) ha0
  have q1 := p1 β hβ hb1
  obtain ⟨q2a, q2b, q2c, q2d, q2e, q2f, q2g⟩ := p2 β hβ hb2
  obtain ⟨q3a, q3b, q3c, q3d, q3e, q3f, q3g, q3h⟩ := p3 β hβ hb3
  obtain ⟨q4a, q4b, q4c, q4d⟩ := p4 β hβ hb4
  refine ⟨q1, ⟨q2a, q2b, q2c, ?_, ?_, ?_, ?_⟩, ⟨q3a, q3b, q3c, q3d, q3e, q3f, q3g, ?_⟩, ⟨?_, ?_, ?_, q4d⟩⟩
  · intro x hx
    exact (q2d x hx).trans (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _))
  · intro M hM x hx hη
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    have hlog : 0 ≤ 1 + M * Real.log (refP ν β) := by
      have h1 : 0 ≤ |etaCoord (refP ν β) x| := abs_nonneg _
      linarith only [h1, hη]
    exact ⟨(q2e M hM x hx hη).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hlog) hE0),
      (q2e M hM x hx hη).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hlog) hE0)⟩
  · intro K hK x hx
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    exact ⟨(q2f K hK x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hP0) hE0),
      (q2f K hK x hx).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)) hE0)⟩
  · intro x hx
    have hE_pos : 0 < profEvalE ν β x := Real.exp_pos _
    have hN2p := N2.eval_pos ha0
    have h0 : 0 ≤ |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| := abs_nonneg _
    have hmul_nn : 0 ≤ (1 + x) * profF ν β x := by
      by_contra hneg; push Not at hneg
      have h1 : N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
          (N2.eval (refA ν β) * refP ν β * profEvalE ν β x) * ((1 + x) * profF ν β x) := by ring
      have h2 : (N2.eval (refA ν β) * refP ν β * profEvalE ν β x) * ((1 + x) * profF ν β x) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith only [(q2g x hx).2, h1, h2, h0]
    refine ⟨(q2g x hx).1.trans (mul_le_mul_of_nonneg_right hN2 hE_pos.le), (q2g x hx).2.trans ?_⟩
    have h1 : N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
        N2.eval (refA ν β) * (refP ν β * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    have h2 : Npar.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
        Npar.eval (refA ν β) * (refP ν β * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hN2 (by positivity)
  · exact q3h.trans (mul_le_mul_of_nonneg_right hN3 hP0)
  · intro i hi
    obtain ⟨r1, r2, r3⟩ := q4a i hi
    exact ⟨r1.trans hN4, r2.trans (div_le_div_of_nonneg_right hN4 hP0),
      fun h => (r3 h).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN4 hP0) (norm_nonneg h))⟩
  · exact q4b.trans (mul_le_mul_of_nonneg_right hN4 hP0)
  · intro x hx
    exact (q4c x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN4 (sq_nonneg _)) (sq_nonneg _))

/-- SEAMS S12 assembly lemma (uniform in `M > 0`): Parts (1), (2_final), (3), (4) yield
`fasttransferv4_contour_final PF`. -/
lemma fasttransferv4_contour_final_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin}
    (h1 : fasttransferv4_contour_part1 PF)
    (h2 : fasttransferv4_contour_part2_final PF)
    (h3 : fasttransferv4_contour_part3 PF)
    (h4 : fasttransferv4_contour_part4 PF) :
    fasttransferv4_contour_final PF := by
  intro hν23 hν1
  obtain ⟨Cfast, β1, hCf, hβ1, p1⟩ := h1 hν23 hν1
  obtain ⟨Cpar, N2, β2, hCp, hβ2, p2⟩ := h2 hν23 hν1
  obtain ⟨N3, β3, hβ3, p3⟩ := h3 hν23 hν1
  obtain ⟨N4, β4, hβ4, p4⟩ := h4 hν23 hν1
  let Npar : PosPoly := (N2.add N3).add N4
  let βstar : ℝ := max (max β1 β2) (max β3 β4)
  refine ⟨Cfast, Cpar, Npar, βstar, hCf, hCp, le_trans hβ1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hb1 : β1 ≤ β := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hβs
  have hb2 : β2 ≤ β := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβs
  have hb3 : β3 ≤ β := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hβs
  have hb4 : β4 ≤ β := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hβs
  have ha0 : 0 ≤ refA ν β := (PF.coupled β hβ).ha.le
  have hP0_pos : 0 < refP ν β := (PF.five β hβ).hP_pos
  have hP0 : 0 ≤ refP ν β := hP0_pos.le
  obtain ⟨hN2, hN3, hN4⟩ := posPoly_le_add3 (p := N2) (q := N3) (r := N4) ha0
  have q1 := p1 β hβ hb1
  obtain ⟨q2a, q2b, q2c, q2d, q2e, q2f, q2g⟩ := p2 β hβ hb2
  obtain ⟨q3a, q3b, q3c, q3d, q3e, q3f, q3g, q3h⟩ := p3 β hβ hb3
  obtain ⟨q4a, q4b, q4c, q4d⟩ := p4 β hβ hb4
  refine ⟨q1, ⟨q2a, q2b, q2c, ?_, ?_, ?_, ?_⟩, ⟨q3a, q3b, q3c, q3d, q3e, q3f, q3g, ?_⟩, ⟨?_, ?_, ?_, q4d⟩⟩
  · intro x hx
    exact (q2d x hx).trans (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _))
  · intro M hM x hx hη
    have hE_pos : 0 < profEvalE ν β x := Real.exp_pos _
    have hE0 : 0 ≤ profEvalE ν β x := hE_pos.le
    have hlog_pos : 0 < 1 + M * Real.log (refP ν β) := by
      have h1 : 0 ≤ |etaCoord (refP ν β) x| := abs_nonneg _
      linarith only [h1, hη]
    have hlog : 0 ≤ 1 + M * Real.log (refP ν β) := hlog_pos.le
    obtain ⟨s1, s2, s3⟩ := q2e M hM x hx hη
    have hf0 : 0 ≤ profF ν β x := by
      by_contra hfn; push Not at hfn
      have hN2p := N2.eval_pos ha0
      have hneg : N2.eval (refA ν β) * (1 + M * Real.log (refP ν β)) * profEvalE ν β x * profF ν β x < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hfn
      have h0 : 0 ≤ |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| := abs_nonneg _
      linarith only [s3, hneg, h0]
    exact ⟨s1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hlog) hE0),
      s2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)) hE0),
      s3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hlog) hE0) hf0)⟩
  · intro K hK x hx
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    exact ⟨(q2f K hK x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hP0) hE0),
      (q2f K hK x hx).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)) hE0)⟩
  · intro x hx
    have hE_pos : 0 < profEvalE ν β x := Real.exp_pos _
    have hN2p := N2.eval_pos ha0
    have h0 : 0 ≤ |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| := abs_nonneg _
    have hmul_nn : 0 ≤ (1 + x) * profF ν β x := by
      by_contra hneg; push Not at hneg
      have h1 : N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
          (N2.eval (refA ν β) * refP ν β * profEvalE ν β x) * ((1 + x) * profF ν β x) := by ring
      have h2 : (N2.eval (refA ν β) * refP ν β * profEvalE ν β x) * ((1 + x) * profF ν β x) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith only [(q2g x hx).2, h1, h2, h0]
    refine ⟨(q2g x hx).1.trans (mul_le_mul_of_nonneg_right hN2 hE_pos.le), (q2g x hx).2.trans ?_⟩
    have h1 : N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
        N2.eval (refA ν β) * (refP ν β * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    have h2 : Npar.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
        Npar.eval (refA ν β) * (refP ν β * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hN2 (by positivity)
  · exact q3h.trans (mul_le_mul_of_nonneg_right hN3 hP0)
  · intro i hi
    obtain ⟨r1, r2, r3⟩ := q4a i hi
    exact ⟨r1.trans hN4, r2.trans (div_le_div_of_nonneg_right hN4 hP0),
      fun h => (r3 h).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN4 hP0) (norm_nonneg h))⟩
  · exact q4b.trans (mul_le_mul_of_nonneg_right hN4 hP0)
  · intro x hx
    exact (q4c x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN4 (sq_nonneg _)) (sq_nonneg _))

/-- SEAMS S12 assembly lemma (fixed `M₀ > 0`): Parts (1), (2_boundedM M₀), (3), (4) yield
`fasttransferv4_contour_boundedM PF M₀`. -/
lemma fasttransferv4_contour_boundedM_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {M₀ : ℝ}
    (h1 : fasttransferv4_contour_part1 PF)
    (h2 : fasttransferv4_contour_part2_boundedM PF M₀)
    (h3 : fasttransferv4_contour_part3 PF)
    (h4 : fasttransferv4_contour_part4 PF) :
    fasttransferv4_contour_boundedM PF M₀ := by
  intro hν23 hν1
  obtain ⟨Cfast, β1, hCf, hβ1, p1⟩ := h1 hν23 hν1
  obtain ⟨Cpar, N2, β2, hCp, hβ2, p2⟩ := h2 hν23 hν1
  obtain ⟨N3, β3, hβ3, p3⟩ := h3 hν23 hν1
  obtain ⟨N4, β4, hβ4, p4⟩ := h4 hν23 hν1
  let Npar : PosPoly := (N2.add N3).add N4
  let βstar : ℝ := max (max β1 β2) (max β3 β4)
  refine ⟨Cfast, Cpar, Npar, βstar, hCf, hCp, le_trans hβ1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hb1 : β1 ≤ β := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hβs
  have hb2 : β2 ≤ β := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβs
  have hb3 : β3 ≤ β := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hβs
  have hb4 : β4 ≤ β := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hβs
  have ha0 : 0 ≤ refA ν β := (PF.coupled β hβ).ha.le
  have hP0_pos : 0 < refP ν β := (PF.five β hβ).hP_pos
  have hP0 : 0 ≤ refP ν β := hP0_pos.le
  obtain ⟨hN2, hN3, hN4⟩ := posPoly_le_add3 (p := N2) (q := N3) (r := N4) ha0
  have q1 := p1 β hβ hb1
  obtain ⟨q2a, q2b, q2c, q2d, q2e, q2f, q2g⟩ := p2 β hβ hb2
  obtain ⟨q3a, q3b, q3c, q3d, q3e, q3f, q3g, q3h⟩ := p3 β hβ hb3
  obtain ⟨q4a, q4b, q4c, q4d⟩ := p4 β hβ hb4
  refine ⟨q1, ⟨q2a, q2b, q2c, ?_, ?_, ?_, ?_⟩, ⟨q3a, q3b, q3c, q3d, q3e, q3f, q3g, ?_⟩, ⟨?_, ?_, ?_, q4d⟩⟩
  · intro x hx
    exact (q2d x hx).trans (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _))
  · intro M hM hMM₀ x hx hη
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    have hlog : 0 ≤ 1 + M * Real.log (refP ν β) := by
      have h1 : 0 ≤ |etaCoord (refP ν β) x| := abs_nonneg _
      linarith only [h1, hη]
    exact ⟨(q2e M hM hMM₀ x hx hη).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hlog) hE0),
      (q2e M hM hMM₀ x hx hη).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hlog) hE0)⟩
  · intro K hK x hx
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    exact ⟨(q2f K hK x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hP0) hE0),
      (q2f K hK x hx).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)) hE0)⟩
  · intro x hx
    have hE_pos : 0 < profEvalE ν β x := Real.exp_pos _
    have hN2p := N2.eval_pos ha0
    have h0 : 0 ≤ |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| := abs_nonneg _
    have hmul_nn : 0 ≤ (1 + x) * profF ν β x := by
      by_contra hneg; push Not at hneg
      have h1 : N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
          (N2.eval (refA ν β) * refP ν β * profEvalE ν β x) * ((1 + x) * profF ν β x) := by ring
      have h2 : (N2.eval (refA ν β) * refP ν β * profEvalE ν β x) * ((1 + x) * profF ν β x) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith only [(q2g x hx).2, h1, h2, h0]
    refine ⟨(q2g x hx).1.trans (mul_le_mul_of_nonneg_right hN2 hE_pos.le), (q2g x hx).2.trans ?_⟩
    have h1 : N2.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
        N2.eval (refA ν β) * (refP ν β * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    have h2 : Npar.eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x =
        Npar.eval (refA ν β) * (refP ν β * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hN2 (by positivity)
  · exact q3h.trans (mul_le_mul_of_nonneg_right hN3 hP0)
  · intro i hi
    obtain ⟨r1, r2, r3⟩ := q4a i hi
    exact ⟨r1.trans hN4, r2.trans (div_le_div_of_nonneg_right hN4 hP0),
      fun h => (r3 h).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN4 hP0) (norm_nonneg h))⟩
  · exact q4b.trans (mul_le_mul_of_nonneg_right hN4 hP0)
  · intro x hx
    exact (q4c x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN4 (sq_nonneg _)) (sq_nonneg _))

/-! ### Section 2: Proof of Part (1) (`fasttransferv4_contour_part1_final`) on the Full `canonEpsStar` Window -/

/-- Helper: `refA ν β ^ k / refP ν β < ε` for all sufficiently large `β`. -/
private lemma eventually_pow_div_refP_lt {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, refA ν β ^ k / refP ν β < ε := by
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨A₀, hA₀⟩ := eventually_pow_le_exp_half k (c := 2 / ε) (by positivity)
  rw [eventually_atTop]
  refine ⟨max β_cf (Real.exp A₀), fun β hβ => ?_⟩
  have hcf_b := hcf β ((le_max_left _ _).trans hβ) ν hν
  have ha5 : (50000 : ℝ) ≤ refA ν β := hcf_b.ha
  have ha1 : 1 ≤ refA ν β := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := hcf_b.hPb
  have hP0 : 0 < refP ν β := by linarith only [hP8]
  have ha_ge : A₀ ≤ refA ν β := by
    have hlog : A₀ ≤ Real.log β :=
      (Real.le_log_iff_exp_le (by linarith only [hcf_b.hβ])).mpr ((le_max_right _ _).trans hβ)
    exact hlog.trans hcf_b.hloga
  have h1 : (2 / ε) * refA ν β ^ k ≤ Real.exp (refA ν β / 2) := hA₀ (refA ν β) ha_ge
  have h2 : Real.exp (refA ν β / 2) ≤ refP ν β := by
    have hlo : Real.sqrt (refA ν β) * Real.exp (refA ν β / 2) ≤ refP ν β := (Pstar_bounds ha1).1
    have hs1 : 1 ≤ Real.sqrt (refA ν β) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    calc Real.exp (refA ν β / 2) = 1 * Real.exp (refA ν β / 2) := (one_mul _).symm
      _ ≤ Real.sqrt (refA ν β) * Real.exp (refA ν β / 2) :=
          mul_le_mul_of_nonneg_right hs1 (Real.exp_pos _).le
      _ ≤ refP ν β := hlo
  have h3 : (2 / ε) * refA ν β ^ k ≤ refP ν β := h1.trans h2
  rw [div_lt_iff₀ hP0]
  have hmul : 2 * refA ν β ^ k ≤ ε * refP ν β := by
    have h := mul_le_mul_of_nonneg_left h3 hε.le
    have heq : ε * (2 / ε * refA ν β ^ k) = 2 * refA ν β ^ k := by field_simp [hε.ne']
    linarith only [h, heq]
  have hpos : 0 < refA ν β ^ k := by positivity
  linarith only [hmul, hpos]

set_option maxHeartbeats 2400000 in
/-- **S-b Part (1) (`fasttransferv4_contour_part1 Φ.PF`)**:
For every `Φ : FinalData ν wPin`, on `Metric.sphere (S.eig .fast : ℂ) (S.rad .fast)`,
`‖D.res ζ‖ ≤ Cfast * P ^ (-2 : ℝ)`.
Proved directly on the full `canonEpsStar` window using `SpecChain.innerfinitev4_contours_compact_family`
and `SpecChain.fasttransferv4_ordinary_family` on the compact annulus
`closedBall Ω₁ (canonRhoF ν) \ ball Ω₁ (canonRhoF ν / 4)`. -/
theorem fasttransferv4_contour_part1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    fasttransferv4_contour_part1 Φ.PF := by
  intro _ _
  have hL1 : 1 < ν⁻¹ := Φ.hL1
  have hL2 : ν⁻¹ < 1 + canonEpsStar := Φ.hL2
  obtain ⟨hν1, hν2, hL2'⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hL_pos : 0 < ν⁻¹ := inv_pos.mpr hν0
  -- Extract `Ω₁`, uniqueness in `{Re Ω ≥ 0}`, and `frozenallv4_five_family`
  have hfive_all := (SpecChain.frozenallv4_five_family canonColdFamily).choose_spec.2 hL1 hL2'
  obtain ⟨_, _, Ω₁, ρ_five, C_f, CN_f, KN, DN, β_five,
    hΩ₁, _, _, _, hCNf, _, huniq_Ω,
    Ps_fn, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn,
    _, _, _, hlam2_t, hfive⟩ := hfive_all
  have hΩ_eq : Canon.innerOmega1 ν = Ω₁ := Canon.innerOmega1_eq hΩ₁ huniq_Ω
  -- Canonical fast radius factor `ρ := canonRhoF ν ∈ (0, Ω₁ / 4)`
  set ρ : ℝ := canonRhoF ν
  have hρ_pos : 0 < ρ := canonRhoF_pos hL1 hL2
  have hρ_lt : ρ < Ω₁ / 4 := by rw [← hΩ_eq]; exact canonRhoF_lt hL1 hL2
  -- Compact annulus `Kc := closedBall Ω₁ ρ \ ball Ω₁ (ρ / 4)` in `slitPlane` avoiding `Ω₁`
  set Kc : Set ℂ := closedBall (Ω₁ : ℂ) ρ \ ball (Ω₁ : ℂ) (ρ / 4)
  have hKc_comp : IsCompact Kc := (isCompact_closedBall (Ω₁ : ℂ) ρ).diff isOpen_ball
  have hKc_re : ∀ Ω ∈ Kc, (3 / 4) * Ω₁ < Ω.re := by
    intro Ω hΩ
    have h1 : |Ω.re - Ω₁| ≤ dist Ω (Ω₁ : ℂ) := by
      rw [Complex.dist_eq]
      have := Complex.abs_re_le_norm (Ω - (Ω₁ : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at this
    have h2 : dist Ω (Ω₁ : ℂ) ≤ ρ := mem_closedBall.mp hΩ.1
    linarith only [(abs_le.mp (h1.trans h2)).1, hρ_lt]
  have hKc_slit : Kc ⊆ slitPlane := fun Ω hΩ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hKc_re Ω hΩ, hΩ₁]))
  have hKc_unit : ∀ Ω ∈ Kc, IsUnit (1 - innerSin ν Ω) := by
    intro Ω hΩ
    have hΩ_re_pos : 0 < Ω.re := by linarith only [hKc_re Ω hΩ, hΩ₁]
    have hΩ_ne1 : Ω ≠ (Ω₁ : ℂ) := by
      intro heq
      apply hΩ.2
      rw [heq, mem_ball, dist_self]
      linarith only [hρ_pos]
    have hnot_eig : ¬ InnerCount.IsInnerEigenvalue ν⁻¹ Ω := fun he =>
      hΩ_ne1 ((huniq_Ω Ω hΩ_re_pos.le).mp he)
    have hΩ_slit : Ω ∈ slitPlane := hKc_slit hΩ
    set k := InnerCount.slitSqrt Ω
    have hk_re := InnerCount.slitSqrt_re_pos hΩ_slit
    have hk_sq := InnerCount.slitSqrt_sq hΩ_slit
    rw [innerSin_eq_S_raw_Omega hν0 hΩ_slit, ← hk_sq]
    change IsUnit (1 - InnerCount.S_raw k ν⁻¹)
    by_contra hnu
    exact hnot_eig (hk_sq ▸ (InnerCount.isInnerEigenvalue_iff_not_isUnit_S_raw hL_pos hk_re).mpr hnu)
  -- Apply `innerfinitev4_contours_compact_family` and `fasttransferv4_ordinary_family` (valid for ALL `ν ∈ [1/2, 1]`)
  have hcs0 : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨M_K, β_K, hMK_pos, hK_fam⟩ :=
    innerfinitev4_contours_compact_family canonColdFamily hν1 hν2.le hcs0 hKc_comp hKc_slit hKc_unit
  obtain ⟨β_ord, hord_fam⟩ :=
    fasttransferv4_ordinary_family canonColdFamily hν1 hν2.le hcs0
  obtain ⟨β_cf, hcf_fam⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Asymptotic thresholds for `a^44 / Ps`, `a / Ps^2`, and `lam2 / a`
  have ht_a44 : ∀ᶠ β in atTop, 2 * CN_f * (refA ν β ^ 44 / refP ν β) < ρ / 8 := by
    have h := eventually_pow_div_refP_lt hνI 44 (ε := (ρ / 8) / (2 * CN_f)) (by positivity)
    filter_upwards [h] with β hβ
    have h1 := mul_lt_mul_of_pos_left hβ (show (0 : ℝ) < 2 * CN_f by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * CN_f : ℝ) ≠ 0)] at h1
  have ht_a1 : ∀ᶠ β in atTop, refA ν β / refP ν β < min (Ω₁ / 64) (min (1 / 100) (Ω₁ / 16)) := by
    have h := eventually_pow_div_refP_lt hνI 1 (ε := min (Ω₁ / 64) (min (1 / 100) (Ω₁ / 16)))
      (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
    simpa only [pow_one] using h
  have ht_lam2 : ∀ᶠ β in atTop, |lam2_fn β / refA ν β - 2| < 1 := by
    have h : Tendsto (fun β => lam2_fn β / refA ν β) atTop (𝓝 2) := hlam2_t
    exact eventually_atTop.mpr <| Metric.tendsto_atTop.mp h 1 one_pos |>.imp fun β hβ => by
      simpa [Real.dist_eq] using hβ
  obtain ⟨Ω_nam, hFastNam⟩ := Φ.isNamed.named.fast
  obtain ⟨β_nam, hnam⟩ := hFastNam.eig
  obtain ⟨β_asy, hasy⟩ := eventually_atTop.mp ((ht_a44.and ht_a1).and ht_lam2)
  -- Constant `Cfast`
  have hCord_pos : 0 < C_ord := by unfold C_ord; norm_num
  let Cfast : ℝ := 4 * (C_ord / ((3 / 4) * Ω₁) + C_ord / ((3 / 4) * Ω₁) ^ 2 * M_K)
  have hCfast_pos : 0 < Cfast := by positivity
  let βstar : ℝ := max (max Φ.β₁ (max β_five β_K)) (max (max β_ord β_cf) (max β_asy β_nam))
  refine ⟨Cfast, βstar, hCfast_pos, (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβs => ?_⟩
  have hβ_five : β_five ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβs
  have hβ_K : β_K ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβs
  have hβ_ord : β_ord ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_cf : β_cf ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_asy : β_asy ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_nam : β_nam ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hcf := hcf_fam β hβ_cf ν hνI
  have ha5 : (50000 : ℝ) ≤ a := hcf.ha
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hcf.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  -- Unpack `frozenallv4_five_family`, `innerfinitev4_contours_compact_family`, `fasttransferv4_ordinary_family`
  obtain ⟨ha_f, Pr_f, R_f, hPE_f, hPμ_f, hPF_f, HR_f, hPs_f0, ⟨ξm_f, hξm_f, hmax_f, hPs_f_eq⟩,
    hS_neg, hA_pos, hA1, h12, h2F, hexh,
    _, _, _, _, _, _, _, _, _, hd1, _, _, _, hd2, _, _,
    _, hrF, _, _, _, _⟩ := hfive β hβ_five
  obtain ⟨ha_K, Pr_K, Γ_K, Φ_K, R_K, Ps_K, hPs_K0, hPE_K, hPμ_K, _, hPF_K, HΓ_K, HΦ_K, HR_K,
    ⟨ξm_K, hξm_K, hmax_K, hPs_K_eq⟩, hK_z⟩ := hK_fam β hβ_K
  obtain ⟨ha_o, Pr_o, Γ_o, Φ_o, R_o, Ps_o, hPs_o0, hPE_o, hPμ_o, _, hPF_o, HΓ_o, HΦ_o, HR_o,
    ⟨ξm_o, hξm_o, hmax_o, hPs_o_eq⟩, _, hord_z⟩ := hord_fam β hβ_ord
  -- Unify all `Ps` values with `Canon.Ps canonK canonK' ν β`
  have hPs_can_f : Canon.Ps canonK canonK' ν β = Ps_fn β := by
    rw [Canon.Ps_eq_of_maximizer hξm_f hmax_f, ← hPs_f_eq]
  have hPs_can_K : Canon.Ps canonK canonK' ν β = Ps_K := by
    rw [Canon.Ps_eq_of_maximizer hξm_K hmax_K, ← hPs_K_eq]
  have hPs_can_o : Canon.Ps canonK canonK' ν β = Ps_o := by
    rw [Canon.Ps_eq_of_maximizer hξm_o hmax_o, ← hPs_o_eq]
  set Ps := Canon.Ps canonK canonK' ν β
  have hPs0 : 0 < Ps := hPs_can_f.symm ▸ hPs_f0
  have hPs_eq_refPmax : Ps = ThermoBlowup.refP canonK canonK' ν β := by
    unfold ThermoBlowup.refP
    rw [hPs_can_f, hPs_f_eq]; unfold asmP; rw [refWmax_eq hξm_f hmax_f]
  obtain ⟨hP_lo, hP_hi⟩ := hcf.hP
  rw [← hPs_eq_refPmax] at hP_lo hP_hi
  -- `P / 2 ≤ Ps` and `Ps ≤ 2 * P`, so `Ps ≥ 5 * 10^7`
  have hPs_ge_half : P / 2 ≤ Ps := hP_lo
  have hPs_ge1 : 1 ≤ Ps := by linarith only [hPs_ge_half, hP8]
  -- Operator congruences `D.linOp = L_f = L_o` via `Canon.coupledLin_eq_canonL`
  have hD_E : D.prof.E = profE canonK canonK' β ν (mZero canonK canonK' β ν) := D.hE_eq
  have hD_μ : D.prof.μ = mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 := D.hμ_eq
  have hD_F : ∀ x, D.prof.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := fun x => congrFun D.hF_eq x
  have hL_D_can : coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) =
      Canon.L canonK canonK' ν β hν1 hν2.le D.ha :=
    Canon.coupledLin_eq_canonL hν1 hν2.le D.ha hD_E hD_μ hD_F
  have hL_f_can : coupledLin ha_f hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) =
      Canon.L canonK canonK' ν β hν1 hν2.le ha_f :=
    Canon.coupledLin_eq_canonL hν1 hν2.le ha_f hPE_f hPμ_f hPF_f
  have hL_o_can : coupledLin ha_o hν1 hν2.le Pr_o.Vm Pr_o.Bm (Pr_o.Cm hν0) (Pr_o.Rm hν0) =
      Canon.L canonK canonK' ν β hν1 hν2.le ha_o :=
    Canon.coupledLin_eq_canonL hν1 hν2.le ha_o hPE_o hPμ_o hPF_o
  have hL_Df : coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) =
      coupledLin ha_f hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) :=
    hL_D_can.trans hL_f_can.symm
  have hL_Do : coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) =
      coupledLin ha_o hν1 hν2.le Pr_o.Vm Pr_o.Bm (Pr_o.Cm hν0) (Pr_o.Rm hν0) :=
    hL_D_can.trans hL_o_can.symm
  -- Identify `S.eig .fast = lamF_fn β` and bound `S.eig .frame2 ≤ 3 * a`
  obtain ⟨⟨hqa44, hqa1⟩, hqlam2⟩ := hasy β hβ_asy
  have ha_lt_P : a < min (Ω₁ / 64) (min (1 / 100) (Ω₁ / 16)) * P := (div_lt_iff₀ hP0).mp hqa1
  have ha_lt_Ω64 : a < (Ω₁ / 64) * P := ha_lt_P.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hP0.le)
  obtain ⟨_, _, hnam_spec⟩ := hnam β hβ_nam
  have hlamF_eq : S.eig .fast = lamF_fn β := by
    have hlamF_gt_3a : 3 * a ≤ (lamF_fn β : ℂ).re := by
      simp only [Complex.ofReal_re]
      have h1 : CN_f * a ^ 44 / Ps < ρ / 8 := by
        have h1a : 2 * CN_f * (a ^ 44 / P) < ρ / 8 := hqa44
        have h1b : CN_f * a ^ 44 / Ps ≤ 2 * CN_f * (a ^ 44 / P) := by
          rw [show 2 * CN_f * (a ^ 44 / P) = CN_f * a ^ 44 / (P / 2) by field_simp [hP0.ne']]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hPs_ge_half
        exact h1b.trans_lt h1a
      have h2 : |lamF_fn β / Ps ^ 2 - Ω₁| < ρ / 8 := by
        rw [hPs_can_f]; exact hrF.trans_lt (by rwa [← hPs_can_f])
      have h3 : (Ω₁ / 2) * Ps ^ 2 ≤ lamF_fn β := by
        have h3a : Ω₁ / 2 ≤ lamF_fn β / Ps ^ 2 := by linarith only [(abs_lt.mp h2).1, hρ_lt, hΩ₁]
        exact (le_div_iff₀ (sq_pos_of_pos hPs0)).mp h3a
      have h4 : 3 * a ≤ (Ω₁ / 2) * Ps ^ 2 := by
        have hPs2 : P / 2 ≤ Ps ^ 2 := hPs_ge_half.trans (le_self_pow₀ hPs_ge1 (by norm_num))
        have hP2_ge : P ≤ Ps ^ 2 := by nlinarith only [hPs_ge_half, hP8]
        nlinarith only [ha_lt_Ω64, hP2_ge, hΩ₁]
      linarith only [h3, h4]
    have hnot_nonEig_f : (lamF_fn β : ℂ) ∉ nonEig D.linOp := by
      have hre : -(a / 32) ≤ (lamF_fn β : ℂ).re := by linarith only [hlamF_gt_3a, ha0]
      have hmem : (lamF_fn β : ℂ) ∉ nonEig (coupledLin ha_f hν1 hν2.le Pr_f.Vm Pr_f.Bm
          (Pr_f.Cm hν0) (Pr_f.Rm hν0)) := (hexh _ hre).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      change (lamF_fn β : ℂ) ∉ nonEig (coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm
        (D.prof.Cm hν0) (D.prof.Rm hν0))
      rwa [hL_Df]
    have heqC := ((hnam_spec D).1 (lamF_fn β : ℂ) hlamF_gt_3a).mp hnot_nonEig_f
    rw [Φ.isNamed.eig_eq β hβ .fast]
    exact (Complex.ofReal_injective heqC).symm
  -- Also `S.eig .frame2 ≤ 3 * a` (directly from `hnam_spec` + `S.hdisj`!)
  have hlam2_le : S.eig .frame2 ≤ 3 * a := by
    by_contra hgt
    push Not at hgt
    have hφ2_ne : (S.phi .frame2 : H2Space a) ≠ 0 := by
      intro h0
      have h1 := S.hbiorth .frame2 .frame2
      simp only [↓reduceIte] at h1; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hS2_eig : (S.eig .frame2 : ℂ) ∉ nonEig D.linOp := fun hne =>
      hφ2_ne (hne (S.phi .frame2) (S.hphi_eig .frame2))
    have heqC := ((hnam_spec D).1 (S.eig .frame2 : ℂ) (by simpa using hgt.le)).mp hS2_eig
    have heq : S.eig .frame2 = S.eig .fast := by
      rw [Φ.isNamed.eig_eq β hβ .fast]; exact Complex.ofReal_injective heqC
    have hsep := S.hdisj .frame2 .fast (by decide)
    rw [heq, sub_self, abs_zero] at hsep
    linarith only [hsep, S.hrad_pos .frame2, S.hrad_pos .fast]
  -- Distance `dist (lamF : ℂ) (Ps² Ω₁) < (ρ / 8) * Ps²`
  have hdistF : dist (S.eig .fast : ℂ) (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) < (ρ / 8) * Ps ^ 2 := by
    rw [hlamF_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : CN_f * a ^ 44 / Ps < ρ / 8 := by
      have h1b : CN_f * a ^ 44 / Ps ≤ 2 * CN_f * (a ^ 44 / P) := by
        rw [show 2 * CN_f * (a ^ 44 / P) = CN_f * a ^ 44 / (P / 2) by field_simp [hP0.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hPs_ge_half
      exact h1b.trans_lt hqa44
    have h2 : |lamF_fn β / Ps ^ 2 - Ω₁| < ρ / 8 := by
      rw [hPs_can_f]; exact hrF.trans_lt (by rwa [← hPs_can_f])
    have hPs2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
    have hmul := mul_lt_mul_of_pos_right h2 hPs2
    have heq : |lamF_fn β / Ps ^ 2 - Ω₁| * Ps ^ 2 = |lamF_fn β - Ps ^ 2 * Ω₁| := by
      calc |lamF_fn β / Ps ^ 2 - Ω₁| * Ps ^ 2
          = |lamF_fn β / Ps ^ 2 - Ω₁| * |Ps ^ 2| := by rw [abs_of_pos hPs2]
        _ = |(lamF_fn β / Ps ^ 2 - Ω₁) * Ps ^ 2| := (abs_mul _ _).symm
        _ = |lamF_fn β - Ps ^ 2 * Ω₁| := by congr 1; field_simp [hPs2.ne']
    rwa [heq] at hmul
  -- Lower bound on `S.eig .fast`: `S.eig .fast ≥ (3 / 4) * Ω₁ * Ps²`
  have hlamF_lo : (3 / 4) * Ω₁ * Ps ^ 2 ≤ S.eig .fast := by
    have h1 := hdistF
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := (abs_lt.mp h1).1
    have hPs2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
    have hρP : ρ * Ps ^ 2 < (Ω₁ / 4) * Ps ^ 2 := mul_lt_mul_of_pos_right hρ_lt hPs2
    have hΩP : 0 < Ω₁ * Ps ^ 2 := mul_pos hΩ₁ hPs2
    linarith only [h2, hρP, hΩP]
  -- Bounds on `S.rad .fast = canonRad ν β .fast`: `S.rad .fast ∈ [(7 / 16) ρ Ps², (1 / 2) ρ Ps²]`
  have hrad_eq : S.rad .fast = min ((ρ * Ps ^ 2 - dist (S.eig .fast : ℂ) (((Ps ^ 2 * Ω₁ : ℝ) : ℂ))) / 2)
      ((S.eig .fast - S.eig .frame2) / 3) := by
    rw [Φ.rad_eq β hβ .fast]
    unfold canonRad
    have heF : Canon.lamF canonK canonK' ν β = S.eig .fast := (Φ.eig_eq β hβ .fast).symm
    have he2 : Canon.lam2 canonK canonK' ν β = S.eig .frame2 := (Φ.eig_eq β hβ .frame2).symm
    dsimp only
    rw [heF, he2, hΩ_eq]
  have hrad_lo : (7 / 16) * ρ * Ps ^ 2 ≤ S.rad .fast := by
    rw [hrad_eq]
    refine le_min ?_ ?_
    · linarith only [hdistF]
    · have h3a_le : 3 * a ≤ (Ω₁ / 8) * Ps ^ 2 := by
        have hP2_ge : P ≤ Ps ^ 2 := by nlinarith only [hPs_ge_half, hP8]
        nlinarith only [ha_lt_Ω64, hP2_ge, hΩ₁]
      have hPs2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
      have hρP : ρ * Ps ^ 2 < (Ω₁ / 4) * Ps ^ 2 := mul_lt_mul_of_pos_right hρ_lt hPs2
      have hΩP : 0 < Ω₁ * Ps ^ 2 := mul_pos hΩ₁ hPs2
      linarith only [hlamF_lo, hlam2_le, h3a_le, hρP, hΩP]
  have hrad_hi : S.rad .fast ≤ (1 / 2) * ρ * Ps ^ 2 := by
    rw [hrad_eq]
    have hnn : 0 ≤ dist (S.eig .fast : ℂ) (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) := dist_nonneg
    exact (min_le_left _ _).trans (by linarith only [hnn])
  -- Now bound `‖D.res ζ‖` for every `ζ ∈ Metric.sphere (S.eig .fast : ℂ) (S.rad .fast)`
  dsimp only
  intro ζ hζ
  have hζ_dist : dist ζ (S.eig .fast : ℂ) = S.rad .fast := mem_sphere.mp hζ
  -- Show `Ω := ζ / Ps² ∈ Kc`
  set Ω : ℂ := ζ / ((Ps ^ 2 : ℝ) : ℂ)
  have hPs2_pos : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
  have hPs2_ne : ((Ps ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPs2_pos.ne'
  have hζ_eq : ζ = ((Ps ^ 2 : ℝ) : ℂ) * Ω := by
    simp only [Ω]; exact (mul_div_cancel₀ ζ hPs2_ne).symm
  have hdist_Ω : dist Ω (Ω₁ : ℂ) = dist ζ (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) / Ps ^ 2 := by
    rw [Complex.dist_eq, Complex.dist_eq, hζ_eq]
    have heq : ((Ps ^ 2 : ℝ) : ℂ) * Ω - (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) =
        ((Ps ^ 2 : ℝ) : ℂ) * (Ω - (Ω₁ : ℂ)) := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs2_pos,
      mul_div_cancel_left₀ _ hPs2_pos.ne']
  have hdist_ζ_hi : dist ζ (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) ≤ ρ * Ps ^ 2 := by
    have htri := dist_triangle ζ (S.eig .fast : ℂ) (((Ps ^ 2 * Ω₁ : ℝ) : ℂ))
    have h1 : (1 / 2) * ρ * Ps ^ 2 = (1 / 2) * (ρ * Ps ^ 2) := by ring
    have h2 : (ρ / 8) * Ps ^ 2 = (1 / 8) * (ρ * Ps ^ 2) := by ring
    have hρP : 0 < ρ * Ps ^ 2 := mul_pos hρ_pos hPs2_pos
    linarith only [htri, hζ_dist, hrad_hi, hdistF, h1, h2, hρP]
  have hdist_ζ_lo : (ρ / 4) * Ps ^ 2 ≤ dist ζ (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) := by
    have htri := dist_triangle (S.eig .fast : ℂ) (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) ζ
    rw [dist_comm (S.eig .fast : ℂ) ζ, dist_comm (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) ζ] at htri
    have h1 : (7 / 16) * ρ * Ps ^ 2 = (7 / 16) * (ρ * Ps ^ 2) := by ring
    have h2 : (ρ / 8) * Ps ^ 2 = (1 / 8) * (ρ * Ps ^ 2) := by ring
    have h3 : (ρ / 4) * Ps ^ 2 = (1 / 4) * (ρ * Ps ^ 2) := by ring
    have hρP : 0 < ρ * Ps ^ 2 := mul_pos hρ_pos hPs2_pos
    linarith only [htri, hζ_dist, hrad_lo, hdistF, h1, h2, h3, hρP]
  have hΩ_Kc : Ω ∈ Kc := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, hdist_Ω, div_le_iff₀ hPs2_pos]; exact hdist_ζ_hi
    · rw [mem_ball, not_lt, hdist_Ω, le_div_iff₀ hPs2_pos]; exact hdist_ζ_lo
  -- Real part and norm lower bounds for `ζ`
  have hΩ_re : (3 / 4) * Ω₁ < Ω.re := hKc_re Ω hΩ_Kc
  have hζ_re : (3 / 4) * Ω₁ * Ps ^ 2 < ζ.re := by
    rw [hζ_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := mul_lt_mul_of_pos_right hΩ_re hPs2_pos
    linarith only [h1, show Ps ^ 2 * Ω.re = Ω.re * Ps ^ 2 by ring]
  have hζ_re_strip : -(1 / 32 * a) ≤ ζ.re := by
    have : 0 < (3 / 4) * Ω₁ * Ps ^ 2 := by positivity
    linarith only [hζ_re, this, ha0]
  have hζ_norm_lo : (3 / 4) * Ω₁ * Ps ^ 2 ≤ ‖ζ‖ :=
    hζ_re.le.trans (Complex.re_le_norm ζ)
  have hζ_norm_ord : max (16 * (1 / 32 : ℝ)) 10 * a ≤ ‖ζ‖ := by
    have hmax10 : max (16 * (1 / 32 : ℝ)) 10 = 10 := by norm_num
    rw [hmax10]
    have hP2_ge : P ≤ Ps ^ 2 := by nlinarith only [hPs_ge_half, hP8]
    nlinarith only [ha_lt_Ω64, hP2_ge, hζ_norm_lo, hΩ₁]
  -- Apply `hK_z`, transfer via `schurOp_eq_of_profile`, and apply `hord_z`
  have hζ_re_K : -(1 / 32 * a) ≤ (((Ps_K ^ 2 : ℝ) : ℂ) * Ω).re := by
    rw [← hPs_can_K, ← hζ_eq]; exact hζ_re_strip
  obtain ⟨hzΓK, hzΦK, -, -, huSK, -, hinvSK⟩ := hK_z Ω hΩ_Kc hζ_re_K
  rw [← hPs_can_K, ← hζ_eq] at hzΓK hzΦK huSK hinvSK
  obtain ⟨-, hSeq⟩ := schurOp_eq_of_profile ha_K hν1 hν2.le (by rw [hPE_K, hPE_o])
    (by rw [hPμ_K, hPμ_o]) (fun x => by rw [hPF_K x, hPF_o x]) HΓ_K HΓ_o HΦ_K HΦ_o hzΓK hzΦK
  rw [hSeq] at huSK hinvSK
  obtain ⟨-, -, hzLo, hRo_bd⟩ := hord_z ζ hζ_re_strip hζ_norm_ord huSK
  -- Identify `D.res ζ = R_o ζ`
  have hzD : ζ ∈ nonEig D.linOp := by
    change ζ ∈ nonEig (coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0))
    rwa [hL_Do]
  have hres_eq : D.res ζ = R_o ζ := by
    have HR_o' : IsResolventOn D.linOp (nonEig D.linOp) R_o := by
      change IsResolventOn (coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0))
        (nonEig (coupledLin D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0))) R_o
      rw [hL_Do]; exact HR_o
    exact D.hres.eq_of_isResolventOn HR_o' hzD
  -- Final arithmetic: `‖D.res ζ‖ ≤ C_ord / ((3/4) Ω₁ Ps²) + C_ord / ((3/4) Ω₁)² * M_K / Ps² ≤ Cfast * P⁻²`
  rw [hres_eq]
  rw [← hPs_can_o] at hRo_bd
  have h34_pos : 0 < (3 / 4) * Ω₁ := by positivity
  have hterm1 : C_ord / ‖ζ‖ ≤ C_ord / ((3 / 4) * Ω₁) / Ps ^ 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hCord_pos.le (by positivity) hζ_norm_lo
  have hterm2 : C_ord * Ps ^ 2 / ‖ζ‖ ^ 2 *
      ‖Ring.inverse (1 - schurOp (Pr_o.Sr hν0) Pr_o.ME (Γ_o ζ) (Φ_o ζ))‖ ≤
      C_ord / ((3 / 4) * Ω₁) ^ 2 * M_K / Ps ^ 2 := by
    have hsq_le : ((3 / 4) * Ω₁ * Ps ^ 2) ^ 2 ≤ ‖ζ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hζ_norm_lo 2
    have hfrac : C_ord * Ps ^ 2 / ‖ζ‖ ^ 2 ≤ C_ord / ((3 / 4) * Ω₁) ^ 2 / Ps ^ 2 := by
      have h1 : C_ord * Ps ^ 2 / ‖ζ‖ ^ 2 ≤ C_ord * Ps ^ 2 / ((3 / 4) * Ω₁ * Ps ^ 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
      refine h1.trans_eq ?_
      field_simp [h34_pos.ne', hPs2_pos.ne']
    calc C_ord * Ps ^ 2 / ‖ζ‖ ^ 2 *
            ‖Ring.inverse (1 - schurOp (Pr_o.Sr hν0) Pr_o.ME (Γ_o ζ) (Φ_o ζ))‖
        ≤ (C_ord / ((3 / 4) * Ω₁) ^ 2 / Ps ^ 2) * M_K :=
          mul_le_mul hfrac hinvSK (norm_nonneg _) (by positivity)
      _ = C_ord / ((3 / 4) * Ω₁) ^ 2 * M_K / Ps ^ 2 := by ring
  have hPs_inv : (Ps ^ 2)⁻¹ ≤ 4 * P ^ (-2 : ℝ) := by
    rw [show P ^ (-2 : ℝ) = (P ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast]]
    have hP2_le : P ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hPs_ge_half, hP0]
    rw [show 4 * (P ^ 2)⁻¹ = (P ^ 2 / 4)⁻¹ by field_simp [hP0.ne']]
    exact inv_anti₀ (by positivity) (by linarith only [hP2_le])
  calc ‖R_o ζ‖
      ≤ C_ord / ‖ζ‖ + C_ord * Ps ^ 2 / ‖ζ‖ ^ 2 *
          ‖Ring.inverse (1 - schurOp (Pr_o.Sr hν0) Pr_o.ME (Γ_o ζ) (Φ_o ζ))‖ := hRo_bd
    _ ≤ C_ord / ((3 / 4) * Ω₁) / Ps ^ 2 + C_ord / ((3 / 4) * Ω₁) ^ 2 * M_K / Ps ^ 2 :=
        add_le_add hterm1 hterm2
    _ = (C_ord / ((3 / 4) * Ω₁) + C_ord / ((3 / 4) * Ω₁) ^ 2 * M_K) * (Ps ^ 2)⁻¹ := by ring
    _ ≤ (C_ord / ((3 / 4) * Ω₁) + C_ord / ((3 / 4) * Ω₁) ^ 2 * M_K) * (4 * P ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hPs_inv (by positivity)
    _ = Cfast * P ^ (-2 : ℝ) := by dsimp only [Cfast]; ring

/-! ### Section 3: Proof of Part (2) (`fasttransferv4_contour_part2_final_proved` & `_boundedM_proved`) -/

/-- Helper: `profF ν β x ≤ 25 + 6 * |etaCoord (refP ν β) x|` uniformly for ALL `x ≥ 0`
at large `β`. Combines `|f'| ≤ 6 P` on `[0, 1]` (`FaFamily.asm_cold_deriv`, `mid_deriv`),
`f(1) ≤ 2` (`ProfileHyp` (H2)), `f ≤ 25` on `[1, 2]` (`ProfileHyp` (H2)+(H3iii)), and
`f(x) ≤ exp(-P/50)(1 + x) ≤ 1 + x` on `[2, ∞)` (`ProfileHyp` (H3iv)). -/
private lemma profF_le_linear_eta {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀, ∀ x ≥ 0,
      profF ν β x ≤ 25 + 6 * |etaCoord (refP ν β) x| := by
  obtain ⟨C_H, hCH_pos, β_H, hH⟩ := profile_hyp_H canonColdFamily (M := 20) (by norm_num)
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_R, hR⟩ := rel_facts canonColdFamily
  obtain ⟨β_cd, hcd⟩ := asm_cold_deriv canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Ensure `C_H * a^6 / P < 1 / 50`
  have ht_a6 : ∀ᶠ β in atTop, C_H * (refA ν β ^ 6 / refP ν β) < 1 / 50 := by
    have h := eventually_pow_div_refP_lt hν 6 (ε := (1 / 50) / C_H) (by positivity)
    filter_upwards [h] with β hβ
    have h1 := mul_lt_mul_of_pos_left hβ hCH_pos
    rwa [mul_div_cancel₀ _ hCH_pos.ne'] at h1
  obtain ⟨β_a6, ha6⟩ := eventually_atTop.mp ht_a6
  refine ⟨max (max (max β_H β_Z) (max β_A β_R)) (max (max β_cd β_cf) (max β_a6 2)),
    lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun β hβ x hx0 => ?_⟩
  have hβ_H : β_H ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_Z : β_Z ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_A : β_A ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_R : β_R ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_cd : β_cd ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβ
  have hβ_cf : β_cf ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβ
  have hβ_a6 : β_a6 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβ
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hν
  have F := hA β hβ_A ν hν _ hy hy0
  have G := hR β hβ_R ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, _, hH2, ⟨_, _, hH3iii, hH3iv⟩, _⟩ := hH β hβ_H ν hν _ hy hy0
  have hcold_d := hcd β hβ_cd ν hν _ hy hy0
  have hcf_b := hcf β hβ_cf ν hν
  let a := refA ν β
  let P := refP ν β
  let Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hcf_b.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hPs_eq : Ps = ThermoBlowup.refP canonK canonK' ν β := by
    unfold ThermoBlowup.refP Ps asmP; rw [refWmax_eq hξm hmax]
  obtain ⟨hP_lo, hP_hi⟩ := hcf_b.hP
  rw [← hPs_eq] at hP_lo hP_hi
  change P / 2 ≤ Ps at hP_lo
  have hPs0 : 0 < Ps := by linarith only [hP_lo, hP8]
  have hPs_ge2 : 2 ≤ Ps := by linarith only [hP_lo, hP8]
  have hlogPs_ge1 : 1 ≤ Real.log Ps := by
    have : Real.exp 1 ≤ Ps := by have := Real.exp_one_lt_d9; linarith only [this, hP_lo, hP8]
    exact (Real.le_log_iff_exp_le hPs0).mpr this
  have hCH_small : C_H * a ^ 6 / Ps ≤ 1 / 25 := by
    have h1 : C_H * a ^ 6 / Ps ≤ 2 * (C_H * (a ^ 6 / P)) := by
      rw [show 2 * (C_H * (a ^ 6 / P)) = C_H * a ^ 6 / (P / 2) by field_simp [hP0.ne']]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hP_lo
    have h2 : C_H * (a ^ 6 / P) < 1 / 50 := ha6 β hβ_a6
    linarith only [h1, h2]
  have hc0 := innerC0_bounds
  have habsc0 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
  have hprofF_eq : ∀ t ≥ 0, profF ν β t = asmF canonK canonK' β ν (mZero canonK canonK' β ν) t := fun t ht => by
    unfold profF; rw [abs_of_nonneg ht]
  rw [hprofF_eq x hx0]
  -- Helper: on `[1, 2]` with `innerC0 + Ps * (t - 1) ≤ 20`, `asmF t ≤ 22` (and at `t = 1`, `asmF 1 ≤ 4`)
  have hstrip_le : ∀ t ≥ 1, innerC0 + Ps * (t - 1) ≤ 20 →
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) t ≤ 2 + |innerC0 + Ps * (t - 1)| := by
    intro t ht1 hηt
    have hη_lo : -(5 / 4 : ℝ) ≤ innerC0 + Ps * (t - 1) := by
      have : 0 ≤ Ps * (t - 1) := mul_nonneg hPs0.le (by linarith only [ht1])
      linarith only [this, hc0.1]
    have hη_abs20 : |innerC0 + Ps * (t - 1)| ≤ 20 := abs_le.mpr ⟨by linarith only [hη_lo], hηt⟩
    have hη_abs : |innerC0 + Ps * (t - 1)| ≤ 20 * Real.log Ps := by
      nlinarith only [hη_abs20, hlogPs_ge1]
    have h2 := hH2 (innerC0 + Ps * (t - 1)) hη_abs
    have hmomF : momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps (innerC0 + Ps * (t - 1)) =
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) t := by
      unfold momF; congr 1; field_simp [hPs0.ne']; ring
    rw [hmomF] at h2
    have h3 : |asmF canonK canonK' β ν (mZero canonK canonK' β ν) t -
        innerTheta (innerC0 + Ps * (t - 1))| ≤ 1 := by
      have h3a := (le_add_of_nonneg_left (abs_nonneg _)).trans h2
      have h3b : 1 + |innerC0 + Ps * (t - 1)| ≤ 21 := by linarith only [hη_abs20]
      calc |asmF canonK canonK' β ν (mZero canonK canonK' β ν) t -
              innerTheta (innerC0 + Ps * (t - 1))|
          ≤ C_H * a ^ 6 / Ps * (1 + |innerC0 + Ps * (t - 1)|) := h3a
        _ ≤ (1 / 25) * 21 := mul_le_mul hCH_small h3b (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    have hθ_le := innerTheta_le_one_add_abs (innerC0 + Ps * (t - 1))
    linarith only [(abs_le.mp h3).2, hθ_le]
  have hf1_le4 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) 1 ≤ 4 := by
    have h1 := hstrip_le 1 le_rfl (by linarith only [hc0.2])
    simp only [sub_self, mul_zero, add_zero] at h1
    linarith only [h1, habsc0]
  -- Split into `x ≤ 1`, `1 ≤ x ≤ 2`, `2 ≤ x`
  rcases le_or_gt x 1 with hx1 | hx1
  · -- `0 ≤ x ≤ 1`: MVT on `[x, 1]` using `|asmF' t| ≤ 6 * P`
    have hdiff : ∀ t ∈ Icc x 1,
        HasDerivAt (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) t := fun t ht =>
      (F.ode t (hx0.trans ht.1)).1
    have hbound : ∀ t ∈ Icc x 1,
        ‖asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t‖ ≤ 6 * P := by
      intro t ht
      rw [Real.norm_eq_abs]
      have ht0 : 0 ≤ t := hx0.trans ht.1
      have htR : t ≤ aR β (mZero canonK canonK' β ν) := ht.2.trans F.hR1
      by_cases htl : t ≤ aEll β (mZero canonK canonK' β ν)
      · exact (hcold_d t ⟨ht0, htl⟩).1
      · push Not at htl
        have hm : |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t| ≤ 2 * P :=
          (F.mid_deriv G.2 htl htR).1
        linarith only [hm, hP0]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (f' := asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (s := Icc x 1) (C := 6 * P) (fun t ht => (hdiff t ht).hasDerivWithinAt)
      hbound (convex_Icc x 1) ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 - x by linarith only [hx1])] at hmvt
    have h1mx : P * (1 - x) ≤ 5 / 4 + |etaCoord P x| := by
      have heq : P * (1 - x) = innerC0 - etaCoord P x := by unfold etaCoord; ring
      rw [heq]
      have h1 := le_abs_self (innerC0 - etaCoord P x)
      have h2 := abs_sub innerC0 (etaCoord P x)
      linarith only [h1, h2, habsc0]
    have hf_sub : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x -
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) 1 ≤ 6 * P * (1 - x) := by
      rw [abs_sub_comm] at hmvt
      exact (abs_le.mp hmvt).2
    linarith only [hf_sub, hf1_le4, h1mx]
  · rcases le_or_gt x 2 with hx2 | hx2
    · -- `1 < x ≤ 2`
      by_cases hη20 : innerC0 + Ps * (x - 1) ≤ 20
      · have h1 := hstrip_le x hx1.le hη20
        have hη_lo : -(5 / 4 : ℝ) ≤ innerC0 + Ps * (x - 1) := by
          have : 0 ≤ Ps * (x - 1) := mul_nonneg hPs0.le (by linarith only [hx1])
          linarith only [this, hc0.1]
        have hη_abs : |innerC0 + Ps * (x - 1)| ≤ 20 := abs_le.mpr ⟨by linarith only [hη_lo], hη20⟩
        have hnn : 0 ≤ |etaCoord P x| := abs_nonneg _
        linarith only [h1, hη_abs, hnn]
      · push Not at hη20
        have h1 := hH3iii x hη20.le hx2
        have hexp1 : Real.exp (-((innerC0 + Ps * (x - 1) - 20) / 50)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hη20])
        have hnn : 0 ≤ |etaCoord P x| := abs_nonneg _
        linarith only [h1, hexp1, hnn]
    · -- `2 < x`: use `F.f_envelope` (`f x ≤ 4 * (1 + x)^(1/4) ≤ 4 * (1 + x)`)
      have hfe := (F.f_envelope hx0).2 hx1.le
      have hr : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have hf_le : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 4 * (1 + x) := by
        linarith only [hfe, hr]
      have h1x : 1 + x ≤ 4 + |etaCoord P x| := by
        have hxm1 : x - 1 ≤ (|etaCoord P x| + 5 / 4) / P := by
          have heq : x - 1 = (etaCoord P x - innerC0) / P := by unfold etaCoord; field_simp [hP0.ne']; ring
          rw [heq]
          apply div_le_div_of_nonneg_right _ hP0.le
          have := le_abs_self (etaCoord P x)
          linarith only [this, hc0.1]
        have hdiv : (|etaCoord P x| + 5 / 4) / P ≤ |etaCoord P x| + 5 / 4 :=
          div_le_self (by positivity) hP1
        linarith only [hxm1, hdiv]
      have hnn : 0 ≤ |etaCoord P x| := abs_nonneg _
      linarith only [hf_le, h1x, hnn]

set_option maxHeartbeats 2400000 in
/-- **S-b Part (2) (SEAMS S12 uniform repair, `fasttransferv4_contour_part2_final Φ.PF`)**:
Proves all parameter derivative bounds on `μ̇, Ė, (Ef)̇` for `Φ.PF`, with the sharp true uniform
strip bounds `|Efdot x| ≤ Npar(a) (1 + M log P)² E x` and `|Efdot x| ≤ Npar(a) (1 + M log P) E x f x`
valid for ALL `M > 0`. -/
theorem fasttransferv4_contour_part2_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    fasttransferv4_contour_part2_final Φ.PF := by
  intro _ _
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_c1, hc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨β_rd, hrd⟩ := react_dot_family canonColdFamily
  obtain ⟨β_h6, hh6⟩ := profile_H6_dot canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_fl, _, hfl⟩ := profF_le_linear_eta hνI
  obtain ⟨hA_cd, hMu_cd, _, hEBcf_cd, hRBcf_cd, _, _, hall_c1⟩ := hc1 ν hνI
  -- Build `Npar : PosPoly` dominating `2 * 10^14 * (a + 1)^3`
  let Npar : PosPoly := PosPoly.const (2 * 10 ^ 14) (by positivity) |>.mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 3)
  have hNpar_eval : ∀ a : ℝ, Npar.eval a = 2 * 10 ^ 14 * (1 + a) ^ 3 := fun a => by
    simp only [Npar, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  have hNpar_ge : ∀ a ≥ (1 : ℝ),
      12 * 10 ^ 12 * (a + 1) ^ 3 ≤ Npar.eval a ∧
      255000 ≤ Npar.eval a := fun a ha1 => by
    rw [hNpar_eval a]
    have h1 : (1 : ℝ) ≤ (1 + a) ^ 3 := one_le_pow₀ (by linarith only [ha1])
    refine ⟨?_, ?_⟩
    · rw [show (1 + a : ℝ) = a + 1 by ring]
      nlinarith only [pow_nonneg (by linarith only [ha1] : (0 : ℝ) ≤ a + 1) 3]
    · nlinarith only [h1]
  let βstar : ℝ := max (max Φ.β₁ (β_c1 + 1)) (max (max β_rd β_h6) (max β_cf β_fl))
  refine ⟨9, Npar, βstar, by norm_num, (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβs => ?_⟩
  have hβ_c1_gt : β_c1 < β := by
    have : β_c1 + 1 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs
    linarith only [this]
  have hβ_rd : β_rd ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_h6 : β_h6 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_cf : β_cf ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_fl : β_fl ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let E := profEvalE ν β
  let f := profF ν β
  let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
  let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
  have hcf_b := hcf β hβ_cf ν hνI
  have ha5 : (50000 : ℝ) ≤ a := hcf_b.ha
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hcf_b.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hlogP1 : 1 ≤ Real.log P := by
    have : Real.exp 1 ≤ P := by have := Real.exp_one_lt_d9; linarith only [this, hP8]
    exact (Real.le_log_iff_exp_le hP0).mpr this
  have hβ_pos : 0 < β := by linarith only [hcf_b.hβ]
  have hc1_β := hall_c1 β hβ_c1_gt.le
  -- (a) `|refDot (refMu ν) β| ≤ 9 * μ`
  have hμdot : |refDot (refMu ν) β| ≤ 9 * μ := hc1_β.2.2.2.2.2.2.2.2.1.2.2.1
  -- (b) `Measurable Edot ∧ Measurable Efdot` via `BoundedContinuousFunction` curves `refEBcf`, `refRBcf`
  have hnhds : Ici β_c1 ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds hβ_c1_gt) Ioi_subset_Ici_self
  have hEd_bcf : HasDerivAt (ProfileC1.refEBcf canonK canonK' ν)
      (deriv (ProfileC1.refEBcf canonK canonK' ν) β) β :=
    ((hEBcf_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd_bcf : HasDerivAt (ProfileC1.refRBcf canonK canonK' ν)
      (deriv (ProfileC1.refRBcf canonK canonK' ν) β) β :=
    ((hRBcf_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hvals : ∀ t ≥ β_c1, ∀ ξ : Ici (0 : ℝ),
      ProfileC1.refEBcf canonK canonK' ν t ξ = ProfileC1.refE canonK canonK' ν t ξ ∧
      ProfileC1.refRBcf canonK canonK' ν t ξ = ProfileC1.refR canonK canonK' ν t ξ := fun t ht ξ =>
    (hall_c1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ
  have hEdot_eq : Edot = fun x => β * (deriv (ProfileC1.refEBcf canonK canonK' ν) β) ⟨|x|, abs_nonneg x⟩ := by
    funext x
    let ξ : Ici (0 : ℝ) := ⟨|x|, abs_nonneg x⟩
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ ξ
    have d1 : HasDerivAt (fun t => ProfileC1.refEBcf canonK canonK' ν t ξ)
        (deriv (ProfileC1.refEBcf canonK canonK' ν) β ξ) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hEd_bcf
    have heq : (fun t => ProfileC1.refEBcf canonK canonK' ν t ξ) =ᶠ[𝓝 β]
        fun t => profEvalE ν t x := by
      filter_upwards [hnhds] with t ht
      exact (hvals t ht ξ).1
    have d2 := d1.congr_of_eventuallyEq heq.symm
    show β * deriv (fun t => profEvalE ν t x) β = _
    rw [d2.deriv]
  have hEfdot_eq : Efdot = fun x => β * (ν * (deriv (ProfileC1.refRBcf canonK canonK' ν) β) ⟨|x|, abs_nonneg x⟩) := by
    funext x
    let ξ : Ici (0 : ℝ) := ⟨|x|, abs_nonneg x⟩
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ ξ
    have d1 : HasDerivAt (fun t => ν * ProfileC1.refRBcf canonK canonK' ν t ξ)
        (ν * deriv (ProfileC1.refRBcf canonK canonK' ν) β ξ) β :=
      (ev.hasFDerivAt.comp_hasDerivAt β hRd_bcf).const_mul ν
    have heq : (fun t => ν * ProfileC1.refRBcf canonK canonK' ν t ξ) =ᶠ[𝓝 β]
        fun t => profEvalE ν t x * profF ν t x := by
      filter_upwards [hnhds] with t ht
      rw [(hvals t ht ξ).2]
      unfold ProfileC1.refR ProfileC1.refW ProfileC1.refF profEvalE profW profF
      change ν * (1 / ν * Real.exp (asmW canonK canonK' t ν (mZero canonK canonK' t ν) |x|) *
        asmF canonK canonK' t ν (mZero canonK canonK' t ν) |x|) = _
      field_simp [hν0.ne']
    have d2 := d1.congr_of_eventuallyEq heq.symm
    show β * deriv (fun t => profEvalE ν t x * profF ν t x) β = _
    rw [d2.deriv]
  have habs_cont : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg x⟩ : Ici (0 : ℝ))) :=
    continuous_abs.subtype_mk _
  have hEdot_meas : Measurable Edot := by
    rw [hEdot_eq]
    exact (continuous_const.mul ((deriv (ProfileC1.refEBcf canonK canonK' ν) β).continuous.comp habs_cont)).measurable
  have hEfdot_meas : Measurable Efdot := by
    rw [hEfdot_eq]
    exact (continuous_const.mul (continuous_const.mul
      ((deriv (ProfileC1.refRBcf canonK canonK' ν) β).continuous.comp habs_cont))).measurable
  -- Pointwise identification of `Edot x = E x * wDot x` and `Efdot x = ν * rDot x` for `x ≥ 0`
  have hpt_id : ∀ x ≥ 0,
      Edot x = famEw canonK canonK' ν β x * wDot canonK canonK' ν β x ∧
      Efdot x = ν * rDot canonK canonK' ν β x := by
    intro x hx
    obtain ⟨dw, dr, _, _, _⟩ := hh6 β hβ_h6 ν hνI x hx
    have hE_eq : (fun b => profEvalE ν b x) = fun b => Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) x) := by
      funext b; unfold profEvalE profW; rw [abs_of_nonneg hx]
    have hEf_eq : (fun b => profEvalE ν b x * profF ν b x) =
        fun b => ν * (1 / ν * Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) x) *
          asmF canonK canonK' b ν (mZero canonK canonK' b ν) x) := by
      funext b; unfold profEvalE profW profF; rw [abs_of_nonneg hx]; field_simp [hν0.ne']
    refine ⟨?_, ?_⟩
    · show β * deriv (fun b => profEvalE ν b x) β = _
      rw [hE_eq, (dw.exp).deriv]; unfold famEw wDot; ring
    · show β * deriv (fun b => profEvalE ν b x * profF ν b x) β = _
      rw [hEf_eq, (dr.const_mul ν).deriv]; unfold rDot; ring
  -- (c) Global bound `|Edot x| + |Efdot x| ≤ Npar.eval a * P^2`
  have hglob : ∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2 := by
    obtain ⟨ξm, hξm, hmax, _, hrd_bd⟩ := hrd β hβ_rd ν hνI
    have hPs_eq : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm =
        ThermoBlowup.refP canonK canonK' ν β := by
      unfold ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
    have hPs_le : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ≤ 2 * P := by
      rw [hPs_eq]; exact hcf_b.hP.2
    intro x hx
    obtain ⟨he1, he2⟩ := hpt_id x hx
    rw [he1, he2]
    have h1 := hrd_bd x hx
    have hPs2 : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 ≤ 4 * P ^ 2 := by
      have h0 : 0 ≤ asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
        unfold asmP; positivity
      nlinarith only [hPs_le, h0, hP0]
    have h2 : 3 * 10 ^ 12 * (a + 1) ^ 3 * asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 ≤
        12 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
      have hnn : 0 ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by positivity
      nlinarith only [hPs2, hnn]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hNpar_ge a ha1).1 (sq_nonneg P)))
  -- (d) Strip bound (uniform in ALL `M > 0`)
  have hstrip : ∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
      |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
      |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) ^ 2 * E x ∧
      |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x * f x := by
    intro M hM x hx hη
    obtain ⟨he1, he2⟩ := hpt_id x hx
    obtain ⟨-, -, hstrip_h6, -, -⟩ := hh6 β hβ_h6 ν hνI x hx
    have hE_eq : famEw canonK canonK' ν β x = E x := by unfold famEw E profEvalE profW; rw [abs_of_nonneg hx]
    have hf_eq : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = f x := by
      unfold f profF; rw [abs_of_nonneg hx]
    have hE0 : 0 < E x := Real.exp_pos _
    have hf0 : 0 < f x := by rw [← hf_eq]; exact hc1_β.2.2.2.2.1 x hx
    have hr_pos : 0 < 1 / ν * E x * f x := by positivity
    have h6_at := hstrip_h6 (M * Real.log P) hη
    rw [show Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) = E x from hE_eq, hf_eq] at h6_at
    have hw_bd : |wDot canonK canonK' ν β x| ≤ 10400 * (1 + M * Real.log P) := by
      have h1 : |wDot canonK canonK' ν β x| * (1 / ν * E x * f x) ≤
          10400 * (1 + M * Real.log P) * (1 / ν * E x * f x) := by
        linarith only [h6_at, abs_nonneg (rDot canonK canonK' ν β x)]
      exact le_of_mul_le_mul_right h1 hr_pos
    have hr_bd : |rDot canonK canonK' ν β x| ≤ 10400 * (1 + M * Real.log P) * (1 / ν * E x * f x) := by
      have hnn : 0 ≤ |wDot canonK canonK' ν β x| * (1 / ν * E x * f x) := by positivity
      linarith only [h6_at, hnn]
    have hEd_bd : |Edot x| ≤ 10400 * (1 + M * Real.log P) * E x := by
      rw [he1, hE_eq, abs_mul, abs_of_pos hE0]
      calc E x * |wDot canonK canonK' ν β x| ≤ E x * (10400 * (1 + M * Real.log P)) :=
            mul_le_mul_of_nonneg_left hw_bd hE0.le
        _ = 10400 * (1 + M * Real.log P) * E x := by ring
    have hEfd_Ef : |Efdot x| ≤ 10400 * (1 + M * Real.log P) * E x * f x := by
      rw [he2, abs_mul, abs_of_pos hν0]
      calc ν * |rDot canonK canonK' ν β x|
          ≤ ν * (10400 * (1 + M * Real.log P) * (1 / ν * E x * f x)) :=
            mul_le_mul_of_nonneg_left hr_bd hν0.le
        _ = 10400 * (1 + M * Real.log P) * E x * f x := by field_simp [hν0.ne']
    have hf_lin : f x ≤ 25 * (1 + M * Real.log P) := by
      have h1 := hfl β hβ_fl x hx
      have hM_nn : 0 ≤ M * Real.log P := mul_nonneg hM.le (by linarith only [hlogP1])
      linarith only [h1, hη, hM_nn]
    have hEfd_sq : |Efdot x| ≤ 260000 * (1 + M * Real.log P) ^ 2 * E x := by
      calc |Efdot x| ≤ 10400 * (1 + M * Real.log P) * E x * f x := hEfd_Ef
        _ ≤ 10400 * (1 + M * Real.log P) * E x * (25 * (1 + M * Real.log P)) :=
            mul_le_mul_of_nonneg_left hf_lin (by positivity)
        _ = 260000 * (1 + M * Real.log P) ^ 2 * E x := by ring
    have h260 : (260000 : ℝ) ≤ Npar.eval a := by
      rw [hNpar_eval a]
      have : (1 : ℝ) ≤ (1 + a) ^ 3 := one_le_pow₀ (by linarith only [ha1])
      nlinarith only [this]
    have h104 : (10400 : ℝ) ≤ Npar.eval a := by linarith only [h260]
    have hlog_nn : 0 ≤ 1 + M * Real.log P := by
      have : 0 ≤ M * Real.log P := mul_nonneg hM.le (by linarith only [hlogP1])
      linarith only [this]
    exact ⟨hEd_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h104 hlog_nn) hE0.le),
      hEfd_sq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h260 (sq_nonneg _)) hE0.le),
      hEfd_Ef.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h104 hlog_nn) hE0.le) hf0.le)⟩
  -- (e) Cold bound `∀ K > 0, ∀ x ∈ Icc 0 (cutPoint (-K) P)`
  have hcold : ∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x := by
    intro K hK x hx
    have hE0 : 0 < E x := Real.exp_pos _
    by_cases hx1 : x ≤ 1
    · obtain ⟨he1, he2⟩ := hpt_id x hx.1
      obtain ⟨-, -, -, -, hcold_h6⟩ := hh6 β hβ_h6 ν hνI x hx.1
      obtain ⟨c1, c2⟩ := hcold_h6 hx1
      have hE_eq : famEw canonK canonK' ν β x = E x := by unfold famEw E profEvalE profW; rw [abs_of_nonneg hx.1]
      rw [he1, he2, hE_eq]
      rw [show Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) = E x from hE_eq] at c1 c2
      have h33 : (33150 : ℝ) ≤ Npar.eval a := by linarith only [(hNpar_ge a ha1).2]
      have h650 : (650 : ℝ) ≤ Npar.eval a := by linarith only [h33]
      exact ⟨c1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h650 hP0.le) hE0.le),
        c2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h33 (sq_nonneg P)) hE0.le)⟩
    · -- `1 < x ≤ cutPoint (-K) P` (possible if `innerC0 < 0` and `K` is tiny): then `|etaCoord P x| ≤ 5/4`
      push Not at hx1
      have hη_hi : etaCoord P x ≤ 0 := by
        have h1 : x - 1 ≤ (-K * Real.log P - innerC0) / P := by
          have := hx.2; unfold cutPoint at this; linarith only [this]
        have h2 : P * (x - 1) ≤ -K * Real.log P - innerC0 := by
          have := (le_div_iff₀ hP0).mp h1; linarith only [this]
        have h3 : 0 ≤ K * Real.log P := mul_nonneg hK.le (by linarith only [hlogP1])
        unfold etaCoord; linarith only [h2, h3]
      have hη_lo : -(5 / 4 : ℝ) ≤ etaCoord P x := by
        unfold etaCoord
        have : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith only [hx1])
        linarith only [this, innerC0_bounds.1]
      have hη_abs : |etaCoord P x| ≤ 2 * Real.log P := by
        rw [abs_le]; constructor <;> linarith only [hη_hi, hη_lo, hlogP1]
      obtain ⟨s1, s2, _⟩ := hstrip 2 two_pos x hx.1 hη_abs
      have hlogP_le : 1 + 2 * Real.log P ≤ P := by
        have h1 : Real.log P ≤ P / 4 + 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < P / 4 by positivity)
          have hlog4 : Real.log 4 ≤ 2 := by
            have : (4 : ℝ) ≤ Real.exp 2 := by
              have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
                Nat.factorial_two, Nat.cast_ofNat] at h
              linarith only [h]
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
          rw [Real.log_div hP0.ne' (by norm_num)] at this
          linarith only [this, hlog4]
        linarith only [h1, hP8]
      have hlogP_sq : (1 + 2 * Real.log P) ^ 2 ≤ P ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hlogP1]) hlogP_le 2
      exact ⟨s1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogP_le (Npar.eval_nonneg (by linarith only [ha1]))) hE0.le),
        s2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogP_sq (Npar.eval_nonneg (by linarith only [ha1]))) hE0.le)⟩
  -- (f) Hot bound `∀ x ≥ cutPoint 7 P`
  have hhot : ∀ x ≥ cutPoint 7 P,
      |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x := by
    intro x hx
    have hx1 : 1 ≤ x := by
      have hcut : 1 ≤ cutPoint 7 P := by
        unfold cutPoint
        have hnum : 0 ≤ 7 * Real.log P - innerC0 := by linarith only [hlogP1, innerC0_bounds.2]
        have : 0 ≤ (7 * Real.log P - innerC0) / P := div_nonneg hnum hP0.le
        linarith only [this]
      exact hcut.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    obtain ⟨he1, he2⟩ := hpt_id x hx0
    obtain ⟨-, -, -, hhot_h6, -⟩ := hh6 β hβ_h6 ν hνI x hx0
    obtain ⟨h1, h2⟩ := hhot_h6 hx1
    have hE_eq : famEw canonK canonK' ν β x = E x := by unfold famEw E profEvalE profW; rw [abs_of_nonneg hx0]
    have hf_eq : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = f x := by
      unfold f profF; rw [abs_of_nonneg hx0]
    have hE0 : 0 < E x := Real.exp_pos _
    have hf0 : 0 < f x := by rw [← hf_eq]; exact hc1_β.2.2.2.2.1 x hx0
    have h30 : (30600 : ℝ) ≤ Npar.eval a := by linarith only [(hNpar_ge a ha1).2]
    have h450 : (450 : ℝ) ≤ Npar.eval a := by linarith only [h30]
    refine ⟨?_, ?_⟩
    · rw [he1, hE_eq, abs_mul, abs_of_pos hE0]
      calc E x * |wDot canonK canonK' ν β x| ≤ E x * 450 := mul_le_mul_of_nonneg_left h1 hE0.le
        _ = 450 * E x := by ring
        _ ≤ Npar.eval a * E x := mul_le_mul_of_nonneg_right h450 hE0.le
    · rw [he2, abs_mul, abs_of_pos hν0]
      rw [show Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) = E x from hE_eq, hf_eq] at h2
      calc ν * |rDot canonK canonK' ν β x|
          ≤ ν * (30600 * P * (1 + x) * (1 / ν * E x * f x)) := mul_le_mul_of_nonneg_left h2 hν0.le
        _ = 30600 * P * (1 + x) * E x * f x := by field_simp [hν0.ne']
        _ ≤ Npar.eval a * P * (1 + x) * E x * f x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h30 hP0.le) (by linarith only [hx0]))
              hE0.le) hf0.le
  exact ⟨hμdot, hEdot_meas, hEfdot_meas, hglob, hstrip, hcold, hhot⟩

/-- **S-b Part (2) (SEAMS S12 bounded-`M` repair, `fasttransferv4_contour_part2_boundedM Φ.PF M₀`)**:
Immediate corollary of `fasttransferv4_contour_part2_final_proved` for any fixed `M₀ > 0`
(e.g. `M₀ = C.M`), recovering the literal linear `(1 + M * log P) * E x` strip bound on `|Efdot x|`
for all `M ∈ (0, M₀]`. -/
theorem fasttransferv4_contour_part2_boundedM_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {M₀ : ℝ} (hM₀ : 0 < M₀) :
    fasttransferv4_contour_part2_boundedM Φ.PF M₀ := by
  intro hν23 hν1
  obtain ⟨Cpar, Npar, βstar, hCp, hβmin, hall⟩ :=
    fasttransferv4_contour_part2_final_proved Φ hν23 hν1
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  let factor : PosPoly := PosPoly.linear (1 + M₀) (1 + M₀) (by linarith only [hM₀]) (by linarith only [hM₀])
  let Npar' : PosPoly := Npar.mul factor
  have hfac_eval : ∀ a : ℝ, factor.eval a = (1 + M₀) * (1 + a) := fun a => by
    simp only [factor, PosPoly.eval_linear]; ring
  have hN'_ge : ∀ a ≥ (0 : ℝ), Npar.eval a ≤ Npar'.eval a := fun a ha => by
    simp only [Npar', PosPoly.eval_mul, hfac_eval]
    exact le_mul_of_one_le_right (Npar.eval_nonneg ha) (by nlinarith only [hM₀, ha])
  refine ⟨Cpar, Npar', max βstar β_cf, hCp, hβmin.trans (le_max_left _ _), fun β hβ hβs => ?_⟩
  have hβ1 : βstar ≤ β := (le_max_left _ _).trans hβs
  have hβ2 : β_cf ≤ β := (le_max_right _ _).trans hβs
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hall β hβ hβ1
  have hcf_b := hcf β hβ2 ν hνI
  let a := refA ν β
  let P := refP ν β
  have ha5 : (50000 : ℝ) ≤ a := hcf_b.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hcf_b.hPb
  have ha0 : 0 ≤ a := by linarith only [ha5]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlogP_le_a : Real.log P ≤ a := by
    have h1 : P ≤ Real.exp a := by
      have hPb : P ≤ 4 * Real.sqrt a * Real.exp (a / 2) := (Pstar_bounds (by linarith only [ha5] : (1 : ℝ) ≤ a)).2
      have hsq : 4 * Real.sqrt a ≤ Real.exp (a / 2) := by
        have hlin : 4 * a ≤ Real.exp (a / 2) := by
          have := Real.sum_le_exp_of_nonneg (by linarith only [ha5] : (0 : ℝ) ≤ a / 2) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at this
          nlinarith only [this, ha5]
        have hrt : Real.sqrt a ≤ a := by
          rw [Real.sqrt_le_left ha0]; nlinarith only [ha5]
        linarith only [hlin, hrt]
      calc P ≤ 4 * Real.sqrt a * Real.exp (a / 2) := hPb
        _ ≤ Real.exp (a / 2) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
    exact (Real.log_le_iff_le_exp hP0).mpr h1
  have hlogP_pos : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP8])
  refine ⟨q1, q2, q3, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (q4 x hx).trans (mul_le_mul_of_nonneg_right (hN'_ge a ha0) (sq_nonneg P))
  · intro M hM hMM₀ x hx hη
    obtain ⟨s1, s2, _⟩ := q5 M hM x hx hη
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    have hlog_nn : 0 ≤ 1 + M * Real.log P := by positivity
    have hlin_le : 1 + M * Real.log P ≤ factor.eval a := by
      rw [hfac_eval]
      have h1 : M * Real.log P ≤ M₀ * a := mul_le_mul hMM₀ hlogP_le_a hlogP_pos hM₀.le
      nlinarith only [h1, hM₀, ha0]
    refine ⟨s1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN'_ge a ha0) hlog_nn) hE0), ?_⟩
    calc |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β|
        ≤ Npar.eval a * (1 + M * Real.log P) ^ 2 * profEvalE ν β x := s2
      _ = Npar.eval a * (1 + M * Real.log P) * (1 + M * Real.log P) * profEvalE ν β x := by ring
      _ ≤ Npar.eval a * factor.eval a * (1 + M * Real.log P) * profEvalE ν β x := by
          have h1 : Npar.eval a * (1 + M * Real.log P) ≤ Npar.eval a * factor.eval a :=
            mul_le_mul_of_nonneg_left hlin_le (Npar.eval_nonneg ha0)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlog_nn) hE0
      _ = Npar'.eval a * (1 + M * Real.log P) * profEvalE ν β x := by
          simp only [Npar', PosPoly.eval_mul]
  · intro K hK x hx
    have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    exact ⟨(q6 K hK x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN'_ge a ha0) hP0.le) hE0),
      (q6 K hK x hx).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN'_ge a ha0) (sq_nonneg P)) hE0)⟩
  · intro x hx
    have hE_pos : 0 < profEvalE ν β x := Real.exp_pos _
    have h0 : 0 ≤ |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| := abs_nonneg _
    have hNp := Npar.eval_pos ha0
    have hmul_nn : 0 ≤ (1 + x) * profF ν β x := by
      by_contra hneg; push Not at hneg
      have h1 : Npar.eval a * P * (1 + x) * profEvalE ν β x * profF ν β x =
          (Npar.eval a * P * profEvalE ν β x) * ((1 + x) * profF ν β x) := by ring
      have h2 : (Npar.eval a * P * profEvalE ν β x) * ((1 + x) * profF ν β x) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith only [(q7 x hx).2, h1, h2, h0]
    refine ⟨(q7 x hx).1.trans (mul_le_mul_of_nonneg_right (hN'_ge a ha0) hE_pos.le), (q7 x hx).2.trans ?_⟩
    have h1 : Npar.eval a * P * (1 + x) * profEvalE ν β x * profF ν β x =
        Npar.eval a * (P * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    have h2 : Npar'.eval a * P * (1 + x) * profEvalE ν β x * profF ν β x =
        Npar'.eval a * (P * profEvalE ν β x * ((1 + x) * profF ν β x)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (hN'_ge a ha0) (by positivity)

end ThermoBlowup.Dyn.Final.S
