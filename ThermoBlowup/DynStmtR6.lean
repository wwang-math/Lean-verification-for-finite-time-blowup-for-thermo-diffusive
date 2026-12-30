/-
Copyright (c) 2026. All rights reserved.

# Track ES (Part b5): Audited & Repaired Statements for Part VIIC (`rc9:*` and `evo:*`, #60–#79)

This file defines the repaired `Prop`-valued statements `<label>_statement'` for all 20 unfinished
results in Part VIIC ("Closing the argument", paper lines 29182–30795), in namespace
`ThermoBlowup.Dyn`, enforcing Rule 5 of `COMMON.md`:

* **Full `rc9:physical` (`rc9_physical_statement'`)**: adds uniqueness, `C^∞([0, τmax) × ℝ)`
  regularity with all iterated derivatives bounded on `[0, τ'] × ℝ`, PDE up to `τ = 0` via
  `dTimeOn`, evenness in the parametric part, and both uniform-in-`X` and joint `(τ, X, θ)`
  continuity of `(F, T)`, `∂_X(F, T)`, `∂_X²(F, T)`, `∂_τ(F, T)`.
* **Quantifier orders & missing standing hypotheses repaired**:
  - `rc9:Qfree`: adds `2/3 ≤ ν < 1`, moves `∃ N` outside `∀ β`, restores `0.9 * a ≤ lam`,
    enlargable strip width `M`, and the exact `(uc8:en1)`, `(uc8:en2)`, `(uc8:Dbound)` displays.
  - `rc9:frames`, `rc9:fastloc`, `rc9:fast`, `rc9:relfour`: fixes the invalid `C.K ≤ Kcut`
    quantifier order (`Kstar ≤ Kcut ∧ Kcut + 1 ≤ C.K` so `(H1)–(H9)` holds on `|η| ≤ Z + log P`),
    adds `2/3 ≤ ν < 1`.
  - `CutsK2 PF C`: formalizes condition `(K2)` of Section `rc9:data` (paper lines 29636–29639)
    for `rc9:negl`, `rc9:admissible`, `rc9:closure`, `rc9:chart`, `rc9:tubeimplies`,
    `rc9:initialstate`.
  - `rc9:admissible`: adds `C_b^k` continuity for every `k : ℕ` and `IsNegligible u₀, Q u₀`.
  - `rc9:closure`: adds `ChartCtx`, interval-aware `TubeInputsTIOn`, and `(R10)` `CutResSmallOn`.
  - `rc9:reg`: restores `(b)` `(β, x)` continuity & `E_β` `C¹` into `L^∞`, and `(c)` local `C¹`
    fixed-space Riesz projections `Π^0_{i,β}` with polynomial growth bounds.
  - `rc9:chart`: replaces junk two-sided `deriv` at `s = 0` with `derivWithin ... (Ici 0)`, uses
    `IsParamPhysicalFlow` & `IsChartTrajOn'`, adds `1 < βch`, uniqueness of maximal trajectory,
    and `(rc9:phaseeq)` (`h' ∂_h G = 𝔥^0`) with named `chartPhaseRhsH0`.
  - `rc9:cont`: adds `IsParamPhysicalFlow`, non-junk `derivWithin ... (Ici 0)` and `cVelOn`,
    continuity of `∂_h G`, and `ContDiffOn ℝ 1` in `s` of `q_s, q_amp, 𝔞₁, 𝔞₂, 𝔷_f`.
  - `rc9:tubeimplies` & `rc9:initialstate`: fixes the unprovable arbitrary-`sc` quantifiers using
    `IsMainsecBound` (`ProfileMainsecBounds`) and the exact Step `(i)/(iii)/(iv)` inequalities,
    adds `ChartCtx` + `IsChartTrajOn'`, replaces junk derivatives at `s = 0` with `derivWithin`
    and `cVelOn`, and includes `CutResSmallOn` in `rc9:tubeimplies`.
  - `rc9:main`, `evo:origin`, `evo:terminal`: use `TubeP1_P5On ... (Ici 0)`, `IsChartTrajOn'`,
    `ChartCtx`, `RegionalHypH2`, and parameter regime `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`.

1.  `rc9_layer_statement'`        (#60, `rc9:layer`,        paper line 29182)
2.  `rc9_Qfree_statement'`        (#61, `rc9:Qfree`,        paper line 29278)
3.  `rc9_frames_statement'`       (#62, `rc9:frames`,       paper line 29335)
4.  `rc9_fastloc_statement'`      (#63, `rc9:fastloc`,      paper line 29403)
5.  `rc9_fast_statement'`         (#64, `rc9:fast`,         paper line 29440)
6.  `rc9_amp_statement'`          (#65, `rc9:amp`,          paper line 29475)
7.  `rc9_relfour_statement'`      (#66, `rc9:relfour`,      paper line 29605)
8.  `rc9_negl_statement'`         (#67, `rc9:negl`,         paper line 29745)
9.  `rc9_admissible_statement'`   (#68, `rc9:admissible`,   paper line 29826)
10. `rc9_closure_statement'`      (#69, `rc9:closure`,      paper line 29981)
11. `rc9_physical_statement'`     (#70, `rc9:physical`,     paper line 30085)
12. `rc9_reg_statement'`          (#71, `rc9:reg`,          paper line 30118)
13. `rc9_chart_statement'`        (#72, `rc9:chart`,        paper line 30263)
14. `rc9_cont_statement'`         (#73, `rc9:cont`,         paper line 30366)
15. `rc9_tubeimplies_statement'`  (#74, `rc9:tubeimplies`,  paper line 30499)
16. `rc9_initialstate_statement'` (#75, `rc9:initialstate`, paper line 30528)
17. `rc9_main_statement'`         (#76, `rc9:main`,         paper line 30584)
18. `evo_origin_statement'`       (#77, `evo:origin`,       paper line 30669)
19. `evo_terminal_statement'`     (#78, `evo:terminal`,     paper line 30707)
20. `evo_vanishing_statement'`    (#79, `evo:vanishing`,    paper line 30777)
-/
import ThermoBlowup.DynStmtR5

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### 1. Shared Part VIIC definitions (`dTimeOn`, `CutsK2`, `IsMainsecBound`, `IsFullPhysicalSol`, `chartPhaseRhsH0`) -/

/-- One-sided-at-zero time derivative `∂_τ u(τ, X)` within `[0, ∞)` (agrees with `dTime u τ X`
for `τ > 0` and avoids junk two-sided derivative at `τ = 0`). -/
noncomputable def dTimeOn (u : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ :=
  derivWithin (fun t => u t X) (Ici (0 : ℝ)) τ

lemma dTimeOn_eq_dTime {u : ℝ → ℝ → ℝ} {τ X : ℝ} (hτ : 0 < τ) :
    dTimeOn u τ X = dTime u τ X := by
  unfold dTimeOn dTime
  exact derivWithin_of_mem_nhds (Ici_mem_nhds hτ)

/-- Condition `(K2)` of Section `rc9:data` (paper lines 29636–29639): the fuel-tail cut `C.Kf`
is large enough that for all sufficiently large profiles `β` and all four selected modes
`i ∈ {1, 2, f, amp}`, on `η ≥ C.Kf log P` the fuel component `χ_{i,u}`, its first two
derivatives, and `(D χ_i)_u` are bounded by `θ_i P^{-H₀ - H - 12} (1 + x)³`. -/
def CutsK2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (Np N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let P := refP ν β
      let S := PF.five β hβ
      let Zf := C.Kf * Real.log P
      ∀ i ∈ selectedModes,
        let θi := colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
        ∀ x ≥ 0, Zf ≤ etaCoord P x →
          |S.chiU i x| + |deriv (S.chiU i) x| + |deriv (deriv (S.chiU i)) x| +
            |dilOp (S.chiU i) x| ≤ θi * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3

/-- Non-existential witness predicate for `ProfileMainsecBounds PF C` (Steps `(i)` and `(iii)` of
Section `rc9:mainsec`, paper lines 30426–30438). -/
def IsMainsecBound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (Ncent : PosPoly) (βcent : ℝ) : Prop :=
  βmin ≤ βcent ∧
    ∀ β (hβ : βmin ≤ β), βcent ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      1 ≤ a ∧ a ≤ 3 * Real.log β ∧
      0 ≤ μ ∧ μ ≤ Ncent.eval a * β ^ (-ν⁻¹) ∧
      β ≤ P ∧ 2 ≤ P ∧
      (∀ i ∈ centralModes,
        P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU i) (S.chiV i) ≤ Ncent.eval a ∧
        P * |S.pinCoeff i| ≤ Ncent.eval a) ∧
      8 * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .fast) (S.chiV .fast) ≤ Ncent.eval a * P

lemma profileMainsecBounds_iff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) :
    ProfileMainsecBounds PF C ↔ ∃ Ncent βcent, IsMainsecBound PF C Ncent βcent := Iff.rfl

/-- Full non-parametric physical solution package of Lemma `rc9:physical` (paper lines 30085–30094):
existence, **uniqueness**, **`C^∞([0, τmax) × ℝ)` regularity** with all derivatives bounded on
`[0, τ'] × ℝ`, PDE up to `τ = 0`, evenness, `0 ≤ F ≤ ‖F₀‖_∞`, `T ≥ 0`, and blowup alternative. -/
def IsFullPhysicalSol (ν : ℝ) (ρ : ℕ) (F₀ T₀ : ℝ → ℝ) (τmax : EReal)
    (F T : ℝ → ℝ → ℝ) : Prop :=
  let dom : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ (p.1 : EReal) < τmax}
  (0 : EReal) < τmax ∧
  -- Classical solution on every finite subinterval `(0, τ') ⊂ [0, τmax)`
  (∀ τ' : ℝ, 0 < τ' → (τ' : EReal) < τmax →
    IsClassicalSolution ν (expPow ρ) F₀ T₀ τ' F T) ∧
  -- Uniqueness of classical solutions on `[0, τ')`
  (∀ (τ' : ℝ) (F' T' : ℝ → ℝ → ℝ), 0 < τ' → (τ' : EReal) < τmax →
    IsClassicalSolution ν (expPow ρ) F₀ T₀ τ' F' T' →
    ∀ τ ∈ Ico 0 τ', ∀ X, F' τ X = F τ X ∧ T' τ X = T τ X) ∧
  -- `C^∞` regularity on `[0, τmax) × ℝ` with all derivatives bounded on `[0, τ'] × ℝ`
  ContDiffOn ℝ ∞ (Function.uncurry F) dom ∧
  ContDiffOn ℝ ∞ (Function.uncurry T) dom ∧
  (∀ τ' : ℝ, 0 ≤ τ' → (τ' : EReal) < τmax → ∀ n : ℕ, ∃ M : ℝ,
    ∀ τ ∈ Icc 0 τ', ∀ X : ℝ,
      ‖iteratedFDerivWithin ℝ n (Function.uncurry F) dom (τ, X)‖ ≤ M ∧
      ‖iteratedFDerivWithin ℝ n (Function.uncurry T) dom (τ, X)‖ ≤ M) ∧
  -- PDE holds on `[0, τmax) × ℝ` (one-sided in `τ` at `τ = 0`)
  (∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax → ∀ X : ℝ,
    dTimeOn F τ X = ν * dSpace2 F τ X - F τ X * expPow ρ (T τ X) ∧
    dTimeOn T τ X = dSpace2 T τ X + F τ X * expPow ρ (T τ X)) ∧
  -- Initial data, evenness, fuel cap, nonnegativity
  (∀ X, F 0 X = F₀ X ∧ T 0 X = T₀ X) ∧
  (∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax → ∀ X,
    F τ (-X) = F τ X ∧ T τ (-X) = T τ X ∧
    0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x ∧ 0 ≤ T τ X) ∧
  -- Blowup alternative
  (∀ τ_fin : ℝ, τmax = (τ_fin : EReal) →
    ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < T τ X)

/-- Full parametric physical flow package on `𝒬 = cube 4` of Lemma `rc9:physical`
(paper lines 30094–30099): `IsFullPhysicalSol` for every `θ ∈ cube 4`, openness of
`{(τ, θ) : τ < τmax(θ)}` (lower semicontinuity of `τmax`), uniform-in-`X` continuity in `(τ, θ)`,
and joint continuity in `(τ, X, θ)` of `(F, T)`, `∂_X(F, T)`, `∂_X²(F, T)`, `∂_τ(F, T)`. -/
def IsParamPhysicalFlow (ν : ℝ) (ρ : ℕ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ)
    (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) : Prop :=
  let domTXθ : Set (ℝ × ℝ × (Fin 4 → ℝ)) :=
    {p | p.2.2 ∈ cube 4 ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2}
  (∀ θ ∈ cube 4, IsFullPhysicalSol ν ρ (F₀ θ) (T₀ θ) (τmax θ) (F θ) (T θ)) ∧
  -- Openness of `{(τ, θ) : 0 ≤ τ < τmax(θ)}` + uniform-in-`X` continuity of `(F, T), ∂_X, ∂_X², ∂_τ`
  (∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 → ∀ ε > 0,
    ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
      ∀ τ : ℝ, 0 ≤ τ → |τ - τ0| < δ →
        (τ : EReal) < τmax θ ∧
        ∀ X : ℝ,
          |F θ τ X - F θ0 τ0 X| < ε ∧ |T θ τ X - T θ0 τ0 X| < ε ∧
          |dSpace (F θ) τ X - dSpace (F θ0) τ0 X| < ε ∧
          |dSpace (T θ) τ X - dSpace (T θ0) τ0 X| < ε ∧
          |dSpace2 (F θ) τ X - dSpace2 (F θ0) τ0 X| < ε ∧
          |dSpace2 (T θ) τ X - dSpace2 (T θ0) τ0 X| < ε ∧
          |dTimeOn (F θ) τ X - dTimeOn (F θ0) τ0 X| < ε ∧
          |dTimeOn (T θ) τ X - dTimeOn (T θ0) τ0 X| < ε) ∧
  -- Joint continuity in `(τ, X, θ)` on `domTXθ`
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => F p.2.2 p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => T p.2.2 p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dSpace (F p.2.2) p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dSpace (T p.2.2) p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dSpace2 (F p.2.2) p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dSpace2 (T p.2.2) p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dTimeOn (F p.2.2) p.1 p.2.1) domTXθ ∧
  ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dTimeOn (T p.2.2) p.1 p.2.1) domTXθ

/-- Exact `c`-free right-hand side `𝔥^0` of the chart phase equation `h' · ∂_h G = 𝔥^0`
(`rc9:phaseeq`, paper lines 25855, 30277–30282). -/
noncomputable def chartPhaseRhsH0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : βmin ≤ y.β s) : ℝ :=
  let ys := y.state s
  let a := ys.a ν
  let e := ys.speedE ν ρ
  let μ := ys.mu ν
  let ε := ys.eps ν ρ
  let Ss := PF.five (y.β s) hβ
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  let lam := ys.lam ρ
  ys.phik PF ρ χ F T hβ +
    Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
    Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
    2 * a * ys.b * (Ss.sigmaFn (dilOp Vu) (dilOp Vv) -
      Ss.sigmaFn (fun x => (1 - χ (lam * x)) * refFaU ν (y.β s) x)
        (fun x => (1 - χ (lam * x)) * refFaV ν (y.β s) x)) +
    Ss.sigmaFn
      (fun x => nonlinExpOnlyU ν (y.β s) Vu Vv x +
        χ (lam * x) * lawRemLhU ν ρ ys Vu Vv x +
        e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
        μ * Vu x + y.cutRes0U' ν ρ χ F T I s x)
      (fun x => nonlinExpOnlyV ν (y.β s) Vu Vv x +
        χ (lam * x) * lawRemLhV ν ρ ys Vu Vv x +
        ε * ys.yh ν x - e * refSdotV ν (y.β s) x +
        y.cutRes0V' ν ρ χ F T I s x) +
    ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) -
    ys.b * ε * (1 - Ss.deltaG) +
    e * sigmaDotFn PF (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)

/-! ### 60. Lemma `rc9:layer` (paper line 29182) -/

/-- **Repaired Lemma `rc9:layer` (paper line 29182).**
Already matches the paper statement verbatim (`DynStmt5.rc9_layer_statement`). -/
abbrev rc9_layer_statement' (ν : ℝ) (C : CutsData) : Prop :=
  rc9_layer_statement ν C

/-! ### 61. Proposition `rc9:Qfree` (paper line 29278) -/

/-- **Repaired Proposition `rc9:Qfree` (paper line 29278).**
Adds `2/3 ≤ ν < 1`, moves `∃ N` outside `∀ β`, allows the strip width `C.M` to be sufficiently
large w.r.t. `cf`, restores the paper's `0.9 * a ≤ lam` threshold, and states the exact energy
inequalities `(uc8:en1)`, `(uc8:en2)`, and `(uc8:Dbound)` (paper lines 27130–27141). -/
def rc9_Qfree_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ Mstar : ℝ, 0 < Mstar ∧
      ∀ (C : CutsData), Mstar ≤ C.M →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let E := profEvalE ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            -- (i) Qualitative polynomial growth `(Q)` holds unconditionally for unstable modes
            (∀ j ∈ unstableModes, QualHypQ S j) ∧
            -- (ii) Energy bounds `(uc8:en1)`, `(uc8:en2)`, `(uc8:Dbound)` for `Y ∈ D(𝓛_β)`
            ∀ (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)),
              (9 / 10 : ℝ) * a ≤ lam →
              let g : H2Space a := (lam : ℂ) • (Y : H2Space a) - D.linOp Y
              let Yu := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
              let Yv := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
              let gu := fun x => (ouRep D.ha g.1 |x|).re
              let gv := fun x => (ouRep D.ha g.2 |x|).re
              IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
              let nY := x2Norm a Yu Yv
              let nY0 := y0FnNorm a P C.M E Yu Yv
              let nxY := x2Norm a (fun x => x * Yu x) (fun x => x * Yv x)
              let H1 := (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint C.M P), E x * |Yu x| * |Yv x| * gw a x
              let Hx2 := (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint C.M P), x ^ 2 * E x * |Yu x| * |Yv x| * gw a x
              -- `(uc8:en1)`
              (lam / 4) * nY ^ 2 + ν * x2Norm a (deriv Yu) (deriv Yv) ^ 2 ≤
                x2Norm a gu gv * nY + N.eval a * nY0 ^ 2 + H1 ∧
              -- `(uc8:en2)`
              (lam / 4) * nxY ^ 2 + ν * x2Norm a (fun x => x * deriv Yu x) (fun x => x * deriv Yv x) ^ 2 ≤
                x2Norm a (fun x => x * gu x) (fun x => x * gv x) * nxY +
                  nY ^ 2 + N.eval a * nY0 ^ 2 + Hx2 ∧
              -- `(uc8:Dbound)`
              nxY + x2Norm a (dilOp Yu) (dilOp Yv) ≤
                N.eval a * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) +
                  nY + P * nY0)

/-! ### 62. Proposition `rc9:frames` (paper line 29335) -/

/-- **Repaired Proposition `rc9:frames` (paper line 29335).**
Adds `2/3 ≤ ν < 1` and fixes the cut quantifier order (`Kstar ≤ Kcut ∧ Kcut + 1 ≤ C.K` so
`(H1)–(H9)` holds on `|η| ≤ (Kcut + 1) log P = Z + log P`, matching paper line 29360). -/
def rc9_frames_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData) (Kcut : ℝ), C.H ≤ Htarget → Kstar ≤ Kcut → Kcut + 1 ≤ C.K →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let μ := refMu ν β
            let S := PF.five β hβ
            let Z := Kcut * Real.log P
            let xc := cutPoint (-Kcut) P
            let xZ := cutPoint Kcut P
            let f := profF ν β
            let d := refDepth ν β
            ∀ j ∈ frameModes,
              let θj := N.eval a * frameVarpi ν β (S.eig j) Np * |S.pinCoeff j|
              -- (a) hot side
              (∀ x ≥ xZ,
                |S.chiV j x| + |deriv (S.chiV j) x| ≤ θj * (1 + x) ∧
                |S.chiU j x| + |deriv (S.chiU j) x| ≤ P ^ (-Htarget) * |S.pinCoeff j| * (1 + x) ^ 3) ∧
              -- (b) strip
              (∀ x ≥ 0, |etaCoord P x| ≤ Z →
                |S.chiU j x| + |S.chiV j x| +
                  P⁻¹ * (|deriv (S.chiU j) x| + |deriv (S.chiV j) x|) ≤ θj) ∧
              -- (c) cold side
              (∀ x ∈ Icc 0 xc,
                |S.chiU j x| ≤ θj * f x ∧
                |S.chiV j x| ≤ θj * (1 + d x) ∧
                gwNu a ν x * |deriv (S.chiU j) x| ≤ θj * μ * P ∧
                gw a x * |deriv (S.chiV j) x| ≤ θj)

/-! ### 63. Lemma `rc9:fastloc` (paper line 29403) -/

/-- **Repaired Lemma `rc9:fastloc` (paper line 29403).**
Adds `2/3 ≤ ν < 1` and fixes the cut quantifier order (`Kstar ≤ Kcut ∧ Kcut + 1 ≤ C.K`). -/
def rc9_fastloc_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
      0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
      ∃ Kstar : ℝ, 0 < Kstar ∧
        ∀ (C : CutsData) (Kcut : ℝ), C.H ≤ Htarget → Kstar ≤ Kcut → Kcut + 1 ≤ C.K →
          ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
            ∀ β (hβ : βmin ≤ β), βstar ≤ β →
              ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
              let a := refA ν β
              let P := refP ν β
              let S := PF.five β hβ
              let xc := cutPoint (-Kcut) P
              let xZ := cutPoint Kcut P
              (∀ x ∈ Icc 0 xc,
                |S.phiU .fast x| + |S.phiV .fast x| +
                  P⁻¹ * (|deriv (S.phiU .fast) x| + |deriv (S.phiV .fast) x|) ≤
                  N.eval a * P * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Htarget)) ∧
              (∀ x ≥ xZ,
                |S.phiU .fast x| + |S.phiV .fast x| +
                  P⁻¹ * (|deriv (S.phiU .fast) x| + |deriv (S.phiV .fast) x|) ≤
                  N.eval a * P * Real.exp (-(c₂ * P * (x - xZ))) + P ^ (-Htarget) * (1 + x))

/-! ### 64. Corollary `rc9:fast` (paper line 29440) -/

/-- **Repaired Corollary `rc9:fast` (paper line 29440).**
Adds `2/3 ≤ ν < 1` and fixes the cut quantifier order (`Kstar ≤ Kcut ∧ Kcut + 1 ≤ C.K`). -/
def rc9_fast_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
      0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
      ∃ Kstar : ℝ, 0 < Kstar ∧
        ∀ (C : CutsData) (Kcut : ℝ), C.H ≤ Htarget → Kstar ≤ Kcut → Kcut + 1 ≤ C.K →
          ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
            ∀ β (hβ : βmin ≤ β), βstar ≤ β →
              ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
              let a := refA ν β
              let P := refP ν β
              let μ := refMu ν β
              let S := PF.five β hβ
              let Z := Kcut * Real.log P
              let xc := cutPoint (-Kcut) P
              let xZ := cutPoint Kcut P
              let f := profF ν β
              let θf := N.eval a * P
              (∀ x ∈ Icc 0 xc,
                |S.chiU .fast x| ≤ θf ∧ |S.chiU .fast x| ≤ θf * f x ∧
                |S.chiV .fast x| ≤ θf ∧
                gwNu a ν x * |deriv (S.chiU .fast) x| ≤ θf * μ * P ∧
                gw a x * |deriv (S.chiV .fast) x| ≤ θf) ∧
              (∀ x ≥ 0, |etaCoord P x| ≤ Z →
                |S.chiU .fast x| + |S.chiV .fast x| +
                  P⁻¹ * (|deriv (S.chiU .fast) x| + |deriv (S.chiV .fast) x|) ≤ θf) ∧
              (∀ x ≥ xZ,
                |S.chiV .fast x| ≤ θf * (1 + x) ∧
                |deriv (S.chiV .fast) x| ≤
                  θf * P * Real.exp (-(c₂ * P * (x - xZ))) + N.eval a * (1 + x) ∧
                |S.chiU .fast x| + |deriv (S.chiU .fast) x| ≤ P ^ (-Htarget) * (1 + x) ^ 3)

/-! ### 65. Proposition `rc9:amp` (paper line 29475) -/

/-- **Repaired Proposition `rc9:amp` (paper line 29475).**
Adds the standing parameter hypothesis `1/2 ≤ ν < 1`. -/
def rc9_amp_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  1 / 2 ≤ ν → ν < 1 → rc9_amp_statement PF C

theorem rc9_amp_statement_imp' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) :
    rc9_amp_statement PF C → rc9_amp_statement' PF C :=
  fun h _ _ => h

/-! ### 66. Corollary `rc9:relfour` (paper line 29605) -/

/-- **Repaired Corollary `rc9:relfour` (paper line 29605).**
Adds `2/3 ≤ ν < 1` and allows `C.K` to dominate both `4 * Ke` and `Kstar(cf)`. -/
def rc9_relfour_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Ke : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 < Ke →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), max (4 * Ke) Kstar ≤ C.K →
        ∃ (η₀ : ℝ) (N : PosPoly) (βstar : ℝ), 0 ≤ η₀ ∧ βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let P := refP ν β
            let S := PF.five β hβ
            let ηe := Ke * Real.log P
            let f := profF ν β
            ∀ i ∈ selectedModes,
              let θi := colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
              (∀ x ≥ 0, η₀ ≤ etaCoord P x → etaCoord P x ≤ ηe →
                |S.chiU i x| ≤ θi * (1 + etaCoord P x) * f x) ∧
              (∀ x ≥ 0, etaCoord P x ≤ η₀ → |S.chiU i x| ≤ θi * f x)

/-! ### 67. Lemma `rc9:negl` (paper line 29745) -/

/-- **Repaired Lemma `rc9:negl` (paper line 29745).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, and `(K2)` (`CutsK2 PF C`). -/
def rc9_negl_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → CutsK2 PF C →
  rc9_negl_statement PF ρ C χ

theorem rc9_negl_statement_imp' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    rc9_negl_statement PF ρ C χ → rc9_negl_statement' PF ρ C χ :=
  fun h _ _ _ _ _ => h

/-! ### 68. Theorem `rc9:admissible` (paper line 29826) -/

/-- **Repaired Theorem `rc9:admissible` (paper line 29826).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `CutsK2 PF C`, upgrades `C_b^4` continuity in `(a)`
to `C_b^k` for every `k : ℕ` (paper line 29833), and adds `IsNegligible u₀, Q u₀` in `(f)`. -/
def rc9_admissible_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (Cbd : ℝ) (N Ninit Np : PosPoly) (βstar : ℝ), 0 < Cbd ∧ βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let μ₀ := refMu ν β₀
        let Δ₀ := deltaScale M₀ ρ a₀ β₀
        let S₀ := PF.five β₀ hβ₀
        let Z₀ := C.K * Real.log P₀
        let xc := cutPoint (-C.K) P₀
        let xZ := cutPoint C.K P₀
        let ηe := 2 * C.Kf * Real.log P₀ + 1
        let d₀ := refDepth ν β₀
        let f₀ := profF ν β₀
        -- Continuity of `α ↦ D(α)` into `C_b^Kdeg(ℝ)^2` for EVERY `Kdeg : ℕ`
        (∀ (Kdeg : ℕ) (α0 : Fin 4 → ℝ), InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α0 →
          ∀ ε > 0, ∃ δ > 0, ∀ α, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α →
            (∀ i : Fin 4, |α i - α0 i| < δ) →
            ∀ (k : ℕ), k ≤ Kdeg → ∀ X : ℝ,
              |iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) X -
                iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α0) X| < ε ∧
              |iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) X -
                iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α0) X| < ε) ∧
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α →
          let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
          let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
          let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
          let z := familyZ PF C β₀ hβ₀ α
          let Fconst := fun (_ : ℝ) X => F₀ X
          let Tconst := fun (_ : ℝ) X => T₀ X
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
          let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
          let u0u := fun x => y₀m.augUu ν ρ χ Fconst x -
            (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x +
              α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x)
          let u0v := fun x => y₀m.augUv ν ρ χ Tconst x -
            (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x +
              α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x)
          let Qu0u := fun x => u0u x -
            S₀.psiFn .weak u0u u0v * S₀.phiU .weak x - S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
          let Qu0v := fun x => u0v x -
            S₀.psiFn .weak u0u u0v * S₀.phiV .weak x - S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
          let epsStar := alphaEpsStar ν β₀ ρ M₀ Np N (S₀.eig .frame1)
            (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α
          -- (a) Regularity and sign
          IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
          (∀ X, F₀ X ≤ Cbd ∧ T₀ X ≤ Cbd * y₀.Theta ρ) ∧
          (∀ x ≥ 0, etaCoord P₀ x ≤ ηe →
            (1 / 2) * f₀ x ≤ f₀ x + z.1 x ∧ f₀ x + z.1 x ≤ 2 * f₀ x) ∧
          (∀ x ≥ 0, ηe ≤ etaCoord P₀ x → z.1 x = 0) ∧
          -- (b) Cold side `[0, x_c]`
          (∀ x ∈ Icc 0 xc,
            |z.2 x| ≤ epsStar * Δ₀ * (1 + d₀ x) ∧
            gwNu a₀ ν x * |deriv z.1 x| ≤ epsStar * μ₀ * P₀ * Δ₀ ∧
            gw a₀ x * |deriv z.2 x| ≤ epsStar * Δ₀) ∧
          -- (c) Strip `|η| ≤ Z₀`
          (∀ x ≥ 0, |etaCoord P₀ x| ≤ Z₀ →
            |z.1 x| + |z.2 x| ≤ epsStar * Δ₀ ∧
            |deriv z.1 x| + |deriv z.2 x| ≤ N.eval a₀ * epsStar * P₀ * Δ₀) ∧
          -- (d) Hot fuel
          (∀ x ≥ 0, 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x → z.1 x = 0) ∧
          -- (e) Hot temperature `x ≥ x_Z`
          (∀ x ≥ xZ,
            |z.2 x| ≤ N.eval a₀ * epsStar * Δ₀ ∧
            |deriv z.2 x| ≤ N.eval a₀ * epsStar * P₀ * Δ₀) ∧
          (∀ x ≥ xZ + (2 * a₀)⁻¹, |deriv z.2 x| ≤ N.eval a₀ * epsStar * Δ₀) ∧
          (∀ x ≥ C.Xc + 1, z.2 x = 0) ∧
          -- (f) Augmented form (including negligibility)
          pinFnAt wPin ν β₀ (y₀m.cutVu ν ρ χ Fconst) (y₀m.cutVv ν ρ χ Tconst) = 0 ∧
          y₀m.gaugeG PF ρ χ Fconst Tconst hβ₀ = 0 ∧
          |familyB0 PF β₀ hβ₀ α| ≤ (N.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ∧
          IsNegligible PF C β₀ u0u u0v ∧
          IsNegligible PF C β₀ Qu0u Qu0v ∧
          InitFormI0 PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (α 0) (α 1) (α 2) ∧
          -- (g) Gaussian bounds
          x2Norm a₀ (fun x => (1 + x) * dilOp z.1 x) (fun x => (1 + x) * dilOp z.2 x) ≤
            N.eval a₀ * epsStar * √P₀ * Δ₀ ∧
          (∀ x ∈ Icc 0 3, |dilOp z.1 x| + |dilOp z.2 x| ≤ N.eval a₀ * epsStar * P₀ * Δ₀) ∧
          x2Norm a₀ z.1 z.2 ≤ N.eval a₀ * P₀ * Δ₀

theorem rc9_admissible_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hK2 : CutsK2 PF C) :
    rc9_admissible_statement' PF ρ C χ → rc9_admissible_statement PF ρ C χ := by
  intro h hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨Cbd, N, Ninit, Np, βstar, hCbd, hβmin, hmain⟩ :=
    h hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf hPamp
  refine ⟨Cbd, N, Ninit, Np, βstar, hCbd, hβmin, fun β₀ K₀ hβ₀ hβs hKlo hKhi => ?_⟩
  obtain ⟨hcont, hpt⟩ := hmain β₀ K₀ hβ₀ hβs hKlo hKhi
  refine ⟨fun α0 hα0 => hcont 4 α0 hα0, fun α hα => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, h15, h16, h17, h18⟩ :=
    hpt α hα
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-! ### 69. Theorem `rc9:closure` (paper line 29981) -/

/-- **Repaired Theorem `rc9:closure` (paper line 29981).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `CutsK2 PF C`, `ChartCtx` on `[s₀, s_ext]` with
`s₀ ≤ s₁ ≤ s_ext`, `IsChartTrajOn'`, interval-aware `TubeInputsTIOn`, and restores `(R10)`
`CutResSmallOn` (the cutoff residual bound `‖ℐ_cut'‖_𝒢 ≤ P^{-H}` of `fimiv7:cutprepared`). -/
def rc9_closure_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (CD CP CG Nδ Nn : PosPoly) (Cstar S0 Ccap βstar : ℝ),
      0 < Cstar ∧ 4 ≤ S0 ∧ 0 < Ccap ∧ βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
          let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
          let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
          s₀ ≤ s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
          y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T s₀ (Icc s₀ s_ext) →
          TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
          -- `(H2)` (`(N1)–(N5)` and `0 ≤ T ≤ C_cap Θ`)
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
          -- `(R10)` cutoff residual bound `‖ℐ_cut'‖_𝒢 ≤ P^{-H}`
          CutResSmallOn ν ρ C χ C.H F T y (Icc s₀ s_ext) s₀ s₁ ∧
          -- `(T1), (T3), (T3^+), (T9)` with constants `CD, CP, CG`
          ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let Wu := ys.filtWu PF ρ χ F T hβ
            let Wv := ys.filtWv PF ρ χ F T hβ
            let Ru := ys.remRu PF ρ χ F T hβ
            let Rv := ys.remRv PF ρ χ F T hβ
            let DVu := dilOp (ys.cutVu ν ρ χ F)
            let DVv := dilOp (ys.cutVv ν ρ χ T)
            let DWu := dilOp Wu
            let DWv := dilOp Wv
            let xc := cutPoint (-C.K) P
            prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
              CD.eval a ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ CD.eval a * P * Δ * (1 + x) ^ 4) ∧
            (∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ CP.eval a * P * Δ * (1 + x) ^ 2) ∧
            (∀ x ≥ cutPoint C.Kin P,
              P ^ C.H * (1 + x) ^ (-C.Jsp) * (|Wu x| + |Ru x|) ≤ CP.eval a * P * Δ) ∧
            (∀ x ∈ Icc 0 xc,
              |DVu x| ≤ CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
              |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
            (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4)

/-! ### 70. Lemma `rc9:physical` (paper line 30085) -/

/-- **Repaired Lemma `rc9:physical` (full paper statement, paper line 30085).**
Includes existence, **uniqueness**, **`C^∞([0, τmax) × ℝ)` regularity** with all derivatives
bounded on `[0, τ'] × ℝ`, PDE up to `τ = 0`, evenness, `0 ≤ F ≤ ‖F₀‖_∞`, `T ≥ 0`, blowup
alternative, openness of `{(τ, θ) : τ < τmax(θ)}`, and uniform-in-`X` & joint `(τ, X, θ)`
continuity of `(F, T)`, `∂_X(F, T)`, `∂_X²(F, T)`, `∂_τ(F, T)`. -/
def rc9_physical_statement' : Prop :=
  ∀ (ν : ℝ) (ρ : ℕ), 0 < ν → 2 ≤ ρ →
    (∀ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
      ∃ (τmax : EReal) (F T : ℝ → ℝ → ℝ), IsFullPhysicalSol ν ρ F₀ T₀ τmax F T) ∧
    (∀ (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ),
      (∀ θ ∈ cube 4, IsAdmissibleDatum (F₀ θ) ∧ IsAdmissibleDatum (T₀ θ)) →
      (∀ θ0 ∈ cube 4, ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
        ∀ k ≤ 4, ∀ X : ℝ,
          |iteratedDeriv k (F₀ θ) X - iteratedDeriv k (F₀ θ0) X| < ε ∧
          |iteratedDeriv k (T₀ θ) X - iteratedDeriv k (T₀ θ0) X| < ε) →
      ∃ (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ),
        IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T)

theorem rc9_physical_statement'_imp : rc9_physical_statement' → rc9_physical_statement := by
  intro h ν ρ hν hρ
  obtain ⟨h1, h2⟩ := h ν ρ hν hρ
  refine ⟨fun F₀ T₀ hF₀ hT₀ => ?_, fun F₀ T₀ hadm hcont => ?_⟩
  · obtain ⟨τmax, F, T, hpos, hsol, _, _, _, _, _, hinit, hpt, hblow⟩ := h1 F₀ T₀ hF₀ hT₀
    exact ⟨τmax, F, T, hpos, hsol, hinit, hpt, hblow⟩
  · obtain ⟨τmax, F, T, hfull, hunif, _⟩ := h2 F₀ T₀ hadm hcont
    refine ⟨τmax, F, T, fun θ hθ => ?_, fun θ0 hθ0 τ0 hτ0 hτ0lt => ?_⟩
    · obtain ⟨hpos, hsol, _, _, _, _, _, hinit, hpt, hblow⟩ := hfull θ hθ
      exact ⟨hpos, hsol, hinit, fun τ hτ0 hτlt X =>
        let p := hpt τ hτ0 hτlt X; ⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, hblow⟩
    · obtain ⟨δ, hδ, hspec⟩ := hunif θ0 hθ0 τ0 hτ0 hτ0lt 1 one_pos
      exact ⟨δ, hδ, fun θ hθ hθd τ hτ hτd => (hspec θ hθ hθd τ hτ hτd).1⟩

/-! ### 71. Lemma `rc9:reg` (paper line 30118) -/

/-- **Repaired Lemma `rc9:reg` (paper line 30118).**
Adds `2/3 ≤ ν < 1`, restores `(b)` joint continuity of `(β, x) ↦ (f, f', w₀, w₀')` and its
`β`-derivative plus `C¹` of `β ↦ E_β` into `L^∞`, and restores `(c)` continuity of `deriv λ_i`
and the local `C¹` fixed-space Riesz projections `Π^0_{i,β} ∈ ℬ(ℋ₀, 𝒟₀)` with uniform polynomial
growth bounds on `Π^0_{i,β} φ_{i,β₀}` and its first derivative (paper lines 30122–30135). -/
def rc9_reg_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ β₁ β₂ : ℝ, βstar ≤ β₁ → β₁ ≤ β₂ →
      -- (a) `a, μ, P` are `C¹` on `[β₁, β₂]` and `deriv a > 0`
      (∀ β ∈ Icc β₁ β₂,
        (∃ da > 0, HasDerivAt (refA ν) da β) ∧
        DifferentiableAt ℝ (refMu ν) β ∧
        DifferentiableAt ℝ (refP ν) β) ∧
      ContinuousOn (refA ν) (Icc β₁ β₂) ∧
      ContinuousOn (deriv (refA ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refMu ν) (Icc β₁ β₂) ∧
      ContinuousOn (deriv (refMu ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refP ν) (Icc β₁ β₂) ∧
      ContinuousOn (deriv (refP ν)) (Icc β₁ β₂) ∧
      -- (b) `(β, x) ↦ (f, f', w₀, w₀')` continuous with `β`-derivative, `F_a, Ḟ_a` envelope, `E` `C¹` in `L^∞`
      ContinuousOn (fun p : ℝ × ℝ => profF ν p.1 p.2) (Icc β₁ β₂ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (profF ν p.1) p.2) (Icc β₁ β₂ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => profW ν p.1 p.2) (Icc β₁ β₂ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => profW' ν p.1 p.2) (Icc β₁ β₂ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => refSdotU ν p.1 p.2) (Icc β₁ β₂ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => refSdotV ν p.1 p.2) (Icc β₁ β₂ ×ˢ Ici 0) ∧
      (∀ β₀ ∈ Icc β₁ β₂, ∀ ε > 0, ∃ δ > 0, ∀ β ∈ Icc β₁ β₂, |β - β₀| < δ → ∀ x ≥ 0,
        |profEvalE ν β x - profEvalE ν β₀ x| < ε ∧
        |refDot (fun β' => profEvalE ν β' x) β - refDot (fun β' => profEvalE ν β' x) β₀| < ε) ∧
      (∃ CI : ℝ, ∀ β ∈ Icc β₁ β₂, ∀ x ≥ 0,
        |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤
          CI * (1 + x) ^ 3) ∧
      -- (c) Eigenvalues `λ_i` are `C¹` on `[β₁, β₂]`, and local `C¹` fixed-space Riesz projections `Π^0_{i,β}`
      (∀ i : ModeIdx,
        let lamI := fun β' => if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0
        (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ lamI β) ∧
        ContinuousOn lamI (Icc β₁ β₂) ∧
        ContinuousOn (deriv lamI) (Icc β₁ β₂)) ∧
      (∀ (β₀ : ℝ) (hβ₀ : βmin ≤ β₀), β₀ ∈ Icc β₁ β₂ →
        let a₀ := refA ν β₀
        let D₀ := PF.coupled β₀ hβ₀
        let S₀ := PF.five β₀ hβ₀
        ∀ i : ModeIdx,
          ∃ (δ : ℝ) (Pi0 : ℝ → (H2Space a₀ →L[ℂ] H2Space a₀)) (Cpol : ℝ),
            0 < δ ∧ 0 < Cpol ∧
            ContDiffOn ℝ 1 Pi0 (Ioo (β₀ - δ) (β₀ + δ)) ∧
            (∀ β (hβ : βmin ≤ β), β ∈ Ioo (β₀ - δ) (β₀ + δ) →
              let D := PF.coupled β hβ
              let S := PF.five β hβ
              (∀ u : H2Space a₀, (Pi0 β u).1 ∈ ouDomain D₀.ha ∧ (Pi0 β u).2 ∈ ouDomain D₀.ha) ∧
              -- Agreement with `Π_{i,β}` on `ℋ₀ ∩ X_β²`
              (∀ (gu gv : ℝ → ℝ),
                MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a₀) →
                MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a₀) →
                MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure (refA ν β)) →
                MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure (refA ν β)) →
                let u₀ : H2Space a₀ :=
                  (R10.toLpOU a₀ (fun x => (gu x : ℂ)), R10.toLpOU a₀ (fun x => (gv x : ℂ)))
                let uβ : H2Space (refA ν β) :=
                  (R10.toLpOU (refA ν β) (fun x => (gu x : ℂ)),
                   R10.toLpOU (refA ν β) (fun x => (gv x : ℂ)))
                ∀ x ≥ 0,
                  ouRep D₀.ha (Pi0 β u₀).1 x =
                    ouRep D.ha (rieszP D.res (S.eig i : ℂ) (S.rad i) uβ).1 x ∧
                  ouRep D₀.ha (Pi0 β u₀).2 x =
                    ouRep D.ha (rieszP D.res (S.eig i : ℂ) (S.rad i) uβ).2 x) ∧
              -- Uniform linear growth bound on `Π^0_{i,β} φ_{i,β₀}` and its derivative
              (let phiImg := Pi0 β (S₀.phi i : H2Space a₀)
               ∀ x ≥ 0,
                 ‖ouRep D₀.ha phiImg.1 x‖ + ‖ouRep D₀.ha phiImg.2 x‖ +
                   ‖deriv (ouRep D₀.ha phiImg.1) x‖ + ‖deriv (ouRep D₀.ha phiImg.2) x‖ ≤
                   Cpol * (1 + x)))) ∧
      -- (d) Compact pin `β ↦ ℓ_β Y` is `C¹` for continuous `Y` on `[1/2, 2]`
      (∀ Yu Yv : ℝ → ℝ, ContinuousOn Yv (Icc (1 / 2) 2) →
        (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (fun β' => pinFnAt wPin ν β' Yu Yv) β) ∧
        ContinuousOn (deriv (fun β' => pinFnAt wPin ν β' Yu Yv)) (Icc β₁ β₂))

theorem rc9_reg_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) :
    rc9_reg_statement' PF → rc9_reg_statement PF := by
  intro h
  obtain ⟨βstar, hβmin, hmain⟩ := h hν1 hν2
  refine ⟨βstar, hβmin, fun β₁ β₂ h1 h2 => ?_⟩
  obtain ⟨ha, hca, hcda, hcm, hcdm, hcp, hcdp, _, _, _, _, _, _, _, hCI, hlam, _, hpin⟩ :=
    hmain β₁ β₂ h1 h2
  exact ⟨ha, hca, hcda, hcm, hcdm, hcp, hcdp, hCI,
    fun i => ⟨(hlam i).1, (hlam i).2.1⟩, hpin⟩

/-! ### 72. Proposition `rc9:chart` (paper line 30263) -/

/-- **Repaired Proposition `rc9:chart` (paper line 30263).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `CutsK2 PF C`, `1 < βch`, takes the full
`IsParamPhysicalFlow` hypothesis (even/nonneg + derivative continuity), outputs `IsChartTrajOn'`,
replaces junk two-sided `deriv` at `s = 0` with `derivWithin ... (Ici 0)`, and restores both
**uniqueness** of the maximal chart trajectory `(b)` and the phase equation `(rc9:phaseeq)` `(c)`. -/
def rc9_chart_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ βch : ℝ, max βmin 1 < βch ∧
      -- `β_ch` satisfies the defining chart conditions of Section `rc9:local` (paper line 30222)
      (∀ β ≥ βch, ∀ K ∈ Icc (C.Kminus / 4) (2 * C.Kplus),
        2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
        pExp ρ * chartB ρ β K * refMu ν β ≤ refA ν β) ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βch < β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
          ContinuousOn αOf (cube 4) →
          (∀ θ ∈ cube 4, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) →
          ∀ (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ),
            IsParamPhysicalFlow ν ρ
              (fun θ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ))
              (fun θ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ))
              τmax F T →
            -- Existence of unique maximal chart trajectories `y θ` on `[0, smax θ)`
            ∃ (smax : (Fin 4 → ℝ) → EReal) (y : (Fin 4 → ℝ) → ChartTraj),
              let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
                {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
              -- (b) & (c): Unique maximal trajectory, initial values, chart identities, `(H3)`, `(rc9:phaseeq)`
              (∀ θ ∈ cube 4,
                (0 : EReal) < smax θ ∧
                (y θ).β 0 = β₀ ∧ (y θ).K 0 = K₀ ∧
                (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) ∧ (y θ).τ 0 = 0 ∧
                (∀ hβ0' : βmin ≤ (y θ).β 0,
                  (y θ).k 0 = pinFnAt wPin ν β₀
                    (((y θ).state 0).remRu PF ρ χ (F θ) (T θ) hβ0')
                    (((y θ).state 0).remRv PF ρ χ (F θ) (T θ) hβ0')) ∧
                (∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → β₀ ≤ (y θ).β s) ∧
                (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
                  {s | 0 ≤ s ∧ (s : EReal) < smax θ} ∧
                -- `(rc9:phaseeq)`: `h'_+ · ∂_h G = 𝔥^0` on `[0, smax θ)`
                (∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → ∀ hβ : βmin ≤ (y θ).β s,
                  derivWithin (y θ).h (Ici 0) s * ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ =
                    chartPhaseRhsH0 PF ρ χ (F θ) (T θ) (y θ) (Ici 0) s hβ) ∧
                -- Uniqueness & maximality of `y θ`
                (∀ (s₁ : ℝ) (y' : ChartTraj), 0 < s₁ →
                  y'.β 0 = β₀ → y'.K 0 = K₀ →
                  y'.h 0 = familyH0 PF β₀ hβ₀ (αOf θ) → y'.τ 0 = 0 →
                  y'.k 0 = (y θ).k 0 →
                  y'.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 (Ico 0 s₁) →
                  (s₁ : EReal) ≤ smax θ ∧
                  ∀ s ∈ Ico 0 s₁,
                    y'.β s = (y θ).β s ∧ y'.K s = (y θ).K s ∧ y'.h s = (y θ).h s ∧
                    y'.k s = (y θ).k s ∧ y'.τ s = (y θ).τ s) ∧
                -- (d) Continuation criterion
                (∀ s₁ : ℝ, 0 < s₁ → (∀ t ∈ Ico 0 s₁, (t : EReal) < smax θ) →
                  (∃ βbar : ℝ, ∀ t ∈ Ico 0 s₁, (y θ).β t ≤ βbar) →
                  (∀ t ∈ Ico 0 s₁, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1) →
                  (∀ t ∈ Ico 0 s₁, ∀ ht : βmin ≤ (y θ).β t,
                    1 / 4 ≤ ((y θ).state t).dPhaseG PF ρ χ (F θ) (T θ) ht) →
                  (∃ M : ℝ, ∀ t ∈ Ico 0 s₁, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M) →
                  (s₁ : EReal) < smax θ)) ∧
              -- (e) Relative openness of `𝒟` and continuity of `(y, y'_+)` on `𝒟` (non-junk at `s = 0`)
              (∀ p ∈ Dset, p.1 ∈ cube 4 →
                ∃ U ∈ 𝓝 p, ∀ q ∈ U, q.1 ∈ cube 4 → 0 ≤ q.2 → q ∈ Dset) ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset

/-! ### 73. Proposition `rc9:cont` (paper line 30366) -/

/-- **Repaired Proposition `rc9:cont` (paper line 30366).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, the missing physical flow hypothesis
`IsParamPhysicalFlow`, replaces junk two-sided derivatives at `s = 0` with `derivWithin ... (Ici 0)`
and `cVelOn ν (Ici 0)`, and restores continuity of `∂_h G` and `C¹`-in-`s` regularity of
`q_s, q_amp, 𝔞₁, 𝔞₂, 𝔷_f` (paper lines 30368–30370). -/
def rc9_cont_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ)
    (τmax smax : (Fin 4 → ℝ) → EReal)
    (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) (y : (Fin 4 → ℝ) → ChartTraj),
    max βmin 1 < βch →
    IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
    let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
    (∀ θ ∈ cube 4, (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
      {s | 0 ≤ s ∧ (s : EReal) < smax θ}) →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).cVelOn ν (Ici 0) p.2) Dset ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).dPhaseG PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        y0FnNorm (ys.a ν) (ys.P ν) C.M (profEvalE ν ((y p.1).β p.2))
          (ys.filtWu PF ρ χ (F p.1) (T p.1) hβ) (ys.filtWv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        x2Norm (ys.a ν)
          (ys.remRu PF ρ χ (F p.1) (T p.1) hβ) (ys.remRv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset ∧
    (∀ i : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ i
      else 0) Dset) ∧
    (∀ j ∈ frameModes, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ j
      else 0) Dset) ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).fastZf PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    -- `q_s, q_amp, 𝔞₁, 𝔞₂, 𝔷_f` are `C¹` in `s` on `[0, smax θ)`
    (∀ θ ∈ cube 4,
      let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      (∀ i ∈ centralModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) J) ∧
      (∀ j ∈ frameModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβ j else 0) J) ∧
      ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβ else 0) J)

/-! ### 74. Lemma `rc9:tubeimplies` (paper line 30499) -/

/-- **Repaired Lemma `rc9:tubeimplies` (paper line 30499).**
Fixes the unprovable arbitrary-`sc` quantifier of Round 10 by taking `IsMainsecBound PF C Ncent βcent`
together with the exact Step `(i)` and `(iv)` inequalities on `(M₀, Pf, Pamp, Ps, Nc, Ng)`,
producing the regional constants `(CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap)` (independent of `Xstar`!),
and assuming `ChartCtx` + `IsChartTrajOn'` on `[s₀, s_ext]` (`s₀ ≤ s₁ ≤ s_ext`) and non-junk
`TubeP1_P5On ... (Icc s₀ s_ext)`. Outputs `TubeInputsTIOn`, `RegionalHypH2`, `CutResSmallOn`,
`ExactGaugeH3On`, `SharpTubeOn`, `CoarseTubeOn`, and pointwise `(a), (d)` bounds. -/
def rc9_tubeimplies_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound PF C Ncent βcent →
  ∀ (M₀ Pf Pamp Ps Nc Ng : PosPoly)
    (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) (hPs1 : 1 ≤ Ps.coeff 0),
    (∀ a ≥ 0, Ncent.eval a * (Ps.recip a + Pamp.recip a) ≤ 1 / 2) →
    (∀ a ≥ 0, Nc.eval a + 4 + 8 * a * ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≤ Ng.eval a) →
    ∃ (CD CP CG Nδ Nn : PosPoly) (Cstar S0 Ccap βstar : ℝ),
      0 < Cstar ∧ 4 ≤ S0 ∧ 0 < Ccap ∧ βmin ≤ βstar ∧
      ∀ (Xstar : PosPoly),
        let sc : ShootingConstants :=
          ⟨C, Pamp, Ps, M₀, Pf, Nc, Ng, CD, CP, CG, Xstar, hPamp1, hPs1, hPf1⟩
        let sp := sc.toSharpParams
        let tp : CoarseTubeParams :=
          ⟨CD, PosPoly.const 1 one_pos, CP, PosPoly.const 1 one_pos,
           PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, Xstar⟩
        ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
          βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
            let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
            let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
            ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
            s₀ ≤ s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T s₀ (Icc s₀ s_ext) →
            (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              TubeP1_P5On PF ρ χ sc F T y (Icc s₀ s_ext) s hβ) →
            -- (a) & (b) Tube inputs `(TI1)–(TI3)`
            TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ ∧
            -- (c) `(H2)`, `(R10)` `CutResSmallOn`, `(H3)`, `SharpTubeOn`, `CoarseTubeOn`
            RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
            CutResSmallOn ν ρ C χ C.H F T y (Icc s₀ s_ext) s₀ s₁ ∧
            ExactGaugeH3On PF ρ χ F T y (Icc s₀ s_ext) s₀ s₁ ∧
            SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s_ext) s₀ s₁ ∧
            CoarseTubeOn PF ρ C χ M₀ tp F T y (Icc s₀ s_ext) s₀ s₁ ∧
            -- Pointwise (a) and (d) bounds on `[s₀, s₁]`
            ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              let ys := y.state s
              let a := ys.a ν
              let Δ := deltaScale M₀ ρ a (y.β s)
              |ys.b| ≤ (3 / 2) * Δ ∧
              |y.h s| ≤ 2 * Δ ∧
              1 / 2 ≤ ys.A ∧ ys.A ≤ 2 ∧
              K₀ / 2 < y.K s ∧ y.K s ≤ K₀ ∧
              0 < ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ Ng.eval a * (y.β s) ^ (-pExp ρ) ∧
              pExp ρ * ys.B ρ * ys.mu ν ≤ a ∧
              2 * calWdot (y.β s) ≤ pExp ρ * ys.B ρ ∧
              1 / 2 ≤ ys.dPhaseG PF ρ χ F T hβ ∧
              (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * ys.Theta ρ)

/-! ### 75. Proposition `rc9:initialstate` (paper line 30528) -/

/-- **Repaired Proposition `rc9:initialstate` (paper line 30528).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `CutsK2 PF C`, `IsMainsecBound PF C Ncent βcent`,
the Step `(i), (iii), (iv)` inequalities on `sc` (and `1 ≤ sc.Xstar.coeff 0`), assumes `ChartCtx`
and `IsChartTrajOn'` on `[0, s₁]` (`0 < s₁`), and replaces junk two-sided `deriv y.k 0` and
`y.cVel ν 0` with `derivWithin y.k (Icc 0 s₁) 0 = 0` and `y.cVelOn ν (Icc 0 s₁) 0`. -/
def rc9_initialstate_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound PF C Ncent βcent →
  ∀ (sc : ShootingConstants),
    sc.cuts = C →
    (∀ a ≥ 0, Ncent.eval a * (sc.Ps.recip a + sc.Pamp.recip a) ≤ 1 / 2) →
    (∀ a ≥ 0, Ncent.eval a * sc.Pf.recip a ≤ 1 / 4) →
    (∀ a ≥ 0, 4 * a + 4 ≤ sc.Nc.eval a) →
    1 ≤ sc.Xstar.coeff 0 →
    ∃ (Ninit : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
          (∀ θ ∈ cube 4, InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) →
          (∀ θ ∈ cube 4,
            let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)
            let k₀ := pinFnAt wPin ν β₀
              (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
            let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ (αOf θ), k₀, 0⟩
            shootingY PF ρ χ sc Fconst Tconst y₀m hβ₀ = θ) →
          ∀ (θ : Fin 4 → ℝ) (_hθ : θ ∈ cube 4) (F T : ℝ → ℝ → ℝ) (τmax : ℝ)
            (y : ChartTraj) (s₁ : ℝ) (hβ0_eq : y.β 0 = β₀),
            let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ)
            let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ)
            ChartCtx ν ρ F₀ T₀ τmax F T y 0 s₁ →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
            y.K 0 = K₀ → y.h 0 = familyH0 PF β₀ hβ₀ (αOf θ) → y.τ 0 = 0 →
            y.k 0 = pinFnAt wPin ν β₀
              ((y.state 0).remRu PF ρ χ F T (by change βmin ≤ y.β 0; rw [hβ0_eq]; exact hβ₀))
              ((y.state 0).remRv PF ρ χ F T (by change βmin ≤ y.β 0; rw [hβ0_eq]; exact hβ₀)) →
            (∀ hβ : βmin ≤ y.β 0,
              let ys := y.state 0
              let a₀ := ys.a ν
              let P₀ := ys.P ν
              let Δ₀ := deltaScale sc.M0 ρ a₀ (y.β 0)
              let calS₀ := ambientS P₀ Δ₀
              let Wu := ys.filtWu PF ρ χ F T hβ
              let Wv := ys.filtWv PF ρ χ F T hβ
              let Ru := ys.remRu PF ρ χ F T hβ
              let Rv := ys.remRv PF ρ χ F T hβ
              y0FnNorm a₀ P₀ C.M (profEvalE ν (y.β 0)) Wu Wv ≤ Δ₀ / 8 ∧
              |y.k 0| ≤ Δ₀ / 8 ∧
              derivWithin y.k (Icc 0 s₁) 0 = 0 ∧
              x2Norm a₀ Ru Rv ≤ (1 / 2) * sc.Xstar.eval a₀ * calS₀ ∧
              |ys.modeQ PF ρ χ F T hβ .weak| ≤ P₀ ^ (-C.H0) ∧
              shootingY PF ρ χ sc F T ys hβ = θ ∧
              |ys.b| ≤ (3 / 4) * Δ₀ ∧
              1 / 2 ≤ ys.dPhaseG PF ρ χ F T hβ ∧
              |y.cVelOn ν (Icc 0 s₁) 0| ≤ (1 / 2) * sc.Nc.eval a₀ * Δ₀ ∧
              InitFormI0 PF ρ C χ Ninit F T ys hβ (αOf θ 0) (αOf θ 1) (αOf θ 2))

/-! ### 76. Theorem `rc9:main` (paper line 30584) -/

/-- **Repaired Theorem `rc9:main` (paper line 30584).**
Replaces junk `TubeP1_P5` with `TubeP1_P5On ... (Ici 0)`, adds `IsChartTrajOn'` on `Ici 0`,
initial data caps `‖F₀‖_∞ ≤ Cbd`, `‖T₀‖_∞ ≤ Cbd Θ₀`, and `⨆_X T(τ, X) → ∞` as `τ ↑ τ_∞`. -/
def rc9_main_statement' : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData)
        (χ : ℝ → ℝ) (sc : ShootingConstants) (Nlow : PosPoly) (Cbd Ccap βstar : ℝ),
        IsPhysCutoff C.R χ ∧ sc.cuts = C ∧ 0 < Cbd ∧ 0 < Ccap ∧ βmin < βstar ∧
        ∀ (β₀ K₀ : ℝ), βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          ∃ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj),
            IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
            (∀ X, F₀ X ≤ Cbd ∧ T₀ X ≤ Cbd * (y.state 0).Theta ρ) ∧
            IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τinf F T ∧
            y.β 0 = β₀ ∧ y.K 0 = K₀ ∧ y.τ 0 = 0 ∧
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τinf : EReal) F T 0 (Ici 0) ∧
            (∀ τ ∈ Ico 0 τinf, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
            (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) ∧
            Tendsto y.β atTop atTop ∧
            Tendsto y.τ atTop (𝓝 τinf) ∧
            Tendsto (fun s => (y.state s).Theta ρ) atTop atTop ∧
            Tendsto (fun τ => ⨆ X, T τ X) (𝓝[<] τinf) atTop ∧
            (∀ s ≥ 0,
              (y.state s).Theta ρ - Nlow.eval ((y.state s).a ν) ≤ ⨆ X, T (y.τ s) X ∧
              ∀ X, T (y.τ s) X ≤ Ccap * (y.state s).Theta ρ)

/-! ### 77. Corollary `evo:origin` (paper line 30669) -/

/-- **Repaired Corollary `evo:origin` (paper line 30669).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `IsChartTrajOn'` on `Ici 0` (so `K' = -A μ K`
holds), `ChartCtx` on every `[0, s]`, non-junk `TubeP1_P5On ... (Ici 0)`, `RegionalHypH2` on
every `[0, s]` (providing the cold depth bound `(N1)`), and datum membership in `D(α)`. -/
def evo_origin_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    sc.cuts = C → 0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        βstar ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        (∃ α : Fin 4 → ℝ,
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
          ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X ∧
               T₀ X = familyT0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
        (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y 0 s) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        ∃ Kinf > 0,
          Tendsto y.K atTop (𝓝 Kinf) ∧
          Tendsto (fun τ => T τ 0 - (Real.log (1 / (τinf - τ))) ^ (1 / (ρ : ℝ)))
            (𝓝[<] τinf) (𝓝 (-Kinf))

/-! ### 78. Corollary `evo:terminal` (paper line 30707) -/

/-- **Repaired Corollary `evo:terminal` (paper line 30707).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `IsChartTrajOn'` on `Ici 0`, `ChartCtx` on every
`[0, s]`, non-junk `TubeP1_P5On ... (Ici 0)`, `RegionalHypH2` on every `[0, s]`, and datum
membership in `D(α)`. -/
def evo_terminal_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    sc.cuts = C → 0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf Kinf : ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        βstar ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        0 < Kinf → Tendsto y.K atTop (𝓝 Kinf) →
        (∃ α : Fin 4 → ℝ,
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
          ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X ∧
               T₀ X = familyT0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
        (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y 0 s) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        -- Uniform boundedness away from the origin
        (∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T τ X| ≤ M) ∧
        -- Pointwise terminal limit `T_*(X)` for `X ≠ 0` and its sharp expansion as `X → 0`
        ∃ Tstar : ℝ → ℝ,
          (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
          Tendsto (fun X => Tstar X - (Real.log (1 / |X| ^ 2)) ^ (1 / (ρ : ℝ)))
            (𝓝[≠] 0) (𝓝 0) ∧
          Tendsto (fun X =>
            let U := Real.log (1 / |X| ^ 2)
            Tstar X ^ ρ -
              (U + (2 / pExp ρ) * Real.log U + 2 * Real.log (Real.log U) +
                Real.log (2 * ν * ((ρ : ℝ) * Kinf / pExp ρ) ^ 2)))
            (𝓝[≠] 0) (𝓝 0)

/-! ### 79. Corollary `evo:vanishing` (paper line 30777) -/

/-- **Repaired Corollary `evo:vanishing` (paper line 30777).**
Already matches the paper statement verbatim (`DynStmt5.evo_vanishing_statement`). -/
abbrev evo_vanishing_statement' : Prop := evo_vanishing_statement

end ThermoBlowup.Dyn
