/-
Copyright (c) 2026. All rights reserved.

# Track D (D2, Part VIIC + D4): Closing the argument (`rc9:*`, `evo:*`) and `PaperResults`

This file formalizes the exact Lean statements (`def <label>_statement : Prop`) of all **20**
numbered results in Part VIIC of the paper (`paper.txt` lines 29182–30795):

1.  `rc9:layer`        (`rc9_layer_statement`)
2.  `rc9:Qfree`        (`rc9_Qfree_statement`)
3.  `rc9:frames`       (`rc9_frames_statement`)
4.  `rc9:fastloc`      (`rc9_fastloc_statement`)
5.  `rc9:fast`         (`rc9_fast_statement`)
6.  `rc9:amp`          (`rc9_amp_statement`)
7.  `rc9:relfour`      (`rc9_relfour_statement`)
8.  `rc9:negl`         (`rc9_negl_statement`)
9.  `rc9:admissible`   (`rc9_admissible_statement`)
10. `rc9:closure`      (`rc9_closure_statement`)
11. `rc9:physical`     (`rc9_physical_statement`)
12. `rc9:reg`          (`rc9_reg_statement`)
13. `rc9:chart`        (`rc9_chart_statement`)
14. `rc9:cont`         (`rc9_cont_statement`)
15. `rc9:tubeimplies`  (`rc9_tubeimplies_statement`)
16. `rc9:initialstate` (`rc9_initialstate_statement`)
17. `rc9:main`         (`rc9_main_statement`)
18. `evo:origin`       (`evo_origin_statement`)
19. `evo:terminal`     (`evo_terminal_statement`)
20. `evo:vanishing`    (`evo_vanishing_statement`)

In addition, this file proves **Deliverable D4** (complete Lean proofs, standard axioms only):
* `blowupFramework_of_statements`: constructs `ThermoBlowup.BlowupFramework ν ρ` from the Part VII
  statements (`fimiv7_phase`, `uc8_weak`, `uc8_amp`, `uc8_outgoing`, `uc8_ambient`,
  `uc8_familylemma`, `rc9_admissible`, `rc9_closure`, `rc9_physical`, `rc9_reg`, `rc9_chart`,
  `rc9_cont`, `rc9_tubeimplies`, `rc9_initialstate`, `evo_origin`, `evo_terminal`) by carrying out
  Section `rc9:mainsec` constant selection `(0)–(vi)` and Theorem `rc9:main` Steps 1–2;
* `paperResults_of_statements`: derives `ThermoBlowup.PaperResults` (`MainTheorem.lean`);
* `theoremA_of_statements`: derives `ThermoBlowup.TheoremA` (`Statement.lean`) via
  `Brouwer.theoremA_of_paperResults`;
* `evo_vanishing_of_theoremA`: derives `evo_vanishing_statement` from `TheoremA` via
  `Corollaries.vanishing_rate_of_theoremA`.
-/
import ThermoBlowup.DynStmt4
import ThermoBlowup.Corollaries

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Helper definitions for Part VIIC -/

/-- Reference normalized cold fuel `U₀(x) = L f_β(x) / β` (`rc9:layer`, paper line 29186). -/
noncomputable def refU0 (ν β x : ℝ) : ℝ := ν⁻¹ * profF ν β x / β

/-- Reference cold thermal depth `d(x) = w_f - w_0(x)` (`rc9:layer`, paper line 29190). -/
noncomputable def refDepth (ν β x : ℝ) : ℝ := sSup (profW ν β '' Ici 0) - profW ν β x

/-- The four-column remainder scales `θ_1, θ_2, θ_f, θ_amp` (`rc9:scales`, paper line 29515). -/
noncomputable def colScale (ν β : ℝ) (Np N : PosPoly) (eig1 c1 c2 : ℝ) (i : ModeIdx) : ℝ :=
  let a := refA ν β
  let P := refP ν β
  match i with
  | .frame1 => N.eval a * frameVarpi ν β eig1 Np * |c1|
  | .frame2 => N.eval a * |c2|
  | .fast => N.eval a * P
  | .amp => N.eval a / P
  | .weak => N.eval a / P

/-- Combined parameter size `ε_* = Δ⁻¹ ∑_i |α_i| θ_i` (`rc9:data`, paper line 29720). -/
noncomputable def alphaEpsStar (ν β : ℝ) (ρ : ℕ) (M₀ Np N : PosPoly) (eig1 c1 c2 : ℝ)
    (α : Fin 4 → ℝ) : ℝ :=
  let a := refA ν β
  let Δ := deltaScale M₀ ρ a β
  Δ⁻¹ * (|α 0| * colScale ν β Np N eig1 c1 c2 .frame1 +
    |α 1| * colScale ν β Np N eig1 c1 c2 .frame2 +
    |α 2| * colScale ν β Np N eig1 c1 c2 .fast +
    |α 3| * colScale ν β Np N eig1 c1 c2 .amp)

/-! ### 1. Lemma `rc9:layer` (paper line 29182) -/

/-- **Lemma `rc9:layer` (Edge layer of the reference profile, paper line 29182).**
There are polynomials `N₂(a), N_e(a) ≥ 2` and `N(a)` such that, with `ℓ_e = 4 (a L)⁻¹ log N₂(a)`
and `x_e = x_c - ℓ_e`, for large `β`:
(a) `U₀` is decreasing on `[0, x_c]`, `1/2 ≤ U₀ ≤ 1` on `[0, x_e]`, and `m_ν |U₀'| ≤ N(a) μ` on `[0, x_c]`;
(b) `|U₀'| ≥ 1 / N_e(a)` on `[x_e, x_c]`, `f(x) ≥ f(x_c) + (x_c - x) P / N(a)` there, `f(x_c) ≥ 1`,
and `f ≥ P / N(a)` on `[0, x_e]`;
(c) `d(x) ≥ (x_c - x) P / N(a) - C` on `[x_e, x_c]`, `d ≥ P / N(a)` on `[0, x_e]`, and `d ≤ N(a) P`
on `[0, x_c]`. -/
def rc9_layer_statement (ν : ℝ) (C : CutsData) : Prop :=
  1 / 2 ≤ ν → ν < 1 →
  ∃ (N₂ Ne N : PosPoly) (Cconst βstar : ℝ),
    2 ≤ N₂.coeff 0 ∧ 2 ≤ Ne.coeff 0 ∧ 0 ≤ Cconst ∧ 1 < βstar ∧
    ∀ β ≥ βstar,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let L := ν⁻¹
      let xc := cutPoint (-C.K) P
      let le := 4 * (a * L)⁻¹ * Real.log (N₂.eval a)
      let xe := xc - le
      let U₀ := refU0 ν β
      let f := profF ν β
      let d := refDepth ν β
      -- (a)
      AntitoneOn U₀ (Icc 0 xc) ∧
      (∀ x ∈ Icc 0 xe, 1 / 2 ≤ U₀ x ∧ U₀ x ≤ 1) ∧
      (∀ x ∈ Icc 0 xc, gwNu a ν x * |deriv U₀ x| ≤ N.eval a * μ) ∧
      -- (b)
      (∀ x ∈ Icc xe xc, (Ne.eval a)⁻¹ ≤ |deriv U₀ x| ∧
        f xc + (xc - x) * P / N.eval a ≤ f x) ∧
      1 ≤ f xc ∧
      (∀ x ∈ Icc 0 xe, P / N.eval a ≤ f x) ∧
      -- (c)
      (∀ x ∈ Icc xe xc, (xc - x) * P / N.eval a - Cconst ≤ d x) ∧
      (∀ x ∈ Icc 0 xe, P / N.eval a ≤ d x) ∧
      (∀ x ∈ Icc 0 xc, d x ≤ N.eval a * P)

/-! ### 2. Proposition `rc9:Qfree` (paper line 29278) -/

/-- **Proposition `rc9:Qfree` (Qualitative bounds for the eigenvectors, paper line 29278).**
(i) `uc8:pinned` and `uc8:fastcol` hold without `(Q)` (in fact `(Q)` holds automatically for
`φ_1, φ_2, φ_f` in `D(𝓛_β)`).
(ii) The energy estimates `(uc8:en1)` and `(uc8:en2)` hold for every `Y ∈ D(𝓛_β)` with
`(1 + x) g ∈ X²`, `g = (λ - 𝓛_β) Y`, so `uc8:E3frame` and `uc8:fast` hold without `(Q')`. -/
def rc9_Qfree_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        -- (i) Qualitative polynomial growth `(Q)` holds unconditionally for frame & fast modes
        (∀ j ∈ unstableModes, QualHypQ S j) ∧
        -- (ii) Energy bounds `(uc8:en1)–(uc8:en2)` hold for every `Y ∈ D(𝓛_β)` with `(1+x) g ∈ X²`
        ∃ (N : PosPoly),
          let a := refA ν β
          let P := refP ν β
          ∀ (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)),
            a / 8 ≤ lam →
            let g : H2Space a := (lam : ℂ) • (Y : H2Space a) - D.linOp Y
            let Yu := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
            let Yv := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
            let gu := fun x => (ouRep D.ha g.1 |x|).re
            let gv := fun x => (ouRep D.ha g.2 |x|).re
            IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
            -- `(uc8:en1)` and `(uc8:en2)`
            x2Norm a (deriv Yu) (deriv Yv) ≤
              N.eval a * (x2Norm a gu gv + P * x2Norm a Yu Yv) ∧
            x2Norm a (fun x => x * Yu x) (fun x => x * Yv x) ≤
              N.eval a * (x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) +
                P * x2Norm a Yu Yv)

/-! ### 3. Proposition `rc9:frames` (paper line 29335) -/

/-- **Proposition `rc9:frames` (Frame remainders, paper line 29335).**
Under `(H1)–(H9)`, with `θ_j = N(a) ϖ_j |c_j|` (`j ∈ {1, 2}`):
(a) hot side `x ≥ x_Z`: `|χ_{j,v}| + |χ'_{j,v}| ≤ θ_j (1 + x)` and
`|χ_{j,u}| + |χ'_{j,u}| ≤ P^{-H} |c_j| (1 + x)^3`;
(b) strip `|η| ≤ Z`: `|χ_j| + |∂_η χ_j| ≤ θ_j`;
(c) cold side `[0, x_c]`: `|χ_{j,u}| ≤ θ_j f`, `|χ_{j,v}| ≤ θ_j (1 + d)`,
`m_ν |χ'_{j,u}| ≤ θ_j μ P`, `m |χ'_{j,v}| ≤ θ_j`. -/
def rc9_frames_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ (Kcut : ℝ) (N : PosPoly) (βstar : ℝ), C.K ≤ Kcut ∧ βmin ≤ βstar ∧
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

/-! ### 4. Lemma `rc9:fastloc` (paper line 29403) -/

/-- **Lemma `rc9:fastloc` (Localization of the fast eigenvector, paper line 29403).**
There is `c₂ > 0` such that, for every fixed `H` and suitable cuts,
`|φ_f(x)| + P⁻¹ |φ'_f(x)| ≤ N(a) P e^{-c₂ P (x_c - x)} + P^{-H}` on `[0, x_c]` and
`|φ_f(x)| + P⁻¹ |φ'_f(x)| ≤ N(a) P e^{-c₂ P (x - x_Z)} + P^{-H} (1 + x)` for `x ≥ x_Z`. -/
def rc9_fastloc_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
      0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
      ∃ (Kcut : ℝ) (N : PosPoly) (βstar : ℝ), C.K ≤ Kcut ∧ βmin ≤ βstar ∧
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

/-! ### 5. Corollary `rc9:fast` (paper line 29440) -/

/-- **Corollary `rc9:fast` (Fast remainder, paper line 29440).**
With `θ_f = N(a) P`: on `[0, x_c]`, `|χ_{f,u}| ≤ θ_f ≤ θ_f f`, `|χ_{f,v}| ≤ θ_f`,
`m_ν |χ'_{f,u}| ≤ θ_f μ P`, `m |χ'_{f,v}| ≤ θ_f`; on `|η| ≤ Z`, `|χ_f| + |∂_η χ_f| ≤ θ_f`;
for `x ≥ x_Z`, `|χ_{f,v}| ≤ θ_f (1 + x)`, `|χ'_{f,v}| ≤ θ_f P e^{-c₂ P (x - x_Z)} + N(a) (1 + x)`,
`|χ_{f,u}| + |χ'_{f,u}| ≤ P^{-H} (1 + x)^3`. -/
def rc9_fast_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
      0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
      ∃ (Kcut : ℝ) (N : PosPoly) (βstar : ℝ), C.K ≤ Kcut ∧ βmin ≤ βstar ∧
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

/-! ### 6. Proposition `rc9:amp` (paper line 29475) -/

/-- **Proposition `rc9:amp` (Amplitude remainder, paper line 29475).**
With `θ_amp = N(a) / P`: on `[0, x_c]`, `|χ_{amp,u}| ≤ θ_amp f`, `|χ_{amp,v}| ≤ θ_amp (1 + d)`,
`m_ν |χ'_{amp,u}| ≤ θ_amp μ P`, `m |χ'_{amp,v}| ≤ θ_amp`; on the strip `|χ_amp| + |∂_η χ_amp| ≤ θ_amp`;
for `x ≥ x_Z`, `|χ_{amp,v}| ≤ θ_amp (1 + x)^3`, `|χ'_{amp,v}| ≤ θ_amp (1 + x)^2`. -/
def rc9_amp_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let Z := C.K * Real.log P
      let xc := cutPoint (-C.K) P
      let xZ := cutPoint C.K P
      let f := profF ν β
      let d := refDepth ν β
      let θa := N.eval a / P
      (∀ x ∈ Icc 0 xc,
        |S.chiU .amp x| ≤ θa * f x ∧
        |S.chiV .amp x| ≤ θa * (1 + d x) ∧
        gwNu a ν x * |deriv (S.chiU .amp) x| ≤ θa * μ * P ∧
        gw a x * |deriv (S.chiV .amp) x| ≤ θa) ∧
      (∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |S.chiU .amp x| + |S.chiV .amp x| +
          P⁻¹ * (|deriv (S.chiU .amp) x| + |deriv (S.chiV .amp) x|) ≤ θa) ∧
      (∀ x ≥ xZ,
        |S.chiV .amp x| ≤ θa * (1 + x) ^ 3 ∧
        |deriv (S.chiV .amp) x| ≤ θa * (1 + x) ^ 2)

/-! ### 7. Corollary `rc9:relfour` (paper line 29605) -/

/-- **Corollary `rc9:relfour` (Relative fuel bound for the four remainders, paper line 29605).**
For fixed `K_e` and analysis cut `K ≥ 4 K_e`, with `η_e = K_e log P`, there is `η₀` and a
polynomial `N` such that for `i ∈ {1, 2, f, amp}` and scales `θ_i` (`rc9:scales`),
`|χ_{i,u}(η)| ≤ θ_i (1 + η) f_β(η)` on `η₀ ≤ η ≤ η_e`, and `|χ_{i,u}(x)| ≤ θ_i f(x)` on
`[0, x(η₀)]`. -/
def rc9_relfour_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh Ke : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 < Ke → 4 * Ke ≤ C.K →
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

/-! ### 8. Lemma `rc9:negl` (paper line 29745) -/

/-- **Lemma `rc9:negl` (The cut-off remainder is negligible, paper line 29745).**
Under `(K1)–(K4)` and `InAlphaRange` (`rc9:ranges`), `u₀ = V_base - (I - 𝖳) ∑_i α_i χ_i` and
`Q u₀` are negligible of order `H₀` at `β₀` (`IsNegligible`). -/
def rc9_negl_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let S₀ := PF.five β₀ hβ₀
          let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
          let lam0 := y₀.lam ρ
          let f0 := profF ν β₀
          let yh0 := y₀.yh ν
          let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * f0 x
          let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) *
            ((ρ : ℝ) * y₀.B ρ + yh0 x)
          let sumU := fun x =>
            α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
              α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
          let sumV := fun x =>
            α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
              α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
          let z := familyZ PF C β₀ hβ₀ α
          let u0u := fun x => VbaseU x - (sumU x - z.1 x)
          let u0v := fun x => VbaseV x - (sumV x - z.2 x)
          let Qu0u := fun x => u0u x -
            S₀.psiFn .weak u0u u0v * S₀.phiU .weak x - S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
          let Qu0v := fun x => u0v x -
            S₀.psiFn .weak u0u u0v * S₀.phiV .weak x - S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
          IsNegligible PF C β₀ u0u u0v ∧ IsNegligible PF C β₀ Qu0u Qu0v

/-! ### 9. Theorem `rc9:admissible` (paper line 29826) -/

/-- **Theorem `rc9:admissible` (Admissibility of the four-parameter family, paper line 29826).**
Under `(H1)–(H9)` and `(K1)–(K4)`, for `β₀` large and `α` in `InAlphaRange`:
(a) `D(α) = (F₀, T₀)` is smooth, even, nonnegative, compactly supported (`IsAdmissibleDatum`),
`‖F₀‖_∞ ≤ C`, `‖T₀‖_∞ ≤ C Θ₀`, `(1/2) f ≤ f + z_u ≤ 2 f` for `η ≤ η_e`, `z_u = 0` for `η ≥ η_e`,
and `α ↦ D(α)` is continuous into `C_b^4(ℝ)^2`;
(b) cold side `[0, x_c]`; (c) strip `|η| ≤ Z`; (d) hot fuel (`z_u = 0` on `η ≥ 2 Z_f + 2`);
(e) hot temperature `x ≥ x_Z` (`z_v = 0` for `x ≥ X_c + 1`);
(f) augmented form (`ℓ V₀ = 0`, gauge `G = 0`, `|b₀| ≤ N(a) Δ`, `InitFormI0`);
(g) Gaussian bounds `‖(1 + x) D z‖_{X²} ≤ N(a) ε_* √P Δ`, `sup_{[0,3]} |D z| ≤ N(a) ε_* P Δ`,
`‖z‖_{X²} ≤ N(a) P Δ`. -/
def rc9_admissible_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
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
        -- Continuity of `α ↦ D(α)` into `C_b^4(ℝ)^2` on `InAlphaRange`
        (∀ α0, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α0 →
          ∀ ε > 0, ∃ δ > 0, ∀ α, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α →
            (∀ i : Fin 4, |α i - α0 i| < δ) →
            ∀ (k : ℕ), k ≤ 4 → ∀ X : ℝ,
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
          -- (d) Hot fuel: `z_u = 0` on `η ≥ 2 Z_f + 2`
          (∀ x ≥ 0, 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x → z.1 x = 0) ∧
          -- (e) Hot temperature `x ≥ x_Z`
          (∀ x ≥ xZ,
            |z.2 x| ≤ N.eval a₀ * epsStar * Δ₀ ∧
            |deriv z.2 x| ≤ N.eval a₀ * epsStar * P₀ * Δ₀) ∧
          (∀ x ≥ xZ + (2 * a₀)⁻¹, |deriv z.2 x| ≤ N.eval a₀ * epsStar * Δ₀) ∧
          (∀ x ≥ C.Xc + 1, z.2 x = 0) ∧
          -- (f) Augmented form
          pinFnAt wPin ν β₀ (y₀m.cutVu ν ρ χ Fconst) (y₀m.cutVv ν ρ χ Tconst) = 0 ∧
          y₀m.gaugeG PF ρ χ Fconst Tconst hβ₀ = 0 ∧
          |familyB0 PF β₀ hβ₀ α| ≤ (N.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ∧
          InitFormI0 PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (α 0) (α 1) (α 2) ∧
          -- (g) Gaussian bounds
          x2Norm a₀ (fun x => (1 + x) * dilOp z.1 x) (fun x => (1 + x) * dilOp z.2 x) ≤
            N.eval a₀ * epsStar * √P₀ * Δ₀ ∧
          (∀ x ∈ Icc 0 3, |dilOp z.1 x| + |dilOp z.2 x| ≤ N.eval a₀ * epsStar * P₀ * Δ₀) ∧
          x2Norm a₀ z.1 z.2 ≤ N.eval a₀ * P₀ * Δ₀

/-! ### 10. Theorem `rc9:closure` (paper line 29981) -/

/-- **Theorem `rc9:closure` (Regional closure, paper line 29981).**
For a datum `D(α)` with `α` in `InAlphaRange` and cuts `(K1)–(K4)`, there exist polynomials
`C_D, C_P, C_G, N_δ, N_n` and constants `C_*, S₀, C_cap` — depending ONLY on `M₀, N_g` and the
fixed cuts (NOT on `X_*`, `s₁`, or the trajectory!) — such that for `β₀` large and every chart
interval `[s₀, s₁]` on which `(TI1)–(TI3)` (`TubeInputsTI`) hold:
`(H2)` (`RegionalHypH2`, including `(N1)–(N5)` and `0 ≤ T ≤ C_cap Θ`) holds, the envelope condition
of `fimiv7:cutprepared` holds, and the regional tube bounds `(T1), (T3), (T3^+), (T9)` hold with
constants `C_D, C_P, C_G`. -/
def rc9_closure_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (CD CP CG Nδ Nn : PosPoly) (Cstar S0 Ccap βstar : ℝ),
      0 < Cstar ∧ 4 ≤ S0 ∧ 0 < Ccap ∧ βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : EReal) (y : ChartTraj) (s₀ s₁ : ℝ),
          s₀ ≤ s₁ → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
          (∀ X, F 0 X = familyF0 PF ρ C χ β₀ K₀ hβ₀ α X ∧
                T 0 X = familyT0 PF ρ C χ β₀ K₀ hβ₀ α X) →
          (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
          ChartTraj.IsChartTrajOn PF ρ χ βmin K₀ τmax F T s₀ (Icc s₀ s₁) y →
          TubeInputsTI PF ρ C χ M₀ Ng F T y s₀ s₁ →
          -- `(H2)` (`(N1)–(N5)` and `0 ≤ T ≤ C_cap Θ`)
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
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

/-! ### 11. Lemma `rc9:physical` (paper line 30085) -/

/-- **Lemma `rc9:physical` (Standard facts for the physical flow, paper line 30085).**
For integer `ρ ≥ 2`, `ν > 0`, and even nonnegative `F₀, T₀ ∈ C_c^∞(ℝ)` (`IsAdmissibleDatum`),
there is a unique maximal classical solution `(F, T)` on `[0, τ_max)` (`0 < τ_max ≤ ∞`), even,
`0 ≤ F ≤ ‖F₀‖_∞`, `T ≥ 0`, with blow-up alternative `τ_max < ∞ → sup_{τ < τ_max} ‖T(τ)‖_∞ = ∞`,
and continuous dependence on a parameter `θ` in `𝒬 = cube 4` when the data vary continuously
in `C_b^4(ℝ)^2`. -/
def rc9_physical_statement : Prop :=
  ∀ (ν : ℝ) (ρ : ℕ), 0 < ν → 2 ≤ ρ →
    -- Existence, uniqueness, bounds, and blowup alternative for each admissible datum
    (∀ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
      ∃ (τmax : EReal) (F T : ℝ → ℝ → ℝ),
        (0 : EReal) < τmax ∧
        (∀ τ' : ℝ, 0 < τ' → (τ' : EReal) < τmax →
          IsClassicalSolution ν (expPow ρ) F₀ T₀ τ' F T) ∧
        (∀ X, F 0 X = F₀ X ∧ T 0 X = T₀ X) ∧
        (∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax → ∀ X,
          F τ (-X) = F τ X ∧ T τ (-X) = T τ X ∧
          0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x ∧ 0 ≤ T τ X) ∧
        (∀ τ_fin : ℝ, τmax = (τ_fin : EReal) →
          ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < T τ X)) ∧
    -- Parametric continuous dependence on `𝒬 = cube 4`
    (∀ (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ),
      (∀ θ ∈ cube 4, IsAdmissibleDatum (F₀ θ) ∧ IsAdmissibleDatum (T₀ θ)) →
      (∀ θ0 ∈ cube 4, ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
        ∀ k ≤ 4, ∀ X : ℝ,
          |iteratedDeriv k (F₀ θ) X - iteratedDeriv k (F₀ θ0) X| < ε ∧
          |iteratedDeriv k (T₀ θ) X - iteratedDeriv k (T₀ θ0) X| < ε) →
      ∃ (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ),
        (∀ θ ∈ cube 4, (0 : EReal) < τmax θ ∧
          (∀ τ' : ℝ, 0 < τ' → (τ' : EReal) < τmax θ →
            IsClassicalSolution ν (expPow ρ) (F₀ θ) (T₀ θ) τ' (F θ) (T θ)) ∧
          (∀ X, F θ 0 X = F₀ θ X ∧ T θ 0 X = T₀ θ X) ∧
          (∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax θ → ∀ X,
            0 ≤ F θ τ X ∧ F θ τ X ≤ ⨆ x, F₀ θ x ∧ 0 ≤ T θ τ X) ∧
          (∀ τ_fin : ℝ, τmax θ = (τ_fin : EReal) →
            ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < T θ τ X)) ∧
        -- Lower semicontinuity of `τmax` on `{τ < τmax(θ)}`
        ∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 →
          ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
            ∀ τ : ℝ, 0 ≤ τ → |τ - τ0| < δ → (τ : EReal) < τmax θ)

/-! ### 12. Lemma `rc9:reg` (paper line 30118) -/

/-- **Lemma `rc9:reg` (`C^1` dependence of profile objects in `β`, paper line 30118).**
On every compact interval `I = [β₁, β₂]` of sufficiently large parameters:
(a) `a, μ, P` are `C¹` on `I`, and `ȧ = β ∂_β a > 0` (so `deriv (refA ν) β > 0`);
(b) `(β, x) ↦ (f, f', w₀, w₀')` is `C¹` in `β`, `|F_{a,β}(x)| + |Ḟ_{a,β}(x)| ≤ C_I (1 + x)^3`,
and `β ↦ E_β` is `C¹` into `L^∞`;
(c) near each `β₀ ∈ I`, the five Riesz projections `Π^0_{i,β}` are `C¹`, agree with `Π_{i,β}`,
and the eigenvalues `λ_i` are `C¹`;
(d) `(β, Y) ↦ ℓ_β Y` is `C¹` on `I × C([1/2, 2])²`. -/
def rc9_reg_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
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
      -- (b) Profile pointwise `C¹` and `F_a, Ḟ_a` polynomial envelope
      (∃ CI : ℝ, ∀ β ∈ Icc β₁ β₂, ∀ x ≥ 0,
        |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤
          CI * (1 + x) ^ 3) ∧
      -- (c) Eigenvalues `λ_i` are `C¹` on `[β₁, β₂]`
      (∀ i : ModeIdx,
        (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (fun β' =>
          if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0) β) ∧
        ContinuousOn (fun β' =>
          if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0) (Icc β₁ β₂)) ∧
      -- (d) Compact pin `β ↦ ℓ_β Y` is `C¹` for continuous `Y` on `[1/2, 2]`
      (∀ Yu Yv : ℝ → ℝ, ContinuousOn Yv (Icc (1 / 2) 2) →
        (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (fun β' => pinFnAt wPin ν β' Yu Yv) β) ∧
        ContinuousOn (deriv (fun β' => pinFnAt wPin ν β' Yu Yv)) (Icc β₁ β₂))

/-! ### 13. Proposition `rc9:chart` (paper line 30263) -/

/-- **Proposition `rc9:chart` (The chart trajectory, paper line 30263).**
Given the four-parameter family `D(α(θ))` (`θ ∈ 𝒬 = cube 4`) and its maximal physical solutions
`(F θ, T θ)` on `[0, τ_max θ)` from `rc9:physical`, with `β_ch` as in Section `rc9:local`
(`2 𝒲̇ ≤ p B` and `p B μ ≤ a` for `β ≥ β_ch`, `K ∈ [K_- / 4, 2 K_+]`, paper lines 30219–30222):
(a) `G` and `Φ` are `C¹` on `𝒰_θ` with `∂_h G` given by `(rc9:dhG)`;
(b) for every `θ ∈ 𝒬` there is a unique maximal chart trajectory `y θ` on `[0, s_max θ)` with
`0 < s_max θ ≤ ∞`, starting at `(β₀, K₀, h₀(α(θ)), ℓ R(0), 0)`, and `β` is increasing
(`β₀ ≤ (y θ).β s` on `[0, s_max θ)`);
(c) along `y θ`, the exact chart identities, `(H3)`, and `(rc9:phaseeq)` hold;
(d) continuation criterion: if `s₁ < ∞` and on `[0, s₁) ⊆ [0, s_max θ)` we have `β ≤ β̄`,
`|h| ≤ 1/8`, `|k| ≤ 1`, `∂_h G ≥ 1/4`, and `sup_{s < s₁} ‖T(τ(s))‖_∞ < ∞`, then `s₁ < s_max θ`;
(e) `𝒟 = {(θ, s) : θ ∈ 𝒬, 0 ≤ s < s_max θ}` is relatively open in `𝒬 × [0, ∞)` and
`(θ, s) ↦ (y, y')` is continuous on `𝒟`. -/
def rc9_chart_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ βch : ℝ, βmin ≤ βch ∧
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
            (∀ θ ∈ cube 4, (0 : EReal) < τmax θ ∧
              (∀ τ' : ℝ, 0 < τ' → (τ' : EReal) < τmax θ →
                IsClassicalSolution ν (expPow ρ)
                  (familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ))
                  (familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ)) τ' (F θ) (T θ)) ∧
              (∀ X, F θ 0 X = familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X ∧
                    T θ 0 X = familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X) ∧
              (∀ τ_fin : ℝ, τmax θ = (τ_fin : EReal) →
                ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < T θ τ X)) →
            (∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 →
              ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
                ∀ τ : ℝ, 0 ≤ τ → |τ - τ0| < δ → (τ : EReal) < τmax θ) →
            -- Existence of unique maximal chart trajectories `y θ` on `[0, smax θ)`
            ∃ (smax : (Fin 4 → ℝ) → EReal) (y : (Fin 4 → ℝ) → ChartTraj),
              let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
                {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
              -- (b) & (c): Maximal trajectory, initial values, chart identities, `(H3)`
              (∀ θ ∈ cube 4,
                (0 : EReal) < smax θ ∧
                (y θ).β 0 = β₀ ∧ (y θ).K 0 = K₀ ∧
                (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) ∧ (y θ).τ 0 = 0 ∧
                (∀ hβ0' : βmin ≤ (y θ).β 0,
                  (y θ).k 0 = pinFnAt wPin ν β₀
                    (((y θ).state 0).remRu PF ρ χ (F θ) (T θ) hβ0')
                    (((y θ).state 0).remRv PF ρ χ (F θ) (T θ) hβ0')) ∧
                (∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → β₀ ≤ (y θ).β s) ∧
                ChartTraj.IsChartTrajOn PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
                  {s | 0 ≤ s ∧ (s : EReal) < smax θ} (y θ) ∧
                -- (d) Continuation criterion
                (∀ s₁ : ℝ, 0 < s₁ → (∀ t ∈ Ico 0 s₁, (t : EReal) < smax θ) →
                  (∃ βbar : ℝ, ∀ t ∈ Ico 0 s₁, (y θ).β t ≤ βbar) →
                  (∀ t ∈ Ico 0 s₁, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1) →
                  (∀ t ∈ Ico 0 s₁, ∀ ht : βmin ≤ (y θ).β t,
                    1 / 4 ≤ ((y θ).state t).dPhaseG PF ρ χ (F θ) (T θ) ht) →
                  (∃ M : ℝ, ∀ t ∈ Ico 0 s₁, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M) →
                  (s₁ : EReal) < smax θ)) ∧
              -- (e) Relative openness of `𝒟` and continuity of `(y, y')` on `𝒟`
              (∀ p ∈ Dset, p.1 ∈ cube 4 →
                ∃ U ∈ 𝓝 p, ∀ q ∈ U, q.1 ∈ cube 4 → 0 ≤ q.2 → q ∈ Dset) ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => deriv (y p.1).h p.2) Dset ∧
              ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => deriv (y p.1).k p.2) Dset

/-! ### 14. Proposition `rc9:cont` (paper line 30366) -/

/-- **Proposition `rc9:cont` (Continuity of the tube quantities, paper line 30366).**
On the chart domain `𝒟`, all tube quantities (`β, K, h, b, k, e, c, k', ∂_h G, ‖W‖_{Y₀},
‖R‖_{X²}, q_s, q_amp, 𝔞₁, 𝔞₂, 𝔷_f`) are continuous functions of `(θ, s)` on `𝒟`. -/
def rc9_cont_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (βch K₀ : ℝ) (τmax smax : (Fin 4 → ℝ) → EReal)
    (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) (y : (Fin 4 → ℝ) → ChartTraj),
    βmin ≤ βch →
    let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
    (∀ θ ∈ cube 4, ChartTraj.IsChartTrajOn PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
      {s | 0 ≤ s ∧ (s : EReal) < smax θ} (y θ)) →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => deriv (y p.1).h p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => deriv (y p.1).k p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).cVel ν p.2) Dset ∧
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
      else 0) Dset

/-! ### 15. Lemma `rc9:tubeimplies` (paper line 30499) -/

/-- **Lemma `rc9:tubeimplies` (What the tube implies, paper line 30499).**
Given ordered shooting constants `sc` (with `sc.cuts = C`) and the regional constants
`(Nδ, Nn, Cstar, S0, Ccap)` of `rc9:closure`, for `β₀` large, whenever `(P1)–(P5)` (`TubeP1_P5`)
hold on `[s₀, s₁] ⊆ [s₀, s_max θ)`:
(a) `|b| ≤ (3/2) Δ`, `|h| ≤ 2 Δ`, `K ∈ (K₀ / 2, K₀]`, `0 < e ≤ N_g(a) β^{-p}`,
`p B μ ≤ a`, `2 𝒲̇ ≤ p B`, so `(TI1)` (`ChartGaugeH1`) holds;
(b) `(TI2)` and `(TI3)` hold;
(c) `(H1)–(H3)`, `SharpTube`, and `CoarseTube` hold;
(d) `∂_h G ≥ 1/2` and `0 ≤ T(τ(s), X) ≤ C_cap Θ(s)` for all `X`. -/
def rc9_tubeimplies_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    sc.cuts = C → 0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : EReal) (y : ChartTraj) (s₀ s₁ : ℝ),
          s₀ ≤ s₁ → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
          (∀ X, F 0 X = familyF0 PF ρ C χ β₀ K₀ hβ₀ α X ∧
                T 0 X = familyT0 PF ρ C χ β₀ K₀ hβ₀ α X) →
          (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
          ChartTraj.IsChartTrajOn PF ρ χ βmin K₀ τmax F T s₀ (Icc s₀ s₁) y →
          (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s, TubeP1_P5 PF ρ χ sc F T y s hβ) →
          let sp := sc.toSharpParams
          let tp : CoarseTubeParams :=
            ⟨sc.CD, PosPoly.const 1 one_pos, sc.CP, PosPoly.const 1 one_pos,
             PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, sc.Xstar⟩
          -- (a) & (b) Tube inputs `(TI1)–(TI3)`
          TubeInputsTI PF ρ C χ sc.M0 sc.Ng F T y s₀ s₁ ∧
          -- (c) `(H1)–(H3)`, `SharpTube`, `CoarseTube`
          RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
          ExactGaugeH3 PF ρ χ F T y s₀ s₁ ∧
          SharpTube PF ρ C χ sc.M0 sp F T y s₀ s₁ ∧
          CoarseTube PF ρ C χ sc.M0 tp F T y s₀ s₁ ∧
          -- Pointwise (a) and (d) bounds on `[s₀, s₁]`
          ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let Δ := deltaScale sc.M0 ρ a (y.β s)
            |ys.b| ≤ (3 / 2) * Δ ∧
            |y.h s| ≤ 2 * Δ ∧
            1 / 2 ≤ ys.A ∧ ys.A ≤ 2 ∧
            K₀ / 2 < y.K s ∧ y.K s ≤ K₀ ∧
            0 < ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ sc.Ng.eval a * (y.β s) ^ (-pExp ρ) ∧
            pExp ρ * ys.B ρ * ys.mu ν ≤ a ∧
            2 * calWdot (y.β s) ≤ pExp ρ * ys.B ρ ∧
            1 / 2 ≤ ys.dPhaseG PF ρ χ F T hβ ∧
            (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * ys.Theta ρ)

/-! ### 16. Proposition `rc9:initialstate` (paper line 30528) -/

/-- **Proposition `rc9:initialstate` (The tube at the initial time, paper line 30528).**
For `β₀` large and every `θ ∈ 𝒬 = cube 4`, at `s = s₀ = 0`:
`‖W‖_{Y₀} ≤ Δ / 8`, `|k| ≤ Δ / 8`, `k' = 0`, `‖R‖_{X²} ≤ (1/2) X_* 𝒮`, `|q_s| ≤ P₀^{-H₀}`,
`Y = θ`, `|b| ≤ (3/4) Δ`, `∂_h G ≥ 1/2`, `|c| ≤ (1/2) N_c Δ`, and `InitFormI0` holds. -/
def rc9_initialstate_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants), sc.cuts = C →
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
          ∀ (θ : Fin 4 → ℝ) (_hθ : θ ∈ cube 4) (F T : ℝ → ℝ → ℝ) (y : ChartTraj)
            (hβ0_eq : y.β 0 = β₀), y.K 0 = K₀ → y.h 0 = familyH0 PF β₀ hβ₀ (αOf θ) → y.τ 0 = 0 →
            (∀ X, F 0 X = familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X ∧
                  T 0 X = familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X) →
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
              deriv y.k 0 = 0 ∧
              x2Norm a₀ Ru Rv ≤ (1 / 2) * sc.Xstar.eval a₀ * calS₀ ∧
              |ys.modeQ PF ρ χ F T hβ .weak| ≤ P₀ ^ (-C.H0) ∧
              shootingY PF ρ χ sc F T ys hβ = θ ∧
              |ys.b| ≤ (3 / 4) * Δ₀ ∧
              1 / 2 ≤ ys.dPhaseG PF ρ χ F T hβ ∧
              |y.cVel ν 0| ≤ (1 / 2) * sc.Nc.eval a₀ * Δ₀ ∧
              InitFormI0 PF ρ C χ Ninit F T ys hβ (αOf θ 0) (αOf θ 1) (αOf θ 2))

/-! ### 17. Theorem `rc9:main` (paper line 30584) -/

/-- **Theorem `rc9:main` (Finite-time blowup, paper line 30584).**
There is `ε_* > 0` such that for every `ν ∈ (2/3, 1)` with `ν⁻¹ < 1 + ε_*` and every integer
`ρ ≥ 2` with `p = ρ / (ρ - 1) < ν⁻¹`, there exist smooth even nonnegative compactly supported
data `(F₀, T₀)` and a maximal classical solution `(F, T)` on `[0, τ_∞)` (`0 < τ_∞ < ∞`) whose
chart trajectory exists and satisfies `(P1)–(P5)` for all `s ≥ 0`, with `β(s) → ∞`,
`τ(s) → τ_∞ < ∞`, `0 ≤ F ≤ ‖F₀‖_∞`, and
`Θ(s) - N(a(s)) ≤ sup_X T(τ(s), X) ≤ C Θ(s)` with `Θ(s) → ∞`. -/
def rc9_main_statement : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData)
        (χ : ℝ → ℝ) (sc : ShootingConstants) (Nlow : PosPoly) (Ccap βstar : ℝ),
        IsPhysCutoff C.R χ ∧ sc.cuts = C ∧ 0 < Ccap ∧ βmin < βstar ∧
        ∀ (β₀ K₀ : ℝ), βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          ∃ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj),
            IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
            IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τinf F T ∧
            (∀ τ ∈ Ico 0 τinf, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
            (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5 PF ρ χ sc F T y s hβ) ∧
            Tendsto y.β atTop atTop ∧
            Tendsto y.τ atTop (𝓝 τinf) ∧
            Tendsto (fun s => (y.state s).Theta ρ) atTop atTop ∧
            (∀ s ≥ 0,
              (y.state s).Theta ρ - Nlow.eval ((y.state s).a ν) ≤ ⨆ X, T (y.τ s) X ∧
              ∀ X, T (y.τ s) X ≤ Ccap * (y.state s).Theta ρ)

/-! ### 18. Corollary `evo:origin` (paper line 30669) -/

/-- **Corollary `evo:origin` (Temperature at the origin, paper line 30669).**
Along any trapped chart trajectory satisfying `(P1)–(P5)` for all `s ≥ s₀ = 0` with `τ(s) → τ_∞`,
`K_∞ = lim_{s → ∞} K(s) > 0` exists and
`T(τ, 0) - (log (1 / (τ_∞ - τ)))^{1/ρ} → -K_∞` as `τ ↑ τ_∞`. -/
def evo_origin_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants), sc.cuts = C →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        βstar ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        (∀ s > 0, IsClassicalSolution ν (expPow ρ) F₀ T₀ (y.τ s) F T) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5 PF ρ χ sc F T y s hβ) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        ∃ Kinf > 0,
          Tendsto y.K atTop (𝓝 Kinf) ∧
          Tendsto (fun τ => T τ 0 - (Real.log (1 / (τinf - τ))) ^ (1 / (ρ : ℝ)))
            (𝓝[<] τinf) (𝓝 (-Kinf))

/-! ### 19. Corollary `evo:terminal` (paper line 30707) -/

/-- **Corollary `evo:terminal` (Blowup set and terminal temperature, paper line 30707).**
Along any trapped chart trajectory with `τ(s) → τ_∞` and `K(s) → K_∞ > 0`:
1. for every `r > 0`, `T` stays uniformly bounded on `[0, τ_∞) × {|X| ≥ r}`;
2. for every `X ≠ 0`, the finite limit `T_*(X) = lim_{τ ↑ τ_∞} T(τ, X)` exists;
3. as `X → 0` (`X ≠ 0`), `T_*(X) - (log (1 / |X|²))^{1/ρ} → 0` and more precisely, with
`U(X) = log (1 / |X|²)`,
`T_*(X)^ρ - [U + (2/p) log U + 2 log (log U) + log (2 ν (ρ K_∞ / p)²)] → 0`. -/
def evo_terminal_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants), sc.cuts = C →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf Kinf : ℝ) (y : ChartTraj),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        βstar ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        0 < Kinf → Tendsto y.K atTop (𝓝 Kinf) →
        (∀ s > 0, IsClassicalSolution ν (expPow ρ) F₀ T₀ (y.τ s) F T) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5 PF ρ χ sc F T y s hβ) →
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

/-! ### 20. Corollary `evo:vanishing` (paper line 30777) -/

/-- **Corollary `evo:vanishing` (A reaction rate vanishing at zero, paper line 30777).**
Under the hypotheses of Theorem `rc9:main` / Theorem A, there exists a smooth reaction rate
`g ∈ C^∞(ℝ)` equal to `v` near zero (`v ≤ 1/2`), satisfying `g(v) ≥ c v` for all `v ≥ 0` (some
`c > 0`) and `g(0) = 0`, together with smooth bounded data `(u₀, v₀)` satisfying `u₀ ≥ 0` and
`u₀ + v₀ ≥ 1` whose maximal classical solution blows up at the origin in finite time. -/
def evo_vanishing_statement : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
      ∃ (g : ℝ → ℝ) (c : ℝ),
        0 < c ∧ ContDiff ℝ ∞ g ∧ (∀ v ≤ 1 / 2, g v = v) ∧
        (∀ v ≥ 0, c * v ≤ g v) ∧ g 0 = 0 ∧
        ∃ u₀ v₀ : ℝ → ℝ, ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ v₀ ∧
          (∃ M, ∀ x, |u₀ x| ≤ M ∧ |v₀ x| ≤ M) ∧ (∀ x, 0 ≤ u₀ x) ∧ (∀ x, 1 ≤ u₀ x + v₀ x) ∧
          ∃ τstar : ℝ, ∃ u v : ℝ → ℝ → ℝ,
            IsMaximalClassicalSolution ν g u₀ v₀ τstar u v ∧
            Tendsto (fun τ => v τ 0) (𝓝[<] τstar) atTop

/-! ### Deliverable D4: `PaperResults`, `TheoremA`, and `evo:vanishing` from the Part VII statements -/

/-- Auxiliary asymptotic lemma: for any `PosPoly` `Q` and exponent `r > 0`,
`Q(3 log β) * β^{-r} → 0` as `β → ∞`. -/
lemma PosPoly.tendsto_eval_three_log_mul_rpow_neg (Q : PosPoly) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun β : ℝ => Q.eval (3 * Real.log β) * β ^ (-r)) atTop (𝓝 0) := by
  have hterm : ∀ k : ℕ, Tendsto (fun β : ℝ => (3 * Real.log β) ^ k * β ^ (-r)) atTop (𝓝 0) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simpa using tendsto_rpow_neg_atTop hr
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hdiv : 0 < r / (k : ℝ) := div_pos hr hkpos
      have hlo := isLittleO_log_rpow_atTop hdiv
      have h1 : Tendsto (fun β : ℝ => Real.log β / β ^ (r / (k : ℝ))) atTop (𝓝 0) :=
        hlo.tendsto_div_nhds_zero
      have h2 : Tendsto (fun β : ℝ => (3 * (Real.log β / β ^ (r / (k : ℝ)))) ^ k)
          atTop (𝓝 ((3 * (0 : ℝ)) ^ k)) :=
        ((h1.const_mul 3).pow k)
      rw [mul_zero, zero_pow hk] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [mul_pow, div_pow, ← rpow_natCast (β ^ (r / (k : ℝ))) k,
        ← rpow_mul hβ.le, div_mul_cancel₀ r hkpos.ne', rpow_neg hβ.le, div_eq_mul_inv]
      ring
  have hsum : Tendsto (fun β : ℝ =>
      ∑ k ∈ Finset.range (Q.deg + 1), Q.coeff k * ((3 * Real.log β) ^ k * β ^ (-r)))
      atTop (𝓝 0) := by
    have hgen : ∀ S : Finset ℕ, Tendsto (fun β : ℝ =>
        ∑ k ∈ S, Q.coeff k * ((3 * Real.log β) ^ k * β ^ (-r))) atTop (𝓝 0) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        have h1 : Tendsto (fun β : ℝ => Q.coeff k * ((3 * Real.log β) ^ k * β ^ (-r)))
            atTop (𝓝 (Q.coeff k * 0)) := (hterm k).const_mul (Q.coeff k)
        rw [mul_zero] at h1
        have h2 := h1.add ih
        rw [add_zero] at h2
        refine h2.congr fun β => (Finset.sum_insert hk).symm
    exact hgen (Finset.range (Q.deg + 1))
  refine hsum.congr fun β => ?_
  unfold PosPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Restriction of `ChartTraj.IsChartTrajOn` to a subset `I' ⊆ I` (with `βch' ≤ βch`). -/
lemma ChartTraj.IsChartTrajOn.mono {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {χ : ℝ → ℝ} {βch βch' K₀ : ℝ}
    {τmax : EReal} {F T : ℝ → ℝ → ℝ} {s₀ : ℝ} {I I' : Set ℝ} {y : ChartTraj}
    (h : ChartTraj.IsChartTrajOn PF ρ χ βch K₀ τmax F T s₀ I y)
    (hsub : I' ⊆ I) (hβch : βch' ≤ βch) :
    ChartTraj.IsChartTrajOn PF ρ χ βch' K₀ τmax F T s₀ I' y := by
  rcases h with ⟨hdom, hβm, hcβ, hcK, hch, hck, hcτ, hdβ, hdK, hdh, hdk, hdτ, hG, hdG⟩
  refine ⟨fun s hs => ?_, fun s hs => hβm s (hsub hs),
    hcβ.mono hsub, hcK.mono hsub, hch.mono hsub, hck.mono hsub, hcτ.mono hsub,
    fun s hs => (hdβ s (hsub hs)).mono hsub,
    fun s hs => (hdK s (hsub hs)).mono hsub,
    fun s hs => let ⟨h', hh'⟩ := hdh s (hsub hs); ⟨h', hh'.mono hsub⟩,
    fun s hs hβ => (hdk s (hsub hs) hβ).mono hsub,
    fun s hs => (hdτ s (hsub hs)).mono hsub,
    fun s hs hβ => hG s (hsub hs) hβ,
    fun s hs hβ => hdG s (hsub hs) hβ⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdom s (hsub hs)
  exact ⟨lt_of_le_of_lt hβch h1, h2, h3, h4, h5, h6, h7⟩

/-- Standing profile & central-column envelope package used in steps `(i)`, `(iii)`, and `(vi)`
of Section `rc9:mainsec` (established in Parts I–IV & VI: `ColdExistence.matching_root'`,
`ProfileHypH1_H9`, `filteredprepv6:columns`, `centralpinv4:bound`, `uc8:fastcol`). -/
def ProfileMainsecBounds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (Ncent : PosPoly) (βcent : ℝ), βmin ≤ βcent ∧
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

set_option maxHeartbeats 2000000 in
/-- **Deliverable D4 (core construction): `BlowupFramework ν ρ` from the Part VII statements.**
Carries out the exact non-circular constant selection `(0)–(vi)` of Section `rc9:mainsec`
(`paper.txt` lines 30412–30451) and Steps 1–2 of Theorem `rc9:main` (`paper.txt` lines 30613–30640)
to construct `BlowupFramework ν ρ` (`MainTheorem.lean`). -/
theorem blowupFramework_of_statements {ν : ℝ} {ρ : ℕ}
    (hν1 : 2 / 3 < ν) (_hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (χ : ℝ → ℝ) (hχ : IsPhysCutoff C.R χ)
    (hProf : ProfileMainsecBounds PF C)
    (hPhase : fimiv7_phase_statement PF ρ C χ)
    (hWeak : uc8_weak_statement PF ρ C χ)
    (hAmp : uc8_amp_statement PF ρ C χ)
    (hOut : uc8_outgoing_statement PF ρ C χ)
    (hAmb : uc8_ambient_statement PF ρ C χ)
    (hFam : uc8_familylemma_statement PF ρ C χ)
    (hAdm : rc9_admissible_statement PF ρ C χ)
    (hClos : rc9_closure_statement PF ρ C χ)
    (hPhys : rc9_physical_statement)
    (hReg : rc9_reg_statement PF)
    (hChart : rc9_chart_statement PF ρ C χ)
    (hCont : rc9_cont_statement PF ρ C χ)
    (hTube : rc9_tubeimplies_statement PF ρ C χ)
    (hInit : rc9_initialstate_statement PF ρ C χ)
    (hOrig : evo_origin_statement PF ρ C χ)
    (hTerm : evo_terminal_statement PF ρ C χ) :
    Nonempty (BlowupFramework ν ρ) := by
  have hν0 : 0 < ν := by linarith
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpm1_pos : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  -- Extract profile & independent polynomials BEFORE choosing any tube constants
  obtain ⟨Ncent, βcent, _hβcent_min, hProf'⟩ := hProf
  obtain ⟨Nh, _Nb, Nem, _Nς, hPhase'⟩ := hPhase hχ
  obtain ⟨Ns, hWeak'⟩ := hWeak hχ
  obtain ⟨Na, hAmp'⟩ := hAmp hχ
  obtain ⟨Nf, NX, hAmb'⟩ := hAmb hχ
  -- **Step (i)**: choose `Pamp` and `Ps` (with `2 ≤ coeff 0` so `ε_amp + ϑ_s ≤ 1`)
  let Pamp : PosPoly :=
    PosPoly.add (PosPoly.const 2 (by norm_num)) ((PosPoly.const 4 (by norm_num)).mul Ncent)
  have hPamp1 : 1 ≤ Pamp.coeff 0 := by
    change 1 ≤ (PosPoly.const 2 (by norm_num)).coeff 0 +
      ((PosPoly.const 4 (by norm_num)).mul Ncent).coeff 0
    have hnn := ((PosPoly.const 4 (by norm_num)).mul Ncent).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  let cp : ℝ := 8 / (pExp ρ - 1)
  have hcp_pos : 0 < cp := div_pos (by norm_num) hpm1_pos
  let Ps : PosPoly :=
    PosPoly.add (PosPoly.const 2 (by norm_num))
      (PosPoly.add ((PosPoly.const 4 (by norm_num)).mul Ncent)
        ((PosPoly.const cp hcp_pos).mul (Na.mul Pamp)))
  have hPs1 : 1 ≤ Ps.coeff 0 := by
    change 1 ≤ (PosPoly.const 2 (by norm_num)).coeff 0 +
      (PosPoly.add ((PosPoly.const 4 (by norm_num)).mul Ncent)
        ((PosPoly.const cp hcp_pos).mul (Na.mul Pamp))).coeff 0
    have hnn := (PosPoly.add ((PosPoly.const 4 (by norm_num)).mul Ncent)
      ((PosPoly.const cp hcp_pos).mul (Na.mul Pamp))).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  have hStep_i_cent : ∀ a ≥ 0, Ncent.eval a * (Ps.recip a + Pamp.recip a) ≤ 1 / 2 := by
    intro a ha
    have hPamp_ge : 4 * Ncent.eval a ≤ Pamp.eval a := by
      simp only [Pamp, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      linarith
    have hPs_ge : 4 * Ncent.eval a ≤ Ps.eval a := by
      simp only [Ps, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ cp * (Na.eval a * Pamp.eval a) :=
        mul_nonneg hcp_pos.le (mul_nonneg (Na.eval_pos ha).le (Pamp.eval_pos ha).le)
      linarith
    have h1 : Ncent.eval a * Pamp.recip a ≤ 1 / 4 := by
      unfold PosPoly.recip
      rw [← div_eq_mul_inv, div_le_iff₀ (Pamp.eval_pos ha)]
      linarith
    have h2 : Ncent.eval a * Ps.recip a ≤ 1 / 4 := by
      unfold PosPoly.recip
      rw [← div_eq_mul_inv, div_le_iff₀ (Ps.eval_pos ha)]
      linarith
    linarith
  have hStep_i_amp : ∀ a ≥ 1, Na.eval a * Ps.recip a ≤ (pExp ρ - 1) / 8 * Pamp.recip a := by
    intro a ha1
    have ha : 0 ≤ a := by linarith
    have hPs_ge : cp * (Na.eval a * Pamp.eval a) ≤ Ps.eval a := by
      simp only [Ps, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ 4 * Ncent.eval a := mul_nonneg (by norm_num) (Ncent.eval_pos ha).le
      linarith
    have hPs_pos : 0 < Ps.eval a := Ps.eval_pos ha
    have hPamp_pos : 0 < Pamp.eval a := Pamp.eval_pos ha
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, div_le_iff₀ hPs_pos]
    have hcp_mul : (pExp ρ - 1) / 8 * cp = 1 := by unfold cp; field_simp
    calc Na.eval a = 1 * Na.eval a := (one_mul _).symm
      _ = ((pExp ρ - 1) / 8 * cp) * Na.eval a := by rw [hcp_mul]
      _ = ((pExp ρ - 1) / 8 * (Pamp.eval a)⁻¹) * (cp * (Na.eval a * Pamp.eval a)) := by
          field_simp
      _ ≤ ((pExp ρ - 1) / 8 * (Pamp.eval a)⁻¹) * Ps.eval a :=
          mul_le_mul_of_nonneg_left hPs_ge (by positivity)
  -- **Step (ii)**: choose `M0` with `1 ≤ M0.eval` and `8 Ns(a) ≤ a² M0(a) ϑ_s(a)` for `a ≥ 1`
  let M0 : PosPoly :=
    PosPoly.add (PosPoly.const 1 one_pos) ((PosPoly.const 8 (by norm_num)).mul (Ns.mul Ps))
  have hM0_ge1 : ∀ a ≥ 0, 1 ≤ M0.eval a := by
    intro a ha
    simp only [M0, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 : 0 ≤ 8 * (Ns.eval a * Ps.eval a) :=
      mul_nonneg (by norm_num) (mul_nonneg (Ns.eval_pos ha).le (Ps.eval_pos ha).le)
    linarith
  have hStep_ii : ∀ a ≥ 1, 8 * Ns.eval a ≤ a ^ 2 * M0.eval a * Ps.recip a := by
    intro a ha1
    have ha : 0 ≤ a := by linarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hM_ge : 8 * (Ns.eval a * Ps.eval a) ≤ M0.eval a := by
      simp only [M0, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      linarith
    have hPs_pos : 0 < Ps.eval a := Ps.eval_pos ha
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, le_div_iff₀ hPs_pos]
    have hmul : 8 * (Ns.eval a * Ps.eval a) ≤ a ^ 2 * M0.eval a := by
      calc 8 * (Ns.eval a * Ps.eval a) = 1 * (8 * (Ns.eval a * Ps.eval a)) := (one_mul _).symm
        _ ≤ a ^ 2 * M0.eval a :=
            mul_le_mul ha2 hM_ge
              (mul_nonneg (by norm_num) (mul_nonneg (Ns.eval_pos ha).le hPs_pos.le))
              (by positivity)
    linarith
  -- **Step (iii)**: choose `Pf` with `1 ≤ Pf.coeff 0` and `Nf(a) ε_f(a) ≤ 1/4`
  let Pf : PosPoly :=
    PosPoly.add (PosPoly.const 1 one_pos)
      ((PosPoly.const 4 (by norm_num)).mul (PosPoly.add Nf Ncent))
  have hPf1 : 1 ≤ Pf.coeff 0 := by
    change 1 ≤ (PosPoly.const 1 one_pos).coeff 0 +
      ((PosPoly.const 4 (by norm_num)).mul (PosPoly.add Nf Ncent)).coeff 0
    have hnn := ((PosPoly.const 4 (by norm_num)).mul (PosPoly.add Nf Ncent)).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  have hStep_iii : ∀ a ≥ 0, Nf.eval a * Pf.recip a ≤ 1 / 4 := by
    intro a ha
    have hPf_ge : 4 * Nf.eval a ≤ Pf.eval a := by
      simp only [Pf, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ Ncent.eval a := (Ncent.eval_pos ha).le
      linarith
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, div_le_iff₀ (Pf.eval_pos ha)]
    linarith
  -- **Step (iv)**: choose `Nc = 4a + 2 Nh + 4` and `Ng = Nc + 4 + 8a (ρ K_+)^p`
  let Nc : PosPoly :=
    PosPoly.add (PosPoly.linear 4 4 (by norm_num) (by norm_num))
      ((PosPoly.const 2 (by norm_num)).mul Nh)
  have hStep_iv_Nc : ∀ a ≥ 0, 2 * a + Nh.eval a + 1 < (1 / 2) * Nc.eval a := by
    intro a _
    simp only [Nc, PosPoly.eval_add, PosPoly.eval_linear, PosPoly.eval_mul, PosPoly.eval_const]
    linarith
  let Ng : PosPoly :=
    PosPoly.add Nc (PosPoly.linear 4 (8 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ) (by norm_num)
      (by have : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp; positivity))
  -- **Step (v)**: regional constants from `rc9:closure`, then `Xstar = 2 NX ℭ₀ + 1`
  obtain ⟨CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap, βclos, hCstar, hS0, hCcap, _hβclos_min, _hClos'⟩ :=
    hClos hχ M0 Pf Pamp Ng hPf1 hPamp1
  let C0poly : PosPoly :=
    PosPoly.add (PosPoly.const 6 (by norm_num)) ((PosPoly.const 3 (by norm_num)).mul CD)
  let Xstar : PosPoly :=
    PosPoly.add (PosPoly.const 1 one_pos) ((PosPoly.const 2 (by norm_num)).mul (NX.mul C0poly))
  let sc : ShootingConstants :=
    ⟨C, Pamp, Ps, M0, Pf, Nc, Ng, CD, CP, CG, Xstar, hPamp1, hPs1, hPf1⟩
  let sp : SharpTubeParams := sc.toSharpParams
  let tp : CoarseTubeParams :=
    ⟨CD, PosPoly.const 1 one_pos, CP, PosPoly.const 1 one_pos,
     PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, Xstar⟩
  have hfrakC0_eq : ∀ a, sp.frakC0 a = C0poly.eval a := by
    intro a
    simp only [sp, sc, ShootingConstants.toSharpParams, SharpTubeParams.frakC0, C0poly,
      PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    ring
  have hXstar_eq : ∀ a, Xstar.eval a = 1 + 2 * NX.eval a * sp.frakC0 a := by
    intro a
    rw [hfrakC0_eq a]
    simp only [Xstar, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    ring
  -- Obtain thresholds from every Part VII statement (all constants `sc, sp, tp` are now fixed)
  obtain ⟨ϑh, βphase, hϑh_lim, _hβphase_min, hPhase''⟩ :=
    hPhase' M0 Ng Nδ Nn Cstar S0 Ccap tp
  obtain ⟨_ϑc, βweak, _hϑc_lim, _hβweak_min, hWeak''⟩ :=
    hWeak' M0 Ng Nδ Nn Cstar S0 Ccap sp
  obtain ⟨_ϑa, βamp, _hϑa_lim, _hβamp_min, hAmp''⟩ :=
    hAmp' M0 Ng Nδ Nn Cstar S0 Ccap sp
  obtain ⟨βout, _hβout_min, hOut'⟩ :=
    hOut hχ M0 Ng Nδ Nn Cstar S0 Ccap sp
  obtain ⟨_Nb_fam, _Ninit_fam, βfam, _hβfam_min, hFam'⟩ :=
    hFam hχ M0 Pf Pamp hPf1 hPamp1
  obtain ⟨_Cbd_adm, _N_adm, _Ninit_adm, _Np_adm, βadm, _hCbd, _hβadm_min, hAdm'⟩ :=
    hAdm hχ M0 Pf Pamp hPf1 hPamp1
  obtain ⟨Ninit_init, βinit, _hβinit_min, hInit'⟩ :=
    hInit hχ sc rfl
  obtain ⟨ϑo, _η_amb, _Ntube_amb, βamb, hϑo_lim, _hη_amb, _hβamb_min, hAmb''⟩ :=
    hAmb' M0 Ng Nδ Nn Ninit_init Cstar S0 Ccap sp
  obtain ⟨βreg, _hβreg_min, hReg'⟩ := hReg
  obtain ⟨βch, hβch_min, _hβch_prop, hChart'⟩ := hChart hχ M0 Pf Pamp hPf1 hPamp1
  obtain ⟨βtube, _hβtube_min, hTube'⟩ := hTube hχ sc Nδ Nn Cstar S0 Ccap rfl hCstar hS0 hCcap
  obtain ⟨βorig, _hβorig_min, hOrig'⟩ := hOrig hχ sc rfl
  obtain ⟨βterm, _hβterm_min, hTerm'⟩ := hTerm hχ sc rfl
  -- **Step (vi)**: choose `β₀` large enough that all asymptotic `o(1)` thresholds hold for `β ≥ β₀`
  have h1 : ∀ᶠ β in atTop, ϑo β * sp.frakC (refA ν β) ≤ 1 / 4 :=
    hϑo_lim.eventually (Iic_mem_nhds (by norm_num))
  have h2 : ∀ᶠ β in atTop,
      ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) + tp.K.eval (refA ν β)) ≤ 1 / 2 :=
    hϑh_lim.eventually (Iic_mem_nhds (by norm_num))
  have h3 : ∀ᶠ β in atTop, (Nem.mul Ng).eval (3 * Real.log β) * β ^ (-(1 : ℝ)) ≤ 1 / 4 :=
    ((Nem.mul Ng).tendsto_eval_three_log_mul_rpow_neg one_pos).eventually (Iic_mem_nhds (by norm_num))
  have h4 : ∀ᶠ β in atTop,
      (Nem.mul Ncent).eval (3 * Real.log β) * β ^ (-(ν⁻¹ - pExp ρ + 1)) ≤ 1 / 4 :=
    ((Nem.mul Ncent).tendsto_eval_three_log_mul_rpow_neg (by linarith)).eventually
      (Iic_mem_nhds (by norm_num))
  have h5 : ∀ᶠ β in atTop, Ng.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 :=
    (Ng.tendsto_eval_three_log_mul_rpow_neg hpm1_pos).eventually (Iic_mem_nhds one_pos)
  have h6 : ∀ᶠ β in atTop, M0.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 / 16 :=
    (M0.tendsto_eval_three_log_mul_rpow_neg hpm1_pos).eventually (Iic_mem_nhds (by norm_num))
  have h7 : ∀ᶠ β in atTop, Ps.eval (3 * Real.log β) * β ^ (-(7 : ℝ)) ≤ 3 / 4 :=
    (Ps.tendsto_eval_three_log_mul_rpow_neg (by norm_num : (0 : ℝ) < 7)).eventually
      (Iic_mem_nhds (by norm_num))
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))
  rw [eventually_atTop] at hall
  obtain ⟨βasy, hβasy⟩ := hall
  let β₀ : ℝ :=
    max (max (max (max βmin βcent) (max βclos βphase))
      (max (max βweak βamp) (max βout βfam)))
      (max (max (max βadm βinit) (max βamb (βreg + 1)))
        (max (max (βch + 1) βtube) (max (max βorig βterm) (max βasy 2))))
  have hβ₀_min : βmin ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβ₀_cent : βcent ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβ₀_phase : βphase ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβ₀_weak : βweak ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβ₀_amp : βamp ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβ₀_out : βout ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβ₀_fam : βfam ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβ₀_adm : βadm ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβ₀_init : βinit ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβ₀_amb : βamb ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβ₀_reg : βreg < β₀ := by
    have h1' : βreg + 1 ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  have hβ₀_ch : βch < β₀ := by
    have h1' : βch + 1 ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hβ₀_tube : βtube ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβ₀_orig : βorig ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβ₀_term : βterm ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβ₀_asy : βasy ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβ₀_two : 2 ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- Fix `K₀ := C.Kminus ∈ [C.Kminus, C.Kplus]`
  let K₀ : ℝ := C.Kminus
  have hK₀_lo : C.Kminus ≤ K₀ := le_rfl
  have hK₀_hi : K₀ ≤ C.Kplus := C.hKmp
  -- Obtain the inverted parameter map `αOf : cube 4 → Fin 4 → ℝ` from `uc8:familylemma`
  obtain ⟨_hFam_alpha, αOf, hαOf_cont, hαOf_range, hαOf_Y⟩ :=
    hFam' β₀ K₀ hβ₀_min hβ₀_fam hK₀_lo hK₀_hi
  let F₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ => familyF0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ)
  let T₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ => familyT0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ)
  have hαOf_Y_eq : ∀ θ ∈ cube 4,
      let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ) X
      let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ) X
      let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀_min (αOf θ)
      let k₀ := pinFnAt wPin ν β₀
        (y₀.remRu PF ρ χ Fconst Tconst hβ₀_min) (y₀.remRv PF ρ χ Fconst Tconst hβ₀_min)
      let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀_min (αOf θ), k₀, 0⟩
      shootingY PF ρ χ sc Fconst Tconst y₀m hβ₀_min = θ := by
    intro θ hθ
    obtain ⟨e0, e1, e2, e3⟩ := hαOf_Y θ hθ
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  -- Admissibility and `C_b^4` continuity of `D(α(θ))` from `rc9:admissible`
  obtain ⟨hAdm_cont, hAdm_pt⟩ := hAdm' β₀ K₀ hβ₀_min hβ₀_adm hK₀_lo hK₀_hi
  have hdatum_F : ∀ θ ∈ cube 4, IsAdmissibleDatum (F₀ θ) := fun θ hθ =>
    (hAdm_pt (αOf θ) (hαOf_range θ hθ)).1
  have hdatum_T : ∀ θ ∈ cube 4, IsAdmissibleDatum (T₀ θ) := fun θ hθ =>
    (hAdm_pt (αOf θ) (hαOf_range θ hθ)).2.1
  have hdata_cont : ∀ θ0 ∈ cube 4, ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
      ∀ k ≤ 4, ∀ X : ℝ,
        |iteratedDeriv k (F₀ θ) X - iteratedDeriv k (F₀ θ0) X| < ε ∧
        |iteratedDeriv k (T₀ θ) X - iteratedDeriv k (T₀ θ0) X| < ε := by
    intro θ0 hθ0 ε hε
    obtain ⟨δ1, hδ1, hδ1_spec⟩ := hAdm_cont (αOf θ0) (hαOf_range θ0 hθ0) ε hε
    have hcontAt : ContinuousWithinAt αOf (cube 4) θ0 := hαOf_cont θ0 hθ0
    rw [Metric.continuousWithinAt_iff] at hcontAt
    obtain ⟨δ, hδ, hδ_spec⟩ := hcontAt δ1 hδ1
    refine ⟨δ, hδ, fun θ hθ hθdist => ?_⟩
    have hdist : dist θ θ0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      simpa [Real.dist_eq] using hθdist i
    have hαdist := hδ_spec hθ hdist
    refine hδ1_spec (αOf θ) (hαOf_range θ hθ) (fun i => ?_)
    have hi : dist (αOf θ i) (αOf θ0 i) < δ1 :=
      lt_of_le_of_lt (dist_le_pi_dist (αOf θ) (αOf θ0) i) hαdist
    simpa [Real.dist_eq] using hi
  -- Maximal physical solutions `(F θ, T θ)` on `[0, τmax θ)` from `rc9:physical`
  obtain ⟨τmax, F, T, hPhys_sol, hPhys_lsc⟩ :=
    (hPhys ν ρ hν0 hρ).2 F₀ T₀ (fun θ hθ => ⟨hdatum_F θ hθ, hdatum_T θ hθ⟩) hdata_cont
  -- Unique maximal chart trajectories `y θ` on `[0, smax θ)` from `rc9:chart`
  obtain ⟨smax, y, hChart_traj, hD_open, hcβ, hcK, hch, hck, hcτ, hcdh, hcdk⟩ :=
    hChart' β₀ K₀ hβ₀_min hβ₀_ch hK₀_lo hK₀_hi αOf hαOf_cont hαOf_range τmax F T
      (fun θ hθ =>
        let hP := hPhys_sol θ hθ
        ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2⟩)
      hPhys_lsc
  let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
    {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
  -- Continuity of all tube quantities on `Dset` from `rc9:cont`
  obtain ⟨hcc, hcW, hcR, hcq, hca, hcz⟩ :=
    hCont hχ βch K₀ τmax smax F T y hβch_min
      (fun θ hθ => (hChart_traj θ hθ).2.2.2.2.2.2.2.1)
      hcβ hcK hch hck hcτ hcdh hcdk
  -- Define `Y` and `φ` on `Dset`
  let Yfn : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ) := fun θ s =>
    if hβ : βmin ≤ (y θ).β s then shootingY PF ρ χ sc (F θ) (T θ) ((y θ).state s) hβ else 0
  let φfn : (Fin 4 → ℝ) → ℝ → ℝ := fun θ s =>
    if hβ : βmin ≤ (y θ).β s then shootingPhi PF ρ χ sc (F θ) (T θ) (y θ) s hβ else 2
  -- Basic positivity & lower bounds on `Dset`
  have hβ_ge_β0 : ∀ p ∈ Dset, β₀ ≤ (y p.1).β p.2 := fun p hp =>
    (hChart_traj p.1 hp.1).2.2.2.2.2.2.1 p.2 hp.2.1 hp.2.2
  have hβ_ge_min : ∀ p ∈ Dset, βmin ≤ (y p.1).β p.2 := fun p hp =>
    le_trans hβ₀_min (hβ_ge_β0 p hp)
  have hProf_on : ∀ p ∈ Dset,
      let β := (y p.1).β p.2
      let a := refA ν β
      let P := refP ν β
      1 ≤ a ∧ a ≤ 3 * Real.log β ∧ 0 ≤ refMu ν β ∧
      refMu ν β ≤ Ncent.eval a * β ^ (-ν⁻¹) ∧ β ≤ P ∧ 2 ≤ P ∧
      0 < deltaScale M0 ρ a β := by
    intro p hp
    have hβ0 : β₀ ≤ (y p.1).β p.2 := hβ_ge_β0 p hp
    have hβmin' : βmin ≤ (y p.1).β p.2 := le_trans hβ₀_min hβ0
    have hP := hProf' ((y p.1).β p.2) hβmin' (le_trans hβ₀_cent hβ0)
    have hβpos : 0 < (y p.1).β p.2 := by linarith [hβ₀_two]
    have ha_nn : 0 ≤ refA ν ((y p.1).β p.2) := by linarith [hP.1]
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
      mul_pos (M0.eval_pos ha_nn) (rpow_pos_of_pos hβpos _)⟩
  -- Continuity of `a ∘ β` and `P ∘ β` on `Dset` via `rc9:reg`(a)
  have hca_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refA ν ((y p.1).β p.2)) Dset := by
    intro p hp
    have hβp : βreg < (y p.1).β p.2 := lt_of_lt_of_le hβ₀_reg (hβ_ge_β0 p hp)
    have hr := hReg' βreg ((y p.1).β p.2 + 1) le_rfl (by linarith)
    have hAt : ContinuousAt (refA ν) ((y p.1).β p.2) :=
      hr.2.1.continuousAt (Icc_mem_nhds hβp (by linarith))
    exact hAt.tendsto.comp (hcβ p hp)
  have hcP_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refP ν ((y p.1).β p.2)) Dset := by
    intro p hp
    have hβp : βreg < (y p.1).β p.2 := lt_of_lt_of_le hβ₀_reg (hβ_ge_β0 p hp)
    have hr := hReg' βreg ((y p.1).β p.2 + 1) le_rfl (by linarith)
    have hAt : ContinuousAt (refP ν) ((y p.1).β p.2) :=
      hr.2.2.2.2.2.1.continuousAt (Icc_mem_nhds hβp (by linarith))
    exact hAt.tendsto.comp (hcβ p hp)
  have hcΔ_cont : ContinuousOn
      (fun p : (Fin 4 → ℝ) × ℝ => deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset := by
    unfold deltaScale
    refine (M0.continuous_eval.comp_continuousOn hca_cont).mul ?_
    exact hcβ.rpow_const fun p hp => Or.inl (by linarith [hβ_ge_β0 p hp, hβ₀_two])
  have hcΔb_cont : ContinuousOn
      (fun p : (Fin 4 → ℝ) × ℝ =>
        deltaFlat ρ (refP ν ((y p.1).β p.2))
          (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset := by
    unfold deltaFlat
    refine hcΔ_cont.mul ?_
    exact hcP_cont.rpow_const fun p hp => Or.inl (by linarith [(hProf_on p hp).2.2.2.2.2.1])
  have hcS_cont : ContinuousOn
      (fun p : (Fin 4 → ℝ) × ℝ =>
        ambientS (refP ν ((y p.1).β p.2))
          (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset := by
    unfold ambientS
    exact hcΔ_cont.add (hcP_cont.mul (hcΔ_cont.pow 2))
  -- Continuity of `Y` on `Dset`
  have hcontY : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Yfn p.1 p.2) Dset := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · have hc0 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          (if hβ : βmin ≤ (y p.1).β p.2 then
            ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ .frame1 else 0) /
          deltaFlat ρ (refP ν ((y p.1).β p.2))
            (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
        (hca .frame1 (by simp [frameModes])).div hcΔb_cont fun p hp => by
          unfold deltaFlat
          have hP := (hProf_on p hp).2.2.2.2.2.1
          have hΔ := (hProf_on p hp).2.2.2.2.2.2
          exact (mul_pos hΔ (rpow_pos_of_pos (by linarith) _)).ne'
      refine hc0.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
    · have hc1 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          (if hβ : βmin ≤ (y p.1).β p.2 then
            ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ .frame2 else 0) /
          deltaFlat ρ (refP ν ((y p.1).β p.2))
            (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
        (hca .frame2 (by simp [frameModes])).div hcΔb_cont fun p hp => by
          unfold deltaFlat
          have hP := (hProf_on p hp).2.2.2.2.2.1
          have hΔ := (hProf_on p hp).2.2.2.2.2.2
          exact (mul_pos hΔ (rpow_pos_of_pos (by linarith) _)).ne'
      refine hc1.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
    · have hc2 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          Pf.eval (refA ν ((y p.1).β p.2)) *
            (refP ν ((y p.1).β p.2) *
              (if hβ : βmin ≤ (y p.1).β p.2 then
                ((y p.1).state p.2).fastZf PF ρ χ (F p.1) (T p.1) hβ else 0) /
              deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
        (Pf.continuous_eval.comp_continuousOn hca_cont).mul
          ((hcP_cont.mul hcz).div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne')
      refine hc2.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
    · have hc3 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          Pamp.eval (refA ν ((y p.1).β p.2)) *
            ((if hβ : βmin ≤ (y p.1).β p.2 then
                ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .amp else 0) /
              (refP ν ((y p.1).β p.2) *
                deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)))) Dset :=
        (Pamp.continuous_eval.comp_continuousOn hca_cont).mul
          ((hcq .amp).div (hcP_cont.mul hcΔ_cont) fun p hp => by
            have hP := (hProf_on p hp).2.2.2.2.2.1
            have hΔ := (hProf_on p hp).2.2.2.2.2.2
            exact (mul_pos (by linarith) hΔ).ne')
      refine hc3.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
  -- Continuity of `φ` on `Dset`
  have hcontφ : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => φfn p.1 p.2) Dset := by
    have h1c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        |(y p.1).cVel ν p.2| /
          (Nc.eval (refA ν ((y p.1).β p.2)) *
            deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
      hcc.abs.div ((Nc.continuous_eval.comp_continuousOn hca_cont).mul hcΔ_cont) fun p hp =>
        (mul_pos (Nc.eval_pos (by linarith [(hProf_on p hp).1])) (hProf_on p hp).2.2.2.2.2.2).ne'
    have h2c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        (if hβ : βmin ≤ (y p.1).β p.2 then
          let ys := (y p.1).state p.2
          y0FnNorm (ys.a ν) (ys.P ν) C.M (profEvalE ν ((y p.1).β p.2))
            (ys.filtWu PF ρ χ (F p.1) (T p.1) hβ) (ys.filtWv PF ρ χ (F p.1) (T p.1) hβ)
        else 0) / deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset :=
      hcW.div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne'
    have h3c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        |(y p.1).k p.2| / deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset :=
      hck.abs.div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne'
    have h4c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        |deriv (y p.1).k p.2| / deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset :=
      hcdk.abs.div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne'
    have h5c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        (if hβ : βmin ≤ (y p.1).β p.2 then
          let ys := (y p.1).state p.2
          x2Norm (ys.a ν)
            (ys.remRu PF ρ χ (F p.1) (T p.1) hβ) (ys.remRv PF ρ χ (F p.1) (T p.1) hβ)
        else 0) /
          (Xstar.eval (refA ν ((y p.1).β p.2)) *
            ambientS (refP ν ((y p.1).β p.2))
              (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)))) Dset :=
      hcR.div ((Xstar.continuous_eval.comp_continuousOn hca_cont).mul hcS_cont) fun p hp => by
        have hP := (hProf_on p hp).2.2.2.2.2.1
        have hΔ := (hProf_on p hp).2.2.2.2.2.2
        have hS : 0 < ambientS (refP ν ((y p.1).β p.2))
            (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) := by
          unfold ambientS; positivity
        exact (mul_pos (Xstar.eval_pos (by linarith [(hProf_on p hp).1])) hS).ne'
    have h6c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        Ps.eval (refA ν ((y p.1).β p.2)) *
          |(if hβ : βmin ≤ (y p.1).β p.2 then
              ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .weak else 0)| /
          (refP ν ((y p.1).β p.2) *
            deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
      ((Ps.continuous_eval.comp_continuousOn hca_cont).mul (hcq .weak).abs).div
        (hcP_cont.mul hcΔ_cont) fun p hp => by
          have hP := (hProf_on p hp).2.2.2.2.2.1
          have hΔ := (hProf_on p hp).2.2.2.2.2.2
          exact (mul_pos (by linarith) hΔ).ne'
    have hmax_cont : ∀ {f g : ((Fin 4 → ℝ) × ℝ) → ℝ},
        ContinuousOn f Dset → ContinuousOn g Dset →
        ContinuousOn (fun p => max (f p) (g p)) Dset := by
      intro f g hf hg
      refine (((hf.add hg).add (hf.sub hg).abs).div_const 2).congr fun p _ => ?_
      change max (f p) (g p) = (f p + g p + |f p - g p|) / 2
      rcases le_total (f p) (g p) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    refine (hmax_cont h1c (hmax_cont h2c (hmax_cont h3c
      (hmax_cont h4c (hmax_cont h5c h6c))))).congr fun p hp => ?_
    simp [φfn, shootingPhi, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
  -- Initial state helper from `rc9:initialstate`
  have hInit_at : ∀ θ ∈ cube 4, ∀ hβ : βmin ≤ (y θ).β 0,
      let ys := (y θ).state 0
      let a₀ := ys.a ν
      let P₀ := ys.P ν
      let Δ₀ := deltaScale sc.M0 ρ a₀ ((y θ).β 0)
      let calS₀ := ambientS P₀ Δ₀
      let Wu := ys.filtWu PF ρ χ (F θ) (T θ) hβ
      let Wv := ys.filtWv PF ρ χ (F θ) (T θ) hβ
      let Ru := ys.remRu PF ρ χ (F θ) (T θ) hβ
      let Rv := ys.remRv PF ρ χ (F θ) (T θ) hβ
      y0FnNorm a₀ P₀ C.M (profEvalE ν ((y θ).β 0)) Wu Wv ≤ Δ₀ / 8 ∧
      |(y θ).k 0| ≤ Δ₀ / 8 ∧
      deriv (y θ).k 0 = 0 ∧
      x2Norm a₀ Ru Rv ≤ (1 / 2) * sc.Xstar.eval a₀ * calS₀ ∧
      |ys.modeQ PF ρ χ (F θ) (T θ) hβ .weak| ≤ P₀ ^ (-C.H0) ∧
      shootingY PF ρ χ sc (F θ) (T θ) ys hβ = θ ∧
      |ys.b| ≤ (3 / 4) * Δ₀ ∧
      1 / 2 ≤ ys.dPhaseG PF ρ χ (F θ) (T θ) hβ ∧
      |(y θ).cVel ν 0| ≤ (1 / 2) * sc.Nc.eval a₀ * Δ₀ ∧
      InitFormI0 PF ρ C χ Ninit_init (F θ) (T θ) ys hβ (αOf θ 0) (αOf θ 1) (αOf θ 2) := by
    intro θ hθ hβ
    have hC := hChart_traj θ hθ
    have hP := hPhys_sol θ hθ
    exact hInit' β₀ K₀ hβ₀_min hβ₀_init hK₀_lo hK₀_hi αOf hαOf_range hαOf_Y_eq
      θ hθ (F θ) (T θ) (y θ) hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hP.2.2.1
      (hC.2.2.2.2.2.1 (by rw [hC.2.1]; exact hβ₀_min)) hβ
  -- Helper: initial `q_s` bound `P₀^{-H₀} ≤ (3/4) ϑ_s(a₀) P₀ Δ₀`
  have hqs_init_le : ∀ θ ∈ cube 4, ∀ hβ : βmin ≤ (y θ).β 0,
      let ys := (y θ).state 0
      let a₀ := ys.a ν
      let P₀ := ys.P ν
      let Δ₀ := deltaScale M0 ρ a₀ ((y θ).β 0)
      |ys.modeQ PF ρ χ (F θ) (T θ) hβ .weak| ≤ (3 / 4) * Ps.recip a₀ * P₀ * Δ₀ := by
    intro θ hθ hβ
    have hI := hInit_at θ hθ hβ
    have hβeq : (y θ).β 0 = β₀ := (hChart_traj θ hθ).2.1
    have hp0 : (θ, (0 : ℝ)) ∈ Dset := ⟨hθ, le_rfl, (hChart_traj θ hθ).1⟩
    have hPr := hProf_on (θ, 0) hp0
    have hβ_two : (2 : ℝ) ≤ (y θ).β 0 := by rw [hβeq]; exact hβ₀_two
    have hβ_pos : (0 : ℝ) < (y θ).β 0 := by linarith
    have ha_nn : 0 ≤ refA ν ((y θ).β 0) := by linarith [hPr.1]
    have hP_ge_β : (y θ).β 0 ≤ refP ν ((y θ).β 0) := hPr.2.2.2.2.1
    have hP_pos : 0 < refP ν ((y θ).β 0) := by linarith [hPr.2.2.2.2.2.1]
    have hPH0 : (refP ν ((y θ).β 0)) ^ (-C.H0) ≤ ((y θ).β 0) ^ (-(7 : ℝ)) := by
      calc (refP ν ((y θ).β 0)) ^ (-C.H0)
          ≤ ((y θ).β 0) ^ (-C.H0) :=
            rpow_le_rpow_of_nonpos hβ_pos hP_ge_β (by linarith [C.hH0])
        _ ≤ ((y θ).β 0) ^ (-(7 : ℝ)) :=
            rpow_le_rpow_of_exponent_le (by linarith) (by linarith [C.hH0])
    have hasy7 : Ps.eval (3 * Real.log ((y θ).β 0)) * ((y θ).β 0) ^ (-(7 : ℝ)) ≤ 3 / 4 := by
      rw [hβeq]; exact (hβasy β₀ hβ₀_asy).2.2.2.2.2.2
    have hPs_mono : Ps.eval (refA ν ((y θ).β 0)) ≤ Ps.eval (3 * Real.log ((y θ).β 0)) :=
      Ps.eval_mono ha_nn hPr.2.1
    have hPs_pos : 0 < Ps.eval (refA ν ((y θ).β 0)) := Ps.eval_pos ha_nn
    have h7' : ((y θ).β 0) ^ (-(7 : ℝ)) ≤ (3 / 4) * Ps.recip (refA ν ((y θ).β 0)) := by
      unfold PosPoly.recip
      rw [← div_eq_mul_inv, le_div_iff₀ hPs_pos]
      have h1' : ((y θ).β 0) ^ (-(7 : ℝ)) * Ps.eval (refA ν ((y θ).β 0)) ≤
          Ps.eval (3 * Real.log ((y θ).β 0)) * ((y θ).β 0) ^ (-(7 : ℝ)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hPs_mono (rpow_pos_of_pos hβ_pos _).le
      linarith
    have hPΔ_ge1 : 1 ≤ refP ν ((y θ).β 0) * deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) := by
      unfold deltaScale
      have hM : 1 ≤ M0.eval (refA ν ((y θ).β 0)) := hM0_ge1 _ ha_nn
      have hβp : ((y θ).β 0) ^ (-(1 : ℝ)) ≤ ((y θ).β 0) ^ (1 - pExp ρ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h1' : ((y θ).β 0) * ((y θ).β 0) ^ (-(1 : ℝ)) = 1 := by
        rw [rpow_neg hβ_pos.le, rpow_one, mul_inv_cancel₀ hβ_pos.ne']
      calc (1 : ℝ) = (y θ).β 0 * (1 * ((y θ).β 0) ^ (-(1 : ℝ))) := by linarith
        _ ≤ refP ν ((y θ).β 0) * (M0.eval (refA ν ((y θ).β 0)) * ((y θ).β 0) ^ (1 - pExp ρ)) :=
            mul_le_mul hP_ge_β (mul_le_mul hM hβp (rpow_pos_of_pos hβ_pos _).le (by linarith))
              (by positivity) hP_pos.le
    calc |((y θ).state 0).modeQ PF ρ χ (F θ) (T θ) hβ .weak|
        ≤ (refP ν ((y θ).β 0)) ^ (-C.H0) := hI.2.2.2.2.1
      _ ≤ ((y θ).β 0) ^ (-(7 : ℝ)) := hPH0
      _ ≤ (3 / 4) * Ps.recip (refA ν ((y θ).β 0)) := h7'
      _ = ((3 / 4) * Ps.recip (refA ν ((y θ).β 0))) * 1 := (mul_one _).symm
      _ ≤ ((3 / 4) * Ps.recip (refA ν ((y θ).β 0))) *
            (refP ν ((y θ).β 0) * deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) :=
          mul_le_mul_of_nonneg_left hPΔ_ge1 (mul_nonneg (by norm_num) (Ps.recip_pos ha_nn).le)
      _ = (3 / 4) * Ps.recip (refA ν ((y θ).β 0)) * refP ν ((y θ).β 0) *
            deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) := by ring
  -- Helper: from `good θ s` (`∀ t ∈ Icc 0 s, tube θ t`), obtain `rc9:tubeimplies` on `[0, s]`
  have hTube_on : ∀ θ ∈ cube 4, ∀ s ≥ 0,
      (∀ t ∈ Icc 0 s, (θ, t) ∈ Dset ∧ Yfn θ t ∈ cube 4 ∧ φfn θ t ≤ 1) →
      TubeInputsTI PF ρ C χ sc.M0 sc.Ng (F θ) (T θ) (y θ) 0 s ∧
      RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap (F θ) (T θ) (y θ) 0 s ∧
      ExactGaugeH3 PF ρ χ (F θ) (T θ) (y θ) 0 s ∧
      SharpTube PF ρ C χ sc.M0 sp (F θ) (T θ) (y θ) 0 s ∧
      CoarseTube PF ρ C χ sc.M0 tp (F θ) (T θ) (y θ) 0 s ∧
      ∀ t ∈ Icc 0 s, ∀ hβ : βmin ≤ (y θ).β t,
        let yt := (y θ).state t
        let a := yt.a ν
        let Δ := deltaScale sc.M0 ρ a ((y θ).β t)
        |yt.b| ≤ (3 / 2) * Δ ∧
        |(y θ).h t| ≤ 2 * Δ ∧
        1 / 2 ≤ yt.A ∧ yt.A ≤ 2 ∧
        K₀ / 2 < (y θ).K t ∧ (y θ).K t ≤ K₀ ∧
        0 < yt.speedE ν ρ ∧ yt.speedE ν ρ ≤ sc.Ng.eval a * ((y θ).β t) ^ (-pExp ρ) ∧
        pExp ρ * yt.B ρ * yt.mu ν ≤ a ∧
        2 * calWdot ((y θ).β t) ≤ pExp ρ * yt.B ρ ∧
        1 / 2 ≤ yt.dPhaseG PF ρ χ (F θ) (T θ) hβ ∧
        (∀ X : ℝ, 0 ≤ T θ ((y θ).τ t) X ∧ T θ ((y θ).τ t) X ≤ Ccap * yt.Theta ρ) := by
    intro θ hθ s hs hg
    have hC := hChart_traj θ hθ
    have hP := hPhys_sol θ hθ
    have hsub : Icc 0 s ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
      ⟨ht.1, (hg t ht).1.2.2⟩
    refine hTube' β₀ K₀ hβ₀_min (αOf θ) hβ₀_tube hK₀_lo hK₀_hi (hαOf_range θ hθ)
      (F θ) (T θ) (τmax θ) (y θ) 0 s hs hC.2.1 hC.2.2.1 hC.2.2.2.2.1 hP.2.2.1
      (fun t ht => hβ_ge_min (θ, t) (hg t ht).1)
      (hC.2.2.2.2.2.2.2.1.mono hsub hβch_min)
      (fun t ht hβ => ?_)
    have hgt := hg t ht
    refine ⟨?_, ?_⟩
    · simpa [Yfn, hβ] using hgt.2.1
    · simpa [φfn, hβ] using hgt.2.2
  -- Construct `ShootingData 4`
  let shootData : ShootingData 4 :=
    { s₀ := 0
      D := Dset
      Y := Yfn
      φ := φfn
      mem_init := fun θ hθ => ⟨hθ, le_rfl, (hChart_traj θ hθ).1⟩
      relOpen := hD_open
      contY := hcontY
      contφ := hcontφ
      Y_init := fun θ hθ => by
        have hβ0 : βmin ≤ (y θ).β 0 := by rw [(hChart_traj θ hθ).2.1]; exact hβ₀_min
        simpa [Yfn, hβ0] using (hInit_at θ hθ hβ0).2.2.2.2.2.1
      φ_init := fun θ hθ => by
        have hp0 : (θ, (0 : ℝ)) ∈ Dset := ⟨hθ, le_rfl, (hChart_traj θ hθ).1⟩
        have hβ0 : βmin ≤ (y θ).β 0 := hβ_ge_min (θ, 0) hp0
        have hPr := hProf_on (θ, 0) hp0
        rcases hInit_at θ hθ hβ0 with
          ⟨hI_W, hI_k, hI_k', hI_R, _hI_qs, _hI_Y, _hI_b, _hI_dG, hI_c, _hI_I0⟩
        have hqs := hqs_init_le θ hθ hβ0
        have hstβ0 : ((y θ).state 0).β = (y θ).β 0 := rfl
        simp only [φfn, hβ0, ↓reduceDIte]
        have hΔpos : 0 < deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) := hPr.2.2.2.2.2.2
        have hNcpos : 0 < Nc.eval (refA ν ((y θ).β 0)) := Nc.eval_pos (by linarith [hPr.1])
        have hXpos : 0 < Xstar.eval (refA ν ((y θ).β 0)) := Xstar.eval_pos (by linarith [hPr.1])
        have hPpos : 0 < refP ν ((y θ).β 0) := by linarith [hPr.2.2.2.2.2.1]
        have hSpos : 0 < ambientS (refP ν ((y θ).β 0))
            (deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) := by unfold ambientS; positivity
        have hPspos : 0 < Ps.recip (refA ν ((y θ).β 0)) := Ps.recip_pos (by linarith [hPr.1])
        have hiff := shootingPhi_le_one_iff PF (ρ := ρ) (χ := χ) (sc := sc) (F := F θ) (T := T θ)
          (y := y θ) (s := 0) hβ0
          (show 0 ≤ refA ν ((y θ).β 0) by linarith [hPr.1])
          hPpos hΔpos
        refine hiff.mpr ?_
        dsimp only [ChartState.a, ChartState.P, sc] at hI_W hI_k hI_k' hI_R hI_c hqs ⊢
        simp only [hstβ0] at hI_W hI_k hI_k' hI_R hI_c hqs ⊢
        rw [mul_assoc] at hI_c hI_R
        have hqs' : |((y θ).state 0).modeQ PF ρ χ (F θ) (T θ) hβ0 .weak| ≤
            (3 / 4) * (Ps.recip (refA ν ((y θ).β 0)) * refP ν ((y θ).β 0) *
              deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) := by
          linarith [show (3 / 4 : ℝ) * Ps.recip (refA ν ((y θ).β 0)) * refP ν ((y θ).β 0) *
              deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) =
            (3 / 4) * (Ps.recip (refA ν ((y θ).β 0)) * refP ν ((y θ).β 0) *
              deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) by ring]
        refine ⟨by linarith [hI_c, mul_pos hNcpos hΔpos],
          by linarith [hI_W], by linarith [hI_k],
          by rw [hI_k', abs_zero]; linarith,
          by linarith [hI_R, mul_pos hXpos hSpos],
          by linarith [hqs', mul_pos (mul_pos hPspos hPpos) hΔpos]⟩
      exists_of_tube := fun θ hθ s hs hico => by
        -- Apply `rc9:chart`(d) on `[0, s)`
        have hC := hChart_traj θ hθ
        rcases hC.2.2.2.2.2.2.2.1 with
          ⟨_, _, hC_cβ, _, _, _, _, hC_dβ, _, _, _, _, _, _⟩
        have hlt_smax : ∀ t ∈ Ico 0 s, (t : EReal) < smax θ := fun t ht => (hico t ht).1.2.2
        -- First establish `β(t) ≤ β₀ + s` on `[0, s)` via `β' = β e ≤ 1`
        have hβ_bdd : ∀ t ∈ Ico 0 s, (y θ).β t ≤ β₀ + s := by
          intro t ht
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          have hT := hTube_on θ hθ t ht.1 (fun r hr => hico r (hIcc_sub hr))
          have hsub_dom : Icc 0 t ⊆ {r | 0 ≤ r ∧ (r : EReal) < smax θ} := fun r hr =>
            ⟨hr.1, hlt_smax r (hIcc_sub hr)⟩
          have hcont_β : ContinuousOn (y θ).β (Icc 0 t) := hC_cβ.mono hsub_dom
          have hderiv_le : ∀ r ∈ Ioo 0 t,
              HasDerivAt (fun x => x - (y θ).β x) (1 - ((y θ).state r).phiBeta ν ρ) r ∧
              0 ≤ 1 - ((y θ).state r).phiBeta ν ρ := by
            intro r hr
            have hrIcc : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
            have hd_in := hC_dβ r (hsub_dom hrIcc)
            have hd_at : HasDerivAt (y θ).β (((y θ).state r).phiBeta ν ρ) r :=
              hd_in.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2)
                (fun x hx => hsub_dom ⟨hx.1.le, hx.2.le⟩))
            have hβr_min : βmin ≤ (y θ).β r := hβ_ge_min (θ, r) (hico r (hIcc_sub hrIcc)).1
            have hβr_0 : β₀ ≤ (y θ).β r := hβ_ge_β0 (θ, r) (hico r (hIcc_sub hrIcc)).1
            have hPrr := hProf_on (θ, r) (hico r (hIcc_sub hrIcc)).1
            have hTr := hT.2.2.2.2.2 r hrIcc hβr_min
            have hβr_pos : 0 < (y θ).β r := by linarith [hβ₀_two]
            have hNg_mono : Ng.eval (refA ν ((y θ).β r)) ≤ Ng.eval (3 * Real.log ((y θ).β r)) :=
              Ng.eval_mono (by linarith [hPrr.1]) hPrr.2.1
            have hasy5 : Ng.eval (3 * Real.log ((y θ).β r)) *
                ((y θ).β r) ^ (-(pExp ρ - 1)) ≤ 1 :=
              (hβasy ((y θ).β r) (le_trans hβ₀_asy hβr_0)).2.2.2.2.1
            have hphi_le : ((y θ).state r).phiBeta ν ρ ≤ 1 := by
              unfold ChartState.phiBeta
              dsimp only [ChartTraj.state] at hTr ⊢
              calc (y θ).β r * ((y θ).state r).speedE ν ρ
                  ≤ (y θ).β r * (Ng.eval (refA ν ((y θ).β r)) * ((y θ).β r) ^ (-pExp ρ)) :=
                    mul_le_mul_of_nonneg_left hTr.2.2.2.2.2.2.2.1 hβr_pos.le
                _ = Ng.eval (refA ν ((y θ).β r)) *
                      ((y θ).β r * ((y θ).β r) ^ (-pExp ρ)) := by ring
                _ = Ng.eval (refA ν ((y θ).β r)) * ((y θ).β r) ^ (-(pExp ρ - 1)) := by
                    congr 1
                    rw [← rpow_one_add' hβr_pos.le (by linarith), show (1 : ℝ) + -pExp ρ = -(pExp ρ - 1) by ring]
                _ ≤ Ng.eval (3 * Real.log ((y θ).β r)) * ((y θ).β r) ^ (-(pExp ρ - 1)) :=
                    mul_le_mul_of_nonneg_right hNg_mono (rpow_pos_of_pos hβr_pos _).le
                _ ≤ 1 := hasy5
            exact ⟨(hasDerivAt_id r).sub hd_at, by linarith⟩
          have hmono : MonotoneOn (fun x => x - (y θ).β x) (Icc 0 t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
              (continuousOn_id.sub hcont_β)
              (fun r hr => by
                rw [interior_Icc] at hr
                exact (hderiv_le r hr).1.differentiableAt.differentiableWithinAt)
              (fun r hr => by
                rw [interior_Icc] at hr
                rw [(hderiv_le r hr).1.deriv]
                exact (hderiv_le r hr).2)
          have h0t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
          simp only at h0t
          linarith [hC.2.1, ht.2]
        have hhk : ∀ t ∈ Ico 0 s, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1 := by
          intro t ht
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          have hT := hTube_on θ hθ t ht.1 (fun r hr => hico r (hIcc_sub hr))
          have hβt_min : βmin ≤ (y θ).β t := hβ_ge_min (θ, t) (hico t ht).1
          have hβt_0 : β₀ ≤ (y θ).β t := hβ_ge_β0 (θ, t) (hico t ht).1
          have hPrt := hProf_on (θ, t) (hico t ht).1
          have hTt := hT.2.2.2.2.2 t ⟨ht.1, le_rfl⟩ hβt_min
          have hΔle : deltaScale M0 ρ (refA ν ((y θ).β t)) ((y θ).β t) ≤ 1 / 16 := by
            unfold deltaScale
            have hM_mono : M0.eval (refA ν ((y θ).β t)) ≤ M0.eval (3 * Real.log ((y θ).β t)) :=
              M0.eval_mono (by linarith [hPrt.1]) hPrt.2.1
            have hasy6 := (hβasy ((y θ).β t) (le_trans hβ₀_asy hβt_0)).2.2.2.2.2.1
            have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
            rw [hexp]
            exact le_trans (mul_le_mul_of_nonneg_right hM_mono
              (rpow_pos_of_pos (by linarith [hβ₀_two]) _).le) hasy6
          have hkle : |(y θ).k t| ≤ deltaScale M0 ρ (refA ν ((y θ).β t)) ((y θ).β t) := by
            have hφt : φfn θ t ≤ 1 := (hico t ht).2.2
            simp only [φfn, hβt_min, ↓reduceDIte] at hφt
            have hiff := shootingPhi_le_one_iff PF (ρ := ρ) (χ := χ) (sc := sc) (F := F θ) (T := T θ)
              (y := y θ) (s := t) hβt_min
              (show 0 ≤ refA ν ((y θ).β t) by linarith [hPrt.1])
              (show 0 < refP ν ((y θ).β t) by linarith [hPrt.2.2.2.2.2.1])
              hPrt.2.2.2.2.2.2
            exact (hiff.mp hφt).2.2.1
          have hht_le : |(y θ).h t| ≤ 2 * deltaScale M0 ρ (refA ν ((y θ).β t)) ((y θ).β t) :=
            hTt.2.1
          exact ⟨by linarith, by linarith⟩
        have hdG : ∀ t ∈ Ico 0 s, ∀ ht' : βmin ≤ (y θ).β t,
            1 / 4 ≤ ((y θ).state t).dPhaseG PF ρ χ (F θ) (T θ) ht' := by
          intro t ht ht'
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          have hT := hTube_on θ hθ t ht.1 (fun r hr => hico r (hIcc_sub hr))
          linarith [(hT.2.2.2.2.2 t ⟨ht.1, le_rfl⟩ ht').2.2.2.2.2.2.2.2.2.2.1]
        have hTcap : ∃ M : ℝ, ∀ t ∈ Ico 0 s, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M := by
          let M : ℝ := Ccap * ((β₀ + s) / ((ρ : ℝ) * (K₀ / 2))) ^ (1 / ((ρ : ℝ) - 1))
          refine ⟨M, fun t ht X => ?_⟩
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          have hT := hTube_on θ hθ t ht.1 (fun r hr => hico r (hIcc_sub hr))
          have hβt_min : βmin ≤ (y θ).β t := hβ_ge_min (θ, t) (hico t ht).1
          have hβt_0 : β₀ ≤ (y θ).β t := hβ_ge_β0 (θ, t) (hico t ht).1
          have hTt := hT.2.2.2.2.2 t ⟨ht.1, le_rfl⟩ hβt_min
          have hTX := hTt.2.2.2.2.2.2.2.2.2.2.2 X
          rw [abs_of_nonneg hTX.1]
          have hTheta_le : ((y θ).state t).Theta ρ ≤
              ((β₀ + s) / ((ρ : ℝ) * (K₀ / 2))) ^ (1 / ((ρ : ℝ) - 1)) := by
            unfold ChartState.Theta
            have hKpos : 0 < K₀ / 2 := by have := C.hKminus_pos; unfold K₀; linarith
            have hKtpos : 0 < (y θ).K t := lt_trans hKpos hTt.2.2.2.2.1
            have hβt_pos : 0 < (y θ).β t := by linarith [hβ₀_two]
            have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
            have hρm1_pos : (0 : ℝ) < (ρ : ℝ) - 1 := sub_pos.mpr hρ1
            refine rpow_le_rpow
              (div_nonneg hβt_pos.le (mul_pos hρ_pos hKtpos).le) ?_
              (div_nonneg zero_le_one hρm1_pos.le)
            exact div_le_div₀ (by linarith [hβ₀_two]) (hβ_bdd t ht)
              (mul_pos hρ_pos hKpos) (mul_le_mul_of_nonneg_left hTt.2.2.2.2.1.le hρ_pos.le)
          exact le_trans hTX.2 (mul_le_mul_of_nonneg_left hTheta_le hCcap.le)
        exact ⟨hθ, hs.le, hC.2.2.2.2.2.2.2.2 s hs hlt_smax ⟨β₀ + s, hβ_bdd⟩ hhk hdG hTcap⟩
      strict := fun θ hθ s hs hg => by
        -- Step 1 of Theorem `rc9:main`: margins for `(P1)–(P4)`
        have hC := hChart_traj θ hθ
        have hT := hTube_on θ hθ s hs hg
        have hps : (θ, s) ∈ Dset := (hg s ⟨hs, le_rfl⟩).1
        have hβs_min : βmin ≤ (y θ).β s := hβ_ge_min (θ, s) hps
        have hβs_0 : β₀ ≤ (y θ).β s := hβ_ge_β0 (θ, s) hps
        have hβ0_min : βmin ≤ (y θ).β 0 := hβ_ge_min (θ, 0) (hg 0 ⟨le_rfl, hs⟩).1
        have hPrs := hProf_on (θ, s) hps
        have hasy_s := hβasy ((y θ).β s) (le_trans hβ₀_asy hβs_0)
        have hβall : ∀ t ∈ Icc 0 s, βmin ≤ (y θ).β t := fun t ht => hβ_ge_min (θ, t) (hg t ht).1
        have hβ0_eq : (y θ).β 0 = β₀ := hC.2.1
        -- (1) `uc8:ambient` on `[0, s]` → `‖W‖_{Y₀} + |k| + |k'| ≤ (1/2) Δ` and `‖R‖_{X²} ≤ (3/4) X_* 𝒮`
        have hAmb_s := hAmb'' (F θ) (T θ) (y θ) 0 s (αOf θ 0) (αOf θ 1) (αOf θ 2)
          hs (by rw [hβ0_eq]; exact hβ₀_amb) hβall hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2.1
          (fun hβ0' => (hInit_at θ hθ hβ0').2.2.2.2.2.2.2.2.2) s ⟨hs, le_rfl⟩ hβs_min
        have hNf_le : Nf.eval (refA ν ((y θ).β s)) * Pf.recip (refA ν ((y θ).β s)) ≤ 1 / 4 :=
          hStep_iii _ (by linarith [hPrs.1])
        have hY_half : y0FnNorm (refA ν ((y θ).β s)) (refP ν ((y θ).β s)) C.M
            (profEvalE ν ((y θ).β s))
            (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) +
            |(y θ).k s| + |deriv (y θ).k s| ≤
            (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          calc _ ≤ (Nf.eval (refA ν ((y θ).β s)) * sp.Pf.recip (refA ν ((y θ).β s)) +
                    ϑo ((y θ).β s) * sp.frakC (refA ν ((y θ).β s))) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hAmb_s.1
            _ ≤ (1 / 4 + 1 / 4) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
                have h1' : Nf.eval (refA ν ((y θ).β s)) * sp.Pf.recip (refA ν ((y θ).β s)) ≤ 1 / 4 :=
                  hNf_le
                exact mul_le_mul_of_nonneg_right (by linarith [h1', hasy_s.1]) hPrs.2.2.2.2.2.2.le
            _ = (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by ring
        have hW_nn : 0 ≤ y0FnNorm (refA ν ((y θ).β s)) (refP ν ((y θ).β s)) C.M
            (profEvalE ν ((y θ).β s))
            (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) := by
          unfold y0FnNorm
          have h1' : 0 ≤ stripSupFn (refP ν ((y θ).β s)) C.M
              (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
              (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) := by
            unfold stripSupFn
            refine Real.sSup_nonneg ?_
            rintro _ ⟨x, -, rfl⟩
            positivity
          have h2' : 0 ≤ (refA ν ((y θ).β s)) ^ (-(1 / 4 : ℝ)) *
              xNorm (refA ν ((y θ).β s)) (fun x => √(profEvalE ν ((y θ).β s) x) *
                ((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min x) := by
            unfold xNorm
            exact mul_nonneg (rpow_pos_of_pos (by linarith [hPrs.1]) _).le (Real.sqrt_nonneg _)
          linarith
        have hW_half : y0FnNorm (refA ν ((y θ).β s)) (refP ν ((y θ).β s)) C.M
            (profEvalE ν ((y θ).β s))
            (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) ≤
            (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          linarith [abs_nonneg ((y θ).k s), abs_nonneg (deriv (y θ).k s)]
        have hk_half : |(y θ).k s| ≤ (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          linarith [abs_nonneg (deriv (y θ).k s)]
        have hk'_half : |deriv (y θ).k s| ≤ (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          linarith [abs_nonneg ((y θ).k s)]
        have hR_34 : x2Norm (refA ν ((y θ).β s))
            (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβs_min) ≤
            (3 / 4) * Xstar.eval (refA ν ((y θ).β s)) *
              ambientS (refP ν ((y θ).β s))
                (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
          have hS_pos : 0 < ambientS (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
            unfold ambientS
            have hP := hPrs.2.2.2.2.2.1
            have hΔ := hPrs.2.2.2.2.2.2
            positivity
          have hW2_nn : 0 ≤ x2Norm (refA ν ((y θ).β s))
              (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
              (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) := by
            unfold x2Norm; exact Real.sqrt_nonneg _
          have hXeq := hXstar_eq (refA ν ((y θ).β s))
          have hXge1 : 1 ≤ Xstar.eval (refA ν ((y θ).β s)) := by
            have h1' : 0 ≤ NX.eval (refA ν ((y θ).β s)) := (NX.eval_pos (by linarith [hPrs.1])).le
            have h2' : 0 ≤ sp.frakC0 (refA ν ((y θ).β s)) := by
              rw [hfrakC0_eq]; exact (C0poly.eval_pos (by linarith [hPrs.1])).le
            have h3' : 0 ≤ NX.eval (refA ν ((y θ).β s)) * sp.frakC0 (refA ν ((y θ).β s)) :=
              mul_nonneg h1' h2'
            linarith
          have hcoef : NX.eval (refA ν ((y θ).β s)) * sp.frakC0 (refA ν ((y θ).β s)) +
              ϑo ((y θ).β s) * sp.frakC (refA ν ((y θ).β s)) ≤
              (3 / 4) * Xstar.eval (refA ν ((y θ).β s)) := by
            linarith [hasy_s.1]
          calc x2Norm (refA ν ((y θ).β s))
                (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβs_min)
                (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβs_min)
              ≤ x2Norm (refA ν ((y θ).β s))
                  (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
                  (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) +
                x2Norm (refA ν ((y θ).β s))
                  (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβs_min)
                  (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβs_min) := by linarith
            _ ≤ (NX.eval (refA ν ((y θ).β s)) * sp.frakC0 (refA ν ((y θ).β s)) +
                  ϑo ((y θ).β s) * sp.frakC (refA ν ((y θ).β s))) *
                  ambientS (refP ν ((y θ).β s))
                    (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := hAmb_s.2.1
            _ ≤ ((3 / 4) * Xstar.eval (refA ν ((y θ).β s))) *
                  ambientS (refP ν ((y θ).β s))
                    (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                mul_le_mul_of_nonneg_right hcoef hS_pos.le
        -- (2) `uc8:weak` (second assertion) on `[0, s]` → `|q_s(s)| ≤ (3/4) ϑ_s P Δ`
        have hqs_34 : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
            (3 / 4) * Ps.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          have hW_all := hWeak'' (F θ) (T θ) (y θ) 0 s hs (by rw [hβ0_eq]; exact hβ₀_weak) hβall
            hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2.1
          exact hW_all.2 hStep_ii hβ0_min (hqs_init_le θ hθ hβ0_min) s ⟨hs, le_rfl⟩ hβs_min
        -- (3) `|b(s)| ≤ Δ` from `gaugeG = 0`, `|k| ≤ (1/2) Δ`, and Step `(i)`
        have hb_le : |((y θ).state s).b| ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          have hG0 : ((y θ).state s).gaugeG PF ρ χ (F θ) (T θ) hβs_min = 0 :=
            hT.2.2.1.2.1 s ⟨hs, le_rfl⟩ hβs_min
          unfold ChartState.gaugeG FiveModeData.sigmaFn at hG0
          dsimp only [ChartTraj.state] at hG0
          have hbeq : ((y θ).state s).b = (y θ).k s +
              (PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak +
              (PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp := by
            unfold ChartState.modeQ
            dsimp only [ChartTraj.state]
            linarith
          have hPr_full := hProf' ((y θ).β s) hβs_min (le_trans hβ₀_cent hβs_0)
          have hcw : refP ν ((y θ).β s) * |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak| ≤
              Ncent.eval (refA ν ((y θ).β s)) :=
            (hPr_full.2.2.2.2.2.2.1 .weak (by simp [centralModes])).2
          have hca' : refP ν ((y θ).β s) * |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp| ≤
              Ncent.eval (refA ν ((y θ).β s)) :=
            (hPr_full.2.2.2.2.2.2.1 .amp (by simp [centralModes])).2
          have hPpos : 0 < refP ν ((y θ).β s) := by linarith [hPrs.2.2.2.2.2.1]
          have hcw' : |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak| ≤
              Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s) :=
            (le_div_iff₀' hPpos).mpr hcw
          have hca'' : |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp| ≤
              Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s) :=
            (le_div_iff₀' hPpos).mpr hca'
          have hST_s := hT.2.2.2.1 s ⟨hs, le_rfl⟩ hβs_min
          have hqw : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
              Ps.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
            hST_s.2.2.2.2.2.2.2.2.1
          have hqa : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| ≤
              Pamp.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
            hST_s.2.2.2.2.2.2.2.2.2.1
          have hΔnn : 0 ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hPrs.2.2.2.2.2.2.le
          have hsum_le :
              |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| +
              |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| ≤
              (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            rw [abs_mul, abs_mul]
            have hNP_nn : 0 ≤ Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s) :=
              div_nonneg (Ncent.eval_pos (by linarith [hPrs.1])).le hPpos.le
            have t1 : |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak| *
                |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
                Ncent.eval (refA ν ((y θ).β s)) * Ps.recip (refA ν ((y θ).β s)) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              calc _ ≤ (Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s)) *
                    (Ps.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                      deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                  mul_le_mul hcw' hqw (abs_nonneg _) hNP_nn
                _ = _ := by field_simp
            have t2 : |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp| *
                |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| ≤
                Ncent.eval (refA ν ((y θ).β s)) * Pamp.recip (refA ν ((y θ).β s)) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              calc _ ≤ (Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s)) *
                    (Pamp.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                      deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                  mul_le_mul hca'' hqa (abs_nonneg _) hNP_nn
                _ = _ := by field_simp
            have hcent_i := hStep_i_cent (refA ν ((y θ).β s)) (by linarith [hPrs.1])
            calc _ ≤ Ncent.eval (refA ν ((y θ).β s)) * Ps.recip (refA ν ((y θ).β s)) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) +
                  Ncent.eval (refA ν ((y θ).β s)) * Pamp.recip (refA ν ((y θ).β s)) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := add_le_add t1 t2
              _ = Ncent.eval (refA ν ((y θ).β s)) *
                    (Ps.recip (refA ν ((y θ).β s)) + Pamp.recip (refA ν ((y θ).β s))) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by ring
              _ ≤ (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
                  mul_le_mul_of_nonneg_right hcent_i hΔnn
          rw [hbeq]
          calc |(y θ).k s +
                (PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak +
                (PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp|
              ≤ |(y θ).k s| +
                |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| +
                |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| := by
                have := abs_add_le ((y θ).k s + (PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak)
                  ((PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp)
                have := abs_add_le ((y θ).k s) ((PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak)
                linarith
            _ ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by linarith
        -- (4) `fimiv7:phase` on `[0, s]` → `|c(s)| < (1/2) N_c Δ`
        have hstβs : ((y θ).state s).β = (y θ).β s := rfl
        have hc_half : |(y θ).cVel ν s| <
            (1 / 2) * Nc.eval (refA ν ((y θ).β s)) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          have hPh_s := hPhase'' (F θ) (T θ) (y θ) 0 s hs (by rw [hβ0_eq]; exact hβ₀_phase) hβall
            hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2.2.1 s ⟨hs, le_rfl⟩ hβs_min
          have hTs := hT.2.2.2.2.2 s ⟨hs, le_rfl⟩ hβs_min
          have ha_nn : 0 ≤ refA ν ((y θ).β s) := by linarith [hPrs.1]
          have hβs_pos : 0 < (y θ).β s := by linarith [hβ₀_two]
          have hM0_1 : 1 ≤ M0.eval (refA ν ((y θ).β s)) := hM0_ge1 _ ha_nn
          have hNem_e : Nem.eval (refA ν ((y θ).β s)) * ((y θ).state s).speedE ν ρ ≤
              (1 / 4) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have hmono := (Nem.mul Ng).eval_mono ha_nn hPrs.2.1
            have hasy3 := hasy_s.2.2.1
            have h1' : Nem.eval (refA ν ((y θ).β s)) * ((y θ).state s).speedE ν ρ ≤
                (Nem.mul Ng).eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-pExp ρ) := by
              rw [PosPoly.eval_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hTs.2.2.2.2.2.2.2.1 (Nem.eval_pos ha_nn).le
            have h2' : ((y θ).β s) ^ (-pExp ρ) =
                ((y θ).β s) ^ (-(1 : ℝ)) * ((y θ).β s) ^ (1 - pExp ρ) := by
              rw [← rpow_add hβs_pos]; congr 1; ring
            calc Nem.eval (refA ν ((y θ).β s)) * ((y θ).state s).speedE ν ρ
                ≤ ((Nem.mul Ng).eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-(1 : ℝ))) *
                    ((y θ).β s) ^ (1 - pExp ρ) := by rw [h2'] at h1'; linarith
              _ ≤ ((Nem.mul Ng).eval (3 * Real.log ((y θ).β s)) * ((y θ).β s) ^ (-(1 : ℝ))) *
                    ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmono (rpow_pos_of_pos hβs_pos _).le)
                    (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right hasy3 (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * (M0.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (1 - pExp ρ)) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (rpow_pos_of_pos hβs_pos (1 - pExp ρ)).le hM0_1)
                    (by norm_num)
          have hNem_μ : Nem.eval (refA ν ((y θ).β s)) * refMu ν ((y θ).β s) ≤
              (1 / 4) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have hmono := (Nem.mul Ncent).eval_mono ha_nn hPrs.2.1
            have hasy4 := hasy_s.2.2.2.1
            have h1' : Nem.eval (refA ν ((y θ).β s)) * refMu ν ((y θ).β s) ≤
                (Nem.mul Ncent).eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-ν⁻¹) := by
              rw [PosPoly.eval_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hPrs.2.2.2.1 (Nem.eval_pos ha_nn).le
            have h2' : ((y θ).β s) ^ (-ν⁻¹) =
                ((y θ).β s) ^ (-(ν⁻¹ - pExp ρ + 1)) * ((y θ).β s) ^ (1 - pExp ρ) := by
              rw [← rpow_add hβs_pos]; congr 1; ring
            calc Nem.eval (refA ν ((y θ).β s)) * refMu ν ((y θ).β s)
                ≤ ((Nem.mul Ncent).eval (refA ν ((y θ).β s)) *
                    ((y θ).β s) ^ (-(ν⁻¹ - pExp ρ + 1))) * ((y θ).β s) ^ (1 - pExp ρ) := by
                  rw [h2'] at h1'; linarith
              _ ≤ ((Nem.mul Ncent).eval (3 * Real.log ((y θ).β s)) *
                    ((y θ).β s) ^ (-(ν⁻¹ - pExp ρ + 1))) * ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmono (rpow_pos_of_pos hβs_pos _).le)
                    (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right hasy4 (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * (M0.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (1 - pExp ρ)) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (rpow_pos_of_pos hβs_pos (1 - pExp ρ)).le hM0_1)
                    (by norm_num)
          have hhs_le : |deriv (y θ).h s| ≤
              (Nh.eval (refA ν ((y θ).β s)) + 1) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have h1' := hPh_s.2.1
            dsimp only [ChartState.a, ChartState.mu] at h1'
            simp only [hstβs] at h1'
            have hCZ : tp.CZ.eval (refA ν ((y θ).β s)) = 1 := by
              simp [tp, PosPoly.eval_const]
            rw [hCZ, mul_one] at h1'
            have h2' : ϑh ((y θ).β s) *
                (tp.CD.eval (refA ν ((y θ).β s)) + tp.Qstar.eval (refA ν ((y θ).β s)) +
                  tp.K.eval (refA ν ((y θ).β s))) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) ≤
                (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
              mul_le_mul_of_nonneg_right hasy_s.2.1 hPrs.2.2.2.2.2.2.le
            have htp1 : tp.Qstar.eval (refA ν ((y θ).β s)) = 1 := by simp [tp, PosPoly.eval_const]
            rw [htp1] at h2'
            have h3' : Nem.eval (refA ν ((y θ).β s)) *
                (((y θ).state s).speedE ν ρ + refMu ν ((y θ).β s)) ≤
                (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              rw [mul_add]; linarith
            linarith
          have hc_le : |(y θ).cVel ν s| ≤
              (2 * refA ν ((y θ).β s) + Nh.eval (refA ν ((y θ).β s)) + 1) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have h1' := hPh_s.2.2.1
            dsimp only [ChartState.a] at h1'
            simp only [hstβs] at h1'
            have h2a_nn : 0 ≤ 2 * refA ν ((y θ).β s) := by linarith [hPrs.1]
            have h2' : 2 * refA ν ((y θ).β s) * |((y θ).state s).b| ≤
                2 * refA ν ((y θ).β s) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
              mul_le_mul_of_nonneg_left hb_le h2a_nn
            linarith
          have hstrict_Nc := hStep_iv_Nc (refA ν ((y θ).β s)) ha_nn
          exact lt_of_le_of_lt hc_le
            (mul_lt_mul_of_pos_right hstrict_Nc hPrs.2.2.2.2.2.2)
        -- Combine the 6 bounds into `φfn θ s < 1`
        simp only [φfn, hβs_min, ↓reduceDIte]
        unfold shootingPhi
        dsimp only [ChartState.a, ChartState.P, sc]
        simp only [hstβs]
        have ha_nn : 0 ≤ refA ν ((y θ).β s) := by linarith [hPrs.1]
        have hPpos : 0 < refP ν ((y θ).β s) := by linarith [hPrs.2.2.2.2.2.1]
        have hΔpos : 0 < deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hPrs.2.2.2.2.2.2
        have hNcpos : 0 < Nc.eval (refA ν ((y θ).β s)) *
            deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
          mul_pos (Nc.eval_pos ha_nn) hΔpos
        have hSpos : 0 < ambientS (refP ν ((y θ).β s))
            (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
          unfold ambientS; positivity
        have hXpos : 0 < Xstar.eval (refA ν ((y θ).β s)) *
            ambientS (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
          mul_pos (Xstar.eval_pos ha_nn) hSpos
        have hPΔpos : 0 < refP ν ((y θ).β s) *
            deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
          mul_pos hPpos hΔpos
        have hPs_pos : 0 < Ps.eval (refA ν ((y θ).β s)) := Ps.eval_pos ha_nn
        simp only [max_lt_iff, div_lt_one hNcpos, div_lt_one hΔpos, div_lt_one hXpos,
          div_lt_one hPΔpos]
        refine ⟨by linarith [mul_pos (Nc.eval_pos ha_nn) hΔpos],
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        unfold PosPoly.recip at hqs_34
        have h1' : Ps.eval (refA ν ((y θ).β s)) *
            |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
            (3 / 4) * (refP ν ((y θ).β s) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
          calc Ps.eval (refA ν ((y θ).β s)) *
                |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak|
              ≤ Ps.eval (refA ν ((y θ).β s)) *
                  ((3 / 4) * (Ps.eval (refA ν ((y θ).β s)))⁻¹ * refP ν ((y θ).β s) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                mul_le_mul_of_nonneg_left hqs_34 hPs_pos.le
            _ = (3 / 4) * (refP ν ((y θ).β s) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
                field_simp
        linarith
      outgoing := fun θ hθ s hs hg i hi => by
        -- Step 2 of Theorem `rc9:main`: transversality at `|Y_i(s)| = 1`
        have hC := hChart_traj θ hθ
        have hT := hTube_on θ hθ s hs hg
        have hps : (θ, s) ∈ Dset := (hg s ⟨hs, le_rfl⟩).1
        have hβs_min : βmin ≤ (y θ).β s := hβ_ge_min (θ, s) hps
        have hβs_0 : β₀ ≤ (y θ).β s := hβ_ge_β0 (θ, s) hps
        have hPrs := hProf_on (θ, s) hps
        have hstβ : ∀ t, ((y θ).state t).β = (y θ).β t := fun _ => rfl
        have ha_nn : 0 ≤ refA ν ((y θ).β s) := by linarith [hPrs.1]
        have hPpos : 0 < refP ν ((y θ).β s) := by linarith [hPrs.2.2.2.2.2.1]
        have hΔpos : 0 < deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hPrs.2.2.2.2.2.2
        -- Choose real `s' > s` with `(s' : EReal) < smax θ`
        obtain ⟨s', hs_lt_s', hs'_lt_smax⟩ : ∃ s' : ℝ, s < s' ∧ (s' : EReal) < smax θ := by
          cases hsm : smax θ with
          | bot =>
            have h0 := hps.2.2; rw [hsm] at h0; exact absurd h0 (not_lt_bot)
          | top =>
            exact ⟨s + 1, by linarith, EReal.coe_lt_top (s + 1)⟩
          | coe r =>
            have hsr : s < r := by
              have h0 := hps.2.2; rw [hsm] at h0; exact EReal.coe_lt_coe_iff.mp h0
            exact ⟨(s + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        have hIco_sub : Ico 0 s' ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
          ⟨ht.1, lt_trans (EReal.coe_lt_coe_iff.mpr ht.2) hs'_lt_smax⟩
        have hβ_Ico : ∀ t ∈ Ico 0 s', βmin ≤ (y θ).β t := fun t ht =>
          hβ_ge_min (θ, t) ⟨hθ, hIco_sub ht⟩
        have hTraj_Ico : ChartTraj.IsChartTrajOn PF ρ χ βmin ((y θ).K 0) (τmax θ)
            (F θ) (T θ) 0 (Ico 0 s') (y θ) := by
          rw [hC.2.2.1]
          exact hC.2.2.2.2.2.2.2.1.mono hIco_sub hβch_min
        -- Right derivative of `a(t) = refA ν ((y θ).β t)` at `s` is `≥ 0`
        have ha_deriv_nonneg : ∃ a' ≥ 0,
            HasDerivWithinAt (fun t => refA ν ((y θ).β t)) a' (Ici s) s := by
          have hβs_reg : βreg < (y θ).β s := lt_of_lt_of_le hβ₀_reg hβs_0
          have hr := hReg' βreg ((y θ).β s + 1) le_rfl (by linarith)
          obtain ⟨da, hda_pos, hda⟩ := (hr.1 ((y θ).β s) ⟨hβs_reg.le, by linarith⟩).1
          have hβd_Ico : HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) (Ico 0 s') s := by
            rcases hTraj_Ico with ⟨_, _, _, _, _, _, _, hdβ, _, _, _, _, _, _⟩
            exact hdβ s ⟨hs, hs_lt_s'⟩
          have hβd_Ici : HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) (Ici s) s := by
            refine hβd_Ico.mono_of_mem_nhdsWithin ?_
            exact Filter.mem_of_superset (Ico_mem_nhdsGE hs_lt_s')
              (fun t ht => ⟨le_trans hs ht.1, ht.2⟩)
          have hcomp := hda.comp_hasDerivWithinAt s hβd_Ici
          have hTs := hT.2.2.2.2.2 s ⟨hs, le_rfl⟩ hβs_min
          have hφpos : 0 < ((y θ).state s).phiBeta ν ρ := by
            change 0 < (y θ).β s * ((y θ).state s).speedE ν ρ
            exact mul_pos (by linarith [hβ₀_two]) hTs.2.2.2.2.2.2.1
          exact ⟨da * ((y θ).state s).phiBeta ν ρ, mul_nonneg hda_pos.le hφpos.le, hcomp⟩
        have hOut_s := hOut' (F θ) (T θ) (τmax θ) (y θ) 0 s s' hs hs_lt_s'
          (by rw [hC.2.1]; exact hβ₀_out) hβ_Ico hTraj_Ico
          hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hβs_min
        have hAmp_s := hAmp'' (F θ) (T θ) (τmax θ) (y θ) 0 s s' hs hs_lt_s'
          (by rw [hC.2.1]; exact hβ₀_amp) hβ_Ico hTraj_Ico
          hT.1.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hβs_min
        fin_cases i
        · -- `i = 0`: `𝔞₁ / Δ_♭`
          have hΔb_pos : 0 < deltaFlat ρ (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
            mul_pos hΔpos (rpow_pos_of_pos hPpos _)
          have hfa : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame1| =
              sp.eps1 * deltaFlat ρ (refP ν ((y θ).β s))
                (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_div, abs_of_pos hΔb_pos] at hi
            have : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame1| =
                deltaFlat ρ (refP ν ((y θ).β s))
                  (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
              (div_eq_one_iff_eq hΔb_pos.ne').mp hi
            simpa [sp, ShootingConstants.toSharpParams] using this
          obtain ⟨d, _, hd_pos, hd⟩ := hOut_s.1 hfa
          refine ⟨d, hd_pos, hd.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t <;>
              simp [Yfn, ht, shootingY, ChartState.a, ChartState.P, sc, hstβ]
          · simp [Yfn, hβs_min, shootingY, ChartState.a, ChartState.P, sc, hstβ]
        · -- `i = 1`: `𝔞₂ / Δ_♭`
          have hΔb_pos : 0 < deltaFlat ρ (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
            mul_pos hΔpos (rpow_pos_of_pos hPpos _)
          have hfa : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame2| =
              sp.eps2 * deltaFlat ρ (refP ν ((y θ).β s))
                (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_div, abs_of_pos hΔb_pos] at hi
            have : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame2| =
                deltaFlat ρ (refP ν ((y θ).β s))
                  (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
              (div_eq_one_iff_eq hΔb_pos.ne').mp hi
            simpa [sp, ShootingConstants.toSharpParams] using this
          obtain ⟨d, _, hd_pos, hd⟩ := hOut_s.2.1 hfa
          refine ⟨d, hd_pos, hd.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t <;>
              simp [Yfn, ht, shootingY, ChartState.a, ChartState.P, sc, hstβ]
          · simp [Yfn, hβs_min, shootingY, ChartState.a, ChartState.P, sc, hstβ]
        · -- `i = 2`: `Pf(a) * (P 𝔷_f / Δ)` — use `PosPoly.hasDerivWithinAt_mul_sq_pos`
          have hPf_pos : 0 < Pf.eval (refA ν ((y θ).β s)) := Pf.eval_pos ha_nn
          have hzf : |((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβs_min| =
              sp.Pf.recip (refA ν ((y θ).β s)) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) / refP ν ((y θ).β s) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_mul, abs_div, abs_of_pos hPf_pos, abs_of_pos hPpos, abs_of_pos hΔpos] at hi
            change |((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβs_min| =
              (Pf.eval (refA ν ((y θ).β s)))⁻¹ *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) / refP ν ((y θ).β s)
            field_simp [hPpos.ne', hΔpos.ne', hPf_pos.ne'] at hi ⊢
            linarith
          obtain ⟨d, _, hd_pos, hd⟩ := hOut_s.2.2 hzf
          obtain ⟨a', ha'_nn, ha_der⟩ := ha_deriv_nonneg
          have hgs_nn : 0 ≤ (if ht : βmin ≤ (y θ).β s then
              (refP ν ((y θ).β s) * ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) ht /
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) ^ 2 else 0) := by
            simp only [hβs_min, ↓reduceDIte]; positivity
          obtain ⟨d', hd'_pos, hd'⟩ :=
            Pf.hasDerivWithinAt_mul_sq_pos (a := fun t => refA ν ((y θ).β t))
              ha_nn ha_der ha'_nn hgs_nn hd hd_pos
          refine ⟨d', hd'_pos, hd'.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t
            · simp only [Yfn, ht, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
              ring
            · simp [Yfn, ht]
          · simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
            ring
        · -- `i = 3`: `Pamp(a) * (q_amp / (P Δ))` — use `PosPoly.hasDerivWithinAt_mul_sq_pos`
          have hPamp_pos : 0 < Pamp.eval (refA ν ((y θ).β s)) := Pamp.eval_pos ha_nn
          have hPΔ_pos : 0 < refP ν ((y θ).β s) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := mul_pos hPpos hΔpos
          have hqa : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| =
              sp.Pamp.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_mul, abs_div, abs_of_pos hPamp_pos, abs_of_pos hPΔ_pos] at hi
            change |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| =
              (Pamp.eval (refA ν ((y θ).β s)))⁻¹ * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)
            field_simp [hPamp_pos.ne', hPpos.ne', hΔpos.ne'] at hi ⊢
            linarith
          obtain ⟨d, _, hd_pos, hd⟩ := hAmp_s.2 hStep_i_amp hqa
          obtain ⟨a', ha'_nn, ha_der⟩ := ha_deriv_nonneg
          have hgs_nn : 0 ≤ (if ht : βmin ≤ (y θ).β s then
              (((y θ).state s).modeQ PF ρ χ (F θ) (T θ) ht .amp /
                (refP ν ((y θ).β s) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s))) ^ 2 else 0) := by
            simp only [hβs_min, ↓reduceDIte]; positivity
          obtain ⟨d', hd'_pos, hd'⟩ :=
            Pamp.hasDerivWithinAt_mul_sq_pos (a := fun t => refA ν ((y θ).β t))
              ha_nn ha_der ha'_nn hgs_nn hd hd_pos
          refine ⟨d', hd'_pos, hd'.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t
            · simp only [Yfn, ht, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
              ring
            · simp [Yfn, ht]
          · simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
            ring }
  -- Helper: along any trapped trajectory, `ChartTrajectory` holds on `[0, ∞)`
  have hChart_trapped : ∀ θ ∈ cube 4, (∀ s ≥ shootData.s₀, shootData.tube θ s) →
      ChartTrajectory ρ 0 (y θ).β (y θ).K (fun s => ((y θ).state s).A)
        (fun s => ((y θ).state s).a ν) (fun s => ((y θ).state s).mu ν) (y θ).τ K₀ 1 := by
    intro θ hθ htrap
    have hC := hChart_traj θ hθ
    have hIci_sub : Ici (0 : ℝ) ⊆ {s | 0 ≤ s ∧ (s : EReal) < smax θ} := fun s hs =>
      ⟨hs, (htrap s hs).1.2.2⟩
    have hTraj_Ici := hC.2.2.2.2.2.2.2.1.mono hIci_sub hβch_min
    rcases hTraj_Ici with ⟨_, _, hIci_cβ, _, _, _, hIci_cτ, hIci_dβ, _, _, _, hIci_dτ, _, _⟩
    have hTube_s : ∀ s ≥ 0,
        let ys := (y θ).state s
        1 / 2 ≤ ys.A ∧ ys.A ≤ 2 ∧ K₀ / 2 < (y θ).K s ∧ (y θ).K s ≤ K₀ ∧
        pExp ρ * ys.B ρ * ys.mu ν ≤ ys.a ν ∧
        2 * calWdot ((y θ).β s) ≤ pExp ρ * ys.B ρ := by
      intro s hs
      have hT := hTube_on θ hθ s hs (fun t ht => htrap t ht.1)
      have hβs := hβ_ge_min (θ, s) (htrap s hs).1
      have hTs := hT.2.2.2.2.2 s ⟨hs, le_rfl⟩ hβs
      exact ⟨hTs.2.2.1, hTs.2.2.2.1, hTs.2.2.2.2.1, hTs.2.2.2.2.2.1,
        hTs.2.2.2.2.2.2.2.2.1, hTs.2.2.2.2.2.2.2.2.2.1⟩
    refine
      { two_le_rho := hρ
        K₀_pos := C.hKminus_pos
        a₀_pos := one_pos
        cont_β := hIci_cβ
        cont_τ := hIci_cτ
        deriv_β := fun s hs => (hIci_dβ s hs.le).hasDerivAt (Ici_mem_nhds hs)
        deriv_τ := fun s hs => by
          have hAt := (hIci_dτ s hs.le).hasDerivAt (Ici_mem_nhds hs)
          refine hAt.congr_deriv ?_
          unfold ChartState.phiTau ChartState.lam ChartState.A
          dsimp only [ChartTraj.state]
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        β_gt_one := fun s hs => by
          have := hβ_ge_β0 (θ, s) (htrap s hs).1
          linarith [hβ₀_two]
        A_bounds := fun s hs => ⟨(hTube_s s hs).1, (hTube_s s hs).2.1⟩
        K_bounds := fun s hs => ⟨(hTube_s s hs).2.2.1, (hTube_s s hs).2.2.2.1⟩
        μ_nonneg := fun s hs => (hProf_on (θ, s) (htrap s hs).1).2.2.1
        a_lower := fun s hs => (hProf_on (θ, s) (htrap s hs).1).1
        small_μ := fun s hs => (hTube_s s hs).2.2.2.2.1
        small_W := fun s hs => (hTube_s s hs).2.2.2.2.2 }
  -- Helper: classical solution along `Dset` for `s > 0`
  have hSol_on : ∀ θ ∈ cube 4, ∀ s > 0, (θ, s) ∈ Dset →
      IsClassicalSolution ν (expPow ρ) (F₀ θ) (T₀ θ) ((y θ).τ s) (F θ) (T θ) := by
    intro θ hθ s hs hp
    have hC := hChart_traj θ hθ
    have hP := hPhys_sol θ hθ
    rcases hC.2.2.2.2.2.2.2.1 with
      ⟨hC_dom, _, _, _, _, _, hC_cτ, _, _, _, _, hC_dτ, _, _⟩
    have hτ_lt : ((y θ).τ s : EReal) < τmax θ :=
      (hC_dom s ⟨hs.le, hp.2.2⟩).2.2.2.2.2.2
    -- `τ(0) = 0` and `τ' = λ² > 0` on `[0, s]` imply `0 < τ(s)`
    have hIcc_sub : Icc 0 s ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hp.2.2⟩
    have hcont_τ : ContinuousOn (y θ).τ (Icc 0 s) := hC_cτ.mono hIcc_sub
    have hmono_τ : StrictMonoOn (y θ).τ (Icc 0 s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont_τ ?_
      intro t ht
      rw [interior_Icc] at ht
      have hd := hC_dτ t (hIcc_sub ⟨ht.1.le, ht.2.le⟩)
      have hAt : HasDerivAt (y θ).τ (((y θ).state t).phiTau ρ) t :=
        hd.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
          (fun r hr => hIcc_sub ⟨hr.1.le, hr.2.le⟩))
      rw [hAt.deriv]
      unfold ChartState.phiTau ChartState.lam
      exact pow_pos (Real.exp_pos _) 2
    have hτ_pos : 0 < (y θ).τ s := by
      have hlt := hmono_τ ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs
      rwa [hC.2.2.2.2.1] at hlt
    exact hP.2.1 ((y θ).τ s) hτ_pos hτ_lt
  -- Assemble `BlowupFramework ν ρ`
  refine ⟨{
    F₀ := F₀
    T₀ := T₀
    datum_F := hdatum_F
    datum_T := hdatum_T
    F := F
    T := T
    shoot := shootData
    β := fun θ => (y θ).β
    K := fun θ => (y θ).K
    A := fun θ s => ((y θ).state s).A
    a := fun θ s => ((y θ).state s).a ν
    μ := fun θ s => ((y θ).state s).mu ν
    τ := fun θ => (y θ).τ
    K₀ := K₀
    a₀ := 1
    solution := hSol_on
    tau_init := fun θ hθ => (hChart_traj θ hθ).2.2.2.2.1
    chart := hChart_trapped
    origin := fun θ hθ htrap τinf hτlim => by
      have hC := hChart_traj θ hθ
      have htube_all : ∀ s ≥ 0, ∃ hβ : βmin ≤ (y θ).β s,
          TubeP1_P5 PF ρ χ sc (F θ) (T θ) (y θ) s hβ := fun s hs => by
        have hβs := hβ_ge_min (θ, s) (htrap s hs).1
        refine ⟨hβs, ?_, ?_⟩
        · simpa [shootData, Yfn, hβs] using (htrap s hs).2.1
        · simpa [shootData, φfn, hβs] using (htrap s hs).2.2
      obtain ⟨Kinf, hKinf_pos, _hKlim, hTlim⟩ :=
        hOrig' (F₀ θ) (T₀ θ) (F θ) (T θ) τinf (y θ) (hdatum_F θ hθ) (hdatum_T θ hθ)
          (by rw [hC.2.1]; exact hβ₀_orig) (by rw [hC.2.2.1])
          (by rw [hC.2.2.1]; exact hK₀_hi) hC.2.2.2.2.1
          (fun s hs => hSol_on θ hθ s hs (htrap s hs.le).1)
          htube_all
          (by rw [hC.2.2.1]; exact hChart_trapped θ hθ htrap)
          hτlim
      exact ⟨Kinf, hKinf_pos, hTlim⟩
    terminal := fun θ hθ htrap τinf hτlim => by
      have hC := hChart_traj θ hθ
      have htube_all : ∀ s ≥ 0, ∃ hβ : βmin ≤ (y θ).β s,
          TubeP1_P5 PF ρ χ sc (F θ) (T θ) (y θ) s hβ := fun s hs => by
        have hβs := hβ_ge_min (θ, s) (htrap s hs).1
        refine ⟨hβs, ?_, ?_⟩
        · simpa [shootData, Yfn, hβs] using (htrap s hs).2.1
        · simpa [shootData, φfn, hβs] using (htrap s hs).2.2
      obtain ⟨Kinf, hKinf_pos, hKlim, _⟩ :=
        hOrig' (F₀ θ) (T₀ θ) (F θ) (T θ) τinf (y θ) (hdatum_F θ hθ) (hdatum_T θ hθ)
          (by rw [hC.2.1]; exact hβ₀_orig) (by rw [hC.2.2.1])
          (by rw [hC.2.2.1]; exact hK₀_hi) hC.2.2.2.2.1
          (fun s hs => hSol_on θ hθ s hs (htrap s hs.le).1)
          htube_all
          (by rw [hC.2.2.1]; exact hChart_trapped θ hθ htrap)
          hτlim
      exact (hTerm' (F₀ θ) (T₀ θ) (F θ) (T θ) τinf Kinf (y θ) (hdatum_F θ hθ) (hdatum_T θ hθ)
        (by rw [hC.2.1]; exact hβ₀_term) (by rw [hC.2.2.1])
        (by rw [hC.2.2.1]; exact hK₀_hi) hC.2.2.2.2.1 hKinf_pos hKlim
        (fun s hs => hSol_on θ hθ s hs (htrap s hs.le).1)
        htube_all
        (by rw [hC.2.2.1]; exact hChart_trapped θ hθ htrap)
        hτlim).1 }⟩

/-- **Deliverable D4 (`PaperResults` from the Part VII statements).**
If there exists `ε_* > 0` such that for every admissible `(ν, ρ)` there exist a `ProfileFamily`,
ordered cuts `C : CutsData`, a physical cutoff `χ`, and the Part VII statements hold, then
`ThermoBlowup.PaperResults` (`MainTheorem.lean`) holds. -/
theorem paperResults_of_statements
    (hPhys : rc9_physical_statement)
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          IsPhysCutoff C.R χ ∧
          ProfileMainsecBounds PF C ∧
          fimiv7_phase_statement PF ρ C χ ∧
          uc8_weak_statement PF ρ C χ ∧
          uc8_amp_statement PF ρ C χ ∧
          uc8_outgoing_statement PF ρ C χ ∧
          uc8_ambient_statement PF ρ C χ ∧
          uc8_familylemma_statement PF ρ C χ ∧
          rc9_admissible_statement PF ρ C χ ∧
          rc9_closure_statement PF ρ C χ ∧
          rc9_reg_statement PF ∧
          rc9_chart_statement PF ρ C χ ∧
          rc9_cont_statement PF ρ C χ ∧
          rc9_tubeimplies_statement PF ρ C χ ∧
          rc9_initialstate_statement PF ρ C χ ∧
          evo_origin_statement PF ρ C χ ∧
          evo_terminal_statement PF ρ C χ) :
    PaperResults := by
  obtain ⟨εstar, hε, hMain⟩ := hAll
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  obtain ⟨wPin, βmin, PF, C, χ, hχ, hProf, hPhase, hWeak, hAmp, hOut, hAmb, hFam,
    hAdm, hClos, hReg, hChart, hCont, hTube, hInit, hOrig, hTerm⟩ :=
    hMain ν ρ hν1 hν2 hε' hρ hpL
  exact blowupFramework_of_statements hν1 hν2 hρ hpL PF C χ hχ hProf hPhase hWeak hAmp hOut hAmb
    hFam hAdm hClos hPhys hReg hChart hCont hTube hInit hOrig hTerm

/-- **Deliverable D4 (`TheoremA` from the Part VII statements).**
Combines `paperResults_of_statements` with the already-proved `Brouwer.theoremA_of_paperResults`. -/
theorem theoremA_of_statements
    (hPhys : rc9_physical_statement)
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          IsPhysCutoff C.R χ ∧
          ProfileMainsecBounds PF C ∧
          fimiv7_phase_statement PF ρ C χ ∧
          uc8_weak_statement PF ρ C χ ∧
          uc8_amp_statement PF ρ C χ ∧
          uc8_outgoing_statement PF ρ C χ ∧
          uc8_ambient_statement PF ρ C χ ∧
          uc8_familylemma_statement PF ρ C χ ∧
          rc9_admissible_statement PF ρ C χ ∧
          rc9_closure_statement PF ρ C χ ∧
          rc9_reg_statement PF ∧
          rc9_chart_statement PF ρ C χ ∧
          rc9_cont_statement PF ρ C χ ∧
          rc9_tubeimplies_statement PF ρ C χ ∧
          rc9_initialstate_statement PF ρ C χ ∧
          evo_origin_statement PF ρ C χ ∧
          evo_terminal_statement PF ρ C χ) :
    TheoremA :=
  theoremA_of_paperResults (paperResults_of_statements hPhys hAll)

/-- **Corollary `evo:vanishing` proved directly from `TheoremA`** via
`Corollaries.vanishing_rate_of_theoremA` (`Corollaries.lean`). -/
theorem evo_vanishing_of_theoremA (hA : TheoremA) : evo_vanishing_statement := by
  obtain ⟨εstar, hε, hvan⟩ := vanishing_rate_of_theoremA hA
  refine ⟨εstar, hε, fun ν ρ h1 h2 hρ => ?_⟩
  obtain ⟨hcd, hself, hge, h0, u₀, v₀, hu₀, hv₀, hbd, hu₀nn, hsum, τstar, u, v, hmax, hblow⟩ :=
    hvan ν ρ h1 h2 hρ
  refine ⟨vanishingRate ρ, 1 / 2, by norm_num, hcd, hself,
    fun w hw => by linarith [hge w hw], h0, u₀, v₀, hu₀, hv₀, hbd, hu₀nn, hsum,
    τstar, u, v, hmax, hblow⟩

end ThermoBlowup.Dyn
