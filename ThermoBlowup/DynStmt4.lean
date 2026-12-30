/-
Copyright (c) 2026. All rights reserved.

# Track D (D2, Part VIIB): Formal statements of all 19 `uc8:*` and `ct17:causal` results

This file defines the exact `Prop`-valued statements of all 19 unfinished results in Part VIIB
("Estimates for the perturbation in forward time", paper lines 27236–28998) for the objects
defined in `DynStmt1.lean`–`DynStmt3.lean` and `R10Defs.lean`:

1.  `uc8_pinned_statement` (`uc8:pinned`, line 27236)
2.  `uc8_laplace_statement` (`uc8:laplace`, line 27427)
3.  `uc8_rawobs_statement` (`uc8:rawobs`, line 27473)
4.  `uc8_Sj_statement` (`uc8:Sj`, line 27496)
5.  `uc8_E3frame_statement` (`uc8:E3frame`, line 27553)
6.  `uc8_fast_statement` (`uc8:fast`, line 27619)
7.  `uc8_exactODE_statement` (`uc8:exactODE`, line 27681)
8.  `uc8_kappa_statement` (`uc8:kappa`, line 27717)
9.  `uc8_forcing_statement` (`uc8:forcing`, line 27774)
10. `uc8_outgoing_statement` (`uc8:outgoing`, line 27827)
11. `uc8_centralODE_statement` (`uc8:centralODE`, line 27884)
12. `uc8_weak_statement` (`uc8:weak`, line 28074)
13. `uc8_amp_statement` (`uc8:amp`, line 28158)
14. `uc8_trick_statement` (`uc8:trick`, line 28257)
15. `uc8_fastcol_statement` (`uc8:fastcol`, line 28296)
16. `uc8_initial_statement` (`uc8:initial`, line 28453)
17. `ct17_causal_statement` (`ct17:causal`, line 28687)
18. `uc8_ambient_statement` (`uc8:ambient`, line 28759)
19. `uc8_familylemma_statement` (`uc8:familylemma`, line 28980)
-/
import ThermoBlowup.DynStmt3

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Part VIIB auxiliary definitions (`δ_j`, `ϖ_j`, `S_j^𝒜`, `𝓛̇`, `𝖪_𝒜`, `𝔎`) -/

/-- The frame excess exponent `δ_j = max(0, 1 - (λ_j - μ) / a) + 2 / log P`
(paper line 27184). -/
noncomputable def frameDelta (ν β lam : ℝ) : ℝ :=
  max 0 (1 - (lam - refMu ν β) / refA ν β) + 2 / Real.log (refP ν β)

/-- The frame amplification factor `ϖ_j = (N₀(a) P)^{L δ_j}` (`L = ν⁻¹`, paper line 27185). -/
noncomputable def frameVarpi (ν β lam : ℝ) (N0 : PosPoly) : ℝ :=
  (N0.eval (refA ν β) * refP ν β) ^ (ν⁻¹ * frameDelta ν β lam)

/-- The artificial reduced resolvent `S_j^𝒜 = S_j Q + Π / (λ_j + a)` on `X²`
(`uc8:Sj`, paper line 27499). -/
noncomputable def FiveModeData.artRedInv {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    H2Space a →L[ℂ] H2Space a :=
  S.modeRedInv j * S.projComp +
    (((S.eig j + a : ℝ) : ℂ)⁻¹) • S.projCentral

/-- The full field kernel `K_𝒜(t) g = (𝖪_s(t)(g, 0)).1 + (𝖪_s(t)(g, 0)).2 • F_s`
(using `(W, k) ↦ R = W + k F_s`, paper lines 26015, 27430, 27474). -/
noncomputable def FiveModeData.fieldKernelA {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (t : ℝ) (g : H2Space a) : H2Space a :=
  let out := S.splitKernel t (g, 0)
  out.1 + out.2 • refColAt ν β a

/-- Formal pointwise parameter derivative `𝓛̇ Y = ȧ D Y + μ̇ E_{11} Y + Ḃ Y`
(`fimiv7:rowderivative`, `uc8:hY`, paper lines 26890, 27530). -/
noncomputable def linOpDotU (ν β : ℝ) (yu yv : ℝ → ℝ) (x : ℝ) : ℝ :=
  refDot (refA ν) β * dilOp yu x + refDot (refMu ν) β * yu x -
    (refDot (fun β' => profEvalE ν β' x) β * yu x +
      refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * yv x)

noncomputable def linOpDotV (ν β : ℝ) (yu yv : ℝ → ℝ) (x : ℝ) : ℝ :=
  refDot (refA ν) β * dilOp yv x +
    ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * yu x +
      refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * yv x)

/-- The frame modes `{1, 2}` (paper line 27179). -/
def frameModes : Finset ModeIdx := {.frame1, .frame2}

/-! ### 1. Theorem `uc8:pinned` (paper line 27236) -/

/-- **Theorem `uc8:pinned` (Pinned structure of the frame eigenvectors, paper line 27236).**
Under `(H1)–(H5)` with `K` large and `(Q)`, for `j ∈ {1, 2}`: `c_j ≠ 0`, `(uc8:pin1)`–`(uc8:pin3)`,
`(uc8:hotsharp)` for every fixed `H` (after enlarging `K`), and `(uc8:rj)`. -/
def uc8_pinned_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let S := PF.five β hβ
        let Z := C.K * Real.log P
        ∀ j ∈ frameModes, QualHypQ S j →
          let cj := S.pinCoeff j
          let ϖj := frameVarpi ν β (S.eig j) Np
          cj ≠ 0 ∧
          -- `(uc8:pin1)`
          (∀ x ≥ 0, |etaCoord P x| ≤ Z → max |S.phiU j x| |S.phiV j x| ≤ 3 * P * |cj|) ∧
          y0FnNorm a P C.M (profEvalE ν β) (S.chiU j) (S.chiV j) ≤ N.eval a * ϖj * |cj| ∧
          -- `(uc8:pin2)`
          (N.eval a)⁻¹ * √P * |cj| ≤ x2Norm a (S.phiU j) (S.phiV j) ∧
          x2Norm a (S.phiU j) (S.phiV j) ≤ N.eval a * √P * |cj| ∧
          x2Norm a (dilOp (S.phiU j)) (dilOp (S.phiV j)) ≤ N.eval a * P * |cj| ∧
          -- `(uc8:pin3)`
          prepFnNorm a P C.H C.Jsp C.Kin (S.phiU j) (S.phiV j) ≤ N.eval a * P * |cj| ∧
          prepFnNorm a P C.H C.Jsp C.Kin (dilOp (S.phiU j)) (dilOp (S.phiV j)) ≤
            N.eval a * P ^ 2 * |cj| ∧
          -- `(uc8:hotsharp)` on `η ≥ Z` with `J = 1`
          (∀ x ≥ 0, Z ≤ etaCoord P x →
            |S.phiU j x| + |x * deriv (S.phiU j) x| ≤ P ^ (1 - C.H) * |cj| * (1 + x) ∧
            |deriv (S.phiV j) x| ≤ N.eval a * P * |cj| * (1 + x) ∧
            |S.phiV j x| ≤ N.eval a * ϖj * |cj| * (1 + x)) ∧
          -- `(uc8:rj)`
          let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j)
            (((S.eig j * S.kMode j : ℝ) : ℂ))
          |cj| / 2 ≤ nPhi ∧ nPhi ≤ N.eval a * ϖj * a * |cj| ∧
          nPhi * ‖S.psi j‖ ≤ N.eval a * ϖj * a / √P

/-! ### 2. Lemma `uc8:laplace` (paper line 27427) -/

/-- **Lemma `uc8:laplace` (Analytic semigroup, causal kernel, Laplace transform,
paper line 27427).**
At every large profile `β`, `𝒜` and `B` generate analytic semigroups on `X²` and `X² × ℂ`,
`𝖪(t) = e^{B t} P^-` for `t > 0` and `-∑_{i ∈ {1,2,f}} e^{λ_i t} Φ_i Ψ_i` for `t < 0`,
`e^{B t} P^-` decays exponentially on `t ≥ 0`, and for `Re z ≥ 0`, `z ∉ {λ_1, λ_2, λ_f}`,
`(z - B)⁻¹ = ∫_0^∞ e^{-z t} 𝖪(t) dt + ∑_i Φ_i Ψ_i / (z - λ_i)` (and likewise for `𝒜`). -/
def uc8_laplace_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Stable semigroup exponential decay
      (∀ δ > 0, ∃ C > 0, ∀ t ≥ 0,
        ‖S.augSemigroup t * S.projStable‖ ≤ C * Real.exp (-(a / 32 - δ) * t)) ∧
      -- Laplace formula `(uc8:laplaceformula)` for `B_s`
      (∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig S.augLinOp → ∀ x : AugSpace a,
        S.resB z x =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x)) +
            ∑ j ∈ unstableModes, ((z - (S.eig j : ℂ))⁻¹ * S.PsiAug j x) • S.PhiAug j) ∧
      -- Laplace formula `(uc8:laplaceformula)` for `𝒜_s`
      (∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig D.linOp → z ≠ -(a : ℂ) → ∀ g : H2Space a,
        D.res z (S.projComp g) + (z + (a : ℂ))⁻¹ • S.projCentral g =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) +
            ∑ j ∈ unstableModes,
              ((z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j) g))

/-! ### 3. Lemma `uc8:rawobs` (paper line 27473) -/

/-- **Lemma `uc8:rawobs` (Raw observed kernels, paper line 27473).**
For `𝔎(t) g = (Q_p K_𝒜(t) g, ℓ K_𝒜(t) g) ∈ Y₀ × ℂ`:
`ℓ K_𝒜 g = k + k'/P` and `Q_p K_𝒜 g = W - (k'/P) F_a`, and the `L¹` and pointwise-in-time
bounds hold for prepared `g` (`N(a)/P ‖g‖_𝒢`) and burning `C_r h` (`N(a) ‖h‖_X`, with `N(a)/P ‖h‖_X`
for the pin component). -/
def uc8_rawobs_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (c b : ℝ) (N : PosPoly) (βstar : ℝ), 0 < c ∧ 0 < b ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let Kobs := fun t (g : H2Space a) =>
        R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖
      -- Identities connecting `(Q_p K_𝒜, ℓ K_𝒜)` to `(W, k, k')`
      (∀ t : ℝ, t ≠ 0 → ∀ g : H2Space a,
        let out := S.splitKernel t (g, 0)
        let k' := (P : ℂ) * S.ellCLM out.1
        S.ellCLM (S.fieldKernelA t g) = out.2 + k' / (P : ℂ) ∧
        S.fieldKernelA t g - S.ellCLM (S.fieldKernelA t g) • refColAt ν β a =
          out.1 - (k' / (P : ℂ)) • refColAt ν β a) ∧
      -- Prepared source bounds
      (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        (∫ t : ℝ, Real.exp (c * a * |t|) * Kobs t g) +
          sSup ((fun t => |t| * Real.exp (b * a * |t|) * Kobs t g) '' {t : ℝ | t ≠ 0}) ≤
          N.eval a / P * ng) ∧
      -- Burning source bounds (and sharper pin bound)
      (∀ h : HSpace a,
        let src := R10.burnSource ν D.prof h
        (∫ t : ℝ, Real.exp (c * a * |t|) * Kobs t src) +
          sSup ((fun t => |t| * Real.exp (b * a * |t|) * Kobs t src) '' {t : ℝ | t ≠ 0}) ≤
          N.eval a * ‖h‖ ∧
        (∫ t : ℝ, Real.exp (c * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖) +
          sSup ((fun t => |t| * Real.exp (b * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖) ''
            {t : ℝ | t ≠ 0}) ≤
          N.eval a / P * ‖h‖)

/-! ### 4. Proposition `uc8:Sj` (paper line 27496) -/

/-- **Proposition `uc8:Sj` (Reduced resolvents at the frame roots, paper line 27496).**
For `j ∈ {1, 2}`, `S_j^𝒜 = S_j Q + Π / (λ_j + a)` satisfies `S_j^𝒜 R = S_j R` for `R ∈ ran Q`,
`(uc8:Sjprep)`, `(uc8:Sjburn)`, and `(uc8:SjX)`. -/
def uc8_Sj_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ j ∈ frameModes,
        let SjA := S.artRedInv j
        -- `S_j^𝒜 R = S_j R` for `R ∈ ran Q`
        (∀ R : H2Space a, S.projCentral R = 0 → SjA R = S.modeRedInv j R) ∧
        -- `(uc8:SjX)`
        ‖SjA‖ ≤ N.eval a ∧
        -- `(uc8:Sjprep)`
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (SjA g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (SjA g)‖ ≤
            N.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv) ∧
        -- `(uc8:Sjburn)`
        (∀ h : HSpace a,
          let src := R10.burnSource ν D.prof h
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (SjA src)) ≤
            N.eval a * ‖h‖ ∧
          ‖R10.pinX D.ha wPin P (profW' ν β) (SjA src)‖ ≤ N.eval a / P * ‖h‖)

/-! ### 5. Proposition `uc8:E3frame` (paper line 27553) -/

/-- **Proposition `uc8:E3frame` (Row-derivative estimate for the frame rows, paper line 27553).**
Assume `(H1)–(H7)` and `(Q)`/`(Q')`. For `j ∈ {1, 2}` and smooth `R ∈ ran Q` with `R, R'`
polynomially bounded,
`‖Φ_j‖_𝒴 |ψ_j(𝓛̇ S_j R)| ≤ N(a) ϖ_j [‖(1 + x) R‖_{X²} + ‖R‖_𝒢 / √P]` (`uc8:E3bound`). -/
def uc8_E3frame_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        QualHypQ' D →
        ∀ j ∈ frameModes, QualHypQ S j →
          ∀ (Ru Rv : ℝ → ℝ),
            ContDiff ℝ ∞ Ru → ContDiff ℝ ∞ Rv →
            (∃ CR : ℝ, ∃ kR : ℕ, ∀ x ≥ 0,
              |Ru x| + |Rv x| + |deriv Ru x| + |deriv Rv x| ≤ CR * (1 + x) ^ kR) →
            let RX : H2Space a :=
              (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
            S.projCentral RX = 0 →
            let Y := S.modeRedInv j RX
            let Yu := fun x => (ouRep D.ha Y.1 |x|).re
            let Yv := fun x => (ouRep D.ha Y.2 |x|).re
            let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j)
              (((S.eig j * S.kMode j : ℝ) : ℂ))
            nPhi * |S.psiFn j (linOpDotU ν β Yu Yv) (linOpDotV ν β Yu Yv)| ≤
              N.eval a * frameVarpi ν β (S.eig j) Np *
                (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
                  prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P)

/-! ### 6. Lemma `uc8:fast` (paper line 27619) -/

/-- **Lemma `uc8:fast` (The fast eigenpair in the `X`-gauge, paper line 27619).**
Under `(H1)–(H6)` (and `(Q')`): `‖ψ_f‖ ≤ C`, `‖S_f‖ ≤ C P^{-2}`, `‖Φ_f‖_𝒴 ≤ N(a) P`,
`|γ_f| ≤ N(a)`, and for smooth `R` with polynomially bounded `R, R'`,
`|ψ_f(𝓛̇ S_f R)| ≤ N(a) ‖(1 + x) R‖_{X²}` (`uc8:E3fast`). -/
def uc8_fast_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        QualHypQ' D →
        ‖S.psi .fast‖ ≤ C0 ∧
        ‖S.modeRedInv .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        (∃ γf : ℝ, |γf| ≤ N.eval a) ∧
        ∀ (Ru Rv : ℝ → ℝ),
          ContDiff ℝ ∞ Ru → ContDiff ℝ ∞ Rv →
          (∃ CR : ℝ, ∃ kR : ℕ, ∀ x ≥ 0,
            |Ru x| + |Rv x| + |deriv Ru x| + |deriv Rv x| ≤ CR * (1 + x) ^ kR) →
          let RX : H2Space a :=
            (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
          let Y := S.modeRedInv .fast RX
          let Yu := fun x => (ouRep D.ha Y.1 |x|).re
          let Yv := fun x => (ouRep D.ha Y.2 |x|).re
          |S.psiFn .fast (linOpDotU ν β Yu Yv) (linOpDotV ν β Yu Yv)| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x)

/-! ### 7. Lemma `uc8:exactODE` (paper line 27681) -/

/-- **Lemma `uc8:exactODE` (Exact equations for the gauge-free unstable coordinates,
paper line 27681).**
Along a classical chart solution, `𝔞_j = c_j ψ_j(R)` (`j ∈ {1, 2}`) and `𝔷_f = ψ_f(R)` obey
`(uc8:aODE)` and `(uc8:zODE)`, and `P^+(W, k)` obeys `(uc8:Pplus)` with
`‖Π_j R‖_{X²} ≤ N(a) √P |𝔞_j|` and `‖Π_f R‖_{X²} = |𝔷_f|`. -/
def uc8_exactODE_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  ∀ (Np : PosPoly),
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      s₀ < S → IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s ∧ 0 < y.τ s ∧ y.τ s < τmax) →
      ExactGaugeH3 PF ρ χ F T y s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let as := ys.a ν
        let Ps := ys.P ν
        let es := ys.speedE ν ρ
        let εs := ys.eps ν ρ
        let Ss := PF.five (y.β s) hβ
        let Ru := ys.remRu PF ρ χ F T hβ
        let Rv := ys.remRv PF ρ χ F T hβ
        let Wu := ys.filtWu PF ρ χ F T hβ
        let Wv := ys.filtWv PF ρ χ F T hβ
        let RX : H2Space as :=
          (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))
        let WX : H2Space as :=
          (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
        -- `(uc8:aODE)` for `j ∈ {1, 2}`
        (∀ j ∈ frameModes,
          ∃ (κj fj : ℝ),
            HasDerivAt (fun t =>
                if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
              ((Ss.eig j + εs + es * κj) * ys.frameA PF ρ χ F T hβ j + fj) s) ∧
        -- `(uc8:zODE)` for `𝔷_f`
        (∃ (γf ff : ℝ),
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
            ((Ss.eig .fast + εs - es * γf) * ys.fastZf PF ρ χ F T hβ + ff) s) ∧
        -- `(uc8:Pplus)` and `X²` norms of `Π_j R`, `Π_f R`
        Ss.projUnstable (WX, (y.k s : ℂ)) =
          ∑ j ∈ frameModes,
            (((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j +
          ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast ∧
        (∀ j ∈ frameModes,
          Ss.augYNormWithDeriv C.M
              ((((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j)
              (((Ss.eig j * ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) ≤
            N.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np * as *
              |ys.frameA PF ρ χ F T hβ j| ∧
          ‖rieszP (PF.coupled (y.β s) hβ).res (Ss.eig j : ℂ) (Ss.rad j) RX‖ ≤
            N.eval as * √Ps * |ys.frameA PF ρ χ F T hβ j|) ∧
        Ss.augYNormWithDeriv C.M
            (((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast)
            (((Ss.eig .fast * ys.fastZf PF ρ χ F T hβ * Ss.kMode .fast : ℝ) : ℂ)) ≤
          N.eval as * Ps * |ys.fastZf PF ρ χ F T hβ| ∧
        ‖rieszP (PF.coupled (y.β s) hβ).res (Ss.eig .fast : ℂ) (Ss.rad .fast) RX‖ =
          |ys.fastZf PF ρ χ F T hβ|

/-! ### 8. Lemma `uc8:kappa` (paper line 27717) -/

/-- **Lemma `uc8:kappa` (The connection coefficients, paper line 27717).**
Under `(H1)–(H7)` and `(Q)`, for `j ∈ {1, 2}`,
`|ϰ_j| = |[ℓ̇(φ_j) + ℓ(S_j 𝓛̇ φ_j)] / c_j| ≤ N(a) P`. -/
def uc8_kappa_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        ∀ j ∈ frameModes, QualHypQ S j →
          let dEllPhi := refDot (fun β' => pinFnAt wPin ν β' (S.phiU j) (S.phiV j)) β
          let LdotPhi : H2Space a :=
            (R10.toLpOU a (fun x => (linOpDotU ν β (S.phiU j) (S.phiV j) x : ℂ)),
             R10.toLpOU a (fun x => (linOpDotV ν β (S.phiU j) (S.phiV j) x : ℂ)))
          let ellSLdot := (R10.pinX D.ha wPin P (profW' ν β) (S.modeRedInv j LdotPhi)).re
          |(dEllPhi + ellSLdot) / S.pinCoeff j| ≤ N.eval a * P

/-! ### 9. Proposition `uc8:forcing` (paper line 27774) -/

/-- **Proposition `uc8:forcing` (Forcing of the unstable coordinates, paper line 27774).**
Under `(H1)–(H3)` and `SharpTube` (`uc8:tube`), the forcing terms `𝔣_j` (`j ∈ {1, 2}`) and `𝔣_f`
of `uc8:exactODE` obey `|𝔣_j| ≤ ϑ_u ℭ a Δ_♭` and `|𝔣_f| ≤ ϑ_f ℭ P Δ` with `ϑ_u, ϑ_f → 0`. -/
def uc8_forcing_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Np : PosPoly) (Cstar S0 Ccap : ℝ) (sp : SharpTubeParams),
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ExactGaugeH3 PF ρ χ F T y s₀ s₁ →
        SharpTube PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let e := ys.speedE ν ρ
          let μ := ys.mu ν
          let ε := ys.eps ν ρ
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let calS := ambientS P Δ
          let Δb := deltaFlat ρ P Δ
          let Ss := PF.five (y.β s) hβ
          let θf := N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))
          (∀ j ∈ frameModes,
            let θu := N.eval a * frameVarpi ν (y.β s) (Ss.eig j) Np * P ^ (omega0 ρ) *
              (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)
            ∃ fj : ℝ, |fj| ≤ θu * sp.frakC a * a * Δb) ∧
          (∃ ff : ℝ, |ff| ≤ θf * sp.frakC a * P * Δ)

/-! ### 10. Theorem `uc8:outgoing` (paper line 27827) -/

/-- **Theorem `uc8:outgoing` (The unstable coordinates are outgoing, paper line 27827).**
Fix `ε₁, ε₂ > 0`, `M₀`, and `SharpTubeParams` `sp` (with `ε_f = sp.Pf.recip`). There is `β_*`
(independent of the terminal time `s₁` and of the trajectory!) such that on any chart trajectory
extending past `s ≥ s₀` with `β(s₀) ≥ β_*` on which `(H1)–(H3)` and `SharpTube` hold on `[s₀, s]`:
* `|𝔞_j(s)| = ε_j Δ_{♭,s}` implies `(d/ds)_+ (𝔞_j² / Δ_♭²) ≥ λ_j (𝔞_j² / Δ_♭²) > 0` (`j = 1, 2`),
* `|𝔷_f(s)| = ε_f(a(s)) Δ_s / P_s` implies `(d/ds)_+ (P² 𝔷_f² / Δ²) ≥ λ_f (P² 𝔷_f² / Δ²) > 0`.

Note: we state the right derivative `HasDerivWithinAt ... (Ici s) s` so it applies equally at
`s = s₀` and `s > s₀`, matching `ShootingData.outgoing` (`Shooting.lean`). -/
def uc8_outgoing_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (sp : SharpTubeParams),
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (τmax : EReal) (y : ChartTraj) (s₀ s smax : ℝ),
        s₀ ≤ s → s < smax → βstar ≤ y.β s₀ →
        (∀ t ∈ Ico s₀ smax, βmin ≤ y.β t) →
        ChartTraj.IsChartTrajOn PF ρ χ βmin (y.K s₀) τmax F T s₀ (Ico s₀ smax) y →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s →
        ExactGaugeH3 PF ρ χ F T y s₀ s →
        SharpTube PF ρ C χ M₀ sp F T y s₀ s →
        ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let Δb := deltaFlat ρ P Δ
          let Ss := PF.five (y.β s) hβ
          (|ys.frameA PF ρ χ F T hβ .frame1| = sp.eps1 * Δb →
            ∃ d : ℝ, d ≥ Ss.eig .frame1 * (ys.frameA PF ρ χ F T hβ .frame1 / Δb) ^ 2 ∧ 0 < d ∧
              HasDerivWithinAt
                (fun t => if ht : βmin ≤ y.β t then
                  ((y.state t).frameA PF ρ χ F T ht .frame1 /
                    deltaFlat ρ ((y.state t).P ν) (deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) ^ 2
                  else 0) d (Ici s) s) ∧
          (|ys.frameA PF ρ χ F T hβ .frame2| = sp.eps2 * Δb →
            ∃ d : ℝ, d ≥ Ss.eig .frame2 * (ys.frameA PF ρ χ F T hβ .frame2 / Δb) ^ 2 ∧ 0 < d ∧
              HasDerivWithinAt
                (fun t => if ht : βmin ≤ y.β t then
                  ((y.state t).frameA PF ρ χ F T ht .frame2 /
                    deltaFlat ρ ((y.state t).P ν) (deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) ^ 2
                  else 0) d (Ici s) s) ∧
          (|ys.fastZf PF ρ χ F T hβ| = sp.Pf.recip a * Δ / P →
            ∃ d : ℝ, d ≥ Ss.eig .fast * (P * ys.fastZf PF ρ χ F T hβ / Δ) ^ 2 ∧ 0 < d ∧
              HasDerivWithinAt
                (fun t => if ht : βmin ≤ y.β t then
                  ((y.state t).P ν * (y.state t).fastZf PF ρ χ F T ht /
                    deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) ^ 2
                  else 0) d (Ici s) s)

/-! ### 11. Lemma `uc8:centralODE` (paper line 27884) -/

/-- **Lemma `uc8:centralODE` (Exact central equations, paper line 27884).**
Along a classical solution of `uc8:Ueq`, for `i ∈ {s, amp}`,
`q_i' = (λ_i + ε) q_i + 𝔉_i` (`uc8:qODE`), with `𝔉_i = ψ_i(𝒢_U) + e [∑_{i'} q_{i'} ψ̇_i(φ_{i'}) + ψ̇_i(R)]`,
`|γ_amp| = |ψ̇_amp(φ_amp)| ≤ N(a) μ P`, `|ψ̇_amp(φ_s)| + |ψ̇_s(φ_s)| + |ψ̇_s(φ_amp)| ≤ N(a)`,
and `|ψ̇_i(R)| ≤ N(a) ‖R‖_{X²}`. -/
def uc8_centralODE_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      s₀ < S → IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s ∧ 0 < y.τ s ∧ y.τ s < τmax) →
      ExactGaugeH3 PF ρ χ F T y s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let as := ys.a ν
        let Ps := ys.P ν
        let μs := ys.mu ν
        let es := ys.speedE ν ρ
        let εs := ys.eps ν ρ
        let Ss := PF.five (y.β s) hβ
        let nR := x2Norm as (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)
        ∃ (dpsiPhi : ModeIdx → ModeIdx → ℝ) (dpsiR : ModeIdx → ℝ),
          -- Row-derivative bounds
          |dpsiPhi .amp .amp| ≤ N.eval as * μs * Ps ∧
          |dpsiPhi .amp .weak| + |dpsiPhi .weak .weak| + |dpsiPhi .weak .amp| ≤ N.eval as ∧
          (∀ i ∈ centralModes, |dpsiR i| ≤ N.eval as * nR) ∧
          -- Exact ODE `(uc8:qODE)`
          ∀ i ∈ centralModes,
            let qi := fun t =>
              if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0
            let Fi := Ss.psiFn i (y.sourceGU_u ν ρ χ F T s) (y.sourceGU_v ν ρ χ F T s) +
              es * (ys.modeQ PF ρ χ F T hβ .weak * dpsiPhi i .weak +
                ys.modeQ PF ρ χ F T hβ .amp * dpsiPhi i .amp + dpsiR i)
            HasDerivAt qi ((Ss.eig i + εs) * qi s + Fi) s

/-! ### 12. Proposition `uc8:weak` (paper line 28074) -/

/-- **Proposition `uc8:weak` (Weak coefficient is slaved, paper line 28074).**
**Crucial quantifier order (Section `rc9:mainsec` step `(ii)`):**
There exists a polynomial `N_s : PosPoly` **independent of `M₀` and of all tube constants**
such that for every choice of `M₀, Ng, Nδ, Nn, sp`, there exists `ϑ_c(β) → 0` and `β_*`
(independent of `s₁` and the trajectory) such that under `(H1)–(H3)` and `SharpTube` on `[s₀, s₁]`:
(1) `(uc8:Fs)` and `(uc8:qsbound)` hold;
(2) if `∀ a ≥ 1, 8 N_s(a) ≤ a² M₀(a) ϑ_s(a)` (`ϑ_s = sp.Ps.recip`), then
`|q_s(s₀)| ≤ (3/4) ϑ_s(a(s₀)) P_{s₀} Δ_{s₀}` implies
`|q_s(s)| ≤ (3/4) ϑ_s(a(s)) P_s Δ_s` for all `s ∈ [s₀, s₁]`. -/
def uc8_weak_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ Ns : PosPoly,
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (sp : SharpTubeParams),
      ∃ (ϑc : ℝ → ℝ) (βstar : ℝ),
        Tendsto (fun β => ϑc β * sp.frakC (refA ν β)) atTop (𝓝 0) ∧ βmin ≤ βstar ∧
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ)
          (hs01 : s₀ ≤ s₁), βstar ≤ y.β s₀ →
          ∀ (hβall : ∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s),
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          ExactGaugeH3 PF ρ χ F T y s₀ s₁ →
          SharpTube PF ρ C χ M₀ sp F T y s₀ s₁ →
          -- First assertion: `(uc8:Fs)` and `(uc8:qsbound)`
          (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let hβ₀ : βmin ≤ y.β s₀ := hβall s₀ ⟨le_rfl, hs01⟩
            let a₀ := (y.state s₀).a ν
            let P₀ := (y.state s₀).P ν
            let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
            let ϑs0 := sSup ((fun t =>
                4 * Ns.eval ((y.state t).a ν) / ((y.state t).a ν ^ 2 * M₀.eval ((y.state t).a ν)) +
                4 * ϑc (y.β t) * sp.frakC ((y.state t).a ν) / (y.state t).a ν ^ 4) '' Icc s₀ s₁)
            (∃ Fs : ℝ, |Fs| ≤ (Ns.eval a * a ^ 2 / M₀.eval a + ϑc (y.β s) * sp.frakC a) * Δ) ∧
            |ys.modeQ PF ρ χ F T hβ .weak| / (P * Δ) ≤
              max (|(y.state s₀).modeQ PF ρ χ F T hβ₀ .weak| / (P₀ * Δ₀)) ϑs0) ∧
          -- Second assertion (used in Step 1 of `rc9:main`)
          ((∀ a ≥ 1, 8 * Ns.eval a ≤ a ^ 2 * M₀.eval a * sp.Ps.recip a) →
            ∀ hβ₀ : βmin ≤ y.β s₀,
            |(y.state s₀).modeQ PF ρ χ F T hβ₀ .weak| ≤
              (3 / 4) * sp.Ps.recip ((y.state s₀).a ν) * (y.state s₀).P ν *
                deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) →
            ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              |(y.state s).modeQ PF ρ χ F T hβ .weak| ≤
                (3 / 4) * sp.Ps.recip ((y.state s).a ν) * (y.state s).P ν *
                  deltaScale M₀ ρ ((y.state s).a ν) (y.β s))

/-! ### 13. Proposition `uc8:amp` (paper line 28158) -/

/-- **Proposition `uc8:amp` (Amplitude coefficient is outgoing, paper line 28158).**
**Crucial quantifier order (Section `rc9:mainsec` step `(i)`):**
There exists a polynomial `N_a : PosPoly` **independent of `M₀` and of all tube constants**
such that for every `M₀, Ng, Nδ, Nn, sp`, there exist `ϑ_a(β) → 0` and `β_*` (independent of
`s₁` and the trajectory) such that:
(1) `(uc8:Famp)` holds on `[s₀, s₁]`;
(2) if `∀ a ≥ 1, N_a(a) ϑ_s(a) ≤ (1/8)(p - 1) ε_amp(a)`, then at any `s` where `(H1)–(H3)` and
`SharpTube` hold on `[s₀, s]` (inside a chart trajectory extending past `s`),
`|q_amp(s)| = ε_amp(a(s)) P_s Δ_s` implies
`(d/ds)_+ (q_amp² / (P² Δ²)) ≥ ((p - 1)/2) e (q_amp² / (P² Δ²)) > 0`. -/
def uc8_amp_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ Na : PosPoly,
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (sp : SharpTubeParams),
      ∃ (ϑa : ℝ → ℝ) (βstar : ℝ),
        Tendsto (fun β => ϑa β * sp.frakC (refA ν β)) atTop (𝓝 0) ∧ βmin ≤ βstar ∧
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : EReal) (y : ChartTraj) (s₀ s smax : ℝ),
          s₀ ≤ s → s < smax → βstar ≤ y.β s₀ →
          (∀ t ∈ Ico s₀ smax, βmin ≤ y.β t) →
          ChartTraj.IsChartTrajOn PF ρ χ βmin (y.K s₀) τmax F T s₀ (Ico s₀ smax) y →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s →
          ExactGaugeH3 PF ρ χ F T y s₀ s →
          SharpTube PF ρ C χ M₀ sp F T y s₀ s →
          ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let e := ys.speedE ν ρ
            let Δ := deltaScale M₀ ρ a (y.β s)
            -- `(uc8:Famp)`
            (∃ FampGamma : ℝ,
              |FampGamma| ≤ e * P * Δ * (Na.eval a * sp.Ps.recip a + ϑa (y.β s) * sp.frakC a)) ∧
            -- Outgoing derivative at `|q_amp(s)| = ε_amp P_s Δ_s`
            ((∀ a' ≥ 1, Na.eval a' * sp.Ps.recip a' ≤ (pExp ρ - 1) / 8 * sp.Pamp.recip a') →
              |ys.modeQ PF ρ χ F T hβ .amp| = sp.Pamp.recip a * P * Δ →
              ∃ d : ℝ,
                d ≥ (pExp ρ - 1) / 2 * e * (ys.modeQ PF ρ χ F T hβ .amp / (P * Δ)) ^ 2 ∧
                0 < d ∧
                HasDerivWithinAt
                  (fun t => if ht : βmin ≤ y.β t then
                    ((y.state t).modeQ PF ρ χ F T ht .amp /
                      ((y.state t).P ν * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) ^ 2
                    else 0) d (Ici s) s)

/-! ### 14. Lemma `uc8:trick` (paper line 28257) -/

/-- **Lemma `uc8:trick` (Resolvent form of the stable semigroup on a smooth vector,
paper line 28257).**
For `r = (w, κ) ∈ D(B_s)`, `ρ = w + κ F_s`, `λ_* > 0`, and `t ≥ 0`:
`(uc8:trickformula)` holds with `j = λ_* κ - P_s ℓ_s w`; and for an unstable eigenvector
`r = Φ_j^{(s₀)}` of `B_{s₀}` with `λ_* = λ_j(s₀)`, `(λ_* - B_s) r = -(B_s - B_{s₀}) r` has the
explicit form `(uc8:trickcolumn)`. -/
def uc8_trick_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (r : SemigroupReal.augDom D.ha) (lamStar t : ℝ),
        0 < lamStar → 0 ≤ t →
        let w : H2Space a := (r : AugSpace a).1
        let κ : ℂ := (r : AugSpace a).2
        let ρX : H2Space a := w + κ • refColAt ν β a
        let hρDom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
          Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ S.hFa_dom)
        let j : ℂ := (lamStar : ℂ) * κ - (P : ℂ) * S.ellCLM w
        let src : AugSpace a :=
          ((lamStar : ℂ) • ρX - S.artOp ⟨ρX, hρDom⟩ - j • refColAt ν β a, j)
        S.augSemigroup t (S.projStable (r : AugSpace a)) =
          ∫ σ in Ioi (0 : ℝ),
            Real.exp (-(lamStar * σ)) • S.augSemigroup (t + σ) (S.projStable src)

/-! ### 15. Lemma `uc8:fastcol` (paper line 28296) -/

/-- **Lemma `uc8:fastcol` (Crude structure of the fast eigenvector, paper line 28296).**
Under `(H1)–(H4)` and `(Q)` for `φ_f` (`‖φ_f‖_{X²} = 1`): `(uc8:fastcolbounds)` holds for every
fixed `H` and cut `K_f = K_f(H)`, and `‖D φ_f‖_𝒢 ≤ N(a) P²`, `‖φ_f‖_{Y₀} ≤ N(a) P`,
`|c_f| ≤ N(a)`, `|k_f| ≤ N(a) / P`. -/
def uc8_fastcol_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ) (Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ (Kf : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Kf ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
        let a := refA ν β
        let P := refP ν β
        let S := PF.five β hβ
        QualHypQ S .fast →
        -- `(uc8:fastcolbounds)`
        (∀ x ≥ 0, |S.phiU .fast x| + |S.phiV .fast x| ≤ N.eval a * P * (1 + x) ∧
          |deriv (S.phiU .fast) x| + |deriv (S.phiV .fast) x| ≤ N.eval a * P ^ 3 * (1 + x)) ∧
        (∀ x ∈ Icc 0 3, |deriv (S.phiU .fast) x| + |deriv (S.phiV .fast) x| ≤ N.eval a * P ^ 2) ∧
        (∀ x ≥ cutPoint Kf P, |S.phiU .fast x| + |deriv (S.phiU .fast) x| ≤
          P ^ (-Htarget) * (1 + x)) ∧
        -- Consequences
        prepFnNorm a P C.H C.Jsp C.Kin (dilOp (S.phiU .fast)) (dilOp (S.phiV .fast)) ≤
          N.eval a * P ^ 2 ∧
        y0FnNorm a P C.M (profEvalE ν β) (S.phiU .fast) (S.phiV .fast) ≤ N.eval a * P ∧
        |S.pinCoeff .fast| ≤ N.eval a ∧
        |S.kMode .fast| ≤ N.eval a / P

/-! ### 16. Lemma `uc8:initial` (paper line 28453) -/

/-- **Lemma `uc8:initial` (Initial layer, paper line 28453).**
Under `(H1)` and chart speed bounds on `[s₀, s₁]` and `(H1)–(H7)`, `(Q)`, there is `c > 0`
such that `(uc8:initframe)`, `(uc8:initfast)`, `(uc8:initfilter)`, and the negligible-field bound
hold for every `s ∈ [s₀, s₁]` (`t = s - s₀`). -/
def uc8_initial_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (M₀ Ng Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ (c : ℝ) (N : PosPoly) (βstar : ℝ), 0 < c ∧ βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ProfileHypH1_H9 ν (y.β s) C Np ch Cf cf ηh) →
        ∀ hβ₀ : βmin ≤ y.β s₀,
          let a₀ := (y.state s₀).a ν
          let P₀ := (y.state s₀).P ν
          let e₀ := (y.state s₀).speedE ν ρ
          let S₀ := PF.five (y.β s₀) hβ₀
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
            let t := s - s₀
            let as := (y.state s).a ν
            let Ps := (y.state s).P ν
            let Ss := PF.five (y.β s) hβs
            -- Embed `s₀`-profile vectors into `AugSpace as`
            let embAug := fun (u v : ℝ → ℝ) (k : ℝ) =>
              ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
            -- `(uc8:initframe)`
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
            -- `(uc8:initfast)`
            (let Φf := embAug
                (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν (y.β s₀) x)
                (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν (y.β s₀) x)
                (S₀.kMode .fast)
             let out := Ss.augSemigroup t (Ss.projStable Φf)
             Ss.augYNorm C.M out ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
             ‖out.1‖ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))) ∧
            -- `(uc8:initfilter)`
            (let pair0 := embAug (fun x => -(refFaU ν (y.β s₀) x))
                (fun x => -(refFaV ν (y.β s₀) x)) 1
             let out := Ss.augSemigroup t (Ss.projStable pair0)
             Ss.augYNorm C.M out ≤
               N.eval a₀ * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
             ‖out.1‖ ≤
               N.eval a₀ * √P₀ *
                 (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t)))) ∧
            -- Negligible field
            (∀ (ρu ρv : ℝ → ℝ), IsNegligible PF C (y.β s₀) ρu ρv →
              let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
              Ss.augYNorm C.M out + ‖out.1‖ ≤
                N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)))

/-! ### 17. Proposition `ct17:causal` (paper line 28687) -/

/-- **Proposition `ct17:causal` (Row-by-row causal form of the source table, paper line 28687).**
Every row of Table `fimiv7:tab-sources` satisfies its stated bound for the causal integral
`∫_{s₀}^s e^{(s-t) B_s} P_s^- [·] dt`, including the exact A8 identity `(ct17:A8)` for
`e^{τ B_s} P_s^- (Q_s F_s, 0)` and the causal version of Theorem `fimiv7:interior`. -/
def ct17_causal_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  -- Exact identity `(ct17:A8)` for Row A8 (`τ > 0`)
  (∃ (β0 : ℝ), βmin ≤ β0 ∧
    ∀ β (hβ : βmin ≤ β), β0 ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let jF : ℂ := -((P : ℂ) * S.ellCLM (S.projComp Fa))
      ∀ τ > 0,
        S.augSemigroup τ (S.projStable (S.projComp Fa, 0)) =
          (jF / ((2 * a + P : ℝ) : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (-Fa, 1) -
          ((2 * μ : ℝ) : ℂ) •
            ∫ σ in Ioi (0 : ℝ),
              Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, 0))) ∧
  -- Causal form of the full interior bound of `fimiv7:interior`
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ)
        (HJ_u HJ_v : ℝ → ℝ → ℝ → ℝ),
        s₀ ≤ S → βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU ν ρ χ F s) (y.cutResV ν ρ χ T s) ≤ ((y.state s).P ν) ^ (-H')) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let intOut : AugSpace as :=
            ∫ t in Icc s₀ s,
              if ht : βmin ≤ y.β t then
                Ss.causalKernel (s - t) (frozenForcingF PF ρ χ F T y s₀ s t ht (HJ_u s t) (HJ_v s t))
              else 0
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDeriv : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK'
          Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs ∧
          Js * ‖intOut.1‖ ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Ps * Δs

/-! ### 18. Theorem `uc8:ambient` (paper line 28759) -/

/-- **Theorem `uc8:ambient` (Forward closure of `(T2)`, `(T4)`, `(T6)`, paper line 28759).**
**Crucial quantifier order (Section `rc9:mainsec` steps `(iii)`, `(v)`):**
There exist polynomials `N_f, N_X : PosPoly` **independent of all tube constants and of `M₀`**
such that for every `M₀, Ng, Nδ, Nn, Ninit, sp`, there exist `ϑ_o(β) → 0`, `η > 0`, `N_tube : PosPoly`,
and `β_*` (independent of `s₁` and the trajectory) such that under `(H1)–(H3)`, `SharpTube`, and
`InitFormI0`, for every `s ∈ [s₀, s₁]`:
* `(uc8:closeY)`: `‖W(s)‖_{Y₀} + |k(s)| + |k'(s)| ≤ [N_f(a) ε_f(a) + ϑ_o(β(s)) ℭ(a)] Δ_s`,
* `(uc8:closeX)`: `‖W(s)‖_{X²} + ‖R(s)‖_{X²} ≤ [N_X(a) ℭ₀(a) + ϑ_o(β(s)) ℭ(a)] 𝒮_s`,
* `(check:strictfield)`: `‖W(s)‖_{X²} + ‖R(s)‖_{X²} ≤ N_tube(a) P_s^{-η} 𝒮_s`. -/
def uc8_ambient_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (Nf NX : PosPoly),
    ∀ (M₀ Ng Nδ Nn Ninit : PosPoly) (Cstar S0 Ccap : ℝ) (sp : SharpTubeParams),
      ∃ (ϑo : ℝ → ℝ) (η : ℝ) (Ntube : PosPoly) (βstar : ℝ),
        Tendsto (fun β => ϑo β * sp.frakC (refA ν β)) atTop (𝓝 0) ∧ 0 < η ∧ βmin ≤ βstar ∧
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) (α₁ α₂ αf : ℝ),
          s₀ ≤ s₁ → βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          ExactGaugeH3 PF ρ χ F T y s₀ s₁ →
          SharpTube PF ρ C χ M₀ sp F T y s₀ s₁ →
          (∀ hβ₀ : βmin ≤ y.β s₀, InitFormI0 PF ρ C χ Ninit F T (y.state s₀) hβ₀ α₁ α₂ αf) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let calS := ambientS P Δ
            let Wu := ys.filtWu PF ρ χ F T hβ
            let Wv := ys.filtWv PF ρ χ F T hβ
            let Ru := ys.remRu PF ρ χ F T hβ
            let Rv := ys.remRv PF ρ χ F T hβ
            -- `(uc8:closeY)`
            y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv + |y.k s| + |deriv y.k s| ≤
              (Nf.eval a * sp.Pf.recip a + ϑo (y.β s) * sp.frakC a) * Δ ∧
            -- `(uc8:closeX)`
            x2Norm a Wu Wv + x2Norm a Ru Rv ≤
              (NX.eval a * sp.frakC0 a + ϑo (y.β s) * sp.frakC a) * calS ∧
            -- `(check:strictfield)`
            x2Norm a Wu Wv + x2Norm a Ru Rv ≤ Ntube.eval a * P ^ (-η) * calS

/-! ### 19. Lemma `uc8:familylemma` (paper line 28980) -/

/-- **Lemma `uc8:familylemma` (The family in augmented coordinates, paper line 28980).**
Under `(K1)–(K2)` and `InAlphaRange` (`rc9:ranges`): `|b₀(α)| ≤ N(a) Δ`, `ℓ V₀ = 0` (so `(H3)`
holds at `s₀` with `b = b₀(α)`), `U₀ = ∑_i α_i φ_i + u₀` with `u₀` and `Q u₀` negligible of
order `H₀`, the augmented datum has form `(I0)` with `ρ₀ = Q u₀`, and `(uc8:initcoords)` holds
with smooth remainders `|ς| + |∂_α ς| ≤ P^{-H₀}` (so solving `Y(s₀) = θ` defines a Lipschitz
map `θ ↦ α(θ)` on `𝒬 = [-1, 1]^4`, equation `uc8:theta`). -/
def uc8_familylemma_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Pf Pamp : PosPoly),
    1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (Nb Ninit : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let Δ₀ := deltaScale M₀ ρ a₀ β₀
        let S₀ := PF.five β₀ hβ₀
        (∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α →
          let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
          let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
          let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
          let Fconst := fun (_ : ℝ) X => F₀ X
          let Tconst := fun (_ : ℝ) X => T₀ X
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
          let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
          let V0u := y₀m.cutVu ν ρ χ Fconst
          let V0v := y₀m.cutVv ν ρ χ Tconst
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
          |familyB0 PF β₀ hβ₀ α| ≤ Nb.eval a₀ * Δ₀ ∧
          pinFnAt wPin ν β₀ V0u V0v = 0 ∧
          y₀m.gaugeG PF ρ χ Fconst Tconst hβ₀ = 0 ∧
          IsNegligible PF C β₀ u0u u0v ∧
          IsNegligible PF C β₀ Qu0u Qu0v ∧
          InitFormI0 PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (α 0) (α 1) (α 2) ∧
          -- `(uc8:initcoords)`
          |y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame1 - α 0| ≤ P₀ ^ (-C.H0) ∧
          |y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame2 - α 1| ≤ P₀ ^ (-C.H0) ∧
          |y₀m.fastZf PF ρ χ Fconst Tconst hβ₀ - α 2| ≤ P₀ ^ (-C.H0) ∧
          |y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp - α 3| ≤ P₀ ^ (-C.H0) ∧
          |y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak| ≤ P₀ ^ (-C.H0)) ∧
        -- Lipschitz inversion `θ ↦ α(θ)` on `𝒬 = [-1, 1]^4` (`uc8:theta`, paper lines 29040–29047)
        ∃ αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ),
          ContinuousOn αOf (cube 4) ∧
          (∀ θ ∈ cube 4, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ (αOf θ)) ∧
          (∀ θ ∈ cube 4,
            let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)
            let k₀ := pinFnAt wPin ν β₀
              (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
            let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ (αOf θ), k₀, 0⟩
            let Δb₀ := deltaFlat ρ P₀ Δ₀
            y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame1 / Δb₀ = θ 0 ∧
            y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame2 / Δb₀ = θ 1 ∧
            Pf.eval a₀ * (P₀ * y₀m.fastZf PF ρ χ Fconst Tconst hβ₀ / Δ₀) = θ 2 ∧
            Pamp.eval a₀ * (y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp / (P₀ * Δ₀)) = θ 3)

end ThermoBlowup.Dyn
