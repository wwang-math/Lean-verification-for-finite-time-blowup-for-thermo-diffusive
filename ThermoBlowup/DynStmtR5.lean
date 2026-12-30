/-
Copyright (c) 2026. All rights reserved.

# Track ES (Part b4): Audited & Repaired Statements for Part VIIB (`uc8:*` and `ct17:causal`, #41–#59)

This file defines the repaired `Prop`-valued statements `<label>_statement'` for all 19 unfinished
results in Part VIIB ("Estimates for the perturbation in forward time", paper lines 27236–29049),
in namespace `ThermoBlowup.Dyn`, enforcing Rule 5 of `COMMON.md`:

* **Sign bug repaired**: `DynStmt4.FiveModeData.artRedInv` used the sign-flipped
  `FiveModeData.modeRedInv`. We define `FiveModeData.artRedInv'` using the exact reduced
  resolvent `FiveModeData.reducedRes` (`DynStmtR4`), and use `reducedRes` / `artRedInv'`
  throughout `uc8:Sj`, `uc8:E3frame`, `uc8:fast`, `uc8:exactODE`, `uc8:kappa`.
* **Zero hollow existentials**: We define concrete named Lean functions for:
  - `uc8Kappa` (`ϰ_j = [ℓ̇(φ_j) + ℓ(S_j 𝓛̇ φ_j)] / c_j`, paper line 27692),
  - `uc8ForcingFrame` (`𝔣_j = c_j ψ_j(H^♮) + e c_j ψ_j(𝓛̇ S_j R)`, paper line 27685),
  - `uc8ForcingFast` (`𝔣_f = ψ_f(H^♮) + e ψ_f(𝓛̇ S_f R)`, paper line 27688),
  - `uc8ForcingCentral` (`𝔉_i = ψ_i(𝒢_U) + e [∑ q_{i'} ψ̇_i(φ_{i'}) + ψ̇_i(R)]`, line 27888),
  - `uc8ForcingAmpShifted` (`𝔉_amp + e γ_amp q_amp`, paper line 28163),
  and use `modeGamma PF β .fast` (`γ_f`) and `frozenForcingF'` (`DynStmtR4`, eliminating the free
  `HJ_u, HJ_v` in `ct17:causal`).
* **Standing dynamics, regularity, cutoff smallness, and non-junk derivatives**:
  Dynamic statements carry `ChartCtx`, interval-aware `ChartGaugeH1'`/`ChartGaugeH1On`,
  `ExactGaugeH3On`, `SharpTube'`/`SharpTubeOn`, `CoarseTube'`, `CutResSmallOn` (using exact
  `cutResU'/V'`), and the exact parameter regime `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`
  (or `2/3 ≤ ν < 1` for `ρ`-free spectral lemmas). For `uc8:outgoing` and `uc8:amp` (consumed at
  `s = s₀ = 0` in `ShootingData.outgoing`), `ChartCtx` on `[s₀, s₁]` with `s₀ ≤ s < s₁` and
  `IsAdmissibleDatum F₀, T₀` ensure non-junk right derivatives even at `s = s₀`.
* **Quantifier order & missing displays**:
  `K` is allowed sufficiently large w.r.t. `(cf, Htarget)` where required (`uc8:pinned`,
  `uc8:E3frame`, `uc8:kappa`, `uc8:fastcol`, `uc8:initial`); `IsPrepFinite` prevents junk
  `Real.sSup = 0` in `prepFnNorm`; `Integrable` / `IntegrableOn` prevent junk Bochner integrals;
  `(uc8:trickcolumn)` is restored to `uc8:trick`; smoothness, `|∂_α ς| ≤ P₀^{-H₀}`, explicit
  `(I0)` witnesses, and uniqueness + Lipschitz regularity of `αOf` are restored to
  `uc8:familylemma`.

1.  `uc8_pinned_statement'`      (#41, `uc8:pinned`,      paper line 27236)
2.  `uc8_laplace_statement'`     (#42, `uc8:laplace`,     paper line 27427)
3.  `uc8_rawobs_statement'`      (#43, `uc8:rawobs`,      paper line 27473)
4.  `uc8_Sj_statement'`          (#44, `uc8:Sj`,          paper line 27496)
5.  `uc8_E3frame_statement'`     (#45, `uc8:E3frame`,     paper line 27553)
6.  `uc8_fast_statement'`        (#46, `uc8:fast`,        paper line 27619)
7.  `uc8_exactODE_statement'`    (#47, `uc8:exactODE`,    paper line 27681)
8.  `uc8_kappa_statement'`       (#48, `uc8:kappa`,       paper line 27717)
9.  `uc8_forcing_statement'`     (#49, `uc8:forcing`,     paper line 27774)
10. `uc8_outgoing_statement'`    (#50, `uc8:outgoing`,    paper line 27827)
11. `uc8_centralODE_statement'`  (#51, `uc8:centralODE`,  paper line 27884)
12. `uc8_weak_statement'`        (#52, `uc8:weak`,        paper line 28074)
13. `uc8_amp_statement'`         (#53, `uc8:amp`,         paper line 28158)
14. `uc8_trick_statement'`       (#54, `uc8:trick`,       paper line 28257)
15. `uc8_fastcol_statement'`     (#55, `uc8:fastcol`,     paper line 28296)
16. `uc8_initial_statement'`     (#56, `uc8:initial`,     paper line 28453)
17. `ct17_causal_statement'`     (#57, `ct17:causal`,     paper line 28687)
18. `uc8_ambient_statement'`     (#58, `uc8:ambient`,     paper line 28759)
19. `uc8_familylemma_statement'` (#59, `uc8:familylemma`, paper line 28980)
-/
import ThermoBlowup.DynStmtR4

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### 1. Named Part VIIB operators, connection coefficients, and exact forcings -/

/-- Exact artificial resolvent `(z - 𝒜)⁻¹ = (z - 𝓛)⁻¹ Q + (z + a)⁻¹ Π` on `X²`
(`uc8:laplace`, `uc8:Sj`, paper lines 27460, 27510). -/
noncomputable def FiveModeData.artResCLM {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (z : ℂ) :
    H2Space a →L[ℂ] H2Space a :=
  D.res z * S.projComp + (z + (a : ℂ))⁻¹ • S.projCentral

/-- **Repaired artificial reduced resolvent** `S_j^𝒜 = S_j Q + Π / (λ_j + a)` on `X²`
(`uc8:Sj`, paper line 27499), using the exact sign-corrected reduced resolvent `S.reducedRes j`. -/
noncomputable def FiveModeData.artRedInv' {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    H2Space a →L[ℂ] H2Space a :=
  S.reducedRes j * S.projComp +
    (((S.eig j + a : ℝ) : ℂ)⁻¹) • S.projCentral

/-- Finiteness of the two `sSup` seminorms in `prepFnNorm a P H J K gu gv` (preventing junk
`Real.sSup = 0` on unbounded inputs). -/
def IsPrepFinite (P J K : ℝ) (gu gv : ℝ → ℝ) : Prop :=
  (∃ M₁ : ℝ, ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ M₁) ∧
  (∃ M₂ : ℝ, ∀ x ≥ cutPoint K P, (1 + x) ^ (-J) * |gu x| ≤ M₂)

/-- Cutoff residual prepared smallness `‖ℐ_cut'(s)‖_𝒢 ≤ P_s^{-H'}` on `[s₀, s₁]` with
ambient derivative domain `I` (`fimiv7:cutprepared`, `rc9:closure` (R10)). -/
def CutResSmallOn (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (H' : ℝ)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s₁ : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ s₁,
    prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
      (y.cutResU' ν ρ χ F T I s) (y.cutResV' ν ρ χ F T I s) ≤ ((y.state s).P ν) ^ (-H')

lemma linOpDotPtU_eq_linOpDotU (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    linOpDotPtU ν β u v x = linOpDotU ν β u v x := by
  unfold linOpDotPtU linOpDotU; ring

lemma linOpDotPtV_eq_linOpDotV (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    linOpDotPtV ν β u v x = linOpDotV ν β u v x := rfl

/-- **Named connection coefficient** `ϰ_j = [ℓ̇(φ_j) + ℓ(S_j 𝓛̇ φ_j)] / c_j` for frame modes
`j ∈ {1, 2}` (`uc8:exactODE`, `uc8:kappa`, paper lines 27692, 27718), using exact `S.reducedRes j`. -/
noncomputable def uc8Kappa {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (hβ : βmin ≤ β) (j : ModeIdx) : ℝ :=
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  let dEllPhi := refDot (fun β' => pinFnAt wPin ν β' (S.phiU j) (S.phiV j)) β
  let LdotPhi : H2Space a :=
    (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU j) (S.phiV j) x : ℂ)),
     R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU j) (S.phiV j) x : ℂ)))
  let ellSLdot := (R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j LdotPhi)).re
  (dEllPhi + ellSLdot) / S.pinCoeff j

/-- Unstable row pairing with the projected source
`ψ_i(H^♮) = ψ_i(𝒢_U') - e ∑_{i' ∈ central} q_{i'} ψ_i(φ̇_{i'})` (`uc8:exactODE`, paper line 27693). -/
noncomputable def uc8PsiHNat {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ)
    (hβ : βmin ≤ y.β s) (i : ModeIdx) : ℝ :=
  let ys := y.state s
  let Ss := PF.five (y.β s) hβ
  let es := ys.speedE ν ρ
  Ss.psiFn i (y.sourceGU_u' ν ρ χ F T I s) (y.sourceGU_v' ν ρ χ F T I s) -
    es * ∑ i' ∈ centralModes,
      ys.modeQ PF ρ χ F T hβ i' * Ss.psiFn i (phiDotU PF (y.β s) i') (phiDotV PF (y.β s) i')

/-- **Named frame forcing** `𝔣_j = c_j ψ_j(H^♮) + e c_j ψ_j(𝓛̇ S_j R)` of equation `(uc8:aODE)`
(paper line 27685). -/
noncomputable def uc8ForcingFrame {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ)
    (hβ : βmin ≤ y.β s) (j : ModeIdx) : ℝ :=
  let ys := y.state s
  let Ss := PF.five (y.β s) hβ
  let es := ys.speedE ν ρ
  let Ru := ys.remRu PF ρ χ F T hβ
  let Rv := ys.remRv PF ρ χ F T hβ
  Ss.pinCoeff j * (uc8PsiHNat PF ρ χ F T y I s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv)

/-- **Named fast forcing** `𝔣_f = ψ_f(H^♮) + e ψ_f(𝓛̇ S_f R)` of equation `(uc8:zODE)`
(paper line 27688). -/
noncomputable def uc8ForcingFast {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ)
    (hβ : βmin ≤ y.β s) : ℝ :=
  let ys := y.state s
  let es := ys.speedE ν ρ
  let Ru := ys.remRu PF ρ χ F T hβ
  let Rv := ys.remRv PF ρ χ F T hβ
  uc8PsiHNat PF ρ χ F T y I s hβ .fast + es * modeLdotSjR PF (y.β s) hβ .fast Ru Rv

/-- **Named central forcing** `𝔉_i = ψ_i(𝒢_U') + e [∑_{i' ∈ central} q_{i'} ψ̇_i(φ_{i'}) + ψ̇_i(R)]`
of equation `(uc8:qODE)` (paper line 27888). -/
noncomputable def uc8ForcingCentral {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : βmin ≤ y.β s) (i : ModeIdx) : ℝ :=
  let ys := y.state s
  let Ss := PF.five (y.β s) hβ
  let es := ys.speedE ν ρ
  let Ru := ys.remRu PF ρ χ F T hβ
  let Rv := ys.remRv PF ρ χ F T hβ
  Ss.psiFn i (y.sourceGU_u' ν ρ χ F T I s) (y.sourceGU_v' ν ρ χ F T I s) +
    es * ((∑ i' ∈ centralModes,
      ys.modeQ PF ρ χ F T hβ i' * psiDotFn PF (y.β s) i (Ss.phiU i') (Ss.phiV i')) +
      psiDotFn PF (y.β s) i Ru Rv)

/-- **Named shifted amplitude forcing** `𝔉_amp + e γ_amp q_amp` of equation `(uc8:Famp)`
(paper line 28163). -/
noncomputable def uc8ForcingAmpShifted {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : βmin ≤ y.β s) : ℝ :=
  uc8ForcingCentral PF ρ χ F T y I s hβ .amp +
    (y.state s).speedE ν ρ * modeGamma PF (y.β s) .amp * (y.state s).modeQ PF ρ χ F T hβ .amp

/-! ### 41. Theorem `uc8:pinned` (paper line 27236) -/

/-- **Repaired Theorem `uc8:pinned` (paper line 27236).**
Adds `2/3 ≤ ν < 1` (used in `uc8:energy`, paper line 27165) and corrects the quantifier order so
`K` (via `Kstar ≤ C.Kin`, hence `Kstar ≤ C.K`) can be enlarged depending on `(cf, Htarget)` as
stated in the paper ("with `K` sufficiently large ... and for every fixed `H`, after enlarging `K`"). -/
def uc8_pinned_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kstar ≤ C.Kin →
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

/-! ### 42. Lemma `uc8:laplace` (paper line 27427) -/

/-- **Repaired Lemma `uc8:laplace` (paper line 27427).**
Restores `IntegrableOn` for both Laplace integrals (no junk Bochner integral) and the explicit
`t < 0` formula for the field kernel `K_𝒜(t) = -∑_i e^{λ_i t} Π_i` (paper line 27433). -/
def uc8_laplace_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Stable semigroup exponential decay
      (∀ δ > 0, ∃ C > 0, ∀ t ≥ 0,
        ‖S.augSemigroup t * S.projStable‖ ≤ C * Real.exp (-(a / 32 - δ) * t)) ∧
      -- Anticausal field kernel `K_𝒜(t) = -∑_i e^{λ_i t} Π_i` for `t < 0`
      (∀ t < 0, ∀ g : H2Space a,
        S.fieldKernelA t g =
          -(∑ j ∈ unstableModes,
            (Real.exp (S.eig j * t) : ℂ) • rieszP D.res (S.eig j : ℂ) (S.rad j) g)) ∧
      -- Laplace formula `(uc8:laplaceformula)` for `B_s` with integrability
      (∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig S.augLinOp → ∀ x : AugSpace a,
        IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x))
          (Ioi (0 : ℝ)) ∧
        S.resB z x =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x)) +
            ∑ j ∈ unstableModes, ((z - (S.eig j : ℂ))⁻¹ * S.PsiAug j x) • S.PhiAug j) ∧
      -- Laplace formula `(uc8:laplaceformula)` for `𝒜_s` with integrability
      (∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig D.linOp → z ≠ -(a : ℂ) → ∀ g : H2Space a,
        IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) (Ioi (0 : ℝ)) ∧
        S.artResCLM z g =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) +
            ∑ j ∈ unstableModes,
              ((z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j) g))

theorem uc8_laplace_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    uc8_laplace_statement' PF → uc8_laplace_statement PF := by
  rintro ⟨βstar, hβmin, h⟩
  refine ⟨βstar, hβmin, fun β hβ hβs => ?_⟩
  obtain ⟨hdec, _, hB, hA⟩ := h β hβ hβs
  exact ⟨hdec, fun z hz hne x => (hB z hz hne x).2,
    fun z hz hne hza g => (hA z hz hne hza g).2⟩

/-! ### 43. Lemma `uc8:rawobs` (paper line 27473) -/

/-- **Repaired Lemma `uc8:rawobs` (paper line 27473).**
Eliminates junk `Real.sSup = 0` and junk Bochner integrals by asserting `Integrable` and
pointwise `∀ t ≠ 0` bounds (and requiring `IsPrepFinite` so `prepFnNorm` is non-junk). -/
def uc8_rawobs_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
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
      -- Prepared source bounds (with integrability and non-junk `sup`)
      (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        IsPrepFinite P C.Jsp C.Kout gu gv →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        Integrable (fun t : ℝ => Real.exp (c * a * |t|) * Kobs t g) ∧
        ∀ t : ℝ, t ≠ 0 →
          (∫ s : ℝ, Real.exp (c * a * |s|) * Kobs s g) +
            |t| * Real.exp (b * a * |t|) * Kobs t g ≤ N.eval a / P * ng) ∧
      -- Burning source bounds (and sharper pin bound)
      (∀ h : HSpace a,
        let src := R10.burnSource ν D.prof h
        Integrable (fun t : ℝ => Real.exp (c * a * |t|) * Kobs t src) ∧
        (∀ t : ℝ, t ≠ 0 →
          (∫ s : ℝ, Real.exp (c * a * |s|) * Kobs s src) +
            |t| * Real.exp (b * a * |t|) * Kobs t src ≤ N.eval a * ‖h‖) ∧
        Integrable (fun t : ℝ => Real.exp (c * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖) ∧
        ∀ t : ℝ, t ≠ 0 →
          (∫ s : ℝ, Real.exp (c * a * |s|) * ‖S.ellCLM (S.fieldKernelA s src)‖) +
            |t| * Real.exp (b * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖ ≤
            N.eval a / P * ‖h‖)

/-! ### 44. Proposition `uc8:Sj` (paper line 27496) -/

/-- **Repaired Proposition `uc8:Sj` (paper line 27496).**
Replaces the sign-flipped `S.modeRedInv` / `S.artRedInv` with the exact `S.reducedRes` /
`S.artRedInv'`, includes the defining limit `lim_{z → λ_j} [(z - 𝒜)⁻¹ - Π_j/(z - λ_j)] = S_j^𝒜`,
and adds `IsPrepFinite` to prevent junk `sSup = 0` in `prepFnNorm`. -/
def uc8_Sj_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ j ∈ frameModes,
        let SjA := S.artRedInv' j
        -- Defining limit `S_j^𝒜 = lim_{z → λ_j} [(z - 𝒜)⁻¹ - Π_j / (z - λ_j)]`
        Tendsto
          (fun z : ℂ => S.artResCLM z - (z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j))
          (𝓝[≠] (S.eig j : ℂ)) (𝓝 SjA) ∧
        -- `S_j^𝒜 R = S_j R` for `R ∈ ran Q`
        (∀ R : H2Space a, S.projCentral R = 0 → SjA R = S.reducedRes j R) ∧
        -- `(uc8:SjX)`
        ‖SjA‖ ≤ N.eval a ∧
        -- `(uc8:Sjprep)`
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          IsPrepFinite P C.Jsp C.Kout gu gv →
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

/-! ### 45. Proposition `uc8:E3frame` (paper line 27553) -/

/-- **Repaired Proposition `uc8:E3frame` (paper line 27553).**
Uses the exact named `modeLdotSjR` (sign-corrected `S.reducedRes`), fixes the `Kstar` quantifier
order for `C.K` / `C.Kin`, adds `2/3 ≤ ν < 1`, and requires `IsPrepFinite` on `R`. -/
def uc8_E3frame_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kstar ≤ C.Kin →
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
                IsPrepFinite P C.Jsp C.Kin Ru Rv →
                let RX : H2Space a :=
                  (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
                S.projCentral RX = 0 →
                let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j)
                  (((S.eig j * S.kMode j : ℝ) : ℂ))
                nPhi * |modeLdotSjR PF β hβ j Ru Rv| ≤
                  N.eval a * frameVarpi ν β (S.eig j) Np *
                    (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
                      prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P)

/-! ### 46. Lemma `uc8:fast` (paper line 27619) -/

/-- **Repaired Lemma `uc8:fast` (paper line 27619).**
Eliminates the hollow existential `∃ γf` (replacing it with named `modeGamma PF β .fast`),
uses the exact `S.reducedRes .fast` and `modeLdotSjR`, and adds `2/3 ≤ ν < 1`. -/
def uc8_fast_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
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
        ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
        S.augYNormWithDeriv C.M (S.PhiAug .fast)
            (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
        |modeGamma PF β .fast| ≤ N.eval a ∧
        ∀ (Ru Rv : ℝ → ℝ),
          ContDiff ℝ ∞ Ru → ContDiff ℝ ∞ Rv →
          (∃ CR : ℝ, ∃ kR : ℕ, ∀ x ≥ 0,
            |Ru x| + |Rv x| + |deriv Ru x| + |deriv Rv x| ≤ CR * (1 + x) ^ kR) →
          |modeLdotSjR PF β hβ .fast Ru Rv| ≤
            N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x)

private lemma toLpOU_neg_all (a : ℝ) (f : ℝ → ℂ) :
    R10.toLpOU a (fun x => -f x) = -R10.toLpOU a f := by
  by_cases h : MemLp f 2 (ouMeasure a)
  · have hneg : MemLp (fun x => -f x) 2 (ouMeasure a) := h.neg
    rw [R10.toLpOU_eq_of_memLp h, R10.toLpOU_eq_of_memLp hneg]
    exact MeasureTheory.MemLp.toLp_neg h
  · have hneg : ¬ MemLp (fun x => -f x) 2 (ouMeasure a) := fun hn =>
      h ((hn.neg).ae_eq (Eventually.of_forall fun x => neg_neg (f x)))
    simp [R10.toLpOU, h, hneg]

theorem uc8_fast_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1)
    (hdom : ∀ β (hβ : βmin ≤ β) (X : H2Space (refA ν β)),
      ((PF.five β hβ).modeRedInv .fast X).1 ∈ formDomain (PF.coupled β hβ).ha ∧
      ((PF.five β hβ).modeRedInv .fast X).2 ∈ formDomain (PF.coupled β hβ).ha) :
    uc8_fast_statement' PF C → uc8_fast_statement PF C := by
  intro h Np ch Cf cf ηh hch hCf hcf
  obtain ⟨C0, N, βstar, hC0, hβmin, hmain⟩ := h hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  refine ⟨C0, N, βstar, hC0, hβmin, fun β hβ hβs hH hQ' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain β hβ hβs hH hQ'
  refine ⟨h1, ?_, h3, ⟨modeGamma PF β .fast, h4⟩, fun Ru Rv hRu hRv hpoly => ?_⟩
  · have heq : (PF.five β hβ).reducedRes .fast = -((PF.five β hβ).modeRedInv .fast) :=
      (PF.five β hβ).reducedRes_eq_neg_modeRedInv .fast
    rwa [heq, norm_neg] at h2
  · have h5' := h5 Ru Rv hRu hRv hpoly
    let a := refA ν β
    let D := PF.coupled β hβ
    let S := PF.five β hβ
    let RX : H2Space a := (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
    have hYeq : S.reducedRes .fast RX = -(S.modeRedInv .fast RX) := by
      rw [S.reducedRes_eq_neg_modeRedInv .fast]; rfl
    have hD1 := (hdom β hβ RX).1
    have hD2 := (hdom β hβ RX).2
    have hrep1 : ∀ x, (ouRep D.ha (S.reducedRes .fast RX).1 |x|).re =
        -(ouRep D.ha (S.modeRedInv .fast RX).1 |x|).re := by
      intro x; rw [hYeq]
      change (ouRep D.ha (-(S.modeRedInv .fast RX).1) |x|).re = _
      have hsm : (-(S.modeRedInv .fast RX).1) = (-1 : ℂ) • (S.modeRedInv .fast RX).1 := by
        simp
      rw [hsm, ouRep_smul_of_mem D.ha (-1 : ℂ) hD1 (smul_mem_formDomain D.ha (-1 : ℂ) hD1)
        (abs_nonneg x)]
      simp [S]
    have hrep2 : ∀ x, (ouRep D.ha (S.reducedRes .fast RX).2 |x|).re =
        -(ouRep D.ha (S.modeRedInv .fast RX).2 |x|).re := by
      intro x; rw [hYeq]
      change (ouRep D.ha (-(S.modeRedInv .fast RX).2) |x|).re = _
      have hsm : (-(S.modeRedInv .fast RX).2) = (-1 : ℂ) • (S.modeRedInv .fast RX).2 := by
        simp
      rw [hsm, ouRep_smul_of_mem D.ha (-1 : ℂ) hD2 (smul_mem_formDomain D.ha (-1 : ℂ) hD2)
        (abs_nonneg x)]
      simp [S]
    let g1 := fun y => (ouRep D.ha (S.modeRedInv .fast RX).1 |y|).re
    let g2 := fun y => (ouRep D.ha (S.modeRedInv .fast RX).2 |y|).re
    have hfunU : linOpDotPtU ν β (fun x => (ouRep D.ha (S.reducedRes .fast RX).1 |x|).re)
        (fun x => (ouRep D.ha (S.reducedRes .fast RX).2 |x|).re) =
        fun x => -(linOpDotU ν β g1 g2 x) := by
      funext x
      rw [linOpDotPtU_eq_linOpDotU]
      have hdil : dilOp (fun y => -g1 y) x = -dilOp g1 x := by
        unfold dilOp
        have hd : deriv (fun y => -g1 y) x = -deriv g1 x := deriv.neg (f := g1)
        rw [hd]; ring
      unfold linOpDotU
      simp only [hrep1, hrep2]
      change refDot (refA ν) β * dilOp (fun y => -g1 y) x + refDot (refMu ν) β * (-g1 x) -
          (refDot (fun β' => profEvalE ν β' x) β * (-g1 x) +
            refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * (-g2 x)) = _
      rw [hdil]; ring
    have hfunV : linOpDotPtV ν β (fun x => (ouRep D.ha (S.reducedRes .fast RX).1 |x|).re)
        (fun x => (ouRep D.ha (S.reducedRes .fast RX).2 |x|).re) =
        fun x => -(linOpDotV ν β g1 g2 x) := by
      funext x
      rw [linOpDotPtV_eq_linOpDotV]
      have hdil : dilOp (fun y => -g2 y) x = -dilOp g2 x := by
        unfold dilOp
        have hd : deriv (fun y => -g2 y) x = -deriv g2 x := deriv.neg (f := g2)
        rw [hd]; ring
      unfold linOpDotV
      simp only [hrep1, hrep2]
      change refDot (refA ν) β * dilOp (fun y => -g2 y) x +
          ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * (-g1 x) +
            refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * (-g2 x)) = _
      rw [hdil]; ring
    have hpsi : S.psiFn .fast (fun x => -(linOpDotU ν β g1 g2 x))
        (fun x => -(linOpDotV ν β g1 g2 x)) =
        -(S.psiFn .fast (linOpDotU ν β g1 g2) (linOpDotV ν β g1 g2)) := by
      unfold FiveModeData.psiFn
      have h1' : R10.toLpOU a (fun x => ((-(linOpDotU ν β g1 g2 x) : ℝ) : ℂ)) =
          -R10.toLpOU a (fun x => ((linOpDotU ν β g1 g2 x : ℝ) : ℂ)) := by
        simpa only [Complex.ofReal_neg] using toLpOU_neg_all a (fun x => (linOpDotU ν β g1 g2 x : ℂ))
      have h2' : R10.toLpOU a (fun x => ((-(linOpDotV ν β g1 g2 x) : ℝ) : ℂ)) =
          -R10.toLpOU a (fun x => ((linOpDotV ν β g1 g2 x : ℝ) : ℂ)) := by
        simpa only [Complex.ofReal_neg] using toLpOU_neg_all a (fun x => (linOpDotV ν β g1 g2 x : ℂ))
      rw [h1', h2']
      change (S.psi .fast (-(R10.toLpOU a (fun x => (linOpDotU ν β g1 g2 x : ℂ)),
          R10.toLpOU a (fun x => (linOpDotV ν β g1 g2 x : ℂ))))).re = _
      rw [map_neg, Complex.neg_re]
    unfold modeLdotSjR at h5'
    dsimp only at h5' ⊢
    rw [hfunU, hfunV, hpsi, abs_neg] at h5'
    exact h5'

/-! ### 47. Lemma `uc8:exactODE` (paper line 27681) -/

/-- **Repaired Lemma `uc8:exactODE` (paper line 27681).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartCtx`, and eliminates all hollow existentials
by using the exact named `uc8Kappa`, `uc8ForcingFrame`, `modeGamma PF _ .fast`, and
`uc8ForcingFast` (plus the `(H1)` lower-bound hypothesis on `Np` defining `ϖ_j`). -/
def uc8_exactODE_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  ∀ (Np : PosPoly),
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s ∧
        (Np.eval (refA ν (y.β s)))⁻¹ ≤ refP ν (y.β s) * gw (refA ν (y.β s)) 1) →
      ExactGaugeH3On PF ρ χ F T y (Icc s₀ S) s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let as := refA ν (y.β s)
        let Ps := refP ν (y.β s)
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
        -- `(uc8:aODE)` for `j ∈ {1, 2}` (named `ϰ_j` and `𝔣_j`, zero existentials)
        (∀ j ∈ frameModes,
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
            ((Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * ys.frameA PF ρ χ F T hβ j +
              uc8ForcingFrame PF ρ χ F T y (Icc s₀ S) s hβ j) s) ∧
        -- `(uc8:zODE)` for `𝔷_f` (named `γ_f` and `𝔣_f`, zero existentials)
        HasDerivAt (fun t =>
            if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
          ((Ss.eig .fast + εs - es * modeGamma PF (y.β s) .fast) * ys.fastZf PF ρ χ F T hβ +
            uc8ForcingFast PF ρ χ F T y (Icc s₀ S) s hβ) s ∧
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

/-! ### 48. Lemma `uc8:kappa` (paper line 27717) -/

/-- **Repaired Lemma `uc8:kappa` (paper line 27717).**
Uses exact named `uc8Kappa` (fixing the sign error of `S.modeRedInv` inside `dEllPhi + ellSLdot`),
adds `2/3 ≤ ν < 1`, and fixes the `Kstar` quantifier order for `C.K` / `C.Kin`. -/
def uc8_kappa_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            ∀ j ∈ frameModes, QualHypQ (PF.five β hβ) j →
              |uc8Kappa PF β hβ j| ≤ N.eval (refA ν β) * refP ν β

/-! ### 49. Proposition `uc8:forcing` (paper line 27774) -/

/-- **Repaired Proposition `uc8:forcing` (paper line 27774).**
Eliminates the hollow existentials `∃ fj` and `∃ ff` by bounding the exact named
`uc8ForcingFrame` and `uc8ForcingFast`, adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`,
`ChartCtx` + `ContDiff ℝ 1 F₀, T₀`, `CutResSmallOn` (`2 ≤ H'`), and interval-aware standing
hypotheses on `[s₀, s] ⊆ [s₀, s₁]` (allowing evaluation even at `s = s₀`). -/
def uc8_forcing_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Np : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        s₀ ≤ s → s ≤ s₁ → βstar ≤ y.β s₀ →
        (∀ t ∈ Icc s₀ s, (Np.eval (refA ν (y.β t)))⁻¹ ≤ refP ν (y.β t) * gw (refA ν (y.β t)) 1) →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s₀ s →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s →
        CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s →
        SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s₁) s₀ s →
        ∀ hβ : βmin ≤ y.β s,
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
            |uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j| ≤ θu * sp.frakC a * a * Δb) ∧
          |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤ θf * sp.frakC a * P * Δ

/-! ### 50. Theorem `uc8:outgoing` (paper line 27827) -/

/-- **Repaired Theorem `uc8:outgoing` (paper line 27827).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartCtx` on `[s₀, s₁]` with `s₀ ≤ s < s₁`,
`IsAdmissibleDatum F₀, T₀` (for `C^∞` regularity up to `τ = 0` when `s = s₀`), `CutResSmallOn`,
and non-junk interval-aware standing hypotheses with ambient derivative domain `Icc s₀ s₁`. -/
def uc8_outgoing_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        s₀ ≤ s → s < s₁ → βstar ≤ y.β s₀ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s₀ s →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s →
        CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s →
        SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s₁) s₀ s →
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

/-! ### 51. Lemma `uc8:centralODE` (paper line 27884) -/

/-- **Repaired Lemma `uc8:centralODE` (paper line 27884).**
Eliminates the hollow existentials `∃ dpsiPhi dpsiR` by using the named `psiDotFn`, `modeGamma`,
and `uc8ForcingCentral`, adds `ChartCtx`, and restores the exact identity
`ψ̇_amp(φ_amp) = -γ_amp` (paper line 27891). -/
def uc8_centralODE_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) →
      ExactGaugeH3On PF ρ χ F T y (Icc s₀ S) s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let as := refA ν (y.β s)
        let Ps := refP ν (y.β s)
        let μs := refMu ν (y.β s)
        let εs := ys.eps ν ρ
        let Ss := PF.five (y.β s) hβ
        let Ru := ys.remRu PF ρ χ F T hβ
        let Rv := ys.remRv PF ρ χ F T hβ
        let nR := x2Norm as Ru Rv
        -- Row-derivative identity and bounds (named, zero existentials)
        psiDotFn PF (y.β s) .amp (Ss.phiU .amp) (Ss.phiV .amp) = -modeGamma PF (y.β s) .amp ∧
        |modeGamma PF (y.β s) .amp| ≤ N.eval as * μs * Ps ∧
        |psiDotFn PF (y.β s) .amp (Ss.phiU .weak) (Ss.phiV .weak)| +
          |psiDotFn PF (y.β s) .weak (Ss.phiU .weak) (Ss.phiV .weak)| +
          |psiDotFn PF (y.β s) .weak (Ss.phiU .amp) (Ss.phiV .amp)| ≤ N.eval as ∧
        (∀ i ∈ centralModes, |psiDotFn PF (y.β s) i Ru Rv| ≤ N.eval as * nR) ∧
        -- Exact ODE `(uc8:qODE)` with named `𝔉_i`
        ∀ i ∈ centralModes,
          let qi := fun t =>
            if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0
          HasDerivAt qi
            ((Ss.eig i + εs) * qi s + uc8ForcingCentral PF ρ χ F T y (Icc s₀ S) s hβ i) s

/-! ### 52. Proposition `uc8:weak` (paper line 28074) -/

/-- **Repaired Proposition `uc8:weak` (paper line 28074).**
Eliminates the hollow existential `∃ Fs` (replacing it with named `uc8ForcingCentral ... .weak`),
preserves the exact quantifier order (`∃ Ns` independent of `M₀, sp, H'`), adds `2/3 < ν < 1`,
`2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartCtx` + `ContDiff ℝ 1 F₀, T₀`, `CutResSmallOn`, interval-aware
`ChartGaugeH1'` / `SharpTube'`, and continuity/nonnegativity of `ϑ_c` (preventing junk `sSup`). -/
def uc8_weak_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ Ns : PosPoly,
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
      ∃ (ϑc : ℝ → ℝ) (βstar : ℝ),
        ContinuousOn ϑc (Ici βstar) ∧ (∀ β ≥ βstar, 0 ≤ ϑc β) ∧
        Tendsto (fun β => ϑc β * sp.frakC (refA ν β)) atTop (𝓝 0) ∧ βmin ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ)
          (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁),
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s₁ →
          ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
          SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
          ∀ (hβall : ∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s),
          -- First assertion: `(uc8:Fs)` with named `𝔉_s`, and `(uc8:qsbound)`
          (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let hβ₀ : βmin ≤ y.β s₀ := hβall s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩
            let a₀ := (y.state s₀).a ν
            let P₀ := (y.state s₀).P ν
            let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
            let ϑs0 := sSup ((fun t =>
                4 * Ns.eval ((y.state t).a ν) / ((y.state t).a ν ^ 2 * M₀.eval ((y.state t).a ν)) +
                4 * ϑc (y.β t) * sp.frakC ((y.state t).a ν) / (y.state t).a ν ^ 4) '' Icc s₀ s₁)
            |uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s hβ .weak| ≤
              (Ns.eval a * a ^ 2 / M₀.eval a + ϑc (y.β s) * sp.frakC a) * Δ ∧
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

/-! ### 53. Proposition `uc8:amp` (paper line 28158) -/

/-- **Repaired Proposition `uc8:amp` (paper line 28158).**
Eliminates the hollow existential `∃ FampGamma` (replacing it with named `uc8ForcingAmpShifted`),
preserves the exact quantifier order (`∃ Na` independent of `M₀, sp, H'`), adds `2/3 < ν < 1`,
`2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartCtx` on `[s₀, s₁]` with `s₀ ≤ s < s₁`, `IsAdmissibleDatum F₀, T₀`,
`CutResSmallOn`, and non-junk interval-aware standing hypotheses. -/
def uc8_amp_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ Na : PosPoly,
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
      ∃ (ϑa : ℝ → ℝ) (βstar : ℝ),
        Tendsto (fun β => ϑa β * sp.frakC (refA ν β)) atTop (𝓝 0) ∧ βmin ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
          s₀ ≤ s → s < s₁ → βstar ≤ y.β s₀ →
          ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
          ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s₀ s →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s →
          CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s →
          SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s₁) s₀ s →
          ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let e := ys.speedE ν ρ
            let Δ := deltaScale M₀ ρ a (y.β s)
            -- `(uc8:Famp)` with named `𝔉_amp + e γ_amp q_amp`
            |uc8ForcingAmpShifted PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
              e * P * Δ * (Na.eval a * sp.Ps.recip a + ϑa (y.β s) * sp.frakC a) ∧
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

/-! ### 54. Lemma `uc8:trick` (paper line 28257) -/

/-- **Repaired Lemma `uc8:trick` (paper line 28257).**
Adds `IntegrableOn` for the Bochner integral in `(uc8:trickformula)` AND restores the second
displayed assertion `(uc8:trickcolumn)` (paper lines 28264–28272) for an unstable eigenvector
`Φ_j^{(β₀)}` of `B_{β₀}`. -/
def uc8_trick_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    -- Part 1: `(uc8:trickformula)` with integrability
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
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
        IntegrableOn
          (fun σ : ℝ => Real.exp (-(lamStar * σ)) • S.augSemigroup (t + σ) (S.projStable src))
          (Ioi (0 : ℝ)) ∧
        S.augSemigroup t (S.projStable (r : AugSpace a)) =
          ∫ σ in Ioi (0 : ℝ),
            Real.exp (-(lamStar * σ)) • S.augSemigroup (t + σ) (S.projStable src)) ∧
    -- Part 2: `(uc8:trickcolumn)` for an unstable eigenvector `Φ_j^{(β₀)}` of `B_{β₀}`
    (∀ (β₀ β : ℝ) (hβ₀ : βmin ≤ β₀) (hβ : βmin ≤ β), βstar ≤ β₀ → βstar ≤ β →
      let as := refA ν β
      let Ps := refP ν β
      let P₀ := refP ν β₀
      let Ds := PF.coupled β hβ
      let S₀ := PF.five β₀ hβ₀
      let Ss := PF.five β hβ
      ∀ j ∈ unstableModes,
        let lamStar := S₀.eig j
        let kj0 := S₀.kMode j
        let phi0 : H2Space as :=
          (R10.toLpOU as (fun x => (S₀.phiU j x : ℂ)),
           R10.toLpOU as (fun x => (S₀.phiV j x : ℂ)))
        let F0 : H2Space as :=
          (R10.toLpOU as (fun x => (refFaU ν β₀ x : ℂ)),
           R10.toLpOU as (fun x => (refFaV ν β₀ x : ℂ)))
        let Fs : H2Space as := refColAt ν β as
        let w : H2Space as := phi0 - (kj0 : ℂ) • F0
        let ρX : H2Space as := w + (kj0 : ℂ) • Fs
        ∀ (hφDom : phi0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha))
          (hF0Dom : F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha)),
          let hDiffDom : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
            Submodule.sub_mem _ Ss.hFa_dom hF0Dom
          let hρDom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
            Submodule.add_mem _ (Submodule.sub_mem _ hφDom (Submodule.smul_mem _ _ hF0Dom))
              (Submodule.smul_mem _ _ Ss.hFa_dom)
          (lamStar : ℂ) • ρX - Ss.artOp ⟨ρX, hρDom⟩ =
            ((lamStar : ℂ) • phi0 - Ss.artOp ⟨phi0, hφDom⟩) -
              (kj0 : ℂ) • (Ss.artOp ⟨Fs - F0, hDiffDom⟩ - (lamStar : ℂ) • (Fs - F0)) ∧
          (lamStar : ℂ) * (kj0 : ℂ) - (Ps : ℂ) * Ss.ellCLM w =
            -((Ps : ℂ) * Ss.ellCLM w - (P₀ : ℂ) * S₀.ellCLM (S₀.PhiAug j).1))

theorem uc8_trick_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    uc8_trick_statement' PF → uc8_trick_statement PF := by
  rintro ⟨βstar, hβmin, h1, _⟩
  exact ⟨βstar, hβmin, fun β hβ hβs r lamStar t hlam ht => (h1 β hβ hβs r lamStar t hlam ht).2⟩

/-! ### 55. Lemma `uc8:fastcol` (paper line 28296) -/

/-- **Repaired Lemma `uc8:fastcol` (paper line 28296).**
Adds `2/3 ≤ ν < 1` and fixes the `Kstar` / `Kf` quantifier order so `K` and `K_in` are sufficiently
large w.r.t. `(cf, Htarget)` as required by paper line 28319 ("after enlarging `K`"). -/
def uc8_fastcol_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ (Kf Kstar : ℝ), 0 < Kf ∧ 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kf ≤ C.Kin → Kstar ≤ C.K →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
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

/-! ### 56. Lemma `uc8:initial` (paper line 28453) -/

/-- **Repaired Lemma `uc8:initial` (paper line 28453).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartPathCtx` (so `β' = β e` holds along `[s₀, s₁]`),
`ChartGaugeH1'`, `QualHypQ` on the unstable modes (as explicitly assumed in paper line 28456), and
the `Kstar` quantifier order for `C.K` / `C.Kin`. -/
def uc8_initial_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  ∀ (M₀ Ng Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (c : ℝ) (N : PosPoly) (βstar : ℝ), 0 < c ∧ βmin ≤ βstar ∧
          ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
            ChartPathCtx ν ρ y s₀ s₁ →
            βstar ≤ y.β s₀ →
            (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
            ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
            (∀ s ∈ Icc s₀ s₁, ProfileHypH1_H9 ν (y.β s) C Np ch Cf cf ηh) →
            (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s, ∀ j ∈ unstableModes,
              QualHypQ (PF.five (y.β s) hβ) j) →
            ∀ hβ₀ : βmin ≤ y.β s₀,
              let a₀ := refA ν (y.β s₀)
              let P₀ := refP ν (y.β s₀)
              let e₀ := (y.state s₀).speedE ν ρ
              let S₀ := PF.five (y.β s₀) hβ₀
              ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
                let t := s - s₀
                let as := refA ν (y.β s)
                let Ps := refP ν (y.β s)
                let Ss := PF.five (y.β s) hβs
                let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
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

/-! ### 57. Proposition `ct17:causal` (paper line 28687) -/

/-- **Repaired Proposition `ct17:causal` (paper line 28687).**
Replaces the unconstrained free functions `HJ_u, HJ_v` with the exact named `frozenForcingF'`
(`DynStmtR4`), adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartCtx` + `ContDiff ℝ 1 F₀, T₀`,
interval-aware `ChartGaugeH1'` / `CoarseTube'` / `CutResSmallOn`, `IntegrableOn` for both Bochner
integrals, and the paper's `|c_i d_i| ≤ N(a) μ` bound in item (iii). -/
def ct17_causal_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  -- Exact identity `(ct17:A8)` and `|c_i d_i| ≤ N(a) μ` for Row A8 (`τ > 0`)
  (∃ (N0 : PosPoly) (β0 : ℝ), βmin ≤ β0 ∧
    ∀ β (hβ : βmin ≤ β), β0 ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let jF : ℂ := -((P : ℂ) * S.ellCLM (S.projComp Fa))
      (∀ i ∈ centralModes,
        |S.pinCoeff i * S.psiFn i (refFaU ν β) (refFaV ν β)| ≤ N0.eval a * μ) ∧
      ∀ τ > 0,
        IntegrableOn
          (fun σ : ℝ => Real.exp (-(2 * a * σ)) •
            S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, 0))) (Ioi (0 : ℝ)) ∧
        S.augSemigroup τ (S.projStable (S.projComp Fa, 0)) =
          (jF / ((2 * a + P : ℝ) : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (-Fa, 1) -
          ((2 * μ : ℝ) : ℂ) •
            ∫ σ in Ioi (0 : ℝ),
              Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, 0))) ∧
  -- Causal form of the full interior bound of `fimiv7:interior` with named `frozenForcingF'`
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        CutResSmallOn ν ρ C χ H' F T y (Icc s₀ S) s₀ S →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ S) s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fCausal : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
            else 0
          let intOut : AugSpace as := ∫ t in Icc s₀ s, fCausal t
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDeriv : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK'
          IntegrableOn fCausal (Icc s₀ s) ∧
          Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs ∧
          Js * ‖intOut.1‖ ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Ps * Δs

/-! ### 58. Theorem `uc8:ambient` (paper line 28759) -/

/-- **Repaired Theorem `uc8:ambient` (paper line 28759).**
Preserves the exact quantifier order (`∃ Nf NX` independent of `M₀`, all tube constants, `Ninit`,
`H'`), adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `ChartCtx` + `ContDiff ℝ 1 F₀, T₀`,
`CutResSmallOn` (`2 ≤ H'`), and replaces junk two-sided `deriv y.k s` with
`derivWithin y.k (Icc s₀ s₁) s` (and `ChartGaugeH1'` / `SharpTube'`). -/
def uc8_ambient_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ (Nf NX : PosPoly),
    ∀ (M₀ Ng Nδ Nn Ninit : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
      ∃ (ϑo : ℝ → ℝ) (η : ℝ) (Ntube : PosPoly) (βstar : ℝ),
        Tendsto (fun β => ϑo β * sp.frakC (refA ν β)) atTop (𝓝 0) ∧ 0 < η ∧ βmin ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ)
          (α₁ α₂ αf : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s₁ →
          ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
          SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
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
            -- `(uc8:closeY)` using interval-aware `derivWithin y.k (Icc s₀ s₁) s`
            y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv + |y.k s| +
                |derivWithin y.k (Icc s₀ s₁) s| ≤
              (Nf.eval a * sp.Pf.recip a + ϑo (y.β s) * sp.frakC a) * Δ ∧
            -- `(uc8:closeX)`
            x2Norm a Wu Wv + x2Norm a Ru Rv ≤
              (NX.eval a * sp.frakC0 a + ϑo (y.β s) * sp.frakC a) * calS ∧
            -- `(check:strictfield)`
            x2Norm a Wu Wv + x2Norm a Ru Rv ≤ Ntube.eval a * P ^ (-η) * calS

/-! ### 59. Lemma `uc8:familylemma` (paper line 28980) -/

/-- **Repaired Lemma `uc8:familylemma` (paper line 28980).**
Adds `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, restores smoothness and the derivative bound
`|ς| + ‖D_α ς‖ ≤ P₀^{-H₀}` for all five remainders in `(uc8:initcoords)` (paper line 28997),
pins the explicit `(I0)` remainder `ρ₀ = Q u₀` and scalar `κ₀`, and adds Lipschitz regularity
and uniqueness in `InAlphaRange` for the inverted map `αOf` of `(uc8:theta)`. -/
def uc8_familylemma_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Pf Pamp : PosPoly),
    1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (Nb Ninit : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let Δ₀ := deltaScale M₀ ρ a₀ β₀
        let Δb₀ := deltaFlat ρ P₀ Δ₀
        let S₀ := PF.five β₀ hβ₀
        let box : Set (Fin 4 → ℝ) := {α | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α}
        let mkState : (Fin 4 → ℝ) → ChartState := fun α =>
          let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
          let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
          let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
          ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
        let ς1 : (Fin 4 → ℝ) → ℝ := fun α =>
          (mkState α).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .frame1 - α 0
        let ς2 : (Fin 4 → ℝ) → ℝ := fun α =>
          (mkState α).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .frame2 - α 1
        let ςf : (Fin 4 → ℝ) → ℝ := fun α =>
          (mkState α).fastZf PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ - α 2
        let ςamp : (Fin 4 → ℝ) → ℝ := fun α =>
          (mkState α).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .amp - α 3
        let ςs : (Fin 4 → ℝ) → ℝ := fun α =>
          (mkState α).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .weak
        -- Smoothness of the five remainders on `box`
        ContDiffOn ℝ ∞ ς1 box ∧ ContDiffOn ℝ ∞ ς2 box ∧ ContDiffOn ℝ ∞ ςf box ∧
        ContDiffOn ℝ ∞ ςamp box ∧ ContDiffOn ℝ ∞ ςs box ∧
        (∀ α ∈ box,
          let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
          let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
          let y₀m := mkState α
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
          let κ₀ := α 0 * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
            α 1 * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) +
            α 2 * (S₀.pinCoeff .fast - S₀.kMode .fast) +
            pinFnAt wPin ν β₀ Qu0u Qu0v
          |familyB0 PF β₀ hβ₀ α| ≤ Nb.eval a₀ * Δ₀ ∧
          pinFnAt wPin ν β₀ V0u V0v = 0 ∧
          y₀m.gaugeG PF ρ χ Fconst Tconst hβ₀ = 0 ∧
          IsNegligible PF C β₀ u0u u0v ∧
          IsNegligible PF C β₀ Qu0u Qu0v ∧
          -- Explicit `(I0)` representation with `ρ₀ = Q u₀` and exact `κ₀`
          |κ₀| ≤ Ninit.eval a₀ *
            (a₀ * P₀⁻¹ * (|α 0 * S₀.pinCoeff .frame1| + |α 1 * S₀.pinCoeff .frame2|) +
              |α 2| + P₀ ^ (-C.H0)) ∧
          (∀ x, y₀m.filtWu PF ρ χ Fconst Tconst hβ₀ x =
            α 0 * (S₀.phiU .frame1 x - S₀.kMode .frame1 * refFaU ν β₀ x) +
            α 1 * (S₀.phiU .frame2 x - S₀.kMode .frame2 * refFaU ν β₀ x) +
            α 2 * (S₀.phiU .fast x - S₀.kMode .fast * refFaU ν β₀ x) -
            κ₀ * refFaU ν β₀ x + Qu0u x) ∧
          (∀ x, y₀m.filtWv PF ρ χ Fconst Tconst hβ₀ x =
            α 0 * (S₀.phiV .frame1 x - S₀.kMode .frame1 * refFaV ν β₀ x) +
            α 1 * (S₀.phiV .frame2 x - S₀.kMode .frame2 * refFaV ν β₀ x) +
            α 2 * (S₀.phiV .fast x - S₀.kMode .fast * refFaV ν β₀ x) -
            κ₀ * refFaV ν β₀ x + Qu0v x) ∧
          y₀m.k = α 0 * S₀.kMode .frame1 + α 1 * S₀.kMode .frame2 + α 2 * S₀.kMode .fast + κ₀ ∧
          InitFormI0 PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (α 0) (α 1) (α 2) ∧
          -- `(uc8:initcoords)`: value AND derivative bounds `|ς| + ‖D_α ς‖ ≤ P₀^{-H₀}`
          |ς1 α| + ‖fderivWithin ℝ ς1 box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ς2 α| + ‖fderivWithin ℝ ς2 box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ςf α| + ‖fderivWithin ℝ ςf box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ςamp α| + ‖fderivWithin ℝ ςamp box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ςs α| + ‖fderivWithin ℝ ςs box α‖ ≤ P₀ ^ (-C.H0)) ∧
        -- Uniquely pinned Lipschitz inversion `θ ↦ α(θ)` on `𝒬 = [-1, 1]^4` (`uc8:theta`)
        ∃ αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ),
          (∃ L : NNReal, LipschitzOnWith L αOf (cube 4)) ∧
          ContinuousOn αOf (cube 4) ∧
          (∀ θ ∈ cube 4, αOf θ ∈ box) ∧
          (∀ θ ∈ cube 4,
            let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let y₀m := mkState (αOf θ)
            y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame1 / Δb₀ = θ 0 ∧
            y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame2 / Δb₀ = θ 1 ∧
            Pf.eval a₀ * (P₀ * y₀m.fastZf PF ρ χ Fconst Tconst hβ₀ / Δ₀) = θ 2 ∧
            Pamp.eval a₀ * (y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp / (P₀ * Δ₀)) = θ 3) ∧
          (∀ θ ∈ cube 4, ∀ α ∈ box,
            let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
            let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
            let y₀m := mkState α
            y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame1 / Δb₀ = θ 0 →
            y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame2 / Δb₀ = θ 1 →
            Pf.eval a₀ * (P₀ * y₀m.fastZf PF ρ χ Fconst Tconst hβ₀ / Δ₀) = θ 2 →
            Pamp.eval a₀ * (y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp / (P₀ * Δ₀)) = θ 3 →
            α = αOf θ)

theorem uc8_familylemma_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) :
    uc8_familylemma_statement' PF ρ C χ → uc8_familylemma_statement PF ρ C χ := by
  intro h hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨Nb, Ninit, βstar, hβmin, hmain⟩ := h hν1 hν2 hρ hpL hχ M₀ Pf Pamp hPf hPamp
  refine ⟨Nb, Ninit, βstar, hβmin, fun β₀ K₀ hβ₀ hβs hKlo hKhi => ?_⟩
  obtain ⟨_, _, _, _, _, hbox, αOf, _, hcont, hmem, heq, _⟩ := hmain β₀ K₀ hβ₀ hβs hKlo hKhi
  refine ⟨fun α hα => ?_, αOf, hcont, hmem, heq⟩
  obtain ⟨h1, h2, h3, h4, h5, _, _, _, _, h6, h7, h8, h9, h10, h11⟩ := hbox α hα
  exact ⟨h1, h2, h3, h4, h5, h6,
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) h7,
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) h8,
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) h9,
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) h10,
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) h11⟩

end ThermoBlowup.Dyn
