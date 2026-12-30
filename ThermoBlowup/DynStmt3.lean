/-
Copyright (c) 2026. All rights reserved.

# Track D (D2, Part VIIA): Formal statements of all 18 `fimiv7:*` results

This file defines the exact `Prop`-valued statements of all 18 unfinished results in Part VIIA
("The perturbation equation and its source terms", paper lines 25408–26942) for the objects
defined in `DynStmt1.lean`, `DynStmt2.lean`, and `R10Defs.lean`:

1.  `fimiv7_rawX_statement` (`fimiv7:rawX`, line 25408)
2.  `fimiv7_rawvector_statement` (`fimiv7:rawvector`, line 25547)
3.  `fimiv7_allpairinterface_statement` (`fimiv7:allpairinterface`, line 25751)
4.  `fimiv7_phase_statement` (`fimiv7:phase`, line 25850)
5.  `fimiv7_pinderivative_statement` (`fimiv7:pinderivative`, line 25931)
6.  `fimiv7_projected_statement` (`fimiv7:projected`, line 25966)
7.  `fimiv7_spectral_statement` (`fimiv7:spectral`, line 26026)
8.  `fimiv7_identification_statement` (`fimiv7:identification`, line 26165)
9.  `fimiv7_pair_statement` (`fimiv7:pair`, line 26249)
10. `fimiv7_Farow_statement` (`fimiv7:Farow`, line 26308)
11. `fimiv7_P32_statement` (`fimiv7:P32`, line 26420)
12. `fimiv7_cutprepared_statement` (`fimiv7:cutprepared`, line 26535)
13. `fimiv7_interior_statement` (`fimiv7:interior`, line 26625)
14. `fimiv7_residues_statement` (`fimiv7:residues`, line 26734)
15. `fimiv7_reduced_statement` (`fimiv7:reduced`, line 26785)
16. `fimiv7_lambda2_statement` (`fimiv7:lambda2`, line 26822)
17. `fimiv7_unstableODE_statement` (`fimiv7:unstableODE`, line 26881)
18. `fimiv7_initial_statement` (`fimiv7:initial`, line 26920)
-/
import ThermoBlowup.DynStmt2

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Auxiliary frozen-equation and observation helpers -/

/-- The `𝒴 = Y₀ × ℂ²` norm of an augmented state `out = (W, k) ∈ X² × ℂ` using its frozen
filter velocity `k' = P ℓ W` (`fimiv7:Bs`, paper lines 25339, 26013) via `R10.y0C2Norm`. -/
noncomputable def FiveModeData.augYNorm {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (M : ℝ) (out : AugSpace a) : ℝ :=
  R10.y0C2Norm D.ha D.prof (refP ν β) M (out.1, out.2, (refP ν β : ℂ) * S.ellCLM out.1)

/-- The `𝒴 = Y₀ × ℂ²` norm of an augmented state `out = (W, k)` paired with an explicit filter
derivative `kDeriv ∈ ℂ` (used when the pair atom adds `E_{ss}` to `k'`, paper line 26258). -/
noncomputable def FiveModeData.augYNormWithDeriv {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (_S : FiveModeData ν β a wPin D)
    (M : ℝ) (out : AugSpace a) (kDeriv : ℂ) : ℝ :=
  R10.y0C2Norm D.ha D.prof (refP ν β) M (out.1, out.2, kDeriv)

/-- Formal pointwise differential action of `𝓛_β` on a `C²` pair `(u, v)` at `(ν, β, x)`
(paper line 25318). -/
noncomputable def linOpPtU (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν * deriv (deriv u) x - refA ν β * x * deriv u x + refMu ν β * u x -
    profEvalE ν β x * (u x + profF ν β x * v x)

noncomputable def linOpPtV (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv v) x - refA ν β * x * deriv v x +
    ν⁻¹ * profEvalE ν β x * (u x + profF ν β x * v x)

/-- The scalar pair defect `E_{st} = (P_t ℓ_t - P_s ℓ_s) W̄_t - ε_t k̄_t`
(`fimiv7:frozeneq`, paper line 26085). -/
noncomputable def pairDefectE {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s t : ℝ)
    (hβt : βmin ≤ y.β t) : ℝ :=
  let Jt := y.factorJ ν ρ s₀ t
  let barWu := fun x => (y.state t).filtWu PF ρ χ F T hβt x / Jt
  let barWv := fun x => (y.state t).filtWv PF ρ χ F T hβt x / Jt
  let barK := y.k t / Jt
  (y.state t).P ν * pinFnAt wPin ν (y.β t) barWu barWv -
    (y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv -
    (y.state t).eps ν ρ * barK

/-- The projected forcing `H_t` (`fimiv7:divided`, paper line 25977) given the physical parameter
derivatives `dpsiR` (`ψ̇_i(R)`) and `dphiU, dphiV` (`φ̇_i`). -/
noncomputable def dividedH {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ t : ℝ)
    (hβ : βmin ≤ y.β t) (dpsiR : ModeIdx → ℝ) (dphiU dphiV : ModeIdx → ℝ → ℝ) :
    H2Space (refA ν (y.β t)) :=
  let a := refA ν (y.β t)
  let S := PF.five (y.β t) hβ
  let J := y.factorJ ν ρ s₀ t
  let e := (y.state t).speedE ν ρ
  let GU : H2Space a :=
    (R10.toLpOU a (fun x => (y.sourceGU_u ν ρ χ F T t x : ℂ)),
     R10.toLpOU a (fun x => (y.sourceGU_v ν ρ χ F T t x : ℂ)))
  let dphiX := fun i =>
    (R10.toLpOU a (fun x => (dphiU i x : ℂ)), R10.toLpOU a (fun x => (dphiV i x : ℂ)))
  ((J⁻¹ : ℝ) : ℂ) •
    (S.projComp GU -
      ((e : ℝ) : ℂ) • ∑ i ∈ centralModes, ((dpsiR i : ℝ) : ℂ) • (S.phi i : H2Space a) -
      ((e : ℝ) : ℂ) • ∑ i ∈ centralModes,
        (((y.state t).modeQ PF ρ χ F T hβ i : ℝ) : ℂ) • S.projComp (dphiX i))

/-- The output-frozen augmented forcing `𝔉_s(t) = (H_t + J_{st} - F_s E_{st}, E_{st})` in
`X_s² × ℂ` (`fimiv7:VOC`, paper line 26138), constructed from the pointwise field forcing
`HJ_u, HJ_v` (`H_t + J_{st}`). -/
noncomputable def frozenForcingF {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s t : ℝ)
    (hβt : βmin ≤ y.β t) (HJ_u HJ_v : ℝ → ℝ) : AugSpace (refA ν (y.β s)) :=
  let as := refA ν (y.β s)
  let Est := pairDefectE PF ρ χ F T y s₀ s t hβt
  let HJ : H2Space as :=
    (R10.toLpOU as (fun x => (HJ_u x : ℂ)), R10.toLpOU as (fun x => (HJ_v x : ℂ)))
  (HJ - (Est : ℂ) • refColAt ν (y.β s) as, (Est : ℂ))

/-- The smallness factor `ϑ(β)` of Theorem `fimiv7:interior` (`fimiv7:theta`, paper line 26630). -/
noncomputable def interiorTheta (ν : ℝ) (ρ : ℕ) (M₀ Nθ : PosPoly) (H' : ℝ)
    (y : ChartState) : ℝ :=
  let a := y.a ν
  let P := y.P ν
  let e := y.speedE ν ρ
  let μ := y.mu ν
  let Δ := deltaScale M₀ ρ a y.β
  let B := y.B ρ
  let p := pExp ρ
  Nθ.eval a *
    (Δ + (e + μ) * √P / Δ + μ * √P + e * P + P ^ (-p) + μ * P ^ (2 - p) +
      (B * Δ)⁻¹ + P ^ (-H'))

/-! ### 1. Lemma `fimiv7:rawX` (paper line 25408) -/

/-- **Lemma `fimiv7:rawX` (The raw ambient scale, paper line 25408).**
Under `(H1)–(H3)`, `‖R‖_{X²} ≤ N(a) P Δ` and `‖W‖_{X²} ≤ N(a) P Δ` on `[s₀, S]`, with `N`
independent of `S`. -/
def fimiv7_rawX_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ),
        s₀ ≤ S → βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          x2Norm a (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) ≤ N.eval a * P * Δ ∧
          x2Norm a (ys.filtWu PF ρ χ F T hβ) (ys.filtWv PF ρ χ F T hβ) ≤ N.eval a * P * Δ

/-! ### 2. Lemma `fimiv7:rawvector` (paper line 25547) -/

/-- **Lemma `fimiv7:rawvector` (Exact raw vector equation, paper line 25547).**
On the uncut physical region, the raw perturbation `Z = (u, v)` of `coldtrajv5:raw` satisfies
`(fimiv7:rawvec)`: `Z_s = [𝓛_β + c D + ε I - μ E_{11}] Z + G_chart + 𝒩(Z)` (equivalently
operator correction `c D + (e + 2 b μ) I + μ E_{22}`), and for any differentiable family of dual
rows `ψ(s)` of `𝓛_{β(s)}` with eigenvalue `λ(s)`, `d/ds ψ(Z)` obeys `(fimiv7:modal)`. -/
def fimiv7_rawvector_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (_PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) : Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      s₀ < S → IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s ∧ 0 < y.τ s ∧ y.τ s < τmax ∧
        (∀ x, 0 ≤ T (y.τ s) ((y.state s).lam ρ * x))) →
      (∀ s ∈ Ioo s₀ S,
        HasDerivAt y.β ((y.state s).phiBeta ν ρ) s ∧
        HasDerivAt y.K ((y.state s).phiK ν) s ∧
        HasDerivAt y.τ ((y.state s).phiTau ρ) s ∧
        DifferentiableAt ℝ y.h s) →
      ∀ s ∈ Ioo s₀ S, ∀ x : ℝ,
        let ys := y.state s
        let u := fun t yx => (y.state t).rawZu ν ρ F yx
        let v := fun t yx => (y.state t).rawZv ν ρ T yx
        let e := ys.speedE ν ρ
        let ε := ys.eps ν ρ
        let c := y.cVel ν s
        let μ := ys.mu ν
        let b := ys.b
        let E := profEvalE ν (y.β s) x
        let f := profF ν (y.β s) x
        let Rnl := E * ((f + u s x) * Real.exp (v s x + lawQB ρ (ys.B ρ) (ys.yh ν x + v s x)) -
          f - u s x - f * v s x)
        let Gcu := e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) +
          2 * μ * b * refF0U ν (y.β s) x + c * refFaU ν (y.β s) x
        let Gcv := -(e * refSdotV ν (y.β s) x) + c * refFaV ν (y.β s) x + ε * ys.yh ν x
        HasDerivAt (fun t => u t x)
          (linOpPtU ν (y.β s) (u s) (v s) x + c * dilOp (u s) x + (ε - μ) * u s x + Gcu - Rnl) s ∧
        HasDerivAt (fun t => v t x)
          (linOpPtV ν (y.β s) (u s) (v s) x + c * dilOp (v s) x + ε * v s x + Gcv + ν⁻¹ * Rnl) s ∧
        (ε - μ = e + 2 * b * μ ∧ ε = e + 2 * b * μ + μ) ∧
        ∀ (lam : ℝ → ℝ) (psiZ psiDZ psiGc psiN psiE22 dpsiZ : ℝ → ℝ),
          (∀ t ∈ Ioo s₀ S,
            HasDerivAt psiZ
              ((lam t + (y.state t).speedE ν ρ + 2 * (y.state t).b * (y.state t).mu ν) * psiZ t +
                (y.state t).mu ν * psiE22 t + y.cVel ν t * psiDZ t +
                psiGc t + psiN t + (y.state t).speedE ν ρ * dpsiZ t) t ↔
            HasDerivAt psiZ
              ((lam t + (y.state t).eps ν ρ) * psiZ t -
                (y.state t).mu ν * (psiZ t - psiE22 t) + y.cVel ν t * psiDZ t +
                psiGc t + psiN t + (y.state t).speedE ν ρ * dpsiZ t) t)

/-! ### 3. Corollary `fimiv7:allpairinterface` (paper line 25751) -/

/-- **Corollary `fimiv7:allpairinterface` (Interface with the all-pair burning theorem,
paper line 25751).**
With `𝒜(a) := M₀(a)² β(a)^{2-2p} + (ρ K_+)^p β(a)^{-p}`, `𝒜` has bounded logarithmic
`a`-derivative, `Δ² + B⁻¹ ≤ 𝒜(a)`, the burning density `h_t = h_χ(t)` satisfies the all-pair
moment bound `(fimiv7:nonlinearcost)` for every fixed `q ≥ 0`, and the nonlinear source obeys
the exact identity `(fimiv7:nonlinearsplit)`. -/
def fimiv7_allpairinterface_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    ∃ (Clog σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      (∀ β ≥ βstar,
        let Afn := fun β' => M₀.eval (refA ν β') ^ 2 * β' ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β' ^ (-pExp ρ)
        |deriv Afn β / (Afn β * deriv (refA ν) β)| ≤ Clog) ∧
      ∀ (q : ℕ), ∃ Nq : PosPoly,
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ),
          s₀ ≤ S → βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
          ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
            let ys := y.state s
            let as := ys.a ν
            let Δs := deltaScale M₀ ρ as (y.β s)
            let Bs := ys.B ρ
            let Ss := PF.five (y.β s) hβs
            Δs ^ 2 + Bs⁻¹ ≤
              M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) +
                ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s) ^ (-pExp ρ) ∧
            (∫ t in Icc s₀ S,
              |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
                 let src : H2Space as :=
                   R10.burnSource ν (PF.coupled (y.β s) hβs).prof
                     (R10.toLpOU as (fun x =>
                       (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
                 let out := Ss.splitKernel (s - t) (src, 0)
                 Ss.augYNorm C.M out + ‖out.1‖)) ≤
              (Nq.eval as / as ^ q) * (Δs ^ 2 + Bs⁻¹) ∧
            -- Exact split `(fimiv7:nonlinearsplit)`:
            -- `𝒩_exp(V) + χ ℒ_h(V) = C_r h_χ - [χ 𝒩_exp(Z) - 𝒩_exp(V)] - χ[ℒ_h(Z) - ℒ_h(V)]`
            ∀ x : ℝ,
              let χs := χ (ys.lam ρ * x)
              let E := profEvalE ν (y.β s) x
              let f := profF ν (y.β s) x
              let u := ys.rawZu ν ρ F x
              let v := ys.rawZv ν ρ T x
              let Vu := ys.cutVu ν ρ χ F x
              let Vv := ys.cutVv ν ρ χ T x
              let yh := ys.yh ν x
              let Nexp := fun uu vv =>
                E * ((f + uu) * Real.exp vv - f - uu - f * vv)
              let Lh := fun uu vv =>
                E * (f + uu) * Real.exp vv * (Real.exp (lawQB ρ Bs (yh + vv)) - 1)
              Nexp Vu Vv + χs * Lh Vu Vv =
                √E * burnDensity ν ρ χ F T ys x -
                  (χs * Nexp u v - Nexp Vu Vv) - χs * (Lh u v - Lh Vu Vv)

/-! ### 4. Lemma `fimiv7:phase` (paper line 25850) -/

/-- **Lemma `fimiv7:phase` (Exact phase equation, paper line 25850).**
(1) Under `(H3)`, `b_s` satisfies `(fimiv7:bs)` and `h_s [A + σ(D V) - 2 b (1 - δ_G)] = 𝔥`
(`fimiv7:hs`).
(2) Under `(H1)–(H3)` and `CoarseTube`, there exist fixed polynomials `N_h, N_b, N_em, N_ς : PosPoly`
(independent of all tube constants `C_D, C_Z, C_P, K, K₁, Q_*, X_*`, of `M₀`, and of `S` —
matching step `(iv)` of Section `rc9:mainsec`!) such that for every choice of `M₀, Ng, Nδ, Nn, tp`,
there exist `ϑ_h(β)` with `ϑ_h(β) (C_D(a) + Q_*(a) + K(a)) → 0` as `β → ∞` and `β_*` (independent
of `S`) such that for all `β(s₀) ≥ β_*`:
`|h_s| ≤ N_h(a) C_Z(a) Δ + ϑ_h(β) (C_D(a) + Q_*(a) + K(a)) Δ + N_em(a) (e + μ)`,
`|c| ≤ 2 a |b| + |h_s|`, `|b| ≤ (K(a) + N_b(a) Q_*(a)) Δ`, and
`|c| + |h_s| ≤ N_ς(a) ((C_Z(a) + K(a) + N_b(a) Q_*(a) + C_D(a)) Δ + ε)`. -/
def fimiv7_phase_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (Nh Nb Nem Nς : PosPoly),
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (tp : CoarseTubeParams),
      ∃ (ϑh : ℝ → ℝ) (βstar : ℝ),
        Tendsto (fun β => ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) +
          tp.K.eval (refA ν β))) atTop (𝓝 0) ∧
        βmin ≤ βstar ∧
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ),
          s₀ ≤ S → βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
          ExactGaugeH3 PF ρ χ F T y s₀ S →
          CoarseTube PF ρ C χ M₀ tp F T y s₀ S →
          ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let e := ys.speedE ν ρ
            let μ := ys.mu ν
            let ε := ys.eps ν ρ
            let Δ := deltaScale M₀ ρ a (y.β s)
            let Ss := PF.five (y.β s) hβ
            let hs := deriv y.h s
            let Kb := tp.K.eval a + Nb.eval a * tp.Qstar.eval a
            let ς := (tp.CZ.eval a + Kb + tp.CD.eval a) * Δ + ε
            -- Exact identities `(fimiv7:bs)` and `(fimiv7:hs)`
            (∃ dsigmaU : ℝ,
              deriv (fun t => (y.state t).b) s =
                deriv y.k s +
                  Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
                  Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
                  Ss.sigmaFn (y.sourceGU_u ν ρ χ F T s) (y.sourceGU_v ν ρ χ F T s) +
                  e * dsigmaU ∧
              hs * (ys.A + Ss.sigmaFn (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) -
                  2 * ys.b * (1 - Ss.deltaG)) =
                deriv y.k s +
                  Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
                  Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
                  2 * a * ys.b * Ss.sigmaFn (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) +
                  Ss.sigmaFn
                    (fun x => nonlinExpU ν ρ χ F T ys x +
                      e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
                      μ * ys.cutVu ν ρ χ F x + y.cutResU ν ρ χ F s x)
                    (fun x => nonlinExpV ν ρ χ F T ys x +
                      e * (refF0V ν (y.β s) x - refSdotV ν (y.β s) x) +
                      ε * ys.yh ν x + y.cutResV ν ρ χ T s x) +
                  ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) -
                  ys.b * ε * (1 - Ss.deltaG) + e * dsigmaU) ∧
            -- Bounds `(fimiv7:hsbound)` and consequences
            |hs| ≤ Nh.eval a * tp.CZ.eval a * Δ +
                ϑh (y.β s) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ +
                Nem.eval a * (e + μ) ∧
            |y.cVel ν s| ≤ 2 * a * |ys.b| + |hs| ∧
            |ys.b| ≤ Kb * Δ ∧
            |y.cVel ν s| + |hs| ≤ Nς.eval a * ς

/-! ### 5. Lemma `fimiv7:pinderivative` (paper line 25931) -/

/-- **Lemma `fimiv7:pinderivative` (Parameter derivative of the compact pin, paper line 25931).**
For `wPin` (`IsPinWeight`), `|I_ω(F_a)| ≥ |d₀|/2`, and `sup_{|η|≤1} |Ḟ_{a,v}| ≤ N_F(a) P^{1+θ}`
(`θ ∈ {0, 1}`), `|(P ℓ)^• U| ≤ N(a) P^θ sup_{|η|≤1} |U_v|`; for the constructed reference family,
this holds with `θ = 0`. -/
def fimiv7_pinderivative_statement (ν : ℝ) (wPin : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → IsPinWeight wPin →
  (∀ (θ : ℕ) (NF : PosPoly), θ = 0 ∨ θ = 1 →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ β ≥ βstar,
        let a := refA ν β
        let P := refP ν β
        |R10.pinNormDenom wPin P (profW' ν β)| ≥ 1 / 2 →
        (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |refFaDotV ν β x| ≤ NF.eval a * P ^ (1 + θ)) →
        ∀ (Uu Uv : ℝ → ℝ) (Ssup : ℝ),
          ContinuousOn Uv {x | 0 ≤ x ∧ |etaCoord P x| ≤ 1} →
          (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |Uv x| ≤ Ssup) →
          |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β| ≤
            N.eval a * P ^ θ * Ssup) ∧
  -- For the constructed reference family, `(fimiv7:pindot)` holds unconditionally with `θ = 0`
  (∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
    ∀ β ≥ βstar, ∀ (Uu Uv : ℝ → ℝ) (Ssup : ℝ),
      let a := refA ν β
      let P := refP ν β
      ContinuousOn Uv {x | 0 ≤ x ∧ |etaCoord P x| ≤ 1} →
      (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |Uv x| ≤ Ssup) →
      |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β| ≤ N.eval a * Ssup)

/-! ### 6. Lemma `fimiv7:projected` (paper line 25966) -/

/-- **Lemma `fimiv7:projected` (Exact projected evolution, paper line 25966).**
Along a classical chart trajectory obeying `(H3)`, `R = Q U` satisfies `(fimiv7:Req)`, `k`
satisfies `(fimiv7:keq)` `k' = P (ℓ R - k) = P ℓ W`, and the divided variables `R̄ = R/J`,
`k̄ = k/J`, `W̄ = W/J` satisfy `(fimiv7:divided)`: `R̄' = 𝒜 R̄ + H`, `k̄' = P ℓ W̄ - ε k̄`. -/
def fimiv7_projected_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
    s₀ < S → IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
    (∀ s ∈ Icc s₀ S, βmin ≤ y.β s ∧ 0 < y.τ s ∧ y.τ s < τmax) →
    ExactGaugeH3 PF ρ χ F T y s₀ S →
    ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
      let ys := y.state s
      let P := ys.P ν
      let ε := ys.eps ν ρ
      let J := y.factorJ ν ρ s₀ s
      let Ru := ys.remRu PF ρ χ F T hβ
      let Rv := ys.remRv PF ρ χ F T hβ
      let Wu := ys.filtWu PF ρ χ F T hβ
      let Wv := ys.filtWv PF ρ χ F T hβ
      -- `(fimiv7:keq)`
      HasDerivAt y.k (P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s)) s ∧
      P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s) = P * pinFnAt wPin ν (y.β s) Wu Wv ∧
      -- Divided `k̄` equation in `(fimiv7:divided)`
      HasDerivAt (fun t => y.k t / y.factorJ ν ρ s₀ t)
        (P * pinFnAt wPin ν (y.β s) (fun x => Wu x / J) (fun x => Wv x / J) - ε * (y.k s / J)) s ∧
      -- Pointwise `(fimiv7:Req)` and `(fimiv7:divided)` for `R` and `R̄`
      ∃ (dpsiR : ModeIdx → ℝ) (dphiU dphiV : ModeIdx → ℝ → ℝ),
        let H := dividedH PF ρ χ F T y s₀ s hβ dpsiR dphiU dphiV
        let ha := (PF.coupled (y.β s) hβ).ha
        ∀ x ≥ 0,
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0)
            (linOpPtU ν (y.β s) Ru Rv x + ε * Ru x + J * (ouRep ha H.1 x).re) s ∧
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0)
            (linOpPtV ν (y.β s) Ru Rv x + ε * Rv x + J * (ouRep ha H.2 x).re) s ∧
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)
            (linOpPtU ν (y.β s) (fun z => Ru z / J) (fun z => Rv z / J) x + (ouRep ha H.1 x).re) s ∧
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)
            (linOpPtV ν (y.β s) (fun z => Ru z / J) (fun z => Rv z / J) x + (ouRep ha H.2 x).re) s

/-! ### 7. Lemma `fimiv7:spectral` (paper line 26026) -/

/-- **Lemma `fimiv7:spectral` (Spectral data of `B_s`, paper line 26026).**
At every large profile `β`, the spectrum of `B_s = augLinOp` in `Re z ≥ -a/32` consists solely of
the three simple positive eigenvalues `λ_1, λ_2, λ_f`; `-a` and `-P` are eigenvalues with the
stated eigenvectors `(-F_s, 1)` and `(φ_i - k_i F_s, k_i)`; and for `j ∈ {1, 2, f}`, `Φ_j` and
`Ψ_j` are right eigenvectors and left eigenrows of `B_s` with `Ψ_j Φ_j = 1`, satisfying
`(fimiv7:eigvec)` and `(fimiv7:coordinates)`. -/
def fimiv7_spectral_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Spectrum of `B_s` in `Re z ≥ -a/32` is `{λ_1, λ_2, λ_f}`
      (∀ (u : SemigroupReal.augDom D.ha) (z : ℂ),
        (u : AugSpace a) ≠ 0 → S.augLinOp u = z • (u : AugSpace a) →
        -(a / 32) ≤ z.re → ∃ j ∈ unstableModes, z = (S.eig j : ℂ)) ∧
      -- Eigenvalue `-P` with eigenvector `(-F_s, 1)`
      (∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
          (-(P : ℂ)) • (-(refColAt ν β a), (1 : ℂ))) ∧
      -- Artificial eigenvalue `-a` on the central modes `i ∈ {s, amp}`
      (∀ i ∈ centralModes,
        let ki : ℂ := ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ)
        let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
        ∃ hdom : vec ∈ SemigroupReal.augDom D.ha,
          S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec) ∧
      -- Right eigenvectors `Φ_j` and left eigenrows `Ψ_j` for `j ∈ {1, 2, f}` (`fimiv7:eigvec`)
      (∀ j ∈ unstableModes,
        (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
          S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
        (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
        S.PsiAug j (S.PhiAug j) = 1 ∧
        (∀ W k, S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
        (S.PhiAug j).1 = S.chiX2 j +
          ((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a)

/-! ### 8. Lemma `fimiv7:identification` (paper line 26165) -/

/-- **Lemma `fimiv7:identification` (Identification of the kernel, paper line 26165).**
For a field source `(g, 0)`, the split kernel observation `(W, k, ∂_t k)` of `𝖪_s(·)(g, 0)` has
Fourier transform on the imaginary axis equal to the artificial filtered multiplier
`z ↦ ℳ_𝒜(z) g = (W_g, k_g, z k_g)` (using `R10.filterTriple` with `R_𝒜(z) = (z - 𝒜_s)⁻¹`), so
the prepared and burning `L¹` moments apply to `𝖪_s` in `𝒴_s` and `X_s²`; and for a pair source
`(-F_s j, j)`, the kernel is `1_{t ≥ 0} e^{-P_s t} (-F_s, 1, -P_s) dt + (0, 0, 1) δ₀`. -/
def fimiv7_identification_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Fourier transform identity on the imaginary axis: for every `ξ : ℝ`, `(i ξ - B_s)⁻¹ (g, 0)`
      -- equals `(filterW, filterK)` applied to `(i ξ - 𝒜_s)⁻¹ g`
      (∀ (ξ : ℝ) (g : H2Space a),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg : H2Space a := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
        S.resB z (g, 0) =
          (R10.filterW D.ha wPin P (profW' ν β) (refColAt ν β a) z RAg,
           R10.filterK D.ha wPin P (profW' ν β) z RAg)) ∧
      -- Prepared and burning weighted moments for `𝖪_s` in `𝒴_s` and `X_s²`
      (∀ q : ℕ, ∃ Nq : PosPoly,
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
            S.augYNorm C.M (S.splitKernel t (g, 0))) ≤ Nq.eval a / (P * a ^ q) * ng ∧
          (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
            ‖(S.splitKernel t (g, 0)).1‖) ≤ Nq.eval a / (√P * a ^ q) * ng) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
            S.augYNorm C.M (S.splitKernel t (src, 0))) ≤ Nq.eval a / a ^ q * ‖h‖ ∧
          (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
            ‖(S.splitKernel t (src, 0)).1‖) ≤ Nq.eval a / a ^ q * ‖h‖)) ∧
      -- Pair source kernel `(-F_s, 1)` evolution
      (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
        if 0 < t then (Real.exp (-(P * t)) : ℂ) • (-(refColAt ν β a), 1) else 0)

/-! ### 9. Lemma `fimiv7:pair` (paper line 26249) -/

/-- **Lemma `fimiv7:pair` (Pair response, direct term, and first moment, paper line 26249).**
For the pair source `(-F_s E_{st}, E_{st})`, the causal response is `k_pair(t) = ∫_{-∞}^t e^{-P_s(t-r)} E_{sr} dr`,
`W_pair = -F_s k_pair`, `k'_pair = E_{st} - P_s k_pair` with direct atom `E_{ss} = -ε_s k̄_s`;
under `(T2)`, `(T4)`, and `fimiv7:pinderivative` with exponent `θ ∈ {0, 1}`, `(fimiv7:Ebound)`
and `(fimiv7:paircost)` hold, and separated times `|a_t - a_s| > 1` contribute at most
`N(a_s) P_s^{-J'} Δ_s` for any fixed `J'`. -/
def fimiv7_pair_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (θ : ℕ) (M₀ Ng : PosPoly) (tp : CoarseTubeParams) (J' : ℝ),
    (θ = 0 ∨ θ = 1) → 0 ≤ J' →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ),
        s₀ ≤ S → βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        CoarseTube PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ _hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let es := ys.speedE ν ρ
          let εs := ys.eps ν ρ
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Est := fun t =>
            if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0
          let kpair := ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * Est r
          let WpairU := fun x => -(refFaU ν (y.β s) x * kpair)
          let WpairV := fun x => -(refFaV ν (y.β s) x * kpair)
          let kpair' := Est s - Ps * kpair
          -- Direct atom
          Est s = -(εs * (y.k s / y.factorJ ν ρ s₀ s)) ∧
          -- `(fimiv7:Ebound)` for nearby `t` (`|a_t - a_s| ≤ 1`)
          (∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 →
            |Est t| ≤ N.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs +
              (y.state t).eps ν ρ * tp.K.eval (refA ν (y.β t)) *
                deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ∧
          -- `(fimiv7:paircost)`
          y0FnNorm as Ps C.M (profEvalE ν (y.β s)) WpairU WpairV + |kpair| + |kpair'| ≤
            N.eval as * (es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as + εs * tp.K.eval as) * Δs +
              N.eval as * Ps ^ (-J') * Δs

/-! ### 10. Lemma `fimiv7:Farow` (paper line 26308) -/

/-- **Lemma `fimiv7:Farow` (Undifferentiated `F_a` source at one profile, paper line 26308).**
At profile `β`: `𝒜 F_a = 2 a F_a + D_F` (`D_F = 2 μ F_0 - ∑_{i ∈ {s,amp}} (λ_i + a) d_i φ_i`),
`(fimiv7:Faresolvent)` `R_𝒜(z) F_a = (F_a + R_𝒜(z) D_F)/(z - 2a)`, weighted moments of the kernel
of `(F_a, 0)` are `N_q(a)/a^q` in `𝒴` and `N_q(a) P / a^q` in `X²`, and along any nearby path
replacing `F_{a,t}` by `F_{a,s}` or `Q_t F_t` by `Q_s F_s` obeys the stated two-sided and causal
cost bounds. -/
def fimiv7_Farow_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    -- Algebraic and resolvent identities at one profile
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let DF : H2Space a := ((2 * μ : ℝ) : ℂ) • F0 -
        ∑ i ∈ centralModes, (((S.eig i + a : ℝ) : ℂ) * S.psi i Fa) • (S.phi i : H2Space a)
      S.artOp ⟨Fa, S.hFa_dom⟩ = ((2 * a : ℝ) : ℂ) • Fa + DF ∧
      ∀ (ξ : ℝ),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg := fun g : H2Space a => (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • Fa
        RAg Fa = (z - (2 * a : ℂ))⁻¹ • (Fa + RAg DF)) ∧
    -- Kernel weighted moments for `(F_a, 0)` in `𝒴` and `X²`
    (∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
          S.augYNorm C.M (S.splitKernel t (Fa, 0))) ≤ Nq.eval a / a ^ q ∧
        (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
          ‖(S.splitKernel t (Fa, 0)).1‖) ≤ Nq.eval a * P / a ^ q) ∧
    -- Nearby path costs for `γ(t) F_{a,t}` and `γ(t) Q_t F_{a,t}` (both two-sided and causal)
    (∀ (M₀ Ng : PosPoly), ∃ (N : PosPoly) (β1 : ℝ), βstar ≤ β1 ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ) (γ : ℝ → ℝ) (γstar : ℝ),
        s₀ ≤ S → β1 ≤ y.β s₀ →
        (∀ t ∈ Icc s₀ S, βmin ≤ y.β t ∧ |γ t| ≤ γstar) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let es := (y.state s).speedE ν ρ
          let μs := refMu ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let nearSet := {t ∈ Icc s₀ S | |refA ν (y.β t) - as| ≤ 1}
          let diffF := fun t =>
            let Ft : H2Space as :=
              (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)),
               R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ)))
            ((γ t : ℝ) : ℂ) • (Ft - refColAt ν (y.β s) as)
          let diffQF := fun t =>
            if ht : βmin ≤ y.β t then
              let St := PF.five (y.β t) ht
              let QFt : H2Space as :=
                (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
                  St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
                  St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
                 R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
                  St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
                  St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
              ((γ t : ℝ) : ℂ) • (QFt - Ss.projComp (refColAt ν (y.β s) as))
            else 0
          -- Two-sided and causal costs for `F_t - F_s` and `Q_t F_t - Q_s F_s`
          (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0))) ≤
            N.eval as * es * Ps * γstar ∧
          (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖) ≤
            N.eval as * es * Ps ^ (3 / 2 : ℝ) * γstar ∧
          (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) ≤
            N.eval as * (es * Ps + μs * √Ps) * γstar ∧
          (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
            N.eval as * (es * Ps ^ (3 / 2 : ℝ) + μs * Ps) * γstar ∧
          (∫ t in nearSet, Ss.augYNorm C.M (Ss.causalKernel (s - t) (diffQF t, 0))) ≤
            N.eval as * (es * Ps + μs * √Ps) * γstar ∧
          (∫ t in nearSet, ‖(Ss.causalKernel (s - t) (diffQF t, 0)).1‖) ≤
            N.eval as * (es * Ps ^ (3 / 2 : ℝ) + μs * Ps) * γstar)

/-! ### 11. Lemma `fimiv7:P32` (paper line 26420) -/

/-- **Lemma `fimiv7:P32` (`P^{3/2}`-prepared fields, paper line 26420).**
For fixed `H ≥ 0`, `J ≥ 5/4`, and sufficiently large hot cut `K`:
(1) `(fimiv7:P32profiles)`: `‖F_0 / P^{3/2}‖_𝒢 + ‖Ṡ / P^{3/2}‖_𝒢 + ‖(0, y_h) / P^{3/2}‖_𝒢 ≤ N(a)`;
(2) `(fimiv7:P32fields)`: under `(H1)–(H3)` and `CoarseTube`,
`‖V/(P^{3/2}Δ)‖_𝒢 + ‖E_{11}V/(P^{3/2}Δ)‖_𝒢 + ‖W/(P^{3/2}Δ)‖_𝒢 + ‖R/(P^{3/2}Δ)‖_𝒢 ≤ N(a)(1 + Q_* + K)`;
(3) each field has the global polynomial envelope `N(a) P² (1 + x)²` times its amplitude. -/
def fimiv7_P32_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (Nprof : PosPoly) (β0 : ℝ), βmin ≤ β0 ∧
    (∀ β ≥ β0, ∀ h : ℝ, |h| ≤ 1 →
      let a := refA ν β
      let P := refP ν β
      let P32 := P ^ (3 / 2 : ℝ)
      let yh := fun x => profW ν β x - (calW β + 2 * h)
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P32) (fun _ => 0) +
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P32)
          (fun x => refSdotV ν β x / P32) +
        prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => yh x / P32) ≤
        Nprof.eval a ∧
      ∀ x ≥ 0, |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |yh x| ≤
        Nprof.eval a * P ^ 2 * (1 + x) ^ 2) ∧
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (tp : CoarseTubeParams),
      ∃ (N : PosPoly) (βstar : ℝ), β0 ≤ βstar ∧
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ),
          s₀ ≤ S → βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
          ExactGaugeH3 PF ρ χ F T y s₀ S →
          CoarseTube PF ρ C χ M₀ tp F T y s₀ S →
          ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let sc := P ^ (3 / 2 : ℝ) * Δ
            let Vu := ys.cutVu ν ρ χ F
            let Vv := ys.cutVv ν ρ χ T
            let Wu := ys.filtWu PF ρ χ F T hβ
            let Wv := ys.filtWv PF ρ χ F T hβ
            let Ru := ys.remRu PF ρ χ F T hβ
            let Rv := ys.remRv PF ρ χ F T hβ
            prepFnNorm a P C.H C.Jsp C.Kin (fun x => Vu x / sc) (fun x => Vv x / sc) +
              prepFnNorm a P C.H C.Jsp C.Kin (fun x => Vu x / sc) (fun _ => 0) +
              prepFnNorm a P C.H C.Jsp C.Kin (fun x => Wu x / sc) (fun x => Wv x / sc) +
              prepFnNorm a P C.H C.Jsp C.Kin (fun x => Ru x / sc) (fun x => Rv x / sc) ≤
              N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a) ∧
            ∀ x ≥ 0, |Vu x| + |Vv x| + |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤
              N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a) * P ^ 2 * Δ * (1 + x) ^ 2

/-! ### 12. Lemma `fimiv7:cutprepared` (paper line 26535) -/

/-- **Lemma `fimiv7:cutprepared` (The cutoff residual is a prepared source, paper line 26535).**
Under `(H2)` with hot fuel gradient annulus envelope `|u_x| ≤ N P^m (1 + x)^{m₁}` for `m₁ < J + 1`,
for every fixed `H' > 0`, `‖ℐ_cut‖_{𝒢^{H, J, K_in}} ≤ P^{-H'}` for large `β₀`. -/
def fimiv7_cutprepared_statement (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngrad : PosPoly) (Cstar S0 Ccap m m1 H' : ℝ),
    0 ≤ m1 → m1 < C.Jsp + 1 → 0 < H' →
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ),
        s₀ ≤ S → βstar ≤ y.β s₀ →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        (∀ s ∈ Icc s₀ S, ∀ x ∈ Icc ((y.state s).Xi ρ C.R) (2 * (y.state s).Xi ρ C.R),
          |deriv ((y.state s).rawZu ν ρ F) x| ≤
            Ngrad.eval ((y.state s).a ν) * (y.state s).P ν ^ m * (1 + x) ^ m1) →
        ∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU ν ρ χ F s) (y.cutResV ν ρ χ T s) ≤ ((y.state s).P ν) ^ (-H')

/-! ### 13. Theorem `fimiv7:interior` (paper line 26625) -/

/-- **Theorem `fimiv7:interior` (Conditional interior estimate, uniform in the horizon,
paper line 26625).**
Under `(H1)–(H3)`, `CoarseTube`, and `fimiv7:cutprepared`, with `ϑ(β) → 0` given by
`interiorTheta` (`fimiv7:theta`), for every `s ∈ [s₀, S]`,
`J(s) ‖∫_{s₀}^S 𝖪_s(s - t) 𝔉_s(t) dt‖_{𝒴_s} ≤ ϑ(β_s) ℭ Δ_s` (`fimiv7:interiorY`) and
`J(s) ‖∫_{s₀}^S 𝖪_s^W(s - t) 𝔉_s(t) dt‖_{X_s²} ≤ ϑ(β_s) ℭ P_s Δ_s` (`fimiv7:interiorX`),
with polynomials and thresholds independent of `S`, `s₀`, and the trajectory. -/
def fimiv7_interior_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      (Tendsto (fun β =>
          let y0 : ChartState := ⟨β, C.Kminus, 0, 0, 0⟩
          interiorTheta ν ρ M₀ Nθ H' y0) atTop (𝓝 0)) ∧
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
            ∫ t in Icc s₀ S,
              if ht : βmin ≤ y.β t then
                Ss.splitKernel (s - t) (frozenForcingF PF ρ χ F T y s₀ s t ht (HJ_u s t) (HJ_v s t))
              else 0
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDeriv : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK'
          Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs ∧
          Js * ‖intOut.1‖ ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Ps * Δs

/-! ### 14. Lemma `fimiv7:residues` (paper line 26734) -/

/-- **Lemma `fimiv7:residues` (Observed products of unstable columns and rows,
paper line 26734).**
At one profile, `(fimiv7:frameres)` and `(fimiv7:fastres)`:
`‖Φ_j Ψ_j(·, 0)‖_{𝒢 → 𝒴} ≤ N(a)/P`, `‖Φ_j Ψ_j(C_r ·, 0)‖_{X → 𝒴} ≤ N(a)` for `j ∈ {1, 2}`;
`‖Φ_f Ψ_f(·, 0)‖_{𝒢 → 𝒴} ≤ N(a) P`, `‖Φ_f Ψ_f(C_r ·, 0)‖_{X → 𝒴} ≤ N(a) P²`;
and the explicit consequences for `|ψ_j(g)| (‖χ_j‖_{Y₀} + |ℓ φ_j| + λ_j |k_j|)` and
`|ψ_j(C_r h)| (...)`. -/
def fimiv7_residues_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ) (h : HSpace a),
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        let Crh := R10.burnSource ν D.prof h
        -- Frame modes `j ∈ {1, 2}` (`fimiv7:frameres`)
        (∀ j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx),
          let obsPhi := R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) +
            |S.pinCoeff j| + |S.eig j * S.kMode j|
          S.augYNormWithDeriv C.M (S.PsiAug j (g, 0) • S.PhiAug j)
              ((S.eig j : ℂ) * S.PsiAug j (g, 0) * (S.kMode j : ℂ)) ≤ N.eval a / P * ng ∧
          S.augYNormWithDeriv C.M (S.PsiAug j (Crh, 0) • S.PhiAug j)
              ((S.eig j : ℂ) * S.PsiAug j (Crh, 0) * (S.kMode j : ℂ)) ≤ N.eval a * ‖h‖ ∧
          ‖S.psi j g‖ * obsPhi ≤ N.eval a / P * ng ∧
          ‖S.psi j Crh‖ * obsPhi ≤ N.eval a * ‖h‖) ∧
        -- Fast mode `f` (`fimiv7:fastres`)
        S.augYNormWithDeriv C.M (S.PsiAug .fast (g, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (g, 0) * (S.kMode .fast : ℂ)) ≤
          N.eval a * P * ng ∧
        S.augYNormWithDeriv C.M (S.PsiAug .fast (Crh, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (Crh, 0) * (S.kMode .fast : ℂ)) ≤
          N.eval a * P ^ 2 * ‖h‖

/-! ### 15. Lemma `fimiv7:reduced` (paper line 26785) -/

/-- **Lemma `fimiv7:reduced` (Observed reduced resolvent at `λ_1, λ_2`, paper line 26785).**
For `j ∈ {1, 2}` and `|z - λ_j| ≤ ε a / 2`, the reduced resolvent `(z - 𝓛)⁻¹ (I - Π_j)`
satisfies `(fimiv7:reducedbound)` (`‖Q_p (z - 𝓛)⁻¹ (I - Π_j) g‖_{Y₀} + |ℓ (z - 𝓛)⁻¹ (I - Π_j) g| ≤
N(a) P⁻¹ ‖g‖_𝒢`, `‖(z - 𝓛)⁻¹ (I - Π_j)‖_{X² → X²} ≤ N(a)`), and
`‖Q_p Π_j g‖_{Y₀} + |ℓ Π_j g| ≤ N(a) P⁻¹ ‖g‖_𝒢`. -/
def fimiv7_reduced_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (ε : ℝ) (N : PosPoly) (βstar : ℝ), 0 < ε ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx),
        let Pij := rieszP D.res (S.eig j : ℂ) (S.rad j)
        let Qj := ContinuousLinearMap.id ℂ (H2Space a) - Pij
        ∀ (z : ℂ), ‖z - (S.eig j : ℂ)‖ ≤ ε * a / 2 →
          z ∈ nonEig D.linOp →
          let Rred := D.res z * Qj
          ‖Rred‖ ≤ N.eval a ∧
          ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
            (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
            (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
            let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
            R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Rred g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (Rred g)‖ ≤ N.eval a * P⁻¹ * ng ∧
            R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Pij g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (Pij g)‖ ≤ N.eval a * P⁻¹ * ng

/-! ### 16. Corollary `fimiv7:lambda2` (paper line 26822) -/

/-- **Corollary `fimiv7:lambda2` (Structure of the `λ_2` column, paper line 26822).**
In the normalization `ψ_2(F_a) = 1` (i.e. `φ̃_2 = Π_2 F_a`), `φ̃_2 = F_a + ϱ_2` satisfies
`(fimiv7:rho2)` and `(fimiv7:Phi2)`:
`ϱ_2 = -(I - Π_2) F_a = 2 μ (2 a - 𝓛)⁻¹ (I - Π_2) F_0`, `‖ϱ_2‖_{X²} ≤ N(a) μ P`,
`‖Q_p ϱ_2‖_{Y₀} + |ℓ ϱ_2| ≤ N(a) μ √P`, `|ℓ φ̃_2 - 1| ≤ N(a) μ √P`, `‖χ̃_2‖_{Y₀} ≤ N(a) μ √P`,
`‖Φ̃_2‖_𝒴 ≤ N(a) a`, and `λ_2 k̃_2 / (2 a) → 1`. -/
def fimiv7_lambda2_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
      let phi2t := Pi2 Fa
      let rho2 := phi2t - Fa
      let c2t := (R10.pinX D.ha wPin P (profW' ν β) phi2t).re
      let chi2t := R10.pinProj D.ha wPin P (profW' ν β) Fa phi2t
      let k2t := P * c2t / (S.eig .frame2 + P)
      let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
      -- `(fimiv7:rho2)`
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) ((ContinuousLinearMap.id ℂ (H2Space a) - Pi2) F0))) ∧
      ‖rho2‖ ≤ N.eval a * μ * P ∧
      R10.y0Norm D.ha D.prof P C.M (R10.pinProj D.ha wPin P (profW' ν β) Fa rho2) +
        ‖R10.pinX D.ha wPin P (profW' ν β) rho2‖ ≤ N.eval a * μ * √P ∧
      |c2t - 1| ≤ N.eval a * μ * √P ∧
      R10.y0Norm D.ha D.prof P C.M chi2t ≤ N.eval a * μ * √P ∧
      -- `(fimiv7:Phi2)`
      S.augYNormWithDeriv C.M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ N.eval a * a) ∧
    (∀ ε > 0, ∃ β1 ≥ βstar, ∀ β (hβ : βmin ≤ β), β1 ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let phi2t := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2) (refColAt ν β a)
      let c2t := (R10.pinX D.ha wPin P (profW' ν β) phi2t).re
      let k2t := P * c2t / (S.eig .frame2 + P)
      |S.eig .frame2 * k2t / (2 * a) - 1| ≤ ε)

/-! ### 17. Proposition `fimiv7:unstableODE` (paper line 26881) -/

/-- **Proposition `fimiv7:unstableODE` (Exact unstable equations and stable representation,
paper line 26881).**
For `ζ_j(t) = Ψ_j^{(t)}((W̄, k̄)(t)) = ψ_j^{(t)}(R̄_t)` (`j ∈ {1, 2, f}`):
`(fimiv7:zetaODE)` `ζ_j' = λ_j ζ_j + ψ_j(H_t) + e_t ψ̇_j(R̄_t)`,
`(fimiv7:rowderivative)` `ψ̇_j(R̄) = -γ_j ζ_j + ψ_j(𝓛̇ S_j R̄)`,
and `(fimiv7:split)`
`(W̄, k̄)(s) = e^{B_s(s-s₀)} P_s^- (W̄, k̄)(s₀) + ∫_{s₀}^s e^{B_s(s-t)} P_s^- 𝔉_s(t) dt + ∑_j ζ_j(s) Φ_j^{(s)}`. -/
def fimiv7_unstableODE_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ)
    (dpsiR : ℝ → ModeIdx → ℝ) (dphiU dphiV : ℝ → ModeIdx → ℝ → ℝ)
    (HJ_u HJ_v : ℝ → ℝ → ℝ → ℝ),
    s₀ < S → IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
    (∀ s ∈ Icc s₀ S, βmin ≤ y.β s ∧ 0 < y.τ s ∧ y.τ s < τmax) →
    ExactGaugeH3 PF ρ χ F T y s₀ S →
    ∀ s ∈ Ioo s₀ S, ∀ hβs : βmin ≤ y.β s,
      let ys := y.state s
      let as := ys.a ν
      let Ss := PF.five (y.β s) hβs
      let zeta := fun j t =>
        if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j
            (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
        else 0
      let barState := fun t =>
        if ht : βmin ≤ y.β t then
          let Jt := y.factorJ ν ρ s₀ t
          let Wx : H2Space as :=
            (R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
             R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ)))
          (Wx, ((y.k t / Jt : ℝ) : ℂ))
        else (0, 0)
      -- `(fimiv7:zetaODE)` and `(fimiv7:rowderivative)` for `j ∈ {1, 2, f}`
      (∀ j ∈ unstableModes,
        ∃ (γj LdotSjR : ℝ),
          HasDerivAt (zeta j)
            (Ss.eig j * zeta j s +
              (Ss.psi j (dividedH PF ρ χ F T y s₀ s hβs (dpsiR s) (dphiU s) (dphiV s))).re +
              ys.speedE ν ρ * (-(γj * zeta j s) + LdotSjR)) s) ∧
      -- `(fimiv7:split)`
      barState s =
        Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)) +
        (∫ t in Icc s₀ s,
          if ht : βmin ≤ y.β t then
            Ss.causalKernel (s - t) (frozenForcingF PF ρ χ F T y s₀ s t ht (HJ_u s t) (HJ_v s t))
          else 0) +
        ∑ j ∈ unstableModes, ((zeta j s : ℝ) : ℂ) • Ss.PhiAug j

/-! ### 18. Lemma `fimiv7:initial` (paper line 26920) -/

/-- **Lemma `fimiv7:initial` (Comparison of the initial and moving scales, paper line 26920).**
Under the chart bounds `(H1)`, for each fixed `b > 0` and all sufficiently large `β₀`,
`Δ(s₀) J(s) exp(-b a_s (s - s₀)) ≤ Δ(s)` for all `s ∈ [s₀, S]`. -/
def fimiv7_initial_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  ∀ (M₀ Ng : PosPoly) (b : ℝ), 0 < b →
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ),
        s₀ ≤ S → βstar ≤ y.β s₀ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ S →
        ∀ s ∈ Icc s₀ S,
          deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) *
            y.factorJ ν ρ s₀ s * Real.exp (-(b * refA ν (y.β s) * (s - s₀))) ≤
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)

end ThermoBlowup.Dyn
