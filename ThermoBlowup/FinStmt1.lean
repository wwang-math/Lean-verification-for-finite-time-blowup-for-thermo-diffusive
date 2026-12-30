/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track 0 (Part 1): Repaired Seam Statements and `KernelWindow`

Defines the repaired seam statements shared by Tracks K, M, S, C, D, G, T, F, E, A, B, Z
(`SEAMS.md` items S1–S8, S12; `TRACK_0_statements.md` items 1–7, 9), together with the
one-line implication lemmas where provable:

1. **S1 (`filteredprepv6_theorem_final_statement`)**: `filteredprepv6_theorem_statement'` with
   `pExp ρ < ν⁻¹`, `22 + 220 * (C.H + 10) ≤ C.Kin`, and the three initial hot derivative
   hypotheses of `DynV7.rawprepv5_theorem_statement''`.
2. **S2 & S8 (`CutResSmallOn'`, `fimiv7_cutprepared_final_statement`)**:
   `CutResSmallOn'` adds `IsPrepFinite` and the uniform quartic envelope on `cutResU'/V'`,
   and `fimiv7_cutprepared_final_statement` aligns `fimiv7:cutprepared` with
   `DynCutPrepared.fimiv7_cutprepared_chart` (`20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`
   and the three S1 initial hot derivative bounds).
3. **S4 (`allpairv4_kernel_final`, `trajsourcev6_theorem_final_statement`,
   `trajsourcev6_difference_final_statement`, `fimiv7_allpairinterface_final_statement`)**:
   adds `IsPrepFinite` to the prepared branches so `prepFnNorm` never produces junk `sSup = 0`.
4. **S5 (`prelowv4_circle_final`, `fimiv7_reduced_final_statement`,
   `fimiv7_lambda2_final_statement`)**: adds `IsPrepFinite` to the prepared circle/reduced bounds.
5. **S6 (`artificialv4_fullkernel_final`, `fimiv7_identification_final_statement`,
   `fimiv7_identification_full_final_statement`, `fimiv7_residues_final_statement`)**:
   adds `IsPrepFinite` to every universally quantified prepared input `g`.
6. **S7 (`IsNegligible'`, `InitFormI0'`, `ct17_norms`, `ct17_moments_final`, `ct17_transfer_diff`,
   `ct17_negligible_final`)**: repairs `IsNegligible` (adding `MemLp` of `(ρu, ρv)` and
   measurability + `IsPrepFinite` + `ouRep` a.e. identification of `res = (λ_* - 𝒜_β) ρ`) and
   splits `Need.ct17_transfer_and_moments` cleanly into its four per-track parts.
7. **Item 9 (`central_impulse_moments`, `KernelWindow`)**: packages all 10 uniform-window kernel
   facts with `0 < ε` quantified *before* `ν`, `Φ : FinalData ν wPin`, and `C : CutsData` (S9).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynV4
import ThermoBlowup.DynVI_5
import ThermoBlowup.DynVIIA3
import ThermoBlowup.DynVIIA5
import ThermoBlowup.DynVIIA9
import ThermoBlowup.DynVIIB1
import ThermoBlowup.DynVIIB4a1

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. S1: Repaired `filteredprepv6:theorem` (`filteredprepv6_theorem_final_statement`) -/

/-- **Repaired Theorem `filteredprepv6:theorem` (SEAMS S1, paper line 24679).**
Exact copy of `DynStmtR3.filteredprepv6_theorem_statement'` adding `pExp ρ < ν⁻¹`,
`22 + 220 * (C.H + 10) ≤ C.Kin`, and replacing the false coarse initial hot fuel gradient
hypothesis with the three paper initial hot derivative hypotheses of
`DynV7.rawprepv5_theorem_statement''`. -/
def filteredprepv6_theorem_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  pExp ρ < ν⁻¹ → 22 + 220 * (C.H + 10) ≤ C.Kin → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi Nd : PosPoly) (Cstar CF S0 Ccap : ℝ),
    0 < Cstar → 0 < CF → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          (∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let B := ys.B ρ
            let Δ := deltaScale M₀ ρ a (y.β s)
            let δ := Nδ.eval a * Δ
            let bh := cutPoint C.Kh P
            (∀ x ∈ stripSet P C.M,
              |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
            (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
              let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
              ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
              -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
              ys.rawZv ν ρ T x ≤ 2 * δ) ∧
            (∀ X : ℝ, ys.q * ν * F (y.τ s) X ≤ CF * y.β s)) →
          (∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
            let ys₀ := y.state s₀
            let a₀ := ys₀.a ν
            let P₀ := ys₀.P ν
            let μ₀ := ys₀.mu ν
            let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
            gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
            gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) →
          (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
            |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
              Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
                deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
          (let ys₀ := y.state s₀
           let a₀ := ys₀.a ν
           let P₀ := ys₀.P ν
           let B₀ := ys₀.B ρ
           let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
           let δ₀ := Nδ.eval a₀ * Δ₀
           let bh₀ := cutPoint C.Kh P₀
           (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
           (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
             |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
           (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
             let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
             |deriv (ys₀.fullFuel ν ρ F) x| ≤
               Ngi.eval a₀ * (P₀ + a₀ * x) *
                 (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let μ := ys.mu ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let Qcoef := |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|
            let d := ys.gaugeG PF ρ χ F T hβ
            let frakB := 1 + Qcoef / (P * Δ) + P * |d| / Δ
            let Vu := ys.cutVu ν ρ χ F
            let Vv := ys.cutVv ν ρ χ T
            let Wu := ys.filtWu PF ρ χ F T hβ
            let Wv := ys.filtWv PF ρ χ F T hβ
            let DWu := dilOp Wu
            let DWv := dilOp Wv
            let gu := fun x => DWu x / (P * Δ)
            let gv := fun x => DWv x / (P * Δ)
            prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N.eval a * frakB ∧
            x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
              Nq.eval a * frakB / √P ∧
            (∀ x ≥ 0, |gu x| + |gv x| ≤ N.eval a * frakB * (1 + x) ^ 4) ∧
            √(xTildeNorm a Wu ^ 2 + xTildeNorm a Wv ^ 2) ≤
              N.eval a * (P * Δ + Qcoef + P * |d|) ∧
            (∀ x ≥ 0, |Wu x| + |Wv x| ≤ N.eval a * (P * Δ + Qcoef + P * |d|) * (1 + x) ^ 2) ∧
            y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv ≤
              y0FnNorm a P C.M (profEvalE ν (y.β s)) Vu Vv +
                N.eval a * Qcoef / P + N.eval a * P * |d| ∧
            (|d| ≤ Nd.eval a * Δ / P →
              xNuMass a ν DWu ≤ N.eval a * μ * P * Δ ∧
              xNuNorm a ν DWu ≤ N.eval a * √μ * P * Δ)

/-! ### 2. S2 & S8: `CutResSmallOn'` and repaired `fimiv7:cutprepared` -/

/-- **Strengthened cutoff-residual smallness `(R10)` (SEAMS S2, S8, S12)**:
bundles `CutResSmallOn` (`prepFnNorm ≤ P^{-H'}`) with `IsPrepFinite` and the uniform quartic
polynomial envelope `|cutResU'| + |cutResV'| ≤ Ncut(a) P^4 (1 + x)^4` required by
`fimiv7_interior_statement''` (`DynVIIA9`) and `trajsourcev6_theorem_final_statement` (S4). -/
def CutResSmallOn' (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (H' : ℝ) (Ncut : PosPoly)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s₁ : ℝ) : Prop :=
  CutResSmallOn ν ρ C χ H' F T y I s₀ s₁ ∧
  ∀ s ∈ Icc s₀ s₁,
    IsPrepFinite ((y.state s).P ν) C.Jsp C.Kin
      (y.cutResU' ν ρ χ F T I s) (y.cutResV' ν ρ χ F T I s) ∧
    ∀ x ≥ 0,
      |y.cutResU' ν ρ χ F T I s x| + |y.cutResV' ν ρ χ F T I s x| ≤
        Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ 4

lemma CutResSmallOn'.toCutResSmallOn {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {H' : ℝ} {Ncut : PosPoly} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {I : Set ℝ} {s₀ s₁ : ℝ}
    (h : CutResSmallOn' ν ρ C χ H' Ncut F T y I s₀ s₁) :
    CutResSmallOn ν ρ C χ H' F T y I s₀ s₁ := h.1

/-- **Repaired Lemma `fimiv7:cutprepared` (SEAMS S2, S8, paper line 26535).**
Aligns `DynStmtR4.fimiv7_cutprepared_statement'` with `DynCutPrepared.fimiv7_cutprepared_chart`:
- requires the hot cut condition `20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`,
- replaces the coarse initial hot fuel gradient bound with the three S1 initial hot derivative
  bounds of `rawprepv5_theorem_statement''` (avoiding `ContinuousOn (dSpace F/T)` up to `τ = 0`),
- returns `Ncut : PosPoly` and full `CutResSmallOn'` (prepared smallness, `IsPrepFinite`, and
  uniform quartic polynomial envelope) on `[s₀, S]`. -/
def fimiv7_cutprepared_final_statement (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh →
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi : PosPoly) (Cstar S0 Ccap H' : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H' →
    ∃ (Ncut : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let bh := cutPoint C.Kh P
          ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            0 ≤ ys.fullFuel ν ρ F x ∧
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
            -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
            ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x))) →
        (let ys₀ := y.state s₀
         let a₀ := ys₀.a ν
         let P₀ := ys₀.P ν
         let B₀ := ys₀.B ρ
         let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
         let δ₀ := Nδ.eval a₀ * Δ₀
         let bh₀ := cutPoint C.Kh P₀
         (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
         (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
           |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
         (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
           let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
           |deriv (ys₀.fullFuel ν ρ F) x| ≤
             Ngi.eval a₀ * (P₀ + a₀ * x) *
               (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) →
        CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ S) s₀ S

/-! ### 3. S4: Repaired `allpairv4_kernel`, `trajsourcev6:*`, and `fimiv7:allpairinterface` -/

/-- **Repaired `Dyn.VI.Need.allpairv4_kernel` (SEAMS S4, S12)**:
adds `IsPrepFinite Ps C.Jsp C.Kout gu gv` to the prepared operator bound (matching
`DynPF7.canonPF_allpairv4_kernel_VI5_of_isPrepFinite` verbatim). -/
def allpairv4_kernel_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (cKer βKer : ℝ) (Nprep Nburn Nord : ℕ → PosPoly),
    0 < cKer ∧ βmin ≤ βKer ∧
    ∀ (β : ℝ) (hβ : βmin ≤ β), βKer ≤ β →
      let as := refA ν β
      let Ps := refP ν β
      let Es := profEvalE ν β
      let Ds := PF.coupled β hβ
      let Ss := PF.five β hβ
      ∃ (KprepY KprepX Kburn Kord : ℝ → ℝ),
        (∀ T, 0 ≤ KprepY T ∧ 0 ≤ KprepX T ∧ 0 ≤ Kburn T ∧ 0 ≤ Kord T) ∧
        -- Prepared operator bounds (`𝒢_s^{H, J, K_out}` → `𝒴_s` and `X_s²`), guarded by `IsPrepFinite`
        (∀ (T : ℝ) (gu gv : ℝ → ℝ),
          AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
          IsPrepFinite Ps C.Jsp C.Kout gu gv →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) ≤
            KprepY T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ∧
          ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            KprepX T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv) ∧
        -- Burning operator bound (`C_{r,s} = (-1, L) √E_s` → `𝒴_s` and `X_s²`)
        (∀ (T : ℝ) (r : ℝ → ℝ),
          AEStronglyMeasurable r (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => ((√(Es x))⁻¹ * r x) ^ 2 * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (-(r x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            Kburn T * xNorm as (fun x => (√(Es x))⁻¹ * r x)) ∧
        -- Ordinary `X²` operator bound (`X_s²` → `𝒴_s` and `X_s²`)
        (∀ (T : ℝ) (gu gv : ℝ → ℝ),
          AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            Kord T * x2Norm as gu gv) ∧
        -- Form-domain regularity of split kernel outputs
        (∀ (T : ℝ) (src : H2Space as), R10.pairFormDomain Ds.ha (Ss.splitKernel T (src, 0)).1) ∧
        -- Weighted time moments
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ≤ (Nprep q).eval as / (Ps * as ^ q)) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ≤ (Nprep q).eval as / as ^ q) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ≤ (Nburn q).eval as / as ^ q) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ≤ (Nord q).eval as * Ps / as ^ q) ∧
        -- Measurability of frozen-kernel norm integrands
        (∀ (s₀ s₁ s : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
          s₀ < s₁ → s ∈ Icc s₀ s₁ →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu)) →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv)) →
          (∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => (Gu t x ^ 2 + Gv t x ^ 2) * gw as x) (Ioi 0)) →
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            Ss.augYNorm C.M (Ss.splitKernel (s - t) (src, 0))) (volume.restrict (Icc s₀ s₁)) ∧
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            ‖(Ss.splitKernel (s - t) (src, 0)).1‖) (volume.restrict (Icc s₀ s₁)))

lemma allpairv4_kernel_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : Dyn.VI.Need.allpairv4_kernel PF C) : allpairv4_kernel_final PF C := by
  obtain ⟨cKer, βKer, Nprep, Nburn, Nord, hc, hβ, hall⟩ := h
  refine ⟨cKer, βKer, Nprep, Nburn, Nord, hc, hβ, fun β hβm hβk => ?_⟩
  obtain ⟨KY, KX, KB, KO, hnn, hp, hb, ho, hdom, m1, m2, m3, m4, hm⟩ := hall β hβm hβk
  exact ⟨KY, KX, KB, KO, hnn, fun T gu gv h1 h2 h3 _ => hp T gu gv h1 h2 h3,
    hb, ho, hdom, m1, m2, m3, m4, hm⟩

/-- **Repaired Theorem `trajsourcev6:theorem` (SEAMS S4, S12, paper line 25085)**:
`DynVI_5.trajsourcev6_theorem_gen_statement` with `IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t)`
added in the prepared branch (ruling out infinite hot seminorms when `m > C.Jsp`). -/
def trajsourcev6_theorem_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ →
  ∀ (k Cv CA Mexp : ℝ) (m : ℕ) (N : PosPoly), 0 ≤ k → 0 < Cv → 0 ≤ CA → 0 ≤ Mexp →
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          Dyn.V.IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
          -- (1) Prepared inputs (guarded by `IsPrepFinite`)
          (∀ (Gu Gv : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
              prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
                N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
              let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
              IntegrableOn intY E ∧ IntegrableOn intX E ∧
              (∫ t in E, intY t) ≤ Nq.eval as * Afn as / (Ps * as ^ q) ∧
              (∫ t in E, intX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intY t + intX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q)) ∧
          -- (2) Burning inputs
          (∀ (h : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry h) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              xNorm at' (h t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |h t x| ≤ N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let Et := profEvalE ν (β t)
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (-(√(Et x) * h t x) : ℂ)),
                   R10.toLpOU as (fun x => (ν⁻¹ * √(Et x) * h t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intYX := fun t =>
                |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
              IntegrableOn intYX E ∧
              (∫ t in E, intYX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intYX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q))

lemma trajsourcev6_theorem_gen_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData}
    (h : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C) :
    trajsourcev6_theorem_final_statement PF ρ C := by
  intro hρ k Cv CA Mexp m N hk hCv hCA hM
  obtain ⟨σ, βstar, hσ, hβ, hq⟩ := h hρ k Cv CA Mexp m N hk hCv hCA hM
  refine ⟨σ, βstar, hσ, hβ, fun q J' hJ' => ?_⟩
  obtain ⟨Nq, NqJ, hall⟩ := hq q J' hJ'
  refine ⟨Nq, NqJ, fun s₀ s₁ β Afn hβt hsp => ?_⟩
  obtain ⟨h1, h2⟩ := hall s₀ s₁ β Afn hβt hsp
  exact ⟨fun Gu Gv hGu hGv hbd => h1 Gu Gv hGu hGv fun t ht => (hbd t ht).2, h2⟩

/-- **Repaired Corollary `trajsourcev6:difference` (SEAMS S4, S12, paper line 25202)**:
`DynVI_5.trajsourcev6_difference_gen_statement` with `IsPrepFinite` added for the scaled dilation
source `DW / (P_t Δ_t)`. -/
def trajsourcev6_difference_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ →
  ∀ (k Cv : ℝ) (M₀ N : PosPoly), 0 ≤ k → 0 < Cv →
    ∃ (K σ βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          s₀ < s₁ →
          ContinuousOn β (Icc s₀ s₁) →
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
            |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
              Cv * (refA ν (β t)) ^ k * (refP ν (β t)) ^ (-pExp ρ)) →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
          Measurable (Function.uncurry (fun t => dilOp (Wu t))) →
          Measurable (Function.uncurry (fun t => dilOp (Wv t))) →
          (∀ t ∈ Icc s₀ s₁,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            let Δt := deltaScale M₀ ρ at' (β t)
            let DWu := dilOp (Wu t)
            let DWv := dilOp (Wv t)
            stripSupFn Pt K (Wu t) (Wv t) + xNorm at' (fun x => √(Et x) * Wu t x) ≤
              N.eval at' * Δt ∧
            (∀ x ≥ 0, |Wu t x| + |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2) ∧
            IsPrepFinite Pt C.Jsp C.Kin (fun x => DWu x / (Pt * Δt))
              (fun x => DWv x / (Pt * Δt)) ∧
            prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => DWu x / (Pt * Δt))
              (fun x => DWv x / (Pt * Δt)) ≤ N.eval at' ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 4)) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
            let as := refA ν (β s)
            let Ps := refP ν (β s)
            let μs := refMu ν (β s)
            let Es := profEvalE ν (β s)
            let fs := profF ν (β s)
            let Δs := deltaScale M₀ ρ as (β s)
            let Ss := PF.five (β s) hβs
            let outOf := fun t =>
              let at' := refA ν (β t)
              let μt := refMu ν (β t)
              let Et := profEvalE ν (β t)
              let ft := profF ν (β t)
              let dU := fun x => (at' - as) * dilOp (Wu t) x + (μt - μs) * Wu t x -
                ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let dV := fun x => (at' - as) * dilOp (Wv t) x +
                ν⁻¹ * ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let src : H2Space as :=
                (R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ)))
              Ss.splitKernel (s - t) (src, 0)
            let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
            let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
            IntegrableOn intY (Icc s₀ s₁) ∧ IntegrableOn intX (Icc s₀ s₁) ∧
            (∫ t in Icc s₀ s₁, intY t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) ∧
            (∫ t in Icc s₀ s₁, intX t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))

lemma trajsourcev6_difference_gen_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData}
    (h : Dyn.VI.trajsourcev6_difference_gen_statement PF ρ C) :
    trajsourcev6_difference_final_statement PF ρ C := by
  intro hρ k Cv M₀ N hk hCv
  obtain ⟨K, σ, βstar, hK, hσ, hβ, hq⟩ := h hρ k Cv M₀ N hk hCv
  refine ⟨K, σ, βstar, hK, hσ, hβ, fun q => ?_⟩
  obtain ⟨Nq, hall⟩ := hq q
  refine ⟨Nq, fun s₀ s₁ β Wu Wv hlt hcont hβt hd h1 h2 h3 h4 hbd =>
    hall s₀ s₁ β Wu Wv hlt hcont hβt hd h1 h2 h3 h4 fun t ht => ?_⟩
  obtain ⟨a1, a2, _, a4, a5⟩ := hbd t ht
  exact ⟨a1, a2, a4, a5⟩

/-- **Corollary `fimiv7:allpairinterface` (SEAMS S4, paper line 25751)**:
uses only the burning branch of `trajsourcev6_theorem_final_statement` and has no `prepFnNorm`
hypothesis, so `fimiv7_allpairinterface_statement'` needs no change. -/
abbrev fimiv7_allpairinterface_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  fimiv7_allpairinterface_statement' PF ρ C χ

/-! ### 4. S5: Repaired `prelowv4_circle_bounds`, `fimiv7:reduced`, and `fimiv7:lambda2` -/

/-- **Repaired `Dyn.VIIA.Need.prelowv4_circle_bounds` (SEAMS S5, S12)**:
adds `IsPrepFinite P C.Jsp C.Kout gu gv` (matching `DynPF5.canonPF_prelowv4_circle_bounds_of_isPrepFinite`). -/
def prelowv4_circle_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (ε : ℝ) (N₀ : PosPoly) (β₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 4 ∧ βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ j ∈ frameModes,
        sphere (S.eig j : ℂ) (ε * a) ⊆ nonEig D.linOp ∧
        ∀ ζ ∈ sphere (S.eig j : ℂ) (ε * a),
          ‖D.res ζ‖ ≤ N₀.eval a ∧
          ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
            Measurable gu → Measurable gv →
            IsPrepFinite P C.Jsp C.Kout gu gv →
            (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
            (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
            R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g)‖ ≤
              N₀.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout gu gv

lemma prelowv4_circle_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : Dyn.VIIA.Need.prelowv4_circle_bounds PF C) : prelowv4_circle_final PF C := by
  obtain ⟨ε, N₀, β₀, hε, hε4, hβ, hall⟩ := h
  refine ⟨ε, N₀, β₀, hε, hε4, hβ, fun β hβm hβ0 j hj => ?_⟩
  obtain ⟨hs, hζ⟩ := hall β hβm hβ0 j hj
  exact ⟨hs, fun ζ hζm => ⟨(hζ ζ hζm).1, fun g gu gv h1 h2 _ => (hζ ζ hζm).2 g gu gv h1 h2⟩⟩

/-- **Repaired Lemma `fimiv7:reduced` (SEAMS S5, S12, paper line 26785)**:
adds `IsPrepFinite P C.Jsp C.Kout gu gv` to both prepared-source quantifiers. -/
def fimiv7_reduced_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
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
        ‖S.reducedRes j‖ ≤ N.eval a ∧
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          IsPrepFinite P C.Jsp C.Kout gu gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes j g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j g)‖ ≤ N.eval a * P⁻¹ * ng ∧
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Pij g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (Pij g)‖ ≤ N.eval a * P⁻¹ * ng) ∧
        ∀ (z : ℂ), ‖z - (S.eig j : ℂ)‖ ≤ ε * a / 2 →
          z ∈ nonEig D.linOp →
          let Rred := D.res z * Qj
          ‖Rred‖ ≤ N.eval a ∧
          ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
            Measurable gu → Measurable gv →
            IsPrepFinite P C.Jsp C.Kout gu gv →
            (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
            (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
            let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
            R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Rred g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (Rred g)‖ ≤ N.eval a * P⁻¹ * ng

lemma fimiv7_reduced_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : fimiv7_reduced_statement' PF C) : fimiv7_reduced_final_statement PF C := by
  obtain ⟨ε, N, βstar, hε, hβ, hall⟩ := h
  refine ⟨ε, N, βstar, hε, hβ, fun β hβm hβs j hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall β hβm hβs j hj
  exact ⟨h1, fun g gu gv m1 m2 _ => h2 g gu gv m1 m2,
    fun z hz hne => ⟨(h3 z hz hne).1, fun g gu gv m1 m2 _ => (h3 z hz hne).2 g gu gv m1 m2⟩⟩

/-- **Corollary `fimiv7:lambda2` (SEAMS S5, paper line 26822)**:
no universally quantified arbitrary source `g` appears, so `fimiv7_lambda2_statement'` needs no change. -/
abbrev fimiv7_lambda2_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  fimiv7_lambda2_statement' PF C

/-! ### 5. S6: Repaired `artificialv4_fullkernel`, `fimiv7:identification`, and `fimiv7:residues` -/

/-- **Repaired `Dyn.VIIA.Need.artificialv4_fullkernel` (SEAMS S6, S12)**:
adds `IsPrepFinite P C.Jsp C.Kout gu gv` to the prepared branch (matching
`DynPF7.canonPF_artificialv4_fullkernel_VIIA3_of_isPrepFinite` verbatim). -/
def artificialv4_fullkernel_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (Npt : PosPoly) (β₀ : ℝ), 0 < σ ∧ βmin ≤ β₀ ∧
    ∃ NqFam : ℕ → PosPoly,
      ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          IsPrepFinite P C.Jsp C.Kout gu gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          ∃ K : ℝ → AugSpace a,
            Integrable K ∧
            (∀ t ≠ 0, ContinuousAt K t) ∧
            (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
              S.resB ((ω' : ℂ) * Complex.I) (g, 0)) ∧
            (∀ q : ℕ,
              let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
              let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
              Integrable fY ∧ Integrable fX ∧
              (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / (P * a ^ q) * ng ∧
              (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / (√P * a ^ q) * ng) ∧
            (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / (P * τ) * ng)) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          ∃ K : ℝ → AugSpace a,
            Integrable K ∧
            (∀ t ≠ 0, ContinuousAt K t) ∧
            (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
              S.resB ((ω' : ℂ) * Complex.I) (src, 0)) ∧
            (∀ q : ℕ,
              let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
              let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
              Integrable fY ∧ Integrable fX ∧
              (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / a ^ q * ‖h‖ ∧
              (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / a ^ q * ‖h‖) ∧
            (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖))

lemma artificialv4_fullkernel_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : Dyn.VIIA.Need.artificialv4_fullkernel PF C) : artificialv4_fullkernel_final PF C := by
  obtain ⟨σ, Npt, β₀, hσ, hβ, NqFam, hall⟩ := h
  refine ⟨σ, Npt, β₀, hσ, hβ, NqFam, fun β hβm hβ0 => ?_⟩
  obtain ⟨hp, hb⟩ := hall β hβm hβ0
  exact ⟨fun g gu gv m1 m2 _ => hp g gu gv m1 m2, hb⟩

/-- **Repaired Lemma `fimiv7:identification` (SEAMS S6, S12, paper line 26165)**:
adds `IsPrepFinite P C.Jsp C.Kout gu gv` to the prepared moment bound. -/
def fimiv7_identification_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ (ξ : ℝ) (g : H2Space a),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg : H2Space a := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) ∧
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
        S.resB z (g, 0) =
          (R10.filterW D.ha wPin P (profW' ν β) (refColAt ν β a) z RAg,
           R10.filterK D.ha wPin P (profW' ν β) z RAg)) ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          IsPrepFinite P C.Jsp C.Kout gu gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / (P * a ^ q) * ng ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / (√P * a ^ q) * ng) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (src, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (src, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / a ^ q * ‖h‖ ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / a ^ q * ‖h‖)) ∧
      (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
        if 0 < t then (Real.exp (-(P * t)) : ℂ) • (-(refColAt ν β a), 1) else 0)

/-- **Uniform-in-`β` repaired Lemma `fimiv7:identification` (`_full`, SEAMS S6, S12)**:
`DynVIIA3.fimiv7_identification_statement_full` with `IsPrepFinite P C.Jsp C.Kout gu gv`. -/
def fimiv7_identification_full_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ (ξ : ℝ) (g : H2Space a),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg : H2Space a := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) ∧
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
        S.resB z (g, 0) =
          (R10.filterW D.ha wPin P (profW' ν β) (refColAt ν β a) z RAg,
           R10.filterK D.ha wPin P (profW' ν β) z RAg)) ∧
      (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
        if 0 < t then (Real.exp (-(P * t)) : ℂ) • (-(refColAt ν β a), 1) else 0)) ∧
    (∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          IsPrepFinite P C.Jsp C.Kout gu gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / (P * a ^ q) * ng ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / (√P * a ^ q) * ng) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (src, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (src, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / a ^ q * ‖h‖ ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / a ^ q * ‖h‖))

lemma fimiv7_identification_full_final_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : fimiv7_identification_full_final_statement PF C) :
    fimiv7_identification_final_statement PF C := by
  obtain ⟨σ, βstar, hσ, hβ, h13, h2⟩ := h
  refine ⟨σ, βstar, hσ, hβ, fun β hβm hβs => ?_⟩
  refine ⟨(h13 β hβm hβs).1, fun q => ?_, (h13 β hβm hβs).2⟩
  obtain ⟨Nq, hNq⟩ := h2 q
  exact ⟨Nq, hNq β hβm hβs⟩

/-- **Repaired Lemma `fimiv7:residues` (SEAMS S6, S12, paper line 26734)**:
adds `IsPrepFinite P C.Jsp C.Kout gu gv` to the prepared-source quantifier. -/
def fimiv7_residues_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ) (h : HSpace a),
        Measurable gu → Measurable gv →
        IsPrepFinite P C.Jsp C.Kout gu gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        let Crh := R10.burnSource ν D.prof h
        (∀ j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx),
          let obsPhi := R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) +
            |S.pinCoeff j| + |S.eig j * S.kMode j|
          S.augYNormWithDeriv C.M (S.PsiAug j (g, 0) • S.PhiAug j)
              ((S.eig j : ℂ) * S.PsiAug j (g, 0) * (S.kMode j : ℂ)) ≤ N.eval a / P * ng ∧
          S.augYNormWithDeriv C.M (S.PsiAug j (Crh, 0) • S.PhiAug j)
              ((S.eig j : ℂ) * S.PsiAug j (Crh, 0) * (S.kMode j : ℂ)) ≤ N.eval a * ‖h‖ ∧
          ‖S.psi j g‖ * obsPhi ≤ N.eval a / P * ng ∧
          ‖S.psi j Crh‖ * obsPhi ≤ N.eval a * ‖h‖) ∧
        S.augYNormWithDeriv C.M (S.PsiAug .fast (g, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (g, 0) * (S.kMode .fast : ℂ)) ≤
          N.eval a * P * ng ∧
        S.augYNormWithDeriv C.M (S.PsiAug .fast (Crh, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (Crh, 0) * (S.kMode .fast : ℂ)) ≤
          N.eval a * P ^ 2 * ‖h‖

lemma fimiv7_residues_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : fimiv7_residues_statement' PF C) : fimiv7_residues_final_statement PF C := by
  obtain ⟨N, βstar, hβ, hall⟩ := h
  exact ⟨N, βstar, hβ, fun β hβm hβs g gu gv h m1 m2 _ => hall β hβm hβs g gu gv h m1 m2⟩

/-! ### 6. S7: Repaired `IsNegligible'`, `InitFormI0'`, and split `ct17` propositions -/

/-- **Repaired `IsNegligible` (SEAMS S7, S12)**:
strengthens `Dyn.IsNegligible` so that `(ρu, ρv)` lies in `L²(ouMeasure a)` and for every
`λ_* ∈ [a/2, 3a]` the residual `res = (λ_* - 𝒜_β) ρ` is genuinely represented a.e. by the
measurable pair `(resU, resV)` with `IsPrepFinite P C.Jsp C.Kout resU resV` (eliminating both
the `ouRep`-outside-`formDomain` and the `sSup = 0` junk counterexamples). -/
def IsNegligible' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (ρu ρv : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ρu ∧ ContDiff ℝ 2 ρv ∧
  ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
    let a := refA ν β
    let P := refP ν β
    let P₀ := refP ν β₀
    let D := PF.coupled β hβ
    let S := PF.five β hβ
    let ρX : H2Space a := (R10.toLpOU a (fun x => (ρu x : ℂ)), R10.toLpOU a (fun x => (ρv x : ℂ)))
    MemLp (fun x => (ρu x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (ρv x : ℂ)) 2 (ouMeasure a) ∧
    ∃ hdom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha),
    ∀ lamStar ∈ Icc (a / 2) (3 * a),
      let res := (lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩
      let resU := fun x => (ouRep D.ha res.1 |x|).re
      let resV := fun x => (ouRep D.ha res.2 |x|).re
      Measurable resU ∧ Measurable resV ∧
      IsPrepFinite P C.Jsp C.Kout resU resV ∧
      (res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ)) ∧
      (res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ)) ∧
      prepFnNorm a P C.H C.Jsp C.Kout resU resV +
        P * |pinFnAt wPin ν β ρu ρv| + √P * x2Norm a ρu ρv ≤
        P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)

lemma IsNegligible'.toIsNegligible {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData} {β₀ : ℝ} {ρu ρv : ℝ → ℝ}
    (h : IsNegligible' PF C β₀ ρu ρv) : IsNegligible PF C β₀ ρu ρv := by
  refine ⟨h.1, h.2.1, fun β hβ hβ₀ => ?_⟩
  obtain ⟨_, _, hdom, hlam⟩ := h.2.2 β hβ hβ₀
  exact ⟨hdom, fun lamStar hl => (hlam lamStar hl).2.2.2.2.2⟩

/-- **Repaired initial augmented form `(I0)` (SEAMS S7, S12)**:
`Dyn.InitFormI0` using `IsNegligible'` in place of `IsNegligible`. -/
def InitFormI0' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (Ninit : PosPoly)
    (F T : ℝ → ℝ → ℝ) (y₀ : ChartState) (hβ₀ : βmin ≤ y₀.β)
    (α₁ α₂ αf : ℝ) : Prop :=
  let S := PF.five y₀.β hβ₀
  let a₀ := y₀.a ν
  let P₀ := y₀.P ν
  ∃ (κ₀ : ℝ) (ρ₀u ρ₀v : ℝ → ℝ),
    IsNegligible' PF C y₀.β ρ₀u ρ₀v ∧
    |κ₀| ≤ Ninit.eval a₀ *
      (a₀ * P₀⁻¹ * (|α₁ * S.pinCoeff .frame1| + |α₂ * S.pinCoeff .frame2|) +
        |αf| + P₀ ^ (-C.H0)) ∧
    (∀ x, y₀.filtWu PF ρ χ F T hβ₀ x =
      α₁ * (S.phiU .frame1 x - S.kMode .frame1 * refFaU ν y₀.β x) +
      α₂ * (S.phiU .frame2 x - S.kMode .frame2 * refFaU ν y₀.β x) +
      αf * (S.phiU .fast x - S.kMode .fast * refFaU ν y₀.β x) -
      κ₀ * refFaU ν y₀.β x + ρ₀u x) ∧
    (∀ x, y₀.filtWv PF ρ χ F T hβ₀ x =
      α₁ * (S.phiV .frame1 x - S.kMode .frame1 * refFaV ν y₀.β x) +
      α₂ * (S.phiV .frame2 x - S.kMode .frame2 * refFaV ν y₀.β x) +
      αf * (S.phiV .fast x - S.kMode .fast * refFaV ν y₀.β x) -
      κ₀ * refFaV ν y₀.β x + ρ₀v x) ∧
    y₀.k = α₁ * S.kMode .frame1 + α₂ * S.kMode .frame2 + αf * S.kMode .fast + κ₀

lemma InitFormI0'.toInitFormI0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {Ninit : PosPoly}
    {F T : ℝ → ℝ → ℝ} {y₀ : ChartState} {hβ₀ : βmin ≤ y₀.β} {α₁ α₂ αf : ℝ}
    (h : InitFormI0' PF ρ C χ Ninit F T y₀ hβ₀ α₁ α₂ αf) :
    InitFormI0 PF ρ C χ Ninit F T y₀ hβ₀ α₁ α₂ αf := by
  obtain ⟨κ₀, ρ₀u, ρ₀v, hneg, hrest⟩ := h
  exact ⟨κ₀, ρ₀u, ρ₀v, hneg.toIsNegligible, hrest⟩

/-- **Split part (1) of `Need.ct17_transfer_and_moments` (SEAMS S7, Tracks K / T)**:
`filteredprepv6:Favalues` / `uc8:Fanorm` for fixed `C : CutsData`. -/
def ct17_norms {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (NFa : PosPoly) (βFa : ℝ), βmin ≤ βFa ∧
    ∀ β (hβ : βmin ≤ β), βFa ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      S.augYNorm C.M (-Fa, 1) ≤ NFa.eval a * P ∧
      ‖Fa‖ ≤ NFa.eval a * √P ∧
      y0FnNorm a P C.M (profEvalE ν β) (refFaU ν β) (refFaV ν β) ≤ NFa.eval a * P

/-- **Split part (2) of `Need.ct17_transfer_and_moments`, repaired (SEAMS S7, S12, Track K)**:
adds `IsPrepFinite P C.Jsp C.Kout gu gv` to the prepared branch. -/
def ct17_moments_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ_ord : ℝ) (Nord : PosPoly) (βord : ℝ), 0 < σ_ord ∧ βmin ≤ βord ∧
    ∀ β (hβ : βmin ≤ β), βord ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Prepared source (`filteredkernelv4:prepared-L1`, `ambientkernelv4:filtered`)
      (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        IsPrepFinite P C.Jsp C.Kout gu gv →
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
        (∫ τ in Ioi 0, Real.exp (σ_ord * a * τ) * ‖(S.splitKernel τ (imp, 0)).1‖) ≤ Nord.eval a)

/-- **Split part (3) of `Need.ct17_transfer_and_moments` (SEAMS S7, S12, Track T)**:
adds `IsPrepFinite Ps C.Jsp C.Kout gPu gPv` to all three nearby-regime column decompositions so
that `uc8:initial` can feed `gP` directly into `ct17_moments_final`. -/
def ct17_transfer_diff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ), 0 < ch → 0 < Cf → 0 < cf →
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
              IsPrepFinite Ps C.Jsp C.Kout gPu gPv ∧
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
                IsPrepFinite Ps C.Jsp C.Kout gPu gPv ∧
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
               IsPrepFinite Ps C.Jsp C.Kout gPu gPv ∧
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
                 Nsep.eval as * Ps ^ Msep))

/-- **Split part (4) of `Need.ct17_transfer_and_moments`, repaired (SEAMS S7, S12, Track K)**:
adds `Measurable resU`, `Measurable resV`, `IsPrepFinite P C.Jsp C.Kout resU resV`, and
a.e. identification of `res` with `(resU, resV)` (supplied by `IsNegligible'`). -/
def ct17_negligible_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ_neg : ℝ) (Nneg : PosPoly) (βneg : ℝ), 0 < σ_neg ∧ βmin ≤ βneg ∧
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
          Measurable resU → Measurable resV →
          IsPrepFinite P C.Jsp C.Kout resU resV →
          (res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ)) →
          (res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout resU resV
          IntegrableOn (fun τ => Real.exp (σ_neg * a * τ) * S.augYNorm C.M (S.splitKernel τ (res, 0))) (Ioi 0) ∧
          IntegrableOn (fun τ => Real.exp (σ_neg * a * τ) * ‖(S.splitKernel τ (res, 0)).1‖) (Ioi 0) ∧
          (∫ τ in Ioi 0, Real.exp (σ_neg * a * τ) * S.augYNorm C.M (S.splitKernel τ (res, 0))) ≤ Nneg.eval a / P * ng ∧
          (∫ τ in Ioi 0, Real.exp (σ_neg * a * τ) * ‖(S.splitKernel τ (res, 0)).1‖) ≤ Nneg.eval a / √P * ng

/-- Direct one-line derivation of `ct17_negligible_final` from `ct17_moments_final`. -/
lemma ct17_negligible_of_moments {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : ct17_moments_final PF C) : ct17_negligible_final PF C := by
  obtain ⟨σ, Nord, βord, hσ, hβ, hall⟩ := h
  refine ⟨σ, Nord, βord, hσ, hβ, fun β hβm hβo ρu ρv _ _ hdom hmu hmv hfin h1 h2 => ?_⟩
  exact (hall β hβm hβo).1 _ _ _ hmu hmv hfin h1 h2

/-! ### 7. Item 9: Central impulse moments and uniform `KernelWindow` (SEAMS S9) -/

/-- **Central impulse exponential-weighted moments (`Dyn.VIIA.Need.interior_parts34` part (3),
`artificialv4:impulse`)** separated out as a kernel fact for `KernelWindow`. -/
def central_impulse_moments {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σimp β₀ : ℝ) (Nimp : ℕ → PosPoly),
    0 < σimp ∧ βmin ≤ β₀ ∧ 4 < β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes, ∀ q : ℕ,
        Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σimp * a * |τ|) *
          S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ∧
        Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σimp * a * |τ|) *
          ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ∧
        (∫ τ : ℝ, |τ| ^ q * Real.exp (σimp * a * |τ|) *
          S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ≤
            (Nimp q).eval a / (P * a ^ q) ∧
        (∫ τ : ℝ, |τ| ^ q * Real.exp (σimp * a * |τ|) *
          ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ≤
            (Nimp q).eval a / a ^ q

/-- **Uniform kernel window (`TRACK_0_statements.md` item 9, SEAMS S9)**:
quantifies `0 < ε` depending ONLY on `wPin` (BEFORE `ν`, `Φ : FinalData ν wPin`, and
`C : CutsData`), and packages all 10 kernel facts proved by Track K for `Φ.PF` and `C`. -/
def KernelWindow (wPin : ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧
  ∀ {ν : ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + ε → ∀ C : CutsData,
    Dyn.V.Need.allpairv4_burning_kernel Φ.PF C ∧
    allpairv4_kernel_final Φ.PF C ∧
    artificialv4_fullkernel_final Φ.PF C ∧
    prelowv4_circle_final Φ.PF C ∧
    Dyn.VIIA.Need.artificialv4_opnorm_kernel Φ.PF C ∧
    Dyn.VIIB.Need.artificialv4_fullkernel Φ.PF C ∧
    Dyn.VIIB.Need.frozenallv4_kernel Φ.PF ∧
    ct17_moments_final Φ.PF C ∧
    ct17_negligible_final Φ.PF C ∧
    central_impulse_moments Φ.PF C

namespace KernelWindow

variable {wPin : ℝ → ℝ} {ε : ℝ} {ν : ℝ} {Φ : FinalData ν wPin}

lemma pos (h : KernelWindow wPin ε) : 0 < ε := h.1

lemma burning (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    Dyn.V.Need.allpairv4_burning_kernel Φ.PF C := (h.2 Φ hν C).1

lemma allpair (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    allpairv4_kernel_final Φ.PF C := (h.2 Φ hν C).2.1

lemma artFullVIIA (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    artificialv4_fullkernel_final Φ.PF C := (h.2 Φ hν C).2.2.1

lemma prelowCircle (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    prelowv4_circle_final Φ.PF C := (h.2 Φ hν C).2.2.2.1

lemma opnorm (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    Dyn.VIIA.Need.artificialv4_opnorm_kernel Φ.PF C := (h.2 Φ hν C).2.2.2.2.1

lemma artFullVIIB (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    Dyn.VIIB.Need.artificialv4_fullkernel Φ.PF C := (h.2 Φ hν C).2.2.2.2.2.1

lemma frozenKer (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    Dyn.VIIB.Need.frozenallv4_kernel Φ.PF := (h.2 Φ hν C).2.2.2.2.2.2.1

lemma ct17Moments (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    ct17_moments_final Φ.PF C := (h.2 Φ hν C).2.2.2.2.2.2.2.1

lemma ct17Negl (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    ct17_negligible_final Φ.PF C := (h.2 Φ hν C).2.2.2.2.2.2.2.2.1

lemma centralImpulse (h : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    central_impulse_moments Φ.PF C := (h.2 Φ hν C).2.2.2.2.2.2.2.2.2

end KernelWindow

end ThermoBlowup.Dyn.Final
