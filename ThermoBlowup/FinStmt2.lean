/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track 0 (Part 2): Part VII Seam Statements (`ClosureInputs_final` & S7/S8 Consumers)

Split from `FinStmt1.lean` so tracks K, M, S, T that do not import Part VIIC remain lightweight.
Defines:

1. **Item 8 (S1, S2)**:
   - `ClosureInputs_final`: `DynVIIC7.Need.ClosureInputs` with the three S1 initial hot derivative
     bounds in part (4), `20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`, `22 + 220 * (C.H + 10) ≤ C.Kin`,
     and `CutResSmallOn'` (with `Ncut : PosPoly`) in part (6).
   - `rc9_closure_final_statement`, `rc9_tubeimplies_final_statement` (+ one-line implications to
     `rc9_closure_statement'` and `rc9_tubeimplies_statement''`).
2. **S7 & S8 Part VII consumer statements**:
   - `fimiv7_interior_final_statement` (`fimiv7_interior_statement''` + `IsPrepFinite` on `cutResU'/V'`,
     plus one-line implication from `fimiv7_interior_statement''`).
   - `trajsourcev6_sharpX_final` (`DynVIIB4b1.Need.trajsourcev6_sharpX` using `CutResSmallOn'`).
   - `uc8_initial_final_statement` (using `IsNegligible'`).
   - `ct17_causal_final_statement` (using `CutResSmallOn'`).
   - `uc8_ambient_final_statement` (using `CutResSmallOn'` and `InitFormI0'`).
   - `rc9_negl_final_statement` (using `IsNegligible'`, + implication to `rc9_negl_statement'`).
   - `uc8_familylemma_final_statement` (using `IsNegligible'` & `InitFormI0'`, + implication to
     `uc8_familylemma_statement'`).
   - `rc9_initialstate_final_statement` (using `InitFormI0'`, + implication to
     `rc9_initialstate_statement'`).
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVIIB4b1
import ThermoBlowup.DynVIIC7

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. Item 8 (S1, S2): `ClosureInputs_final`, `rc9_closure_final_statement`, `rc9_tubeimplies_final_statement` -/

/-- **Repaired `DynVIIC7.Need.ClosureInputs` (SEAMS S1, S2, S8, Track C)**:
replaces the coarse initial hot fuel gradient bound in part (4) with the three S1 initial hot
derivative hypotheses of `rawprepv5_theorem_statement''` / `fimiv7_cutprepared_chart`, adds the
cut conditions `20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh` and `22 + 220 * (C.H + 10) ≤ C.Kin`,
and supplies `Ncut : PosPoly` and `CutResSmallOn'` in part (6) for `s₀ = s₁`. -/
def ClosureInputs_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh →
  22 + 220 * (C.H + 10) ≤ C.Kin →
  IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    (∃ ell : ℝ → ℝ, IsHotFlattening C.R ell ∧
      ∃ (Nδ Nn Ngi Ncut₀ CG CPr CD₀ : PosPoly) (Cstar S0 βbar : ℝ),
        0 < Cstar ∧ 4 ≤ S0 ∧ βmin ≤ βbar ∧
        ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
          βbar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
            let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
            let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
            ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
            s₀ ≤ s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T s₀ (Icc s₀ s_ext) →
            TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
            -- (1) `(N1)–(N5)` on `[s₀, s₁]`
            (∀ s ∈ Icc s₀ s₁, NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T (y.state s)) ∧
            -- (2) Upper barrier `(R6)` at `ell` for `hottempv5:reserve`
            (∀ s ∈ Icc s₀ s₁,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s)
              let bh := cutPoint C.Kh P
              ∀ X ≥ ys.lam ρ * bh,
                let z := ell X / ys.lam ρ
                T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) ∧
            -- (3) Wider strip and `4 R` hot value/fuel bounds for `filteredprepv6:theorem` / `fimiv7:cutprepared`
            (∀ s ∈ Icc s₀ s₁,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let B := ys.B ρ
              let Δ := deltaScale M₀ ρ a (y.β s)
              let δ := Nδ.eval a * Δ
              let bh := cutPoint C.Kh P
              (∀ x ∈ stripSet P C.M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
              ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
                let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
                0 ≤ ys.fullFuel ν ρ F x ∧
                ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
                -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
                ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x))) ∧
            -- (4) Initial cold, strip, and S1 hot derivative bounds at `s₀`
            (∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
              let ys₀ := y.state s₀
              let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let μ₀ := ys₀.mu ν
              let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
              gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
              gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) ∧
            (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
              |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
                Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
                  deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ∧
            (let ys₀ := y.state s₀
             let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let B₀ := ys₀.B ρ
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
                   (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) ∧
            -- (5) `(T9)`, remainder `(T3)` for `R`, and hot tail `(T3^+)`
            (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              let ys := y.state s; let a := ys.a ν; let P := ys.P ν
              let Δ := deltaScale M₀ ρ a (y.β s)
              let Wu := ys.filtWu PF ρ χ F T hβ
              let Ru := ys.remRu PF ρ χ F T hβ
              let Rv := ys.remRv PF ρ χ F T hβ
              let DVu := dilOp (ys.cutVu ν ρ χ F)
              let DVv := dilOp (ys.cutVv ν ρ χ T)
              let xc := cutPoint (-C.K) P
              (∀ x ≥ 0, |Ru x| + |Rv x| ≤ CPr.eval a * P * Δ * (1 + x) ^ 2) ∧
              (∀ x ≥ cutPoint C.Kin P,
                P ^ C.H * (1 + x) ^ (-C.Jsp) * (|Wu x| + |Ru x|) ≤ CPr.eval a * P * Δ) ∧
              (∀ x ∈ Icc 0 xc,
                |DVu x| ≤ CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
                |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
              (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4)) ∧
            -- (6) Degenerate single-point `s₀ = s₁` initial-slice `(T1)`, `|W|`, and `(R10)` (`CutResSmallOn'`)
            (s₀ = s₁ →
              CutResSmallOn' ν ρ C χ C.H Ncut₀ F T y (Icc s₀ s_ext) s₀ s₀ ∧
              ∀ hβ : βmin ≤ y.β s₀,
                let ys := y.state s₀; let a := ys.a ν; let P := ys.P ν
                let Δ := deltaScale M₀ ρ a (y.β s₀)
                let Wu := ys.filtWu PF ρ χ F T hβ
                let Wv := ys.filtWv PF ρ χ F T hβ
                let DWu := dilOp Wu; let DWv := dilOp Wv
                prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
                  CD₀.eval a ∧
                (∀ x ≥ 0, |DWu x| + |DWv x| ≤ CD₀.eval a * P * Δ * (1 + x) ^ 4) ∧
                (∀ x ≥ 0, |Wu x| + |Wv x| ≤ CPr.eval a * P * Δ * (1 + x) ^ 2)))

/-- **Repaired Theorem `rc9:closure` (SEAMS S1, S2, S8, paper line 29981)**:
`rc9_closure_statement'` with explicit cut conditions `20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`,
`22 + 220 * (C.H + 10) ≤ C.Kin`, and strengthened `(R10)` output `CutResSmallOn'` (with `Ncut`). -/
def rc9_closure_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh →
  22 + 220 * (C.H + 10) ≤ C.Kin →
  IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (CD CP CG Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap βstar : ℝ),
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
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
          CutResSmallOn' ν ρ C χ C.H Ncut F T y (Icc s₀ s_ext) s₀ s₁ ∧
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

lemma rc9_closure_final_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (h : rc9_closure_final_statement PF ρ C χ) :
    rc9_closure_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp Ng hPf hPamp
  obtain ⟨CD, CP, CG, Nδ, Nn, Ncut, Cstar, S0, Ccap, βstar, h1, h2, h3, h4, hall⟩ :=
    h hν1 hν2 hρ hpL hKh hKin hχ hK2 M₀ Pf Pamp Ng hPf hPamp
  refine ⟨CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap, βstar, h1, h2, h3, h4,
    fun β₀ K₀ hβ₀ α h5 h6 h7 h8 F T τmax y s₀ s₁ s_ext hctx h9 h10 h11 h12 h13 h14 h15 => ?_⟩
  obtain ⟨r1, r2, r3⟩ := hall β₀ K₀ hβ₀ α h5 h6 h7 h8 F T τmax y s₀ s₁ s_ext hctx h9 h10 h11 h12 h13 h14 h15
  exact ⟨r1, r2.toCutResSmallOn, r3⟩

/-- **Repaired Lemma `rc9:tubeimplies` (SEAMS S1, S2, S8, paper line 30499)**:
`DynVIIC7.rc9_tubeimplies_statement''` with the cut conditions of `rc9_closure_final_statement`
and strengthened `(R10)` output `CutResSmallOn'` (with `Ncut`). -/
def rc9_tubeimplies_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh →
  22 + 220 * (C.H + 10) ≤ C.Kin →
  IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound PF C Ncent βcent →
  ∀ (M₀ Pf Pamp Ps Nc Ng : PosPoly)
    (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) (hPs1 : 1 ≤ Ps.coeff 0),
    (∀ a ≥ 0, Ncent.eval a * (Ps.recip a + Pamp.recip a) ≤ 1 / 2) →
    (∀ a ≥ 0, Nc.eval a + 4 + 8 * a * ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≤ Ng.eval a) →
    ∃ (CD CP CG Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap βstar : ℝ),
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
            (∀ hβ₀' : βmin ≤ y.β s₀,
              y.k s₀ = pinFnAt wPin ν (y.β s₀)
                ((y.state s₀).remRu PF ρ χ F T hβ₀') ((y.state s₀).remRv PF ρ χ F T hβ₀')) →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T s₀ (Icc s₀ s_ext) →
            (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              TubeP1_P5On PF ρ χ sc F T y (Icc s₀ s_ext) s hβ) →
            TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ ∧
            RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
            CutResSmallOn' ν ρ C χ C.H Ncut F T y (Icc s₀ s_ext) s₀ s₁ ∧
            ExactGaugeH3On PF ρ χ F T y (Icc s₀ s_ext) s₀ s₁ ∧
            SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s_ext) s₀ s₁ ∧
            CoarseTubeOn PF ρ C χ M₀ tp F T y (Icc s₀ s_ext) s₀ s₁ ∧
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

lemma rc9_tubeimplies_final_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (h : rc9_tubeimplies_final_statement PF ρ C χ) :
    Dyn.VIIC.rc9_tubeimplies_statement'' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMain M₀ Pf Pamp Ps Nc Ng hPf1 hPamp1 hPs1 hS1 hS4
  obtain ⟨CD, CP, CG, Nδ, Nn, Ncut, Cstar, S0, Ccap, βstar, h1, h2, h3, h4, hall⟩ :=
    h hν1 hν2 hρ hpL hKh hKin hχ hK2 Ncent βcent hMain M₀ Pf Pamp Ps Nc Ng hPf1 hPamp1 hPs1 hS1 hS4
  refine ⟨CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap, βstar, h1, h2, h3, h4,
    fun Xstar β₀ K₀ hβ₀ α h5 h6 h7 h8 F T τmax y s₀ s₁ s_ext hctx h9 h10 h11 h12 h13 hk0 h14 h15 => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
    hall Xstar β₀ K₀ hβ₀ α h5 h6 h7 h8 F T τmax y s₀ s₁ s_ext hctx h9 h10 h11 h12 h13 hk0 h14 h15
  exact ⟨a1, a2, a3.toCutResSmallOn, a4, a5, a6, a7⟩

/-! ### 2. S4 / S7 / S8 repaired Part VII consumer statements -/

/-- **Repaired Theorem `fimiv7:interior` (SEAMS S4, S8, S12, paper line 26625)**:
`DynVIIA9.fimiv7_interior_statement''` with `IsPrepFinite` on `cutResU'/V'` alongside the
`prepFnNorm ≤ P^{-H'}` and polynomial-envelope hypotheses. -/
def fimiv7_interior_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      (Tendsto (fun β =>
          let y0 : ChartState := ⟨β, C.Kminus, 0, 0, 0⟩
          interiorTheta ν ρ M₀ Nθ H' y0) atTop (𝓝 0)) ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          IsPrepFinite ((y.state s).P ν) C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ∧
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fInt : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              Ss.splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
            else 0
          let intOut : AugSpace as := ∫ t in Icc s₀ S, fInt t
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDeriv : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK'
          IntegrableOn fInt (Icc s₀ S) ∧
          Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs ∧
          Js * ‖intOut.1‖ ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Ps * Δs

lemma fimiv7_interior_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : Dyn.VIIA.fimiv7_interior_statement'' PF ρ C χ) :
    fimiv7_interior_final_statement PF ρ C χ := by
  intro hρ hp hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp h1 h2 h3 h4
  obtain ⟨Nθ, βstar, hβ, htend, hall⟩ :=
    h hρ hp hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp h1 h2 h3 h4
  refine ⟨Nθ, βstar, hβ, htend, fun F₀ T₀ F T τmax y s₀ S hctx hF hT hβs hβm hH1 hH2 hH3 hCT hcut =>
    hall F₀ T₀ F T τmax y s₀ S hctx hF hT hβs hβm hH1 hH2 hH3 hCT fun s hs => (hcut s hs).2⟩

/-- **Repaired `Dyn.VIIB.Need.trajsourcev6_sharpX` (SEAMS S8, Track D2)**:
replaces `CutResSmallOn` with `CutResSmallOn'` (carrying `Ncut : PosPoly`). -/
def trajsourcev6_sharpX_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
    ∃ (Nsharp : PosPoly) (βsharp : ℝ), βmin ≤ βsharp ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βsharp ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ s₁) s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let es := ys.speedE ν ρ
          let μs := ys.mu ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let Ds := PF.coupled (y.β s) hβs
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fCausal : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs ht)
            else 0
          let intOut : AugSpace as := ∫ t in Icc s₀ s, fCausal t
          let Wu := ys.filtWu PF ρ χ F T hβs
          let Wv := ys.filtWv PF ρ χ F T hβs
          let WX : H2Space as :=
            (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
          R10.pairFormDomain Ds.ha intOut.1 ∧
          Js * ‖intOut.1‖ ≤
            Nsharp.eval as *
              (Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs +
                Ps ^ (-H') / calS) * sp.frakC as * calS ∧
          ContinuousOn Wu (Ici 0) ∧ ContinuousOn Wv (Ici 0) ∧
          R10.pairFormDomain Ds.ha WX ∧
          (∀ x ≥ 0, ouRep Ds.ha WX.1 x = (Wu x : ℂ) ∧ ouRep Ds.ha WX.2 x = (Wv x : ℂ))) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
            ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ)
            ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ)
            ((y.state s).remRv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => derivWithin y.k (Icc s₀ s₁) s) (Icc s₀ s₁)

lemma trajsourcev6_sharpX_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : Dyn.VIIB.Need.trajsourcev6_sharpX PF ρ C χ) :
    trajsourcev6_sharpX_final PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ M₀ Ng Nδ Nn _ Cstar S0 Ccap H' sp h1 h2 h3 h4
  obtain ⟨Nsharp, βsharp, hβ, hall⟩ := h hν1 hν2 hρ hp hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp h1 h2 h3 h4
  exact ⟨Nsharp, βsharp, hβ, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF hT hβs hH1 hH2 hcut hH3 hST =>
    hall F₀ T₀ F T τmax y s₀ s₁ hctx hF hT hβs hH1 hH2 hcut.toCutResSmallOn hH3 hST⟩

/-- **Repaired Lemma `uc8:initial` (SEAMS S7, paper line 28453)**:
`uc8_initial_statement'` using `IsNegligible'` in the negligible-field clause. -/
def uc8_initial_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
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
                (let Φf := embAug
                    (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν (y.β s₀) x)
                    (S₀.kMode .fast)
                 let out := Ss.augSemigroup t (Ss.projStable Φf)
                 Ss.augYNorm C.M out ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
                 ‖out.1‖ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))) ∧
                (let pair0 := embAug (fun x => -(refFaU ν (y.β s₀) x))
                    (fun x => -(refFaV ν (y.β s₀) x)) 1
                 let out := Ss.augSemigroup t (Ss.projStable pair0)
                 Ss.augYNorm C.M out ≤
                   N.eval a₀ * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
                 ‖out.1‖ ≤
                   N.eval a₀ * √P₀ *
                     (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t)))) ∧
                (∀ (ρu ρv : ℝ → ℝ), IsNegligible' PF C (y.β s₀) ρu ρv →
                  let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
                  Ss.augYNorm C.M out + ‖out.1‖ ≤
                    N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)))

lemma uc8_initial_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ}
    (h : uc8_initial_statement' PF ρ) : uc8_initial_final_statement PF ρ := by
  intro hν1 hν2 hρ hp M₀ Ng Np ch Cf cf ηh Ht hch hCf hcf hHt
  obtain ⟨Ks, hKs, hC⟩ := h hν1 hν2 hρ hp M₀ Ng Np ch Cf cf ηh Ht hch hCf hcf hHt
  refine ⟨Ks, hKs, fun C hCH hCK => ?_⟩
  obtain ⟨c, N, βstar, hc, hβ, hall⟩ := hC C hCH hCK
  refine ⟨c, N, βstar, hc, hβ, fun y s₀ s₁ hctx hβs hβm hH1 hProf hQ hβ₀ s hs hβs' => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hall y s₀ s₁ hctx hβs hβm hH1 hProf hQ hβ₀ s hs hβs'
  exact ⟨a1, a2, a3, fun ρu ρv hneg => a4 ρu ρv hneg.toIsNegligible⟩

/-- **Repaired Proposition `ct17:causal` (SEAMS S8, paper line 28687)**:
`ct17_causal_statement'` using `CutResSmallOn'` (carrying `Ncut : PosPoly`). -/
def ct17_causal_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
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
  ∀ (M₀ Ng Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ S) s₀ S →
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

lemma ct17_causal_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : ct17_causal_statement' PF ρ C χ) : ct17_causal_final_statement PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ
  obtain ⟨h1, h2⟩ := h hν1 hν2 hρ hp hχ
  refine ⟨h1, fun M₀ Ng Nδ Nn _ Cstar S0 Ccap H' tp hC hS hCc hH => ?_⟩
  obtain ⟨Nθ, βstar, hβ, hall⟩ := h2 M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hC hS hCc hH
  exact ⟨Nθ, βstar, hβ, fun F₀ T₀ F T τmax y s₀ S hctx hF hT hβs hH1 hH2 hcut hH3 hCT =>
    hall F₀ T₀ F T τmax y s₀ S hctx hF hT hβs hH1 hH2 hcut.toCutResSmallOn hH3 hCT⟩

/-- **Repaired Theorem `uc8:ambient` (SEAMS S7, S8, paper line 28759)**:
`uc8_ambient_statement'` using `CutResSmallOn'` (carrying `Ncut`) and `InitFormI0'`. -/
def uc8_ambient_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ (Nf NX : PosPoly),
    ∀ (M₀ Ng Nδ Nn Ncut Ninit : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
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
          CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ s₁) s₀ s₁ →
          ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
          SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
          (∀ hβ₀ : βmin ≤ y.β s₀, InitFormI0' PF ρ C χ Ninit F T (y.state s₀) hβ₀ α₁ α₂ αf) →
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
            y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv + |y.k s| +
                |derivWithin y.k (Icc s₀ s₁) s| ≤
              (Nf.eval a * sp.Pf.recip a + ϑo (y.β s) * sp.frakC a) * Δ ∧
            x2Norm a Wu Wv + x2Norm a Ru Rv ≤
              (NX.eval a * sp.frakC0 a + ϑo (y.β s) * sp.frakC a) * calS ∧
            x2Norm a Wu Wv + x2Norm a Ru Rv ≤ Ntube.eval a * P ^ (-η) * calS

lemma uc8_ambient_imp_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : uc8_ambient_statement' PF ρ C χ) : uc8_ambient_final_statement PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ
  obtain ⟨Nf, NX, h1⟩ := h hν1 hν2 hρ hp hχ
  refine ⟨Nf, NX, fun M₀ Ng Nδ Nn _ Ninit Cstar S0 Ccap H' sp hC hS hCc hH => ?_⟩
  obtain ⟨ϑo, η, Ntube, βstar, ht, hη, hβ, hall⟩ :=
    h1 M₀ Ng Nδ Nn Ninit Cstar S0 Ccap H' sp hC hS hCc hH
  exact ⟨ϑo, η, Ntube, βstar, ht, hη, hβ,
    fun F₀ T₀ F T τmax y s₀ s₁ α₁ α₂ αf hctx hF hT hβs hH1 hH2 hcut hH3 hST hI0 =>
      hall F₀ T₀ F T τmax y s₀ s₁ α₁ α₂ αf hctx hF hT hβs hH1 hH2 hcut.toCutResSmallOn hH3 hST
        fun hβ₀ => (hI0 hβ₀).toInitFormI0⟩

/-- **Repaired Lemma `rc9:negl` (SEAMS S7, paper line 29745)**:
`rc9_negl_statement'` producing `IsNegligible'` for `u₀` and `Q u₀`. -/
def rc9_negl_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → CutsK2 PF C →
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
          IsNegligible' PF C β₀ u0u u0v ∧ IsNegligible' PF C β₀ Qu0u Qu0v

lemma rc9_negl_final_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : rc9_negl_final_statement PF ρ C χ) : rc9_negl_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hp hK2 hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨βstar, hβ, hall⟩ := h hν1 hν2 hρ hp hK2 hχ M₀ Pf Pamp hPf hPamp
  exact ⟨βstar, hβ, fun β₀ K₀ hβ₀ h1 h2 h3 α hα =>
    let p := hall β₀ K₀ hβ₀ h1 h2 h3 α hα; ⟨p.1.toIsNegligible, p.2.toIsNegligible⟩⟩

/-- **Repaired Lemma `uc8:familylemma` (SEAMS S7, paper line 28980)**:
`uc8_familylemma_statement'` producing `IsNegligible'` and `InitFormI0'`. -/
def uc8_familylemma_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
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
          IsNegligible' PF C β₀ u0u u0v ∧
          IsNegligible' PF C β₀ Qu0u Qu0v ∧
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
          InitFormI0' PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (α 0) (α 1) (α 2) ∧
          |ς1 α| + ‖fderivWithin ℝ ς1 box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ς2 α| + ‖fderivWithin ℝ ς2 box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ςf α| + ‖fderivWithin ℝ ςf box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ςamp α| + ‖fderivWithin ℝ ςamp box α‖ ≤ P₀ ^ (-C.H0) ∧
          |ςs α| + ‖fderivWithin ℝ ςs box α‖ ≤ P₀ ^ (-C.H0)) ∧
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

lemma uc8_familylemma_final_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : uc8_familylemma_final_statement PF ρ C χ) :
    uc8_familylemma_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨Nb, Ninit, βstar, hβ, hall⟩ := h hν1 hν2 hρ hp hχ M₀ Pf Pamp hPf hPamp
  refine ⟨Nb, Ninit, βstar, hβ, fun β₀ K₀ hβ₀ h1 h2 h3 => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, hbox, hinv⟩ := hall β₀ K₀ hβ₀ h1 h2 h3
  refine ⟨c1, c2, c3, c4, c5, fun α hα => ?_, hinv⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := hbox α hα
  exact ⟨a1, a2, a3, a4.toIsNegligible, a5.toIsNegligible, a6, a7, a8, a9, a10.toInitFormI0,
    a11, a12, a13, a14, a15⟩

/-- **Repaired Proposition `rc9:initialstate` (SEAMS S7, paper line 30528)**:
`rc9_initialstate_statement'` producing `InitFormI0'`. -/
def rc9_initialstate_final_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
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
              InitFormI0' PF ρ C χ Ninit F T ys hβ (αOf θ 0) (αOf θ 1) (αOf θ 2))

lemma rc9_initialstate_final_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (h : rc9_initialstate_final_statement PF ρ C χ) :
    rc9_initialstate_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ hK2 Ncent βcent hMain sc hsc h1 h2 h3 h4
  obtain ⟨Ninit, βstar, hβ, hall⟩ := h hν1 hν2 hρ hp hχ hK2 Ncent βcent hMain sc hsc h1 h2 h3 h4
  refine ⟨Ninit, βstar, hβ, fun β₀ K₀ hβ₀ h5 h6 h7 αOf h8 h9 θ hθ F T τmax y s₁ hβ0 hctx htr hK hH hT hk hβ' => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    hall β₀ K₀ hβ₀ h5 h6 h7 αOf h8 h9 θ hθ F T τmax y s₁ hβ0 hctx htr hK hH hT hk hβ'
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10.toInitFormI0⟩

end ThermoBlowup.Dyn.Final
