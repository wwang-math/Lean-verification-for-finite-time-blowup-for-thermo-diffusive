/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 7): Proofs of `rc9:closure` (#69) and `rc9:tubeimplies` (#74)

* `rc9_closure_of` (`#69`, paper line 29981): proves `rc9_closure_statement'` chaining
  `rc9_admissible_of` (`DynVIIC6`), `MaxPrinciple.IsClassicalSolution.fuel_le`,
  `hottempv5_reserve_statement'`, `filteredprepv6_theorem_statement'`,
  `fimiv7_cutprepared_statement'`, `ChartCtx.cVelWithin_eq_of_subset`, and literal
  `Need.ClosureInputs`.
* `rc9_tubeimplies_statement''` (`#74`, paper line 30499 — **statement repair documented in
  `NOTES_EVIIC.md` `CHANGED STATEMENTS`**): exact copy of `DynStmtR6.rc9_tubeimplies_statement'`
  adding only the missing initial-pin hypothesis
  `∀ hβ₀' : βmin ≤ y.β s₀, y.k s₀ = pinFnAt wPin ν (y.β s₀) ((y.state s₀).remRu ...) ((y.state s₀).remRv ...)`
  (already present in `rc9_chart_statement'`, `rc9_initialstate_statement'`, and at the unique
  call site in `DynStmtR7.blowupFramework_of_statements'`).
* `rc9_tubeimplies_of` (`#74`, paper line 30499): proves `rc9_tubeimplies_statement''` chaining
  `rc9_closure_of`, `filteredprepv6_compatibility_statement'`, `Chart.chart_speed_bounds`,
  `Chart.chart_Kbeta`, `TubeChains.{tube_b_bound, tube_h_bound, tube_dhG}`,
  `shootingPhiOn_le_one_iff`, `shootingY_mem_cube_iff`, and literal `Need.TubeImpliesInputs`.
-/
import ThermoBlowup.DynVIIC6
import ThermoBlowup.RC9Closure
import ThermoBlowup.TubeChains
import ThermoBlowup.MaxPrinciple

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIC

/-! ### 1. Literal Parts III–V inputs for `#69 rc9:closure` and `#74 rc9:tubeimplies` -/

namespace Need

/-- Literal Part V regional-barrier and column-tail inputs for **Theorem `rc9:closure` (#69)**
(paper lines 29981–30058):
1. Smooth hot flattening `ell` (`IsHotFlattening C.R ell`) for `hottempv5:reserve`;
2. The Part V regional barrier outputs `(Nδ, Nn, Ngi, Ngrad, CG, CPr, CD₀, Cstar, S0, mGrad, βbar)`
   covering lines (R1)–(R8) (`coldtrajv5:depth`, `coldgradv5:strip`, `coldgradv5:physical`,
   `hotstripv5:smalltrace`, `hotfuelv5:barrier`, `hottempv5:upper`, `hottempv5:lower`,
   `hotfuelgradv5:prepared`, `rawprepv5:theorem`):
   - `(N1)–(N5)` (`NonlinearInputsN1_N5`),
   - upper temperature barrier `(R6)` at `ell` feeding `hottempv5:reserve`,
   - wider strip value bound, `4 R` hot barrier, and `[Ξ, 2Ξ]` annulus fuel gradient bound
     feeding `filteredprepv6:theorem` and `fimiv7:cutprepared`,
   - initial cold/strip/hot gradient bounds at `s₀`,
   - `(T9)` raw dilation bounds, `(T3)` remainder `|Ru| + |Rv|` and `(T3^+)` hot tail bounds,
   - degenerate single-point (`s₀ = s₁`) initial-slice `(T1)`, `|Wu| + |Wv|`, and `CutResSmallOn`
     bounds (where `s₀ < s₁` is unavailable for dynamic `ChartCtx` subinterval theorems). -/
def ClosureInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    (∃ ell : ℝ → ℝ, IsHotFlattening C.R ell ∧
      ∃ (Nδ Nn Ngi Ngrad CG CPr CD₀ : PosPoly) (Cstar S0 mGrad βbar : ℝ),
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
            -- (3) Wider strip, `4 R` hot region, and annulus gradient bounds for `filteredprepv6:theorem` / `fimiv7:cutprepared`
            (∀ s ∈ Icc s₀ s₁,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let B := ys.B ρ
              let Δ := deltaScale M₀ ρ a (y.β s)
              let δ := Nδ.eval a * Δ
              let bh := cutPoint C.Kh P
              (∀ x ∈ stripSet P C.M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
              (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
                let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
                ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
                -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
                ys.rawZv ν ρ T x ≤ 2 * δ) ∧
              (∀ x ∈ Icc (ys.Xi ρ C.R) (2 * ys.Xi ρ C.R),
                |deriv (ys.rawZu ν ρ F) x| ≤ Ngrad.eval a * P ^ mGrad * (1 + x) ^ (5 / 2 : ℝ))) ∧
            -- (4) Initial cold, strip, and hot gradient bounds at `s₀`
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
            (∀ x ≥ cutPoint C.Kh ((y.state s₀).P ν),
              |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
                Ngi.eval ((y.state s₀).a ν) * y.β s₀ *
                  ((y.state s₀).P ν + (y.state s₀).a ν * x)) ∧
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
            -- (6) Degenerate single-point `s₀ = s₁` initial-slice `(T1)`, `|W|`, `(R10)`
            (s₀ = s₁ →
              CutResSmallOn ν ρ C χ C.H F T y (Icc s₀ s_ext) s₀ s₀ ∧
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

/-- Literal Parts III–IV profile & `σ`-functional inputs for **Lemma `rc9:tubeimplies` (#74)**
(paper lines 30499–30524):
1. Amplitude-column lower bound `1 / 2 ≤ P * ‖χ_amp‖_{Y₀}` for large `β` (since `φ_{amp,u}(0) = 1`
   gives `P * ‖χ_amp‖_{Y₀} ≍ a log P → ∞`), ensuring `1 / 2 ≤ Ncent(a)` for every `IsMainsecBound`;
2. Basic measurability / strip-boundedness / `L²(gw a)` integrability of `√E * χ_{i',u}`
   (`i' ∈ centralModes`) and of `√E * W_u` on classical solutions, so Minkowski subadditivity
   applies cleanly to `y0FnNorm` for `V = W + q_s χ_s + q_amp χ_amp`;
3. `σ`-row estimates of paper lines 30520–30523:
   - `|σ(D V)| ≤ N_σ(a) * (C_D(a) + C_G(a) + 1) * P^(-1/2) * Δ` under `(T1)`, `(T9)`, and
     `|q_s| + |q_amp| ≤ P Δ`,
   - `|σ((1 - χ_s) F_a)| ≤ P^(-C.H)` when `1/2 ≤ A ≤ 2` and `C.Kminus / 2 ≤ K ≤ C.Kplus`. -/
def TubeImpliesInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∃ (Nσ : PosPoly) (βt : ℝ), βmin ≤ βt ∧
    -- (1) Profile lower bound `1/2 ≤ P ‖χ_amp‖_{Y₀}` and central-column `Y₀` regularity
    (∀ β (hβ : βmin ≤ β), βt ≤ β →
      let a := refA ν β; let P := refP ν β; let S := PF.five β hβ
      1 / 2 ≤ P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .amp) (S.chiV .amp) ∧
      ∀ i ∈ centralModes,
        BddAbove ((fun x => max |S.chiU i x| |S.chiV i x|) '' stripSet P C.M) ∧
        AEStronglyMeasurable (fun x => √(profEvalE ν β x) * S.chiU i x) (volume.restrict (Ioi 0)) ∧
        IntegrableOn (fun x => (√(profEvalE ν β x) * S.chiU i x) ^ 2 * gw a x) (Ioi 0)) ∧
    -- (2) `Y₀` regularity of filtered field `W` on a classical solution
    (∀ (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β),
      βt ≤ y.β → Continuous (F y.τ) → Continuous (T y.τ) →
      let a := y.a ν; let P := y.P ν
      let Wu := y.filtWu PF ρ χ F T hβ; let Wv := y.filtWv PF ρ χ F T hβ
      BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) ∧
      AEStronglyMeasurable (fun x => √(profEvalE ν y.β x) * Wu x) (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun x => (√(profEvalE ν y.β x) * Wu x) ^ 2 * gw a x) (Ioi 0)) ∧
    -- (3) `σ(D V)` and `σ((1 - χ_s) F_a)` bounds (paper lines 30520–30523)
    (∀ (M₀ CD CG : PosPoly) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β),
      βt ≤ y.β →
      1 / 2 ≤ y.A → y.A ≤ 2 → C.Kminus / 2 ≤ y.K → y.K ≤ C.Kplus →
      let a := y.a ν; let P := y.P ν; let Δ := deltaScale M₀ ρ a y.β
      let S := PF.five y.β hβ
      let Wu := y.filtWu PF ρ χ F T hβ; let Wv := y.filtWv PF ρ χ F T hβ
      let DVu := dilOp (y.cutVu ν ρ χ F); let DVv := dilOp (y.cutVv ν ρ χ T)
      let DWu := dilOp Wu; let DWv := dilOp Wv
      let xc := cutPoint (-C.K) P
      y.gaugeG PF ρ χ F T hβ = 0 →
      |y.modeQ PF ρ χ F T hβ .weak| + |y.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ →
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
        CD.eval a →
      (∀ x ∈ Icc 0 xc,
        |DVu x| ≤ CG.eval a * y.mu ν * P * Δ / gwNu a ν x ∧
        |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) →
      (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4) →
      |S.sigmaFn DVu DVv| ≤ Nσ.eval a * (CD.eval a + CG.eval a + 1) * P ^ (-(1 / 2 : ℝ)) * Δ ∧
      |S.sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν y.β x)
        (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν y.β x)| ≤ P ^ (-C.H))

end Need

/-! ### 2. Modular helper lemmas for `#69 rc9:closure` and `#74 rc9:tubeimplies` -/

private lemma cutResU'_eq_of_cVelOn_eq {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I J : Set ℝ} {s x : ℝ}
    (hc : y.cVelOn ν I s = y.cVelOn ν J s) :
    y.cutResU' ν ρ χ F T I s x = y.cutResU' ν ρ χ F T J s x := by
  unfold ChartTraj.cutResU'
  dsimp only
  rw [hc]

private lemma cutResV'_eq_of_cVelOn_eq {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I J : Set ℝ} {s x : ℝ}
    (hc : y.cVelOn ν I s = y.cVelOn ν J s) :
    y.cutResV' ν ρ χ F T I s x = y.cutResV' ν ρ χ F T J s x := by
  unfold ChartTraj.cutResV'
  dsimp only
  rw [hc]

private lemma two_mul_pExp_lt_H {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 2 / 3 < ν) (hpL : pExp ρ < ν⁻¹) :
    2 * pExp ρ < C.H := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hinv : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith only [hν1]
  have hH : 6 ≤ C.H := C.hH
  linarith only [hpL, hinv, hH]

private lemma scaled_fuel_cap {ν : ℝ} {Cbd Kminus β K Fval : ℝ}
    (hν : 0 < ν) (hKm : 0 < Kminus) (hβ : 0 < β)
    (hK : Kminus / 2 ≤ K) (hF0 : 0 ≤ Fval) (hF : Fval ≤ Cbd) :
    (β / K) * ν * Fval ≤ (2 * ν * Cbd / Kminus) * β := by
  have hK0 : 0 < K := by linarith only [hKm, hK]
  have hinv : K⁻¹ ≤ 2 / Kminus := by
    rw [le_div_iff₀ hKm]
    have h1 : 2 * K ≥ Kminus := by linarith only [hK]
    have h2 : K⁻¹ * Kminus ≤ K⁻¹ * (2 * K) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK0.le)
    have h3 : K⁻¹ * (2 * K) = 2 := by field_simp [hK0.ne']
    linarith only [h2, h3]
  have hβν : 0 ≤ β * ν := mul_nonneg hβ.le hν.le
  calc (β / K) * ν * Fval
      = (β * ν) * K⁻¹ * Fval := by ring
    _ ≤ (β * ν) * (2 / Kminus) * Cbd := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hinv hβν
        · exact hF
        · exact hF0
        · exact mul_nonneg hβν (by positivity)
    _ = (2 * ν * Cbd / Kminus) * β := by ring

private lemma xNorm_const_mul (a c : ℝ) (u : ℝ → ℝ) :
    xNorm a (fun x => c * u x) = |c| * xNorm a u := by
  unfold xNorm
  have heq : (fun x => (c * u x) ^ 2 * gw a x) = fun x => c ^ 2 * (u x ^ 2 * gw a x) := by
    funext x; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma xNorm_add_le {a : ℝ} {f g : ℝ → ℝ}
    (hmf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hmg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hIf : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0))
    (hIg : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0)) :
    xNorm a (fun x => f x + g x) ≤ xNorm a f + xNorm a g := by
  set μ0 := volume.restrict (Ioi (0 : ℝ))
  have hgw_pos : ∀ x, 0 < gw a x := fun x => Real.exp_pos _
  have hgw_cont : Continuous (gw a) := by
    unfold gw
    exact Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2)
  have hprod_int : Integrable (fun x => f x * g x * gw a x) μ0 := by
    refine Integrable.mono' ((hIf.add hIg).const_mul (1 / 2 : ℝ))
      ((hmf.mul hmg).mul hgw_cont.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hgw_pos x)]
    have hsq : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
    have h1 : |f x| * |g x| ≤ (f x ^ 2 + g x ^ 2) / 2 := by
      have hfs : |f x| ^ 2 = f x ^ 2 := sq_abs (f x)
      have hgs : |g x| ^ 2 = g x ^ 2 := sq_abs (g x)
      nlinarith only [hsq, hfs, hgs]
    have h2 := mul_le_mul_of_nonneg_right h1 (hgw_pos x).le
    dsimp only [Pi.add_apply]
    linarith only [h2]
  set A := ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x
  set B := ∫ x in Ioi (0 : ℝ), f x * g x * gw a x
  set C := ∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x
  have hA : 0 ≤ A := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hgw_pos x).le
  have hC : 0 ≤ C := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hgw_pos x).le
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have heq : (fun x => (f x + t * g x) ^ 2 * gw a x) =
        fun x => (f x ^ 2 * gw a x + (2 * t) * (f x * g x * gw a x)) +
          t ^ 2 * (g x ^ 2 * gw a x) := by
      funext x; ring
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (f x + t * g x) ^ 2 * gw a x :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hgw_pos x).le
    have hi1 : Integrable (fun x => (2 * t) * (f x * g x * gw a x)) μ0 :=
      hprod_int.const_mul (2 * t)
    have hi2 : Integrable (fun x => t ^ 2 * (g x ^ 2 * gw a x)) μ0 :=
      hIg.const_mul (t ^ 2)
    have hi12 : Integrable (fun x => f x ^ 2 * gw a x + (2 * t) * (f x * g x * gw a x)) μ0 :=
      hIf.add hi1
    rw [heq, integral_add hi12 hi2, integral_add hIf hi1,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hcs : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBn
        have hq := hquad (-(A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at hq
        have hcalc : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hBn]
        linarith only [hq, hcalc]
      rw [hB0, hC0]; norm_num
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hq := hquad (-B / C)
      have hmul := mul_nonneg hq hCpos.le
      have hcalc : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
        field_simp [hCpos.ne']; ring
      linarith only [hmul, hcalc]
  have hB_le : B ≤ √A * √C := by
    rw [← Real.sqrt_mul hA]
    calc B ≤ |B| := le_abs_self B
      _ = √(B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
      _ ≤ √(A * C) := Real.sqrt_le_sqrt hcs
  have hsum_eq : ∫ x in Ioi (0 : ℝ), (f x + g x) ^ 2 * gw a x = A + 2 * B + C := by
    have heq : (fun x => (f x + g x) ^ 2 * gw a x) =
        fun x => (f x ^ 2 * gw a x + 2 * (f x * g x * gw a x)) + g x ^ 2 * gw a x := by
      funext x; ring
    have hi1 : Integrable (fun x => 2 * (f x * g x * gw a x)) μ0 := hprod_int.const_mul 2
    have hi12 : Integrable (fun x => f x ^ 2 * gw a x + 2 * (f x * g x * gw a x)) μ0 := hIf.add hi1
    rw [heq, integral_add hi12 hIg, integral_add hIf hi1, integral_const_mul]
  unfold xNorm
  rw [hsum_eq]
  have hle : A + 2 * B + C ≤ (√A + √C) ^ 2 := by
    have hsqA : √A ^ 2 = A := Real.sq_sqrt hA
    have hsqC : √C ^ 2 = C := Real.sq_sqrt hC
    nlinarith only [hB_le, hsqA, hsqC]
  calc √(A + 2 * B + C) ≤ √((√A + √C) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √A + √C := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C))

private lemma stripSupFn_const_mul (P M c : ℝ) (u v : ℝ → ℝ) :
    stripSupFn P M (fun x => c * u x) (fun x => c * v x) = |c| * stripSupFn P M u v := by
  unfold stripSupFn
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, abs_zero, max_self]
    by_cases hne : (stripSet P M).Nonempty
    · have himg : (fun _ : ℝ => (0 : ℝ)) '' stripSet P M = {0} := by
        ext y; simp [hne]
      rw [himg, csSup_singleton]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    by_cases hne : (stripSet P M).Nonempty
    · by_cases hB : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M)
      · have hB' : BddAbove ((fun x => max |c * u x| |c * v x|) '' stripSet P M) := by
          obtain ⟨B, hB⟩ := hB
          refine ⟨|c| * B, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ hc_pos.le]
          exact mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) hc_pos.le
        apply le_antisymm
        · apply csSup_le (hne.image _)
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ hc_pos.le]
          exact mul_le_mul_of_nonneg_left (le_csSup hB ⟨x, hx, rfl⟩) hc_pos.le
        · rw [← le_div_iff₀' hc_pos]
          apply csSup_le (hne.image _)
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [le_div_iff₀' hc_pos]
          have h1 : |c| * max |u x| |v x| = max |c * u x| |c * v x| := by
            rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ hc_pos.le]
          rw [h1]
          exact le_csSup hB' ⟨x, hx, rfl⟩
      · have hB' : ¬ BddAbove ((fun x => max |c * u x| |c * v x|) '' stripSet P M) := by
          intro hBc
          apply hB
          obtain ⟨B, hBc⟩ := hBc
          refine ⟨B / |c|, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [le_div_iff₀' hc_pos]
          have h1 : |c| * max |u x| |v x| = max |c * u x| |c * v x| := by
            rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ hc_pos.le]
          rw [h1]
          exact hBc ⟨x, hx, rfl⟩
        rw [Real.sSup_of_not_bddAbove hB', Real.sSup_of_not_bddAbove hB, mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]

private lemma stripSupFn_add_le {P M : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hB₁ : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M))
    (hB₂ : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M)) :
    stripSupFn P M (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      stripSupFn P M u₁ v₁ + stripSupFn P M u₂ v₂ := by
  by_cases hne : (stripSet P M).Nonempty
  · unfold stripSupFn
    apply csSup_le (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    have h1 : max |u₁ x| |v₁ x| ≤ sSup ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M) :=
      le_csSup hB₁ ⟨x, hx, rfl⟩
    have h2 : max |u₂ x| |v₂ x| ≤ sSup ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M) :=
      le_csSup hB₂ ⟨x, hx, rfl⟩
    have hu : |u₁ x + u₂ x| ≤ max |u₁ x| |v₁ x| + max |u₂ x| |v₂ x| :=
      (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have hv : |v₁ x + v₂ x| ≤ max |u₁ x| |v₁ x| + max |u₂ x| |v₂ x| :=
      (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact (max_le hu hv).trans (add_le_add h1 h2)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold stripSupFn
    simp only [hne, Set.image_empty, Real.sSup_empty, add_zero, le_refl]

private lemma y0FnNorm_const_mul {a P M c : ℝ} {E u v : ℝ → ℝ} :
    y0FnNorm a P M E (fun x => c * u x) (fun x => c * v x) =
      |c| * y0FnNorm a P M E u v := by
  unfold y0FnNorm
  rw [stripSupFn_const_mul]
  have heq : (fun x => √(E x) * (c * u x)) = fun x => c * (√(E x) * u x) := by
    funext x; ring
  rw [heq, xNorm_const_mul]
  ring

private lemma y0FnNorm_add_le {a P M : ℝ} {E u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (ha : 0 < a)
    (hB₁ : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M))
    (hB₂ : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M))
    (hm₁ : AEStronglyMeasurable (fun x => √(E x) * u₁ x) (volume.restrict (Ioi 0)))
    (hm₂ : AEStronglyMeasurable (fun x => √(E x) * u₂ x) (volume.restrict (Ioi 0)))
    (hI₁ : IntegrableOn (fun x => (√(E x) * u₁ x) ^ 2 * gw a x) (Ioi 0))
    (hI₂ : IntegrableOn (fun x => (√(E x) * u₂ x) ^ 2 * gw a x) (Ioi 0)) :
    y0FnNorm a P M E (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      y0FnNorm a P M E u₁ v₁ + y0FnNorm a P M E u₂ v₂ := by
  unfold y0FnNorm
  have hS := stripSupFn_add_le hB₁ hB₂
  have hX : xNorm a (fun x => √(E x) * (u₁ x + u₂ x)) ≤
      xNorm a (fun x => √(E x) * u₁ x) + xNorm a (fun x => √(E x) * u₂ x) := by
    have heq : (fun x => √(E x) * (u₁ x + u₂ x)) =
        fun x => √(E x) * u₁ x + √(E x) * u₂ x := by funext x; ring
    rw [heq]
    exact xNorm_add_le hm₁ hm₂ hI₁ hI₂
  have ha4 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := (Real.rpow_pos_of_pos ha _).le
  have hX' := mul_le_mul_of_nonneg_left hX ha4
  linarith only [hS, hX']

private lemma cutVu_eq_filtWu_add {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {ys : ChartState} {hβ : βmin ≤ ys.β}
    (hG : ys.gaugeG PF ρ χ F T hβ = 0) :
    ys.cutVu ν ρ χ F =
      fun x => ys.filtWu PF ρ χ F T hβ x +
        (ys.modeQ PF ρ χ F T hβ .weak * (PF.five ys.β hβ).chiU .weak x +
         ys.modeQ PF ρ χ F T hβ .amp * (PF.five ys.β hβ).chiU .amp x) := by
  funext x
  unfold ChartState.gaugeG FiveModeData.sigmaFn at hG
  unfold ChartState.filtWu ChartState.remRu ChartState.augUu FiveModeData.chiU ChartState.modeQ
  linear_combination -(hG * refFaU ν ys.β x)

private lemma cutVv_eq_filtWv_add {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {ys : ChartState} {hβ : βmin ≤ ys.β}
    (hG : ys.gaugeG PF ρ χ F T hβ = 0) :
    ys.cutVv ν ρ χ T =
      fun x => ys.filtWv PF ρ χ F T hβ x +
        (ys.modeQ PF ρ χ F T hβ .weak * (PF.five ys.β hβ).chiV .weak x +
         ys.modeQ PF ρ χ F T hβ .amp * (PF.five ys.β hβ).chiV .amp x) := by
  funext x
  unfold ChartState.gaugeG FiveModeData.sigmaFn at hG
  unfold ChartState.filtWv ChartState.remRv ChartState.augUv FiveModeData.chiV ChartState.modeQ
  linear_combination -(hG * refFaV ν ys.β x)

private lemma bddAbove_const_mul_max {P M c : ℝ} {u v : ℝ → ℝ}
    (hB : BddAbove ((fun x => max |u x| |v x|) '' stripSet P M)) :
    BddAbove ((fun x => max |c * u x| |c * v x|) '' stripSet P M) := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨|c| * B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg c)]
  exact mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) (abs_nonneg c)

private lemma bddAbove_add_max {P M : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hB₁ : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M))
    (hB₂ : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M)) :
    BddAbove ((fun x => max |u₁ x + u₂ x| |v₁ x + v₂ x|) '' stripSet P M) := by
  obtain ⟨B₁, hB₁⟩ := hB₁
  obtain ⟨B₂, hB₂⟩ := hB₂
  refine ⟨B₁ + B₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hu : |u₁ x + u₂ x| ≤ max |u₁ x| |v₁ x| + max |u₂ x| |v₂ x| :=
    (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  have hv : |v₁ x + v₂ x| ≤ max |u₁ x| |v₁ x| + max |u₂ x| |v₂ x| :=
    (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  exact (max_le hu hv).trans (add_le_add (hB₁ ⟨x, hx, rfl⟩) (hB₂ ⟨x, hx, rfl⟩))

private lemma integrableOn_add_sq_gw {a : ℝ} {f g : ℝ → ℝ}
    (hmf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hmg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hIf : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0))
    (hIg : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => (f x + g x) ^ 2 * gw a x) (Ioi 0) := by
  have hgw_cont : Continuous (gw a) := by
    unfold gw
    exact Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2)
  refine Integrable.mono' ((hIf.add hIg).const_mul (2 : ℝ))
    (((hmf.add hmg).pow 2).mul hgw_cont.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hgw : 0 < gw a x := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hgw.le)]
  have h1 : (f x + g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) := by nlinarith only [sq_nonneg (f x - g x)]
  have h2 := mul_le_mul_of_nonneg_right h1 hgw.le
  dsimp only [Pi.add_apply]
  linarith only [h2]

/-- Elementary `sSup` bootstrap: if `y.β` is continuous on `[s₀, s_ext]` with `y.β s₀ = β₀ > 0`, and
whenever `β₀ / 2 ≤ y.β t` we have `HasDerivWithinAt y.β d (Icc s₀ s_ext) t` with `0 < d`, then
`β₀ ≤ y.β s` for all `s ∈ Icc s₀ s₁`. -/
private lemma beta_ge_init_on_Icc {yβ : ℝ → ℝ} {s₀ s₁ s_ext β₀ : ℝ}
    (hs1ext : s₁ ≤ s_ext) (hβ₀ : 0 < β₀)
    (hcont : ContinuousOn yβ (Icc s₀ s_ext)) (hinit : yβ s₀ = β₀)
    (hpos : ∀ t ∈ Icc s₀ s₁, β₀ / 2 ≤ yβ t → ∃ d > 0, HasDerivWithinAt yβ d (Icc s₀ s_ext) t) :
    ∀ s ∈ Icc s₀ s₁, β₀ ≤ yβ s := by
  intro s hs
  by_contra hlt
  push Not at hlt
  set E : Set ℝ := {t ∈ Icc s₀ s | β₀ ≤ yβ t}
  have hE_ne : E.Nonempty := ⟨s₀, ⟨le_rfl, hs.1⟩, hinit.ge⟩
  have hE_bdd : BddAbove E := ⟨s, fun t ht => ht.1.2⟩
  set tstar := sSup E
  have hsub_ext : Icc s₀ s ⊆ Icc s₀ s_ext := Icc_subset_Icc le_rfl (hs.2.trans hs1ext)
  have hE_closed : IsClosed E :=
    (hcont.mono hsub_ext).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have htstar_mem : tstar ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
  have htstar_lt : tstar < s := lt_of_le_of_ne htstar_mem.1.2 (fun heq => by
    have h1 := htstar_mem.2; rw [heq] at h1; linarith only [h1, hlt])
  have hcont_at : ContinuousWithinAt yβ (Icc s₀ s) tstar :=
    (hcont.mono hsub_ext) tstar htstar_mem.1
  have hnhds : {t | β₀ / 2 < yβ t} ∈ 𝓝[Icc s₀ s] tstar :=
    hcont_at (isOpen_Ioi.mem_nhds (show β₀ / 2 < yβ tstar by linarith only [htstar_mem.2, hβ₀]))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  set t₂ := min s (tstar + δ / 2)
  have htstar_lt_t2 : tstar < t₂ := lt_min htstar_lt (by linarith only [hδ])
  have ht2_le_s : t₂ ≤ s := min_le_left _ _
  have hIcc_sub_s : Icc tstar t₂ ⊆ Icc s₀ s := Icc_subset_Icc htstar_mem.1.1 ht2_le_s
  have hIcc_sub_s1 : Icc tstar t₂ ⊆ Icc s₀ s₁ := hIcc_sub_s.trans (Icc_subset_Icc le_rfl hs.2)
  have hIcc_sub_ext : Icc tstar t₂ ⊆ Icc s₀ s_ext := hIcc_sub_s.trans hsub_ext
  have hge_half : ∀ t ∈ Icc tstar t₂, β₀ / 2 ≤ yβ t := by
    intro t ht
    have hdist : dist t tstar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith only [ht.1])]
      have ht_le : t ≤ tstar + δ / 2 := ht.2.trans (min_le_right _ _)
      linarith only [ht_le, hδ]
    exact (hball ⟨hdist, hIcc_sub_s ht⟩).le
  have hmono : MonotoneOn yβ (Icc tstar t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc tstar t₂) (hcont.mono hIcc_sub_ext) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, _, hd⟩ := hpos t (hIcc_sub_s1 (Ioo_subset_Icc_self ht)) (hge_half t (Ioo_subset_Icc_self ht))
      have hmem : Icc s₀ s_ext ∈ 𝓝 t :=
        Icc_mem_nhds (lt_of_le_of_lt htstar_mem.1.1 ht.1)
          (lt_of_lt_of_le ht.2 (ht2_le_s.trans (hs.2.trans hs1ext)))
      exact (hd.hasDerivAt hmem).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd_pos, hd⟩ :=
        hpos t (hIcc_sub_s1 (Ioo_subset_Icc_self ht)) (hge_half t (Ioo_subset_Icc_self ht))
      have hmem : Icc s₀ s_ext ∈ 𝓝 t :=
        Icc_mem_nhds (lt_of_le_of_lt htstar_mem.1.1 ht.1)
          (lt_of_lt_of_le ht.2 (ht2_le_s.trans (hs.2.trans hs1ext)))
      rw [(hd.hasDerivAt hmem).deriv]
      exact hd_pos.le
  have ht2_ge : β₀ ≤ yβ t₂ :=
    htstar_mem.2.trans (hmono ⟨le_rfl, htstar_lt_t2.le⟩ ⟨htstar_lt_t2.le, le_rfl⟩ htstar_lt_t2.le)
  have ht2_mem_E : t₂ ∈ E := ⟨⟨htstar_mem.1.1.trans htstar_lt_t2.le, ht2_le_s⟩, ht2_ge⟩
  have ht2_le_tstar : t₂ ≤ tstar := le_csSup hE_bdd ht2_mem_E
  linarith only [htstar_lt_t2, ht2_le_tstar]

/-- Zero-integral barrier proof of `K₀ / 2 < y.K s ∧ y.K s ≤ K₀` on `Icc s₀ s₁` using the monotone
barrier `φ(t) = log (y.K t) - (y.β t)^(-γ)` with `γ = (ν⁻¹ - pExp ρ) / 2 > 0`. -/
private lemma K_bounds_on_Icc {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ s_ext β₀ K₀ γ : ℝ}
    (hs01 : s₀ ≤ s₁) (hs1ext : s₁ ≤ s_ext) (hK₀ : 0 < K₀)
    (hβ₀_eq : y.β s₀ = β₀) (hK₀_eq : y.K s₀ = K₀) (hβ₀_lt_log2 : β₀ ^ (-γ) < Real.log 2)
    (hcontβ : ContinuousOn y.β (Icc s₀ s_ext))
    (hcontK : ContinuousOn y.K (Icc s₀ s_ext))
    (hderivβ : ∀ t ∈ Icc s₀ s_ext, HasDerivWithinAt y.β ((y.state t).phiBeta ν ρ) (Icc s₀ s_ext) t)
    (hderivK : ∀ t ∈ Icc s₀ s_ext, HasDerivWithinAt y.K ((y.state t).phiK ν) (Icc s₀ s_ext) t)
    (hβ_ge : ∀ t ∈ Icc s₀ s₁, 1 < y.β t)
    (hK_pos : ∀ t ∈ Icc s₀ s₁, 0 < y.K t)
    (hμ_nn : ∀ t ∈ Icc s₀ s₁, 0 ≤ (y.state t).mu ν)
    (hbarrier : ∀ t ∈ Icc s₀ s₁,
      (y.state t).A * (y.state t).mu ν ≤ γ * (y.β t) ^ (-γ) * (y.state t).speedE ν ρ) :
    ∀ s ∈ Icc s₀ s₁, K₀ / 2 < y.K s ∧ y.K s ≤ K₀ := by
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc le_rfl hs1ext
  rcases eq_or_lt_of_le hs01 with rfl | hlt
  · intro s hs
    have hse : s = s₀ := le_antisymm hs.2 hs.1
    rw [hse, hK₀_eq]
    exact ⟨by linarith only [hK₀], le_rfl⟩
  · have hK_anti : AntitoneOn y.K (Icc s₀ s₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s₁) (hcontK.mono hsub) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have hmem : Icc s₀ s_ext ∈ 𝓝 t := Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs1ext)
        exact ((hderivK t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt hmem).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htcc : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
        have hmem : Icc s₀ s_ext ∈ 𝓝 t := Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs1ext)
        rw [((hderivK t (hsub htcc)).hasDerivAt hmem).deriv]
        have hμt := hμ_nn t htcc
        unfold ChartState.mu at hμt
        unfold ChartState.phiK ChartState.A ChartState.mu
        dsimp only [ChartTraj.state] at hμt ⊢
        have h1 : 0 ≤ Real.exp (2 * y.h t) * refMu ν (y.β t) * y.K t :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le hμt) (hK_pos t htcc).le
        linarith only [h1]
    set φ : ℝ → ℝ := fun t => Real.log (y.K t) - (y.β t) ^ (-γ)
    have hφ_cont : ContinuousOn φ (Icc s₀ s₁) := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.log (hcontK.mono hsub) (fun t ht => (hK_pos t ht).ne')
      · exact (hcontβ.mono hsub).rpow_const (fun t ht => Or.inl (by linarith only [hβ_ge t ht]))
    have hφ_deriv : ∀ t ∈ Ioo s₀ s₁,
        HasDerivAt φ (γ * (y.β t) ^ (-γ) * (y.state t).speedE ν ρ - (y.state t).A * (y.state t).mu ν) t := by
      intro t ht
      have htcc : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
      have hmem : Icc s₀ s_ext ∈ 𝓝 t := Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs1ext)
      have hdβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t :=
        (hderivβ t (hsub htcc)).hasDerivAt hmem
      have hdK : HasDerivAt y.K (-((y.state t).A * (y.state t).mu ν * y.K t)) t :=
        (hderivK t (hsub htcc)).hasDerivAt hmem
      have hKt : 0 < y.K t := hK_pos t htcc
      have hβt : 0 < y.β t := by linarith only [hβ_ge t htcc]
      have hdlog : HasDerivAt (fun r => Real.log (y.K r)) (-((y.state t).A * (y.state t).mu ν)) t := by
        refine (hdK.log hKt.ne').congr_deriv ?_
        field_simp [hKt.ne']
      have hdrpow : HasDerivAt (fun r => (y.β r) ^ (-γ))
          (-(γ * (y.β t) ^ (-γ) * (y.state t).speedE ν ρ)) t := by
        have h1 := hdβ.rpow_const (p := -γ) (Or.inl hβt.ne')
        refine h1.congr_deriv ?_
        have hrp : (y.β t) ^ (-γ - 1) * y.β t = (y.β t) ^ (-γ) := by
          rw [Real.rpow_sub hβt, Real.rpow_one, div_mul_cancel₀ _ hβt.ne']
        calc (y.β t * (y.state t).speedE ν ρ) * (-γ) * (y.β t) ^ (-γ - 1)
            = -γ * ((y.β t) ^ (-γ - 1) * y.β t) * (y.state t).speedE ν ρ := by ring
          _ = -(γ * (y.β t) ^ (-γ) * (y.state t).speedE ν ρ) := by rw [hrp]; ring
      exact (hdlog.sub hdrpow).congr_deriv (by ring)
    have hφ_mono : MonotoneOn φ (Icc s₀ s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hφ_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ht).deriv]
        linarith only [hbarrier t (Ioo_subset_Icc_self ht)]
    intro s hs
    refine ⟨?_, ?_⟩
    · have hle : φ s₀ ≤ φ s := hφ_mono ⟨le_rfl, hlt.le⟩ hs hs.1
      have hβs_pos : 0 < (y.β s) ^ (-γ) := Real.rpow_pos_of_pos (by linarith only [hβ_ge s hs]) _
      have hlog_lt : Real.log (K₀ / 2) < Real.log (y.K s) := by
        rw [Real.log_div hK₀.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        have hφ0 : φ s₀ = Real.log K₀ - β₀ ^ (-γ) := by simp only [φ, hK₀_eq, hβ₀_eq]
        have hφs : φ s = Real.log (y.K s) - (y.β s) ^ (-γ) := rfl
        linarith only [hle, hφ0, hφs, hβ₀_lt_log2, hβs_pos]
      have h1 := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_log (by positivity : (0 : ℝ) < K₀ / 2), Real.exp_log (hK_pos s hs)] at h1
    · have h1 := hK_anti ⟨le_rfl, hlt.le⟩ hs hs.1
      rwa [hK₀_eq] at h1

/-- Large-`β` asymptotic thresholds for `rc9:tubeimplies` extracted into a clean standalone lemma. -/
private lemma tubeimplies_thresholds {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 2 / 3 < ν) (hpL : pExp ρ < ν⁻¹) (hρ : 2 ≤ ρ)
    (Ncent M₀ Ncomp Nσ CD CG : PosPoly) :
    let γ := (ν⁻¹ - pExp ρ) / 2
    ∃ βthr : ℝ, Real.exp 1 ≤ βthr ∧ 2 ≤ βthr ∧
      ∀ β ≥ βthr,
        let a3 := 3 * Real.log β
        β ^ (-γ) < Real.log 2 ∧
        8 ≤ pExp ρ * (β / (2 * (ρ : ℝ) * C.Kplus)) ^ pExp ρ ∧
        pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval a3 * β ^ (pExp ρ - ν⁻¹) ≤ 1 ∧
        pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval a3 * β ^ (pExp ρ - ν⁻¹) ≤
          γ * β ^ (-γ) ∧
        M₀.eval a3 * β ^ (1 - pExp ρ) ≤ 1 / 24 ∧
        (Ncomp.mul Ncent).eval a3 * β ^ (-ν⁻¹) ≤ 1 ∧
        (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval a3 *
          (M₀.eval a3 * β ^ (1 - pExp ρ)) * β ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 ∧
        β ^ (-C.H) ≤ 1 / 8 := by
  intro γ
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hpL]
  have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith only [this]
  have hp_gt1 : 1 < pExp ρ := one_lt_pExp hρ_gt1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL_pos : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp_gt1]
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_gt1]
  set cK : ℝ := pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ
  have hcK : 0 < cK := by positivity
  have ht1 : ∀ᶠ β : ℝ in atTop, β ^ (-γ) < Real.log 2 :=
    (tendsto_rpow_neg_atTop hγ).eventually (gt_mem_nhds (Real.log_pos one_lt_two))
  have ht2 : ∀ᶠ β : ℝ in atTop, 8 ≤ pExp ρ * (β / (2 * (ρ : ℝ) * C.Kplus)) ^ pExp ρ := by
    have hpow : Tendsto (fun β : ℝ => β ^ pExp ρ) atTop atTop :=
      tendsto_rpow_atTop (by linarith only [hp_gt1])
    have hmul : Tendsto (fun β : ℝ => (pExp ρ / (2 * (ρ : ℝ) * C.Kplus) ^ pExp ρ) * β ^ pExp ρ)
        atTop atTop :=
      hpow.const_mul_atTop (by positivity)
    filter_upwards [hmul.eventually_ge_atTop 8, eventually_gt_atTop (0 : ℝ)] with β hβ hβ0
    have heq : pExp ρ * (β / (2 * (ρ : ℝ) * C.Kplus)) ^ pExp ρ =
        (pExp ρ / (2 * (ρ : ℝ) * C.Kplus) ^ pExp ρ) * β ^ pExp ρ := by
      rw [Real.div_rpow hβ0.le (by positivity)]; ring
    rwa [heq]
  have hP3 := ((PosPoly.const cK hcK).mul Ncent).tendsto_eval_three_log_mul_rpow_neg hγ
  have ht3 : ∀ᶠ β : ℝ in atTop,
      ((PosPoly.const cK hcK).mul Ncent).eval (3 * Real.log β) * β ^ (-γ) ≤ min 1 γ :=
    hP3.eventually (Iic_mem_nhds (lt_min one_pos hγ))
  have hP4 := M₀.tendsto_eval_three_log_mul_rpow_neg hpm1
  have ht4 : ∀ᶠ β : ℝ in atTop, M₀.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 / 24 :=
    hP4.eventually (Iic_mem_nhds (by norm_num))
  have hP5 := (Ncomp.mul Ncent).tendsto_eval_three_log_mul_rpow_neg hL_pos
  have ht5 : ∀ᶠ β : ℝ in atTop,
      (Ncomp.mul Ncent).eval (3 * Real.log β) * β ^ (-ν⁻¹) ≤ 1 :=
    hP5.eventually (Iic_mem_nhds one_pos)
  set Q6 : PosPoly := (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).mul M₀
  have hP6 := Q6.tendsto_eval_three_log_mul_rpow_neg (by norm_num : (0 : ℝ) < 1 / 2)
  have ht6 : ∀ᶠ β : ℝ in atTop, Q6.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 :=
    hP6.eventually (Iic_mem_nhds (by norm_num))
  have hHpos : 0 < C.H := by linarith only [C.hH]
  have ht7 : ∀ᶠ β : ℝ in atTop, β ^ (-C.H) ≤ 1 / 8 :=
    (tendsto_rpow_neg_atTop hHpos).eventually (Iic_mem_nhds (by norm_num))
  have hall := (ht1.and (ht2.and (ht3.and (ht4.and (ht5.and (ht6.and ht7))))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨B, hB⟩ := hall
  refine ⟨max (max (Real.exp 1) 2) B, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), fun β hβ => ?_⟩
  have hβB : B ≤ β := le_trans (le_max_right _ _) hβ
  have hβ2 : 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ1 : 1 ≤ β := by linarith only [hβ2]
  have hβ0 : 0 < β := by linarith only [hβ2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hB β hβB
  have h3_eq : ((PosPoly.const cK hcK).mul Ncent).eval (3 * Real.log β) =
      cK * Ncent.eval (3 * Real.log β) := by
    rw [PosPoly.eval_mul, PosPoly.eval_const]
  rw [h3_eq] at h3
  have hsplit : β ^ (pExp ρ - ν⁻¹) = β ^ (-γ) * β ^ (-γ) := by
    rw [← Real.rpow_add hβ0]
    congr 1; dsimp only [γ]; ring
  have hβγ_le1 : β ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith only [hγ])
  have h3a : cK * Ncent.eval (3 * Real.log β) * β ^ (pExp ρ - ν⁻¹) ≤ 1 := by
    rw [hsplit, ← mul_assoc]
    calc cK * Ncent.eval (3 * Real.log β) * β ^ (-γ) * β ^ (-γ)
        ≤ (min 1 γ) * β ^ (-γ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hβ0 _).le
      _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hβγ_le1 (Real.rpow_pos_of_pos hβ0 _).le zero_le_one
      _ = 1 := one_mul 1
  have h3b : cK * Ncent.eval (3 * Real.log β) * β ^ (pExp ρ - ν⁻¹) ≤ γ * β ^ (-γ) := by
    rw [hsplit, ← mul_assoc]
    calc cK * Ncent.eval (3 * Real.log β) * β ^ (-γ) * β ^ (-γ)
        ≤ (min 1 γ) * β ^ (-γ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hβ0 _).le
      _ ≤ γ * β ^ (-γ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hβ0 _).le
  have h4' : M₀.eval (3 * Real.log β) * β ^ (1 - pExp ρ) ≤ 1 / 24 := by
    have heq : -(pExp ρ - 1) = 1 - pExp ρ := by ring
    rwa [heq] at h4
  have h6' : (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval (3 * Real.log β) *
      (M₀.eval (3 * Real.log β) * β ^ (1 - pExp ρ)) * β ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 := by
    have hβ1p : β ^ (1 - pExp ρ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith only [hp_gt1])
    have ha3_nn : 0 ≤ 3 * Real.log β := mul_nonneg (by norm_num) (Real.log_nonneg hβ1)
    have hQ6_eq : Q6.eval (3 * Real.log β) =
        (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval (3 * Real.log β) *
          M₀.eval (3 * Real.log β) := PosPoly.eval_mul _ _ _
    have hnn1 : 0 ≤ (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval (3 * Real.log β) *
        M₀.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ)) := by
      have := (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval_nonneg ha3_nn
      have := M₀.eval_nonneg ha3_nn
      positivity
    calc (Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval (3 * Real.log β) *
            (M₀.eval (3 * Real.log β) * β ^ (1 - pExp ρ)) * β ^ (-(1 / 2 : ℝ))
        = ((Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval (3 * Real.log β) *
            M₀.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ))) * β ^ (1 - pExp ρ) := by ring
      _ ≤ ((Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))).eval (3 * Real.log β) *
            M₀.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hβ1p hnn1
      _ = Q6.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ)) := by rw [hQ6_eq]; ring
      _ ≤ 1 / 8 := h6
  exact ⟨h1, h2, h3a, h3b, h4', h5, h6', h7⟩

/-- Helper: given `β ≥ βthr`, `K ∈ [C.Kminus / 4, 2 * C.Kplus]`, `1 ≤ a ≤ 3 log β`,
`0 ≤ μ ≤ Ncent(a) β^(-ν⁻¹)`, derive `2 * calWdot β ≤ p B`, `p B μ ≤ a`, and `p B μ / a ≤ γ β^(-γ)`. -/
private lemma chart_smallness_of_thr {ν : ℝ} {ρ : ℕ} {C : CutsData} {Ncent : PosPoly}
    {β K a μ γ : ℝ}
    (hρ : 2 ≤ ρ) (hβ_e : Real.exp 1 ≤ β) (hK_lo : C.Kminus / 4 ≤ K) (hK_hi : K ≤ 2 * C.Kplus)
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3 * Real.log β)
    (hμ0 : 0 ≤ μ) (hμ_le : μ ≤ Ncent.eval a * β ^ (-ν⁻¹))
    (h2 : 8 ≤ pExp ρ * (β / (2 * (ρ : ℝ) * C.Kplus)) ^ pExp ρ)
    (h3a : pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval (3 * Real.log β) *
      β ^ (pExp ρ - ν⁻¹) ≤ 1)
    (h3b : pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval (3 * Real.log β) *
      β ^ (pExp ρ - ν⁻¹) ≤ γ * β ^ (-γ)) :
    2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
    pExp ρ * chartB ρ β K * μ ≤ a ∧
    pExp ρ * chartB ρ β K * μ / a ≤ γ * β ^ (-γ) := by
  have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith only [this]
  have hp_gt1 : 1 < pExp ρ := one_lt_pExp hρ_gt1
  have hp0 : 0 < pExp ρ := by linarith only [hp_gt1]
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hK0 : 0 < K := by linarith only [hKm, hK_lo]
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_gt1]
  have hβ1 : 1 < β := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hβ_e
  have hβ0 : 0 < β := by linarith only [hβ1]
  have hlog_ge1 : 1 ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos 1) hβ_e
    rwa [Real.log_exp] at this
  have hWd_le4 : calWdot β ≤ 4 := by
    unfold calWdot
    have hdiv : 2 / Real.log β ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [hlog_ge1])]
      linarith only [hlog_ge1]
    linarith only [hdiv]
  have hB_lo : (β / (2 * (ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ chartB ρ β K := by
    unfold chartB
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (ρ : ℝ) * K ≤ 2 * (ρ : ℝ) * C.Kplus := by nlinarith only [hρ0, hK_hi]
    exact mul_le_mul_of_nonneg_left hmul hβ0.le
  have hW_bound : 2 * calWdot β ≤ pExp ρ * chartB ρ β K := by
    have h1 := mul_le_mul_of_nonneg_left hB_lo hp0.le
    linarith only [hWd_le4, h2, h1]
  have hB_hi : chartB ρ β K ≤ (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * β ^ pExp ρ := by
    unfold chartB
    rw [← Real.mul_rpow (by positivity) hβ0.le]
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [div_le_iff₀ (by positivity)]
    have h2' : 1 ≤ 4 / ((ρ : ℝ) * C.Kminus) * ((ρ : ℝ) * K) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith only [hρ0, hK_lo]
    have h3' := mul_le_mul_of_nonneg_left h2' hβ0.le
    linarith only [h3']
  have hN_mono : Ncent.eval a ≤ Ncent.eval (3 * Real.log β) :=
    Ncent.eval_mono (by linarith only [ha1]) ha3
  have hpBμ_le : pExp ρ * chartB ρ β K * μ ≤
      pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval (3 * Real.log β) * β ^ (pExp ρ - ν⁻¹) := by
    have hB0 : 0 ≤ chartB ρ β K := by unfold chartB; positivity
    have h1 : pExp ρ * chartB ρ β K * μ ≤
        (pExp ρ * ((4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * β ^ pExp ρ)) *
          (Ncent.eval (3 * Real.log β) * β ^ (-ν⁻¹)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hB_hi hp0.le
      · exact hμ_le.trans (mul_le_mul_of_nonneg_right hN_mono (Real.rpow_pos_of_pos hβ0 _).le)
      · exact hμ0
      · positivity
    have hrp : β ^ pExp ρ * β ^ (-ν⁻¹) = β ^ (pExp ρ - ν⁻¹) := by
      rw [← Real.rpow_add hβ0, sub_eq_add_neg]
    calc pExp ρ * chartB ρ β K * μ
        ≤ pExp ρ * ((4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * β ^ pExp ρ) *
            (Ncent.eval (3 * Real.log β) * β ^ (-ν⁻¹)) := h1
      _ = pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval (3 * Real.log β) *
            (β ^ pExp ρ * β ^ (-ν⁻¹)) := by ring
      _ = pExp ρ * (4 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Ncent.eval (3 * Real.log β) *
            β ^ (pExp ρ - ν⁻¹) := by rw [hrp]
  have hpBμ_le_a : pExp ρ * chartB ρ β K * μ ≤ a := le_trans (hpBμ_le.trans h3a) ha1
  have hpBμ_div : pExp ρ * chartB ρ β K * μ / a ≤ γ * β ^ (-γ) :=
    (div_le_self (by unfold chartB; positivity) ha1).trans (hpBμ_le.trans h3b)
  exact ⟨hW_bound, hpBμ_le_a, hpBμ_div⟩

private lemma speed_upper_of_K_le {ρ : ℕ} {C : CutsData} {Ng : PosPoly}
    {β K A a μ : ℝ}
    (hρ : 2 ≤ ρ) (hβ1 : 1 < β) (hK0 : 0 < K) (hK_hi : K ≤ C.Kplus)
    (hA_lo : 0 < A) (hA_hi : A ≤ 2) (ha1 : 1 ≤ a) (hμ0 : 0 ≤ μ)
    (hsmall : pExp ρ * chartB ρ β K * μ ≤ a)
    (hW2 : 2 * calWdot β ≤ pExp ρ * chartB ρ β K)
    (hStepIV : 8 * a * ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≤ Ng.eval a) :
    0 < chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ∧
    chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ≤ Ng.eval a * β ^ (-pExp ρ) := by
  have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith only [this]
  have hp_gt1 : 1 < pExp ρ := one_lt_pExp hρ_gt1
  have hp0 : 0 < pExp ρ := by linarith only [hp_gt1]
  have hβ0 : 0 < β := by linarith only [hβ1]
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_gt1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hB0 : 0 < chartB ρ β K := by unfold chartB; positivity
  have hpB0 : 0 < pExp ρ * chartB ρ β K := mul_pos hp0 hB0
  have hWd0 : 0 ≤ calWdot β := (calWdot_pos hβ1).le
  have hsb := chart_speed_bounds hA_lo (by linarith only [ha1]) hpB0 hμ0 hsmall hWd0 hW2
  refine ⟨lt_of_lt_of_le (div_pos (mul_pos hA_lo (by linarith only [ha1])) hpB0) hsb.1, ?_⟩
  have hB_lo : β ^ pExp ρ / ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≤ chartB ρ β K := by
    unfold chartB
    rw [← Real.div_rpow hβ0.le (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_hi hρ0.le) hβ0.le
  have hinvB : (pExp ρ * chartB ρ β K)⁻¹ ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β ^ (-pExp ρ) := by
    have hpB_ge : β ^ pExp ρ / ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≤ pExp ρ * chartB ρ β K := by
      calc β ^ pExp ρ / ((ρ : ℝ) * C.Kplus) ^ pExp ρ
          ≤ chartB ρ β K := hB_lo
        _ = 1 * chartB ρ β K := (one_mul _).symm
        _ ≤ pExp ρ * chartB ρ β K := mul_le_mul_of_nonneg_right hp_gt1.le hB0.le
    have h1 := inv_anti₀ (by positivity) hpB_ge
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hβ0.le] at h1
    exact h1
  calc chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β)
      ≤ 4 * A * a / (pExp ρ * chartB ρ β K) := hsb.2
    _ = (4 * A * a) * (pExp ρ * chartB ρ β K)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (8 * a) * (((ρ : ℝ) * C.Kplus) ^ pExp ρ * β ^ (-pExp ρ)) := by
        apply mul_le_mul (by nlinarith only [hA_hi, ha1]) hinvB (inv_nonneg.mpr hpB0.le)
          (by linarith only [ha1])
    _ = (8 * a * ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * β ^ (-pExp ρ) := by ring
    _ ≤ Ng.eval a * β ^ (-pExp ρ) :=
        mul_le_mul_of_nonneg_right hStepIV (Real.rpow_pos_of_pos hβ0 _).le

/-! ### 3. Theorem `rc9:closure` (#69, paper line 29981) -/

/-- **Theorem `rc9:closure` (#69, paper line 29981)** given `rc9_admissible_statement'`,
`hottempv5_reserve_statement'`, `filteredprepv6_theorem_statement'`, `fimiv7_cutprepared_statement'`,
and `Need.ClosureInputs`. -/
theorem rc9_closure_of_adm {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' PF ρ C χ)
    (hRes : hottempv5_reserve_statement' ν ρ C.Kminus C.Kplus)
    (hFilt : filteredprepv6_theorem_statement' PF ρ C χ)
    (hCut : fimiv7_cutprepared_statement' ν ρ C χ)
    (hIn : Need.ClosureInputs PF ρ C χ) :
    rc9_closure_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp Ng hPf1 hPamp1
  have hν_half : 1 / 2 ≤ ν := by linarith only [hν1]
  have hν0 : 0 < ν := by linarith only [hν1]
  obtain ⟨Cbd, _Nadm, _Ninit, _Np, βadm, hCbd, hβadm, hAdm_main⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨ell, hell, Nδ, Nn, Ngi, Ngrad, CG, CPr, CD₀, Cstar, S0, mGrad, βbar,
      hCstar, hS0, hβbar, hBar_main⟩ :=
    hIn hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp Ng hPf1 hPamp1
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  obtain ⟨Ccap_res, _Nres, βres0, hCcap_res, _hβres0, hRes_H⟩ :=
    hRes hν_half hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Ng Nδ Nn Nn C.R C.Kc C.Kh 2 Cbd
      C.hR_pos C.hKc hKh_pos (by norm_num) hCbd
  obtain ⟨βres, _hβres_ge, hRes_main⟩ := hRes_H C.H (two_mul_pExp_lt_H hν1 hpL)
  set Ccap : ℝ := max Ccap_res Cbd
  have hCcap : 0 < Ccap := lt_of_lt_of_le hCcap_res (le_max_left _ _)
  set CF : ℝ := 2 * ν * Cbd / C.Kminus
  have hCF : 0 < CF := div_pos (mul_pos (mul_pos two_pos hν0) hCbd) C.hKminus_pos
  obtain ⟨Nfilt, βfilt, _hβfilt, hFilt_q⟩ :=
    hFilt hχ M₀ Ng Nδ Nn Ngi (PosPoly.const 1 one_pos) Cstar CF S0 Ccap hCstar hCF hS0 hCcap
  obtain ⟨_Nfq, hFilt_main⟩ := hFilt_q 0
  have hm1_lt : (5 / 2 : ℝ) < C.Jsp + 1 := by linarith only [C.hJsp]
  have hH_pos : 0 < C.H := by linarith only [C.hH]
  obtain ⟨βcut, _hβcut, hCut_main⟩ :=
    hCut hν_half hν2 hρ hpL hχ M₀ Ng Nδ Nn Ngi Ngrad Cstar CF S0 Ccap mGrad (5 / 2) C.H
      hCstar hCF hS0 hCcap (by norm_num) hm1_lt hH_pos
  set CD : PosPoly := (Nfilt.smulPos 2 two_pos).maxPoly CD₀
  set CP : PosPoly := (Nfilt.smulPos 2 two_pos).add (CPr.smulPos 2 two_pos)
  set βstar : ℝ := max (max βadm βbar) (max βres (max βfilt βcut))
  have hβstar : βmin ≤ βstar := le_trans hβadm (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap, βstar, hCstar, hS0, hCcap, hβstar, ?_⟩
  intro β₀ K₀ hβ₀ α hβ₀s hKlo hKhi hα F T τmax y s₀ s₁ s_ext
  dsimp only
  intro hctx hs01 hs1ext hβ0eq hK0eq hτ0eq htraj hTI
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc le_rfl hs1ext
  have hβ₀_adm : βadm ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀s
  have hAdm_pt := (hAdm_main β₀ K₀ hβ₀ hβ₀_adm hKlo hKhi).2 α hα
  have hF0_adm : IsAdmissibleDatum (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) := hAdm_pt.1
  have hT0_adm : IsAdmissibleDatum (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) := hAdm_pt.2.1
  have hF0_le : ∀ X, familyF0 PF ρ C χ β₀ K₀ hβ₀ α X ≤ Cbd := fun X => (hAdm_pt.2.2.1 X).1
  have hT0_le : ∀ X, familyT0 PF ρ C χ β₀ K₀ hβ₀ α X ≤
      Cbd * (ChartState.mk β₀ K₀ (familyH0 PF β₀ hβ₀ α) 0 0).Theta ρ :=
    fun X => (hAdm_pt.2.2.1 X).2
  have hF0_c1 : ContDiff ℝ 1 (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) := hF0_adm.smooth.of_le (by simp)
  have hT0_c1 : ContDiff ℝ 1 (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) := hT0_adm.smooth.of_le (by simp)
  have hF_le_Cbd : ∀ s ∈ Icc s₀ s₁, ∀ X : ℝ, F (y.τ s) X ≤ Cbd := by
    intro s hs X
    have hτs := hctx.τ_mem s (hsub hs)
    exact hctx.sol.fuel_le hν0.le (fun r => by unfold expPow; positivity)
      hF0_adm.nonneg hF0_le (y.τ s) ⟨hτs.1, hτs.2⟩ X
  have hFuel_scaled : ∀ s ∈ Icc s₀ s₁, ∀ X : ℝ,
      (y.state s).q * ν * F (y.τ s) X ≤ CF * y.β s := by
    intro s hs X
    have hG := hTI.1 s hs
    have hβ_gt1 := hctx.β_gt_one s (hsub hs)
    have hτs := hctx.τ_mem s (hsub hs)
    have hFnn := hctx.nonneg_F (y.τ s) ⟨hτs.1, hτs.2⟩ X
    unfold ChartState.q
    dsimp only [ChartTraj.state]
    exact scaled_fuel_cap hν0 C.hKminus_pos (by linarith only [hβ_gt1])
      hG.1 hFnn (hF_le_Cbd s hs X)
  have hβ₀_bar : βbar ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀s
  obtain ⟨hN15, hUpper, hWide, hInitCold, hInitStrip, hInitHot, hTailT9, hDegen⟩ :=
    hBar_main β₀ K₀ hβ₀ α hβ₀_bar hKlo hKhi hα F T τmax y s₀ s₁ s_ext
      hctx hs01 hs1ext hβ0eq hK0eq hτ0eq htraj hTI
  rcases eq_or_lt_of_le hs01 with rfl | hs_lt
  · -- Degenerate single-point interval `s₀ = s₁`
    obtain ⟨hCut0, hT10⟩ := hDegen rfl
    have hH2 : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₀ := by
      intro s hs
      have hse : s = s₀ := le_antisymm hs.2 hs.1
      subst s
      have hτ0 := hctx.τ_mem s₀ (hsub hs)
      refine ⟨hN15 s₀ hs, fun X => ⟨hctx.nonneg_T (y.τ s₀) ⟨hτ0.1, hτ0.2⟩ X, ?_⟩,
        fun X => hctx.nonneg_F (y.τ s₀) ⟨hτ0.1, hτ0.2⟩ X⟩
      rw [hτ0eq, hctx.sol.initial_T]
      have hTh_eq : (ChartState.mk β₀ K₀ (familyH0 PF β₀ hβ₀ α) 0 0).Theta ρ =
          (y.state s₀).Theta ρ := by
        unfold ChartState.Theta ChartTraj.state; dsimp only; rw [hβ0eq, hK0eq]
      have hTh_nn : 0 ≤ (y.state s₀).Theta ρ := by
        unfold ChartState.Theta
        dsimp only [ChartTraj.state]
        have hβ1 := hctx.β_gt_one s₀ (hsub hs)
        have hK := hctx.K_pos (s := s₀) (hsub hs)
        have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ by omega)
        exact Real.rpow_nonneg (div_nonneg (by linarith only [hβ1]) (mul_nonneg hρ0.le hK.le)) _
      exact (hT0_le X).trans
        (by rw [hTh_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hTh_nn)
    refine ⟨hH2, hCut0, fun s hs hβ => ?_⟩
    have hse : s = s₀ := le_antisymm hs.2 hs.1
    subst s
    have ha_nn : 0 ≤ (y.state s₀).a ν := (PF.coupled (y.β s₀) hβ).ha.le
    have hCD_ge : CD₀.eval ((y.state s₀).a ν) ≤ CD.eval ((y.state s₀).a ν) :=
      PosPoly.eval_le_maxPoly_right _ _ ha_nn
    have hCP_ge2 : 2 * CPr.eval ((y.state s₀).a ν) ≤ CP.eval ((y.state s₀).a ν) := by
      dsimp only [CP]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_smulPos]
      linarith only [Nfilt.eval_nonneg ha_nn]
    have hCP_ge1 : CPr.eval ((y.state s₀).a ν) ≤ CP.eval ((y.state s₀).a ν) := by
      linarith only [hCP_ge2, CPr.eval_nonneg ha_nn]
    obtain ⟨h1a, h1b, h1c⟩ := hT10 hβ
    obtain ⟨hR3, hT3p, hT9a, hT9b⟩ := hTailT9 s₀ hs hβ
    have hP0 : 0 < (y.state s₀).P ν := (PF.five (y.β s₀) hβ).hP_pos
    have hΔ0 : 0 < deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) := by
      unfold deltaScale
      exact mul_pos (M₀.eval_pos ha_nn)
        (Real.rpow_pos_of_pos (by linarith only [hctx.β_gt_one s₀ (hsub hs)]) _)
    refine ⟨h1a.trans hCD_ge, fun x hx => (h1b x hx).trans ?_, fun x hx => ?_,
      fun x hx => (hT3p x hx).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP_ge1 hP0.le) hΔ0.le),
      hT9a, hT9b⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD_ge hP0.le) hΔ0.le)
        (by positivity)
    · have hW := h1c x hx
      have hR := hR3 x hx
      have hfac : 0 ≤ (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) * (1 + x) ^ 2 :=
        mul_nonneg (mul_nonneg hP0.le hΔ0.le) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hCP_ge2 hfac
      linarith only [hW, hR, hmul]
  · -- Nondegenerate interval `s₀ < s₁`: chain `hottempv5:reserve`, `filteredprepv6:theorem`, `fimiv7:cutprepared`
    have hctx_sub : ChartCtx ν ρ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
        τmax F T y s₀ s₁ :=
      hctx.mono le_rfl hs_lt hs1ext
    have hcVel_eq : ∀ s ∈ Icc s₀ s₁,
        y.cVelWithin ν s₀ s₁ s = y.cVelWithin ν s₀ s_ext s :=
      fun s hs => hctx.cVelWithin_eq_of_subset le_rfl hs_lt hs1ext hs
    have hG_sub : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ := by
      intro s hs
      have hG := hTI.1 s hs
      refine ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, ?_⟩
      change |((y.state s).b)| + |y.h s| + |y.cVelWithin ν s₀ s₁ s| ≤ _
      rw [hcVel_eq s hs]
      exact hG.2.2.2.2
    have hβ₀_res : βres ≤ y.β s₀ := by
      rw [hβ0eq]
      exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀s
    have hβ₀_filt : βfilt ≤ y.β s₀ := by
      rw [hβ0eq]
      exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ₀s
    have hβ₀_cut : βcut ≤ y.β s₀ := by
      rw [hβ0eq]
      exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ₀s
    -- (1) `hottempv5:reserve` ⇒ physical temperature cap `0 ≤ T ≤ Ccap * Θ`
    have hRes_out := hRes_main ell (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
      F T τmax y s₀ s₁ hell hctx_sub hβ₀_res hG_sub hF_le_Cbd (fun s hs => by
        have hN := hN15 s hs
        refine ⟨fun x hx => (hN.1.2 x hx).1, fun x hx => ?_, hUpper s hs⟩
        have hst : |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
            Nn.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := (hN.2.1 x hx).1
        have h0 : 0 ≤ |(y.state s).rawZu ν ρ F x| := abs_nonneg _
        linarith only [hst, h0])
    have hH2 : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ := by
      intro s hs
      have hτs := hctx.τ_mem s (hsub hs)
      refine ⟨hN15 s hs, fun X => ?_, fun X => hctx.nonneg_F (y.τ s) ⟨hτs.1, hτs.2⟩ X⟩
      have hTcap := (hRes_out s hs).1 X
      have hTh_nn : 0 ≤ (y.state s).Theta ρ := by
        unfold ChartState.Theta
        dsimp only [ChartTraj.state]
        have hβ1 := hctx.β_gt_one s (hsub hs)
        have hK := hctx.K_pos (s := s) (hsub hs)
        have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ by omega)
        exact Real.rpow_nonneg (div_nonneg (by linarith only [hβ1]) (mul_nonneg hρ0.le hK.le)) _
      exact ⟨hTcap.1, hTcap.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hTh_nn)⟩
    -- (2) `fimiv7:cutprepared` ⇒ `CutResSmallOn` on `Icc s₀ s_ext`
    have hCut_sub := hCut_main (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
      F T τmax y s₀ s₁ hctx_sub hF0_c1 hT0_c1 hβ₀_cut hG_sub hH2
      (fun s hs => ⟨(hWide s hs).1, (hWide s hs).2.1, hFuel_scaled s hs, (hWide s hs).2.2⟩)
      hInitCold hInitStrip hInitHot
    have hCut_out : CutResSmallOn ν ρ C χ C.H F T y (Icc s₀ s_ext) s₀ s₁ := by
      intro s hs
      have hU : y.cutResU' ν ρ χ F T (Icc s₀ s_ext) s = y.cutResU' ν ρ χ F T (Icc s₀ s₁) s := by
        funext x; exact cutResU'_eq_of_cVelOn_eq (hcVel_eq s hs).symm
      have hV : y.cutResV' ν ρ χ F T (Icc s₀ s_ext) s = y.cutResV' ν ρ χ F T (Icc s₀ s₁) s := by
        funext x; exact cutResV'_eq_of_cVelOn_eq (hcVel_eq s hs).symm
      rw [hU, hV]
      exact hCut_sub s hs
    -- (3) `filteredprepv6:theorem` ⇒ `(T1)` and `|Wu| + |Wv|` in `(T3)`
    have hFilt_out := hFilt_main (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
      F T τmax y s₀ s₁ hctx_sub hF0_c1 hT0_c1 hβ₀_filt
      (fun s hs => htraj.1.2.1 s (hsub hs)) hG_sub hH2
      (fun s hs => ⟨(hWide s hs).1, (hWide s hs).2.1, hFuel_scaled s hs⟩)
      hInitCold hInitStrip hInitHot
    refine ⟨hH2, hCut_out, fun s hs hβ => ?_⟩
    have ha_nn : 0 ≤ (y.state s).a ν := (PF.coupled (y.β s) hβ).ha.le
    have hP_pos : 0 < (y.state s).P ν := (PF.five (y.β s) hβ).hP_pos
    have hΔ_pos : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      unfold deltaScale
      exact mul_pos (M₀.eval_pos ha_nn)
        (Real.rpow_pos_of_pos (by linarith only [hctx.β_gt_one s (hsub hs)]) _)
    have hPΔ_pos : 0 < (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_pos hP_pos hΔ_pos
    obtain ⟨_hTI2, hG0, hQ_le⟩ := hTI.2 s hs hβ
    obtain ⟨hF_prep, _hF_x2, hF_guv, _hF_xt, hF_W, _hF_y0, _hF_nu⟩ := hFilt_out s hs hβ
    obtain ⟨hR3, hT3p, hT9a, hT9b⟩ := hTailT9 s hs hβ
    have hfrakB_le2 : 1 + (|(y.state s).modeQ PF ρ χ F T hβ .weak| +
        |(y.state s).modeQ PF ρ χ F T hβ .amp|) /
        ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) +
        (y.state s).P ν * |(y.state s).gaugeG PF ρ χ F T hβ| /
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 2 := by
      rw [hG0, abs_zero, mul_zero, zero_div, add_zero]
      have hdiv : (|(y.state s).modeQ PF ρ χ F T hβ .weak| +
          |(y.state s).modeQ PF ρ χ F T hβ .amp|) /
          ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ≤ 1 :=
        (div_le_one hPΔ_pos).mpr hQ_le
      linarith only [hdiv]
    have hCD_ge : 2 * Nfilt.eval ((y.state s).a ν) ≤ CD.eval ((y.state s).a ν) := by
      have h1 := PosPoly.eval_le_maxPoly_left (Nfilt.smulPos 2 two_pos) CD₀ ha_nn
      rwa [PosPoly.eval_smulPos] at h1
    have hNf_nn : 0 ≤ Nfilt.eval ((y.state s).a ν) := Nfilt.eval_nonneg ha_nn
    have hCP_ge : 2 * Nfilt.eval ((y.state s).a ν) + CPr.eval ((y.state s).a ν) ≤
        CP.eval ((y.state s).a ν) := by
      dsimp only [CP]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_smulPos]
      linarith only [CPr.eval_nonneg ha_nn]
    have hCP_ge_CPr : CPr.eval ((y.state s).a ν) ≤ CP.eval ((y.state s).a ν) := by
      linarith only [hCP_ge, hNf_nn]
    refine ⟨?_, ?_, ?_, ?_, hT9a, hT9b⟩
    · exact hF_prep.trans ((mul_le_mul_of_nonneg_left hfrakB_le2 hNf_nn).trans (by linarith only [hCD_ge]))
    · intro x hx
      have hguv := hF_guv x hx
      have hdiv_eq : |dilOp ((y.state s).filtWu PF ρ χ F T hβ) x /
            ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| +
          |dilOp ((y.state s).filtWv PF ρ χ F T hβ) x /
            ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| =
          (|dilOp ((y.state s).filtWu PF ρ χ F T hβ) x| +
            |dilOp ((y.state s).filtWv PF ρ χ F T hβ) x|) /
            ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
        rw [abs_div, abs_div, abs_of_pos hPΔ_pos, add_div]
      rw [hdiv_eq, div_le_iff₀ hPΔ_pos] at hguv
      have h1 : Nfilt.eval ((y.state s).a ν) *
          (1 + (|(y.state s).modeQ PF ρ χ F T hβ .weak| +
              |(y.state s).modeQ PF ρ χ F T hβ .amp|) /
              ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) +
            (y.state s).P ν * |(y.state s).gaugeG PF ρ χ F T hβ| /
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ≤ CD.eval ((y.state s).a ν) :=
        (mul_le_mul_of_nonneg_left hfrakB_le2 hNf_nn).trans (by linarith only [hCD_ge])
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 + x) ^ 4)) hPΔ_pos.le
      linarith only [hguv, h2]
    · intro x hx
      have hW := hF_W x hx
      rw [hG0, abs_zero, mul_zero, add_zero] at hW
      have hR := hR3 x hx
      have hW' : |(y.state s).filtWu PF ρ χ F T hβ x| + |(y.state s).filtWv PF ρ χ F T hβ x| ≤
          2 * Nfilt.eval ((y.state s).a ν) * (y.state s).P ν *
            deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 := by
        have hsum_le : (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
            (|(y.state s).modeQ PF ρ χ F T hβ .weak| + |(y.state s).modeQ PF ρ χ F T hβ .amp|) ≤
            2 * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
          linarith only [hQ_le]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hNf_nn) (sq_nonneg (1 + x))
        linarith only [hW, hmul]
      have hfac : 0 ≤ (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 :=
        mul_nonneg hPΔ_pos.le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hCP_ge hfac
      linarith only [hW', hR, hmul]
    · intro x hx
      exact (hT3p x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCP_ge_CPr hP_pos.le) hΔ_pos.le)

/-- **Theorem `rc9:closure` (#69, paper line 29981):** chains within-track `rc9_admissible_of`
(`DynVIIC6`), leaving only cross-track primed statements and literal `Need.*` inputs. -/
theorem rc9_closure_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hPin : ∀ C' : CutsData, filteredprepv6_pinned_statement' PF C')
    (hCols : ∀ C' : CutsData, filteredprepv6_columns_statement' PF C')
    (hScalarCut : coldtrajv5_scalarcut_statement' ν ρ C.Kminus C.Kplus)
    (hInitData : hottempv5_initialdata_statement' ν ρ C.Kminus C.Kplus C.R χ)
    (hFastCol : uc8_fastcol_statement' PF)
    (hFamLemma : uc8_familylemma_statement' PF ρ C χ)
    (hRes : hottempv5_reserve_statement' ν ρ C.Kminus C.Kplus)
    (hFilt : filteredprepv6_theorem_statement' PF ρ C χ)
    (hCut : fimiv7_cutprepared_statement' ν ρ C χ)
    (hQIn : Need.QfreeInputs PF)
    (hFrAux : Need.FrameAuxInputs PF)
    (hFLIn : Need.FastLocInputs PF)
    (hFaIn : Need.FastFaInputs PF)
    (hAmpIn : ∀ C' : CutsData, Need.AmpColumnInputs PF C')
    (hRelIn : Need.RelFourInputs PF)
    (hAdmIn : Need.AdmissibleInputs PF ρ C χ)
    (hClIn : Need.ClosureInputs PF ρ C χ) :
    rc9_closure_statement' PF ρ C χ :=
  rc9_closure_of_adm PF ρ C χ
    (rc9_admissible_of PF ρ C χ hPin hCols hScalarCut hInitData hFastCol hFamLemma
      hQIn hFrAux hFLIn hFaIn hAmpIn hRelIn hAdmIn)
    hRes hFilt hCut hClIn

/-! ### 4. Repaired statement & proof of Lemma `rc9:tubeimplies` (#74, paper line 30499) -/

/-- **Repaired Lemma `rc9:tubeimplies` (#74, paper line 30499; see `CHANGED STATEMENTS` in
`NOTES_EVIIC.md`).**
Exact copy of `DynStmtR6.rc9_tubeimplies_statement'` adding ONLY the single missing initial-pin
hypothesis
`∀ hβ₀' : βmin ≤ y.β s₀, y.k s₀ = pinFnAt wPin ν (y.β s₀) ((y.state s₀).remRu ...) ((y.state s₀).remRv ...)`,
which is required by the 4th conjunct of `ExactGaugeH3On`, is already present in both
`rc9_chart_statement'` and `rc9_initialstate_statement'`, and is already in scope at the unique
consumer call site in `DynStmtR7.blowupFramework_of_statements'`. -/
def rc9_tubeimplies_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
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
            (∀ hβ₀' : βmin ≤ y.β s₀,
              y.k s₀ = pinFnAt wPin ν (y.β s₀)
                ((y.state s₀).remRu PF ρ χ F T hβ₀') ((y.state s₀).remRv PF ρ χ F T hβ₀')) →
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

/-- **Lemma `rc9:tubeimplies` (#74, paper line 30499)** given `rc9_closure_statement'`,
`filteredprepv6_compatibility_statement'`, and `Need.TubeImpliesInputs`. -/
theorem rc9_tubeimplies_of_closure {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hCl : rc9_closure_statement' PF ρ C χ)
    (hComp : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hIn : Need.TubeImpliesInputs PF ρ C χ) :
    rc9_tubeimplies_statement'' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMain M₀ Pf Pamp Ps Nc Ng hPf1 hPamp1 hPs1 hStepI hStepIV
  obtain ⟨CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap, βcl, hCstar, hS0, hCcap, hβcl, hCl_main⟩ :=
    hCl hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp Ng hPf1 hPamp1
  obtain ⟨Ncomp, βcomp, hβcomp, hComp_main⟩ := hComp hχ
  obtain ⟨Nσ, βt, hβt, hIn_prof, hIn_W, hIn_sig⟩ := hIn hν1 hν2 hρ hpL hχ hK2
  set γ : ℝ := (ν⁻¹ - pExp ρ) / 2
  obtain ⟨βthr, hβthr_e, hβthr_2, hThr⟩ :=
    tubeimplies_thresholds (C := C) hν1 hpL hρ Ncent M₀ Ncomp Nσ CD CG
  set βhalf : ℝ := max (max βcent βthr) (max βcomp βt)
  set βstar : ℝ := max βcl (2 * βhalf)
  have hβhalf_ge_e : Real.exp 1 ≤ βhalf :=
    le_trans hβthr_e (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβhalf_ge_2 : 2 ≤ βhalf :=
    le_trans hβthr_2 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβstar : βmin ≤ βstar := le_trans hβcl (le_max_left _ _)
  refine ⟨CD, CP, CG, Nδ, Nn, Cstar, S0, Ccap, βstar, hCstar, hS0, hCcap, hβstar, ?_⟩
  intro Xstar
  dsimp only
  set sc : ShootingConstants :=
    ⟨C, Pamp, Ps, M₀, Pf, Nc, Ng, CD, CP, CG, Xstar, hPamp1, hPs1, hPf1⟩
  set sp := sc.toSharpParams
  set tp : CoarseTubeParams :=
    ⟨CD, PosPoly.const 1 one_pos, CP, PosPoly.const 1 one_pos,
     PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, Xstar⟩
  intro β₀ K₀ hβ₀ α hβ₀s hKlo hKhi hα F T τmax y s₀ s₁ s_ext
    hctx hs01 hs1ext hβ0eq hK0eq hτ0eq hpin0 htraj htube
  have ⟨⟨hdom_on, hβmin_on, _, _, _, _, _, _, _, _, hk_deriv_on, _, hG_zero_on, _⟩, _⟩ := htraj
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc le_rfl hs1ext
  have hβ₀_half : βhalf ≤ β₀ / 2 := by
    have h1 : 2 * βhalf ≤ β₀ := le_trans (le_max_right _ _) hβ₀s
    linarith only [h1]
  have hβ₀_pos : 0 < β₀ := by linarith only [hβhalf_ge_2, hβ₀_half]
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  -- Step 1: Bootstrap `β₀ ≤ y.β s` on `Icc s₀ s₁` via `beta_ge_init_on_Icc`
  have hβ_ge_β₀ : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := by
    refine beta_ge_init_on_Icc hs1ext hβ₀_pos hctx.cont_β hβ0eq ?_
    intro t ht hβ_t_half
    have hβt_ge_half : βhalf ≤ y.β t := hβ₀_half.trans hβ_t_half
    have hβt_cent : βcent ≤ y.β t :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβt_ge_half
    have hβt_thr : βthr ≤ y.β t :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβt_ge_half
    have hβt_min : βmin ≤ y.β t := hβmin_on t (hsub ht)
    have hMt := hMain.2 (y.β t) hβt_min hβt_cent
    have hdom := hdom_on t (hsub ht)
    have hK_lo_t : C.Kminus / 4 ≤ y.K t := by
      have h1 : K₀ / 4 < y.K t := hdom.2.1
      linarith only [h1, hKlo]
    have hK_hi_t : y.K t ≤ 2 * C.Kplus := by
      have h1 : y.K t < 2 * K₀ := hdom.2.2.1
      linarith only [h1, hKhi]
    have hT := hThr (y.β t) hβt_thr
    have hsm := chart_smallness_of_thr (C := C) (Ncent := Ncent) (K := y.K t) (γ := γ) hρ
      (hβthr_e.trans hβt_thr) hK_lo_t hK_hi_t hMt.1 hMt.2.1 hMt.2.2.1 hMt.2.2.2.1
      hT.2.1 hT.2.2.1 hT.2.2.2.1
    have hβt_gt1 : 1 < y.β t := hctx.β_gt_one t (hsub ht)
    have hβt_pos : 0 < y.β t := by linarith only [hβt_gt1]
    have hA_pos : 0 < (y.state t).A := Real.exp_pos _
    have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by
      have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
      linarith only [this]
    have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one (one_lt_pExp hρ_gt1)
    have hB_pos : 0 < (y.state t).B ρ := by
      unfold ChartState.B chartB
      dsimp only [ChartTraj.state]
      have hKt := hctx.K_pos (s := t) (hsub ht)
      have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_gt1]
      positivity
    have hsb := chart_speed_bounds hA_pos (by linarith only [hMt.1]) (mul_pos hp_pos hB_pos)
      hMt.2.2.1 hsm.2.1 (calWdot_pos hβt_gt1).le hsm.1
    have he_pos : 0 < (y.state t).speedE ν ρ :=
      lt_of_lt_of_le (div_pos (mul_pos hA_pos (by linarith only [hMt.1])) (mul_pos hp_pos hB_pos)) hsb.1
    exact ⟨(y.state t).phiBeta ν ρ, mul_pos hβt_pos he_pos,
      hctx.deriv_β t (hsub ht)⟩
  -- Helper: all threshold & Mainsec properties at any `s ∈ Icc s₀ s₁`
  have hβ_ge_half : ∀ s ∈ Icc s₀ s₁, βhalf ≤ y.β s := fun s hs => by
    have h1 := hβ_ge_β₀ s hs
    linarith only [hβ₀_half, hβhalf_ge_2, h1]
  have hSmall_on : ∀ s ∈ Icc s₀ s₁,
      2 * calWdot (y.β s) ≤ pExp ρ * (y.state s).B ρ ∧
      pExp ρ * (y.state s).B ρ * (y.state s).mu ν ≤ (y.state s).a ν ∧
      pExp ρ * (y.state s).B ρ * (y.state s).mu ν / (y.state s).a ν ≤ γ * (y.β s) ^ (-γ) := by
    intro s hs
    have hβs_half := hβ_ge_half s hs
    have hβs_cent : βcent ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs_half
    have hβs_thr : βthr ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs_half
    have hβs_min : βmin ≤ y.β s := hβmin_on s (hsub hs)
    have hMs := hMain.2 (y.β s) hβs_min hβs_cent
    have hdom := hdom_on s (hsub hs)
    have hK_lo_s : C.Kminus / 4 ≤ y.K s := by
      have h1 : K₀ / 4 < y.K s := hdom.2.1
      linarith only [h1, hKlo]
    have hK_hi_s : y.K s ≤ 2 * C.Kplus := by
      have h1 : y.K s < 2 * K₀ := hdom.2.2.1
      linarith only [h1, hKhi]
    have hT := hThr (y.β s) hβs_thr
    exact chart_smallness_of_thr (C := C) (Ncent := Ncent) (K := y.K s) (γ := γ) hρ
      (hβthr_e.trans hβs_thr) hK_lo_s hK_hi_s hMs.1 hMs.2.1 hMs.2.2.1 hMs.2.2.2.1
      hT.2.1 hT.2.2.1 hT.2.2.2.1
  -- Step 2: Zero-integral barrier proof of `K₀ / 2 < y.K s ∧ y.K s ≤ K₀`
  have hK_bounds : ∀ s ∈ Icc s₀ s₁, K₀ / 2 < y.K s ∧ y.K s ≤ K₀ := by
    have hβ₀_thr : βthr ≤ β₀ := by
      have h1 : βthr ≤ βhalf := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h1, hβ₀_half, hβhalf_ge_2]
    refine K_bounds_on_Icc hs01 hs1ext hK₀_pos hβ0eq hK0eq (hThr β₀ hβ₀_thr).1
      hctx.cont_β hctx.cont_K hctx.deriv_β hctx.deriv_K
      (fun t ht => hctx.β_gt_one t (hsub ht))
      (fun t ht => hctx.K_pos (s := t) (hsub ht))
      (fun t ht => (hMain.2 (y.β t) (hβmin_on t (hsub ht))
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge_half t ht))).2.2.1)
      ?_
    intro t ht
    have hsm := hSmall_on t ht
    have hMs := hMain.2 (y.β t) (hβmin_on t (hsub ht))
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge_half t ht))
    have ha1_t : 1 ≤ (y.state t).a ν := hMs.1
    have ha_pos_t : 0 < (y.state t).a ν := by linarith only [ha1_t]
    have hA_pos : 0 < (y.state t).A := Real.exp_pos _
    have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by
      have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
      linarith only [this]
    have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one (one_lt_pExp hρ_gt1)
    have hβt_gt1 : 1 < y.β t := hctx.β_gt_one t (hsub ht)
    have hβt_pos : 0 < y.β t := by linarith only [hβt_gt1]
    have hB_pos : 0 < (y.state t).B ρ := by
      unfold ChartState.B chartB
      dsimp only [ChartTraj.state]
      have hKt := hctx.K_pos (s := t) (hsub ht)
      have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ_gt1]
      positivity
    have hsb := chart_speed_bounds hA_pos ha_pos_t (mul_pos hp_pos hB_pos)
      hMs.2.2.1 hsm.2.1 (calWdot_pos hβt_gt1).le hsm.1
    have he_pos : 0 < (y.state t).speedE ν ρ :=
      lt_of_lt_of_le (div_pos (mul_pos hA_pos ha_pos_t) (mul_pos hp_pos hB_pos)) hsb.1
    have hKb := chart_Kbeta hA_pos ha_pos_t (mul_pos hp_pos hB_pos)
      hMs.2.2.1 hsm.2.1 (calWdot_pos hβt_gt1).le hsm.1
    have hdiv_le : (y.state t).A * (y.state t).mu ν / (y.state t).speedE ν ρ ≤ γ * (y.β t) ^ (-γ) := by
      change (y.state t).A * refMu ν (y.β t) /
          chartSpeed (y.state t).A ((y.state t).a ν) (pExp ρ * (y.state t).B ρ)
            (refMu ν (y.β t)) (calWdot (y.β t)) ≤ γ * (y.β t) ^ (-γ)
      rw [hKb.1]
      exact hKb.2.trans hsm.2.2
    exact (div_le_iff₀ he_pos).mp hdiv_le
  -- Step 3: Pointwise tube consequences (`|b| ≤ 3/2 Δ`, `|h| ≤ 2 Δ`, `A ∈ [1/2, 2]`, `speedE`, `(TI1)–(TI3)`)
  have hPt_pre : ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
      let ys := y.state s
      let a := ys.a ν
      let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      |ys.b| ≤ (3 / 2) * Δ ∧
      |y.h s| ≤ 2 * Δ ∧
      1 / 2 ≤ ys.A ∧ ys.A ≤ 2 ∧
      0 < ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ Ng.eval a * (y.β s) ^ (-pExp ρ) ∧
      |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ s_ext) s| ≤ Ng.eval a * Δ ∧
      y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) ≤ 2 * Δ ∧
      ys.gaugeG PF ρ χ F T hβ = 0 ∧
      |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ ∧
      |y.cVelOn ν (Icc s₀ s_ext) s| ≤ Nc.eval a * Δ ∧
      y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.filtWu PF ρ χ F T hβ) (ys.filtWv PF ρ χ F T hβ) ≤ Δ ∧
      |y.k s| ≤ Δ ∧ |derivWithin y.k (Icc s₀ s_ext) s| ≤ Δ ∧
      x2Norm a (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) ≤ Xstar.eval a * ambientS P Δ ∧
      |ys.modeQ PF ρ χ F T hβ .weak| ≤ Ps.recip a * P * Δ ∧
      |ys.frameA PF ρ χ F T hβ .frame1| ≤ deltaFlat ρ P Δ ∧
      |ys.frameA PF ρ χ F T hβ .frame2| ≤ deltaFlat ρ P Δ ∧
      |ys.fastZf PF ρ χ F T hβ| ≤ Pf.recip a * Δ / P ∧
      |ys.modeQ PF ρ χ F T hβ .amp| ≤ Pamp.recip a * P * Δ ∧
      ambientS P Δ ≤ P * Δ := by
    intro s hs hβ
    have hβs_half := hβ_ge_half s hs
    have hβs_cent : βcent ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs_half
    have hβs_thr : βthr ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs_half
    have hβs_t : βt ≤ y.β s := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs_half
    have hMs := hMain.2 (y.β s) hβ hβs_cent
    have hTs := hThr (y.β s) hβs_thr
    have ha1 : 1 ≤ (y.state s).a ν := hMs.1
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha1]
    have hP2 : 2 ≤ (y.state s).P ν := hMs.2.2.2.2.2.1
    have hP_pos : 0 < (y.state s).P ν := by linarith only [hP2]
    have hβ_gt1 : 1 < y.β s := hctx.β_gt_one s (hsub hs)
    have hβ_pos : 0 < y.β s := by linarith only [hβ_gt1]
    have hΔ_pos : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      unfold deltaScale
      exact mul_pos (M₀.eval_pos ha0) (Real.rpow_pos_of_pos hβ_pos _)
    have hΔ_le : deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 / 24 := by
      unfold deltaScale
      have hM_mono := M₀.eval_mono ha0 hMs.2.1
      exact (mul_le_mul_of_nonneg_right hM_mono (Real.rpow_pos_of_pos hβ_pos _).le).trans hTs.2.2.2.2.1
    -- Unpack `TubeP1_P5On`
    have hT := htube s hs hβ
    have hP5 := (shootingY_mem_cube_iff PF hβ ha0 hP_pos hΔ_pos).mp hT.1
    have hP14 := (shootingPhiOn_le_one_iff PF hβ ha0 hP_pos hΔ_pos).mp hT.2
    have hG0 : (y.state s).gaugeG PF ρ χ F T hβ = 0 := hG_zero_on s (hsub hs) hβ
    -- `|b| ≤ (3/2) Δ`
    have hcs_bd : |(PF.five (y.β s) hβ).pinCoeff .weak| ≤ Ncent.eval ((y.state s).a ν) / (y.state s).P ν := by
      rw [le_div_iff₀ hP_pos, mul_comm]
      exact (hMs.2.2.2.2.2.2.1 .weak (by simp [centralModes])).2
    have hca_bd : |(PF.five (y.β s) hβ).pinCoeff .amp| ≤ Ncent.eval ((y.state s).a ν) / (y.state s).P ν := by
      rw [le_div_iff₀ hP_pos, mul_comm]
      exact (hMs.2.2.2.2.2.2.1 .amp (by simp [centralModes])).2
    have hNcent_div_nn : 0 ≤ Ncent.eval ((y.state s).a ν) / (y.state s).P ν :=
      div_nonneg (Ncent.eval_nonneg ha0) hP_pos.le
    have hcq_s : |(PF.five (y.β s) hβ).pinCoeff .weak| * |(y.state s).modeQ PF ρ χ F T hβ .weak| ≤
        Ncent.eval ((y.state s).a ν) * Ps.recip ((y.state s).a ν) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      calc |(PF.five (y.β s) hβ).pinCoeff .weak| * |(y.state s).modeQ PF ρ χ F T hβ .weak|
          ≤ (Ncent.eval ((y.state s).a ν) / (y.state s).P ν) *
              (Ps.recip ((y.state s).a ν) * (y.state s).P ν *
                deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) :=
            mul_le_mul hcs_bd hP14.2.2.2.2.2 (abs_nonneg _) hNcent_div_nn
        _ = Ncent.eval ((y.state s).a ν) * Ps.recip ((y.state s).a ν) *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by field_simp [hP_pos.ne']
    have hcq_a : |(PF.five (y.β s) hβ).pinCoeff .amp| * |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
        Ncent.eval ((y.state s).a ν) * Pamp.recip ((y.state s).a ν) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      calc |(PF.five (y.β s) hβ).pinCoeff .amp| * |(y.state s).modeQ PF ρ χ F T hβ .amp|
          ≤ (Ncent.eval ((y.state s).a ν) / (y.state s).P ν) *
              (Pamp.recip ((y.state s).a ν) * (y.state s).P ν *
                deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) :=
            mul_le_mul hca_bd hP5.2.2.2 (abs_nonneg _) hNcent_div_nn
        _ = Ncent.eval ((y.state s).a ν) * Pamp.recip ((y.state s).a ν) *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by field_simp [hP_pos.ne']
    have hcq_sum : |(PF.five (y.β s) hβ).pinCoeff .weak| * |(y.state s).modeQ PF ρ χ F T hβ .weak| +
        |(PF.five (y.β s) hβ).pinCoeff .amp| * |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) / 2 := by
      have hSI := hStepI ((y.state s).a ν) ha0
      have hmul := mul_le_mul_of_nonneg_right hSI hΔ_pos.le
      linarith only [hcq_s, hcq_a, hmul]
    have hb_eq : (y.state s).b = y.k s +
        ∑ i ∈ centralModes, (PF.five (y.β s) hβ).pinCoeff i * (y.state s).modeQ PF ρ χ F T hβ i := by
      have hG0' : (y.state s).b - y.k s -
          ((PF.five (y.β s) hβ).pinCoeff .weak * (y.state s).modeQ PF ρ χ F T hβ .weak +
           (PF.five (y.β s) hβ).pinCoeff .amp * (y.state s).modeQ PF ρ χ F T hβ .amp) = 0 := hG0
      have hsum : ∑ i ∈ centralModes,
          (PF.five (y.β s) hβ).pinCoeff i * (y.state s).modeQ PF ρ χ F T hβ i =
          (PF.five (y.β s) hβ).pinCoeff .weak * (y.state s).modeQ PF ρ χ F T hβ .weak +
          (PF.five (y.β s) hβ).pinCoeff .amp * (y.state s).modeQ PF ρ χ F T hβ .amp := by
        simp [centralModes]
      linarith only [hG0', hsum]
    have hb_bd : |(y.state s).b| ≤ (3 / 2) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      refine tube_b_bound centralModes
        (fun i => (PF.five (y.β s) hβ).pinCoeff i)
        (fun i => (y.state s).modeQ PF ρ χ F T hβ i)
        hb_eq hP14.2.2.1 ?_
      simpa [centralModes] using hcq_sum
    -- `|h| ≤ 2 Δ` and `1/2 ≤ A ≤ 2`
    have h2b_le : |2 * (y.state s).b| ≤ 1 / 4 := by
      rw [abs_mul, abs_two]
      linarith only [hb_bd, hΔ_le]
    have hA_eq : (y.state s).A = 1 + 2 * (y.state s).b := by
      unfold ChartState.A ChartState.b; ring
    have hh_eq : y.h s = 1 / 2 * Real.log (1 + 2 * (y.state s).b) := by
      rw [← hA_eq]
      unfold ChartState.A
      dsimp only [ChartTraj.state]
      rw [Real.log_exp]; ring
    have hh_bd : |y.h s| ≤ 2 * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      (tube_h_bound hh_eq hb_bd h2b_le).2
    have hA_lo : 1 / 2 ≤ (y.state s).A := by
      have h1 := (abs_le.mp h2b_le).1
      linarith only [hA_eq, h1]
    have hA_hi : (y.state s).A ≤ 2 := by
      have h1 := (abs_le.mp h2b_le).2
      linarith only [hA_eq, h1]
    -- Speed bounds and `(TI1)` gauge
    have hK_bd := hK_bounds s hs
    have hsm := hSmall_on s hs
    have hS4 := hStepIV ((y.state s).a ν) ha0
    have hSp := speed_upper_of_K_le (C := C) (Ng := Ng) hρ hβ_gt1
      (hctx.K_pos (s := s) (hsub hs)) (hK_bd.2.trans hKhi) (by linarith only [hA_lo]) hA_hi
      ha1 hMs.2.2.1 hsm.2.1 hsm.1 (by
        have hNc0 := Nc.eval_nonneg ha0
        linarith only [hS4, hNc0])
    have hGauge_sum : |(y.state s).b| + |y.h s| + |y.cVelOn ν (Icc s₀ s_ext) s| ≤
        Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      have hNc_le : Nc.eval ((y.state s).a ν) + 7 / 2 ≤ Ng.eval ((y.state s).a ν) := by
        have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
        have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ by omega)
        have hpos : 0 ≤ 8 * (y.state s).a ν * ((ρ : ℝ) * C.Kplus) ^ pExp ρ := by positivity
        linarith only [hS4, hpos]
      have hmul := mul_le_mul_of_nonneg_right hNc_le hΔ_pos.le
      linarith only [hb_bd, hh_bd, hP14.1, hmul]
    -- `(TI3)`: `|q_s| + |q_amp| ≤ P Δ` via `1/2 ≤ P ‖χ_amp‖_{Y₀} ≤ Ncent(a)`
    have hInP := hIn_prof (y.β s) hβ hβs_t
    have hNcent_half : 1 / 2 ≤ Ncent.eval ((y.state s).a ν) :=
      hInP.1.trans (hMs.2.2.2.2.2.2.1 .amp (by simp [centralModes])).1
    have hRecip_sum : Ps.recip ((y.state s).a ν) + Pamp.recip ((y.state s).a ν) ≤ 1 := by
      have hSI := hStepI ((y.state s).a ν) ha0
      have hpos : 0 < Ps.recip ((y.state s).a ν) + Pamp.recip ((y.state s).a ν) :=
        add_pos (Ps.recip_pos ha0) (Pamp.recip_pos ha0)
      have h1 := mul_le_mul_of_nonneg_right hNcent_half hpos.le
      linarith only [h1, hSI]
    have hQ_sum : |(y.state s).modeQ PF ρ χ F T hβ .weak| +
        |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
        (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      have hPΔ_nn : 0 ≤ (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        mul_nonneg hP_pos.le hΔ_pos.le
      have h1 := mul_le_mul_of_nonneg_right hRecip_sum hPΔ_nn
      have hqs_le : |(y.state s).modeQ PF ρ χ F T hβ .weak| ≤
          Ps.recip ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        hP14.2.2.2.2.2
      have hqa_le : |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
          Pamp.recip ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        hP5.2.2.2
      have hdist : (Ps.recip ((y.state s).a ν) + Pamp.recip ((y.state s).a ν)) *
          ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) =
          Ps.recip ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
          Pamp.recip ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
        ring
      linarith only [hqs_le, hqa_le, h1, hdist]
    -- `(TI2)`: `y0FnNorm ... cutVu cutVv ≤ 2 Δ` via exact identity `V = W + q_s χ_s + q_amp χ_amp`
    have hV_y0 : y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
        ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) ≤
        2 * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      rw [cutVu_eq_filtWu_add PF hG0, cutVv_eq_filtWv_add PF hG0]
      have hτs := hctx.τ_mem s (hsub hs)
      have hF_cont : Continuous (F (y.τ s)) := by
        refine continuousOn_univ.mp ?_
        exact hctx.sol.cont_F.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun x _ => ⟨⟨hτs.1, hτs.2⟩, mem_univ x⟩)
      have hT_cont : Continuous (T (y.τ s)) := by
        refine continuousOn_univ.mp ?_
        exact hctx.sol.cont_T.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun x _ => ⟨⟨hτs.1, hτs.2⟩, mem_univ x⟩)
      have hW_reg := hIn_W F T (y.state s) hβ hβs_t hF_cont hT_cont
      have hcs_reg := hInP.2 .weak (by simp [centralModes])
      have hca_reg := hInP.2 .amp (by simp [centralModes])
      set qs := (y.state s).modeQ PF ρ χ F T hβ .weak
      set qa := (y.state s).modeQ PF ρ χ F T hβ .amp
      set S := PF.five (y.β s) hβ
      set E := profEvalE ν (y.β s)
      set a := (y.state s).a ν
      set P := (y.state s).P ν
      have hms : AEStronglyMeasurable (fun x => √(E x) * (qs * S.chiU .weak x)) (volume.restrict (Ioi 0)) := by
        have heq : (fun x => √(E x) * (qs * S.chiU .weak x)) = fun x => qs * (√(E x) * S.chiU .weak x) := by
          funext x; ring
        rw [heq]; exact hcs_reg.2.1.const_mul qs
      have hma : AEStronglyMeasurable (fun x => √(E x) * (qa * S.chiU .amp x)) (volume.restrict (Ioi 0)) := by
        have heq : (fun x => √(E x) * (qa * S.chiU .amp x)) = fun x => qa * (√(E x) * S.chiU .amp x) := by
          funext x; ring
        rw [heq]; exact hca_reg.2.1.const_mul qa
      have hIs : IntegrableOn (fun x => (√(E x) * (qs * S.chiU .weak x)) ^ 2 * gw a x) (Ioi 0) := by
        have heq : (fun x => (√(E x) * (qs * S.chiU .weak x)) ^ 2 * gw a x) =
            fun x => qs ^ 2 * ((√(E x) * S.chiU .weak x) ^ 2 * gw a x) := by funext x; ring
        rw [heq]; exact hcs_reg.2.2.const_mul (qs ^ 2)
      have hIa : IntegrableOn (fun x => (√(E x) * (qa * S.chiU .amp x)) ^ 2 * gw a x) (Ioi 0) := by
        have heq : (fun x => (√(E x) * (qa * S.chiU .amp x)) ^ 2 * gw a x) =
            fun x => qa ^ 2 * ((√(E x) * S.chiU .amp x) ^ 2 * gw a x) := by funext x; ring
        rw [heq]; exact hca_reg.2.2.const_mul (qa ^ 2)
      have hm_sum : AEStronglyMeasurable
          (fun x => √(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) (volume.restrict (Ioi 0)) := by
        have heq : (fun x => √(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) =
            fun x => √(E x) * (qs * S.chiU .weak x) + √(E x) * (qa * S.chiU .amp x) := by
          funext x; ring
        rw [heq]; exact hms.add hma
      have hI_sum : IntegrableOn
          (fun x => (√(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) ^ 2 * gw a x) (Ioi 0) := by
        have heq : (fun x => (√(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) ^ 2 * gw a x) =
            fun x => (√(E x) * (qs * S.chiU .weak x) + √(E x) * (qa * S.chiU .amp x)) ^ 2 * gw a x := by
          funext x; ring
        rw [heq]; exact integrableOn_add_sq_gw hms hma hIs hIa
      have hB_sum := bddAbove_add_max (bddAbove_const_mul_max (c := qs) hcs_reg.1)
        (bddAbove_const_mul_max (c := qa) hca_reg.1)
      have hstep1 := y0FnNorm_add_le (by linarith only [ha1]) hW_reg.1 hB_sum hW_reg.2.1 hm_sum
        hW_reg.2.2 hI_sum
      have hstep2 := y0FnNorm_add_le (by linarith only [ha1])
        (bddAbove_const_mul_max (c := qs) hcs_reg.1) (bddAbove_const_mul_max (c := qa) hca_reg.1)
        hms hma hIs hIa
      rw [y0FnNorm_const_mul, y0FnNorm_const_mul] at hstep2
      have hys_bd : y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak) ≤ Ncent.eval a / P := by
        rw [le_div_iff₀ hP_pos, mul_comm]
        exact (hMs.2.2.2.2.2.2.1 .weak (by simp [centralModes])).1
      have hya_bd : y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp) ≤ Ncent.eval a / P := by
        rw [le_div_iff₀ hP_pos, mul_comm]
        exact (hMs.2.2.2.2.2.2.1 .amp (by simp [centralModes])).1
      have hqys : |qs| * y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak) ≤
          Ncent.eval a * Ps.recip a * deltaScale M₀ ρ a (y.β s) := by
        calc |qs| * y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak)
            ≤ (Ps.recip a * P * deltaScale M₀ ρ a (y.β s)) * (Ncent.eval a / P) :=
              mul_le_mul hP14.2.2.2.2.2 hys_bd
                (add_nonneg (stripSupFn_nonneg _ _ _ _) (mul_nonneg (Real.rpow_pos_of_pos (by linarith only [ha1]) _).le (xNorm_nonneg _ _)))
                (by positivity [Ps.recip_pos ha0])
          _ = Ncent.eval a * Ps.recip a * deltaScale M₀ ρ a (y.β s) := by field_simp [hP_pos.ne']
      have hqya : |qa| * y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp) ≤
          Ncent.eval a * Pamp.recip a * deltaScale M₀ ρ a (y.β s) := by
        calc |qa| * y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp)
            ≤ (Pamp.recip a * P * deltaScale M₀ ρ a (y.β s)) * (Ncent.eval a / P) :=
              mul_le_mul hP5.2.2.2 hya_bd
                (add_nonneg (stripSupFn_nonneg _ _ _ _) (mul_nonneg (Real.rpow_pos_of_pos (by linarith only [ha1]) _).le (xNorm_nonneg _ _)))
                (by positivity [Pamp.recip_pos ha0])
          _ = Ncent.eval a * Pamp.recip a * deltaScale M₀ ρ a (y.β s) := by field_simp [hP_pos.ne']
      have hstep1' : y0FnNorm a P C.M E
          (fun x => (y.state s).filtWu PF ρ χ F T hβ x + (qs * S.chiU .weak x + qa * S.chiU .amp x))
          (fun x => (y.state s).filtWv PF ρ χ F T hβ x + (qs * S.chiV .weak x + qa * S.chiV .amp x)) ≤
          y0FnNorm a P C.M E ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) +
          y0FnNorm a P C.M E (fun x => qs * S.chiU .weak x + qa * S.chiU .amp x)
            (fun x => qs * S.chiV .weak x + qa * S.chiV .amp x) := hstep1
      have hstep2' : y0FnNorm a P C.M E (fun x => qs * S.chiU .weak x + qa * S.chiU .amp x)
            (fun x => qs * S.chiV .weak x + qa * S.chiV .amp x) ≤
          |qs| * y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak) +
          |qa| * y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp) := hstep2
      have hSI := mul_le_mul_of_nonneg_right (hStepI a ha0) hΔ_pos.le
      have hdist : Ncent.eval a * (Ps.recip a + Pamp.recip a) * deltaScale M₀ ρ a (y.β s) =
          Ncent.eval a * Ps.recip a * deltaScale M₀ ρ a (y.β s) +
          Ncent.eval a * Pamp.recip a * deltaScale M₀ ρ a (y.β s) := by ring
      have hW_y0 : y0FnNorm a P C.M E ((y.state s).filtWu PF ρ χ F T hβ)
          ((y.state s).filtWv PF ρ χ F T hβ) ≤ deltaScale M₀ ρ a (y.β s) := hP14.2.1
      change y0FnNorm a P C.M E
          (fun x => (y.state s).filtWu PF ρ χ F T hβ x + (qs * S.chiU .weak x + qa * S.chiU .amp x))
          (fun x => (y.state s).filtWv PF ρ χ F T hβ x + (qs * S.chiV .weak x + qa * S.chiV .amp x)) ≤
          2 * deltaScale M₀ ρ a (y.β s)
      linarith only [hstep1', hstep2', hW_y0, hqys, hqya, hSI, hdist, hΔ_pos]
    -- `ambientS P Δ ≤ P * Δ`
    have hS_le : ambientS ((y.state s).P ν) (deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ≤
        (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      unfold ambientS
      have h1 : 1 ≤ (y.state s).P ν * (1 - deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
        nlinarith only [hP2, hΔ_le]
      have h2 := mul_le_mul_of_nonneg_right h1 hΔ_pos.le
      nlinarith only [h2]
    exact ⟨hb_bd, hh_bd, hA_lo, hA_hi, hSp.1, hSp.2, hGauge_sum, hV_y0, hG0, hQ_sum,
      hP14.1, hP14.2.1, hP14.2.2.1, hP14.2.2.2.1, hP14.2.2.2.2.1, hP14.2.2.2.2.2,
      hP5.1, hP5.2.1, hP5.2.2.1, hP5.2.2.2, hS_le⟩
  -- Step 4: Assemble `TubeInputsTIOn` and invoke `rc9:closure`!
  have hTI : TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ := by
    refine ⟨fun s hs => ?_, fun s hs hβ => ?_⟩
    · have hβ := hβmin_on s (hsub hs)
      obtain ⟨_, _, _, _, he_pos, he_le, hG_sum, _⟩ := hPt_pre s hs hβ
      have hK := hK_bounds s hs
      exact ⟨by linarith only [hK.1, hKlo], hK.2.trans hKhi, he_pos.le, he_le, hG_sum⟩
    · obtain ⟨_, _, _, _, _, _, _, hVy0, hG0, hQsum, _⟩ := hPt_pre s hs hβ
      exact ⟨hVy0, hG0, hQsum⟩
  have hβ₀_cl : βcl ≤ β₀ := le_trans (le_max_left _ _) hβ₀s
  obtain ⟨hH2, hCut_out, hT_cl⟩ :=
    hCl_main β₀ K₀ hβ₀ α hβ₀_cl hKlo hKhi hα F T τmax y s₀ s₁ s_ext
      hctx hs01 hs1ext hβ0eq hK0eq hτ0eq htraj hTI
  -- Step 5: Assemble `ExactGaugeH3On`, `SharpTubeOn`, `CoarseTubeOn`, and `(d)` `1/2 ≤ dPhaseG`
  have hH3 : ExactGaugeH3On PF ρ χ F T y (Icc s₀ s_ext) s₀ s₁ :=
    ⟨fun s hs => hβmin_on s (hsub hs),
     fun s hs hβ => hG_zero_on s (hsub hs) hβ,
     fun s hs hβ => hk_deriv_on s (hsub hs) hβ,
     hpin0⟩
  have hSharp : SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s_ext) s₀ s₁ := by
    intro s hs hβ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hWy0, hk, hk', hR2, hqs, ha1, ha2, hzf, hqa, _⟩ :=
      hPt_pre s hs hβ
    have hC := hT_cl s hs hβ
    dsimp only [sp, sc, ShootingConstants.toSharpParams]
    simp only [PosPoly.eval_const, one_mul]
    exact ⟨hC.1, hC.2.1, hWy0, hC.2.2.1, hC.2.2.2.1, hk, hk', hR2, hqs, hqa, ha1, ha2, hzf,
      hC.2.2.2.2.1, hC.2.2.2.2.2⟩
  have hCoarse : CoarseTubeOn PF ρ C χ M₀ tp F T y (Icc s₀ s_ext) s₀ s₁ := by
    intro s hs hβ
    obtain ⟨_, _, _, _, _, _, _, _, _, hQsum, _, hWy0, hk, hk', hR2, _, _, _, _, _, hSle⟩ :=
      hPt_pre s hs hβ
    have hC := hT_cl s hs hβ
    have ha0 : 0 ≤ (y.state s).a ν := (PF.coupled (y.β s) hβ).ha.le
    dsimp only [tp]
    simp only [PosPoly.eval_const, one_mul]
    exact ⟨hC.1, hC.2.1, hWy0, hC.2.2.1, hk, hk', hQsum,
      hR2.trans (by
        have hmul := mul_le_mul_of_nonneg_left hSle (Xstar.eval_nonneg ha0)
        linarith only [hmul])⟩
  refine ⟨hTI, hH2, hCut_out, hH3, hSharp, hCoarse, fun s hs hβ => ?_⟩
  obtain ⟨hb_bd, hh_bd, hA_lo, hA_hi, he_pos, he_le, _, _, hG0, hQsum, _⟩ := hPt_pre s hs hβ
  have hK := hK_bounds s hs
  have hsm := hSmall_on s hs
  have hC := hT_cl s hs hβ
  -- `(d)` `1 / 2 ≤ dPhaseG` via `TubeChains.tube_dhG` + `filteredprepv6:compatibility`
  have hdG : 1 / 2 ≤ (y.state s).dPhaseG PF ρ χ F T hβ := by
    have hβs_half := hβ_ge_half s hs
    have hβs_cent : βcent ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs_half
    have hβs_thr : βthr ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs_half
    have hβs_comp : βcomp ≤ y.β s :=
      le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs_half
    have hβs_t : βt ≤ y.β s := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs_half
    have hMs := hMain.2 (y.β s) hβ hβs_cent
    have hTs := hThr (y.β s) hβs_thr
    have ha1 : 1 ≤ (y.state s).a ν := hMs.1
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha1]
    have ha3 : (y.state s).a ν ≤ 3 * Real.log (y.β s) := hMs.2.1
    have ha3_nn : 0 ≤ 3 * Real.log (y.β s) := by linarith only [ha0, ha3]
    have hP2 : 2 ≤ (y.state s).P ν := hMs.2.2.2.2.2.1
    have hP_pos : 0 < (y.state s).P ν := by linarith only [hP2]
    have hβ_pos : 0 < y.β s := by linarith only [hctx.β_gt_one s (hsub hs)]
    have hP_ge_β : y.β s ≤ (y.state s).P ν := hMs.2.2.2.2.1
    have hComp_s := hComp_main (y.β s) hβ hβs_comp
    have hK_lo_s : C.Kminus / 2 ≤ (y.state s).K := by
      dsimp only [ChartTraj.state]; linarith only [hK.1, hKlo]
    have hK_hi_s : (y.state s).K ≤ C.Kplus := hK.2.trans hKhi
    have hSig := hIn_sig M₀ CD CG F T (y.state s) hβ hβs_t hA_lo hA_hi
      hK_lo_s hK_hi_s hG0 hQsum hC.1 hC.2.2.2.2.1 hC.2.2.2.2.2
    have hΔ_le : deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 / 24 := by
      unfold deltaScale
      exact (mul_le_mul_of_nonneg_right (M₀.eval_mono ha0 ha3) (Real.rpow_pos_of_pos hβ_pos _).le).trans
        hTs.2.2.2.2.1
    have h2b_le : 2 * |(y.state s).b| ≤ 1 / 8 := by linarith only [hb_bd, hΔ_le]
    have hA_ge : 1 - 2 * |(y.state s).b| ≤ (y.state s).A := by
      have hA_eq : (y.state s).A = 1 + 2 * (y.state s).b := by unfold ChartState.A ChartState.b; ring
      linarith only [hA_eq, neg_abs_le (y.state s).b]
    have h1mδ : |1 - (PF.five (y.β s) hβ).deltaG| ≤ 1 := by
      rw [abs_sub_comm]
      have h1 : |(PF.five (y.β s) hβ).deltaG - 1| ≤
          Ncomp.eval ((y.state s).a ν) * (Ncent.eval ((y.state s).a ν) * (y.β s) ^ (-ν⁻¹)) :=
        hComp_s.1.trans (mul_le_mul_of_nonneg_left hMs.2.2.2.1 (Ncomp.eval_nonneg ha0))
      have h2 : (Ncomp.mul Ncent).eval ((y.state s).a ν) ≤ (Ncomp.mul Ncent).eval (3 * Real.log (y.β s)) :=
        (Ncomp.mul Ncent).eval_mono ha0 ha3
      have h3 : Ncomp.eval ((y.state s).a ν) * (Ncent.eval ((y.state s).a ν) * (y.β s) ^ (-ν⁻¹)) =
          (Ncomp.mul Ncent).eval ((y.state s).a ν) * (y.β s) ^ (-ν⁻¹) := by
        rw [PosPoly.eval_mul]; ring
      rw [h3] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hβ_pos _).le).trans hTs.2.2.2.2.2.1)
    have hσDV_le : |(PF.five (y.β s) hβ).sigmaFn (dilOp ((y.state s).cutVu ν ρ χ F))
        (dilOp ((y.state s).cutVv ν ρ χ T))| ≤ 1 / 8 := by
      set Q := Nσ.mul ((CD.add CG).add (PosPoly.const 1 one_pos))
      have hQ_eq : Q.eval ((y.state s).a ν) =
          Nσ.eval ((y.state s).a ν) * (CD.eval ((y.state s).a ν) + CG.eval ((y.state s).a ν) + 1) := by
        simp only [Q, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have hQ_mono : Q.eval ((y.state s).a ν) ≤ Q.eval (3 * Real.log (y.β s)) :=
        Q.eval_mono ha0 ha3
      have hM_mono : M₀.eval ((y.state s).a ν) ≤ M₀.eval (3 * Real.log (y.β s)) :=
        M₀.eval_mono ha0 ha3
      have hPrpow : ((y.state s).P ν) ^ (-(1 / 2 : ℝ)) ≤ (y.β s) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hβ_pos hP_ge_β (by norm_num)
      have hΔ_le_a3 : deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤
          M₀.eval (3 * Real.log (y.β s)) * (y.β s) ^ (1 - pExp ρ) :=
        mul_le_mul_of_nonneg_right hM_mono (Real.rpow_pos_of_pos hβ_pos _).le
      have hΔ_nn : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
        unfold deltaScale; exact mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_pos_of_pos hβ_pos _).le
      calc |(PF.five (y.β s) hβ).sigmaFn (dilOp ((y.state s).cutVu ν ρ χ F))
              (dilOp ((y.state s).cutVv ν ρ χ T))|
          ≤ Q.eval ((y.state s).a ν) * ((y.state s).P ν) ^ (-(1 / 2 : ℝ)) *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by rw [hQ_eq]; exact hSig.1
        _ = (Q.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
              ((y.state s).P ν) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ (Q.eval (3 * Real.log (y.β s)) * (M₀.eval (3 * Real.log (y.β s)) * (y.β s) ^ (1 - pExp ρ))) *
              (y.β s) ^ (-(1 / 2 : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul hQ_mono hΔ_le_a3 hΔ_nn (Q.eval_nonneg ha3_nn)
            · exact hPrpow
            · exact (Real.rpow_pos_of_pos hP_pos _).le
            · exact mul_nonneg (Q.eval_nonneg ha3_nn)
                (mul_nonneg (M₀.eval_nonneg ha3_nn)
                  (Real.rpow_pos_of_pos hβ_pos _).le)
        _ ≤ 1 / 8 := hTs.2.2.2.2.2.2.1
    have hr_le : |-((PF.five (y.β s) hβ).sigmaFn
        (fun x => (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x)
        (fun x => (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x))| ≤ 1 / 8 := by
      rw [abs_neg]
      have hPH : ((y.state s).P ν) ^ (-C.H) ≤ (y.β s) ^ (-C.H) :=
        Real.rpow_le_rpow_of_nonpos hβ_pos hP_ge_β (by linarith only [C.hH])
      exact (hSig.2.trans hPH).trans hTs.2.2.2.2.2.2.2
    have hdG_eq : (y.state s).dPhaseG PF ρ χ F T hβ =
        (y.state s).A +
          (PF.five (y.β s) hβ).sigmaFn (dilOp ((y.state s).cutVu ν ρ χ F))
            (dilOp ((y.state s).cutVv ν ρ χ T)) -
          2 * (y.state s).b * (1 - (PF.five (y.β s) hβ).deltaG) +
          -((PF.five (y.β s) hβ).sigmaFn
            (fun x => (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x)
            (fun x => (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x)) := by
      unfold ChartState.dPhaseG FiveModeData.deltaG
      dsimp only [ChartTraj.state]
      ring
    have h2bδ : 2 * |(y.state s).b| * |1 - (PF.five (y.β s) hβ).deltaG| ≤ 1 / 8 := by
      calc 2 * |(y.state s).b| * |1 - (PF.five (y.β s) hβ).deltaG|
          ≤ (1 / 8) * 1 := mul_le_mul h2b_le h1mδ (abs_nonneg _) (by norm_num)
        _ = 1 / 8 := mul_one _
    exact tube_dhG hdG_eq hA_ge h2b_le (by linarith only [hσDV_le, h2bδ, hr_le])
  exact ⟨hb_bd, hh_bd, hA_lo, hA_hi, hK.1, hK.2, he_pos, he_le,
    hsm.2.1, hsm.1, hdG, (hH2 s hs).2.1⟩

/-- **Lemma `rc9:tubeimplies` (#74, paper line 30499):** chains within-track `rc9_closure_of`
(`DynVIIC7`), leaving only cross-track primed statements and literal `Need.*` inputs. -/
theorem rc9_tubeimplies_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hPin : ∀ C' : CutsData, filteredprepv6_pinned_statement' PF C')
    (hCols : ∀ C' : CutsData, filteredprepv6_columns_statement' PF C')
    (hScalarCut : coldtrajv5_scalarcut_statement' ν ρ C.Kminus C.Kplus)
    (hInitData : hottempv5_initialdata_statement' ν ρ C.Kminus C.Kplus C.R χ)
    (hFastCol : uc8_fastcol_statement' PF)
    (hFamLemma : uc8_familylemma_statement' PF ρ C χ)
    (hRes : hottempv5_reserve_statement' ν ρ C.Kminus C.Kplus)
    (hFilt : filteredprepv6_theorem_statement' PF ρ C χ)
    (hCut : fimiv7_cutprepared_statement' ν ρ C χ)
    (hComp : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hQIn : Need.QfreeInputs PF)
    (hFrAux : Need.FrameAuxInputs PF)
    (hFLIn : Need.FastLocInputs PF)
    (hFaIn : Need.FastFaInputs PF)
    (hAmpIn : ∀ C' : CutsData, Need.AmpColumnInputs PF C')
    (hRelIn : Need.RelFourInputs PF)
    (hAdmIn : Need.AdmissibleInputs PF ρ C χ)
    (hClIn : Need.ClosureInputs PF ρ C χ)
    (hTubeIn : Need.TubeImpliesInputs PF ρ C χ) :
    rc9_tubeimplies_statement'' PF ρ C χ :=
  rc9_tubeimplies_of_closure PF ρ C χ
    (rc9_closure_of PF ρ C χ hPin hCols hScalarCut hInitData hFastCol hFamLemma
      hRes hFilt hCut hQIn hFrAux hFLIn hFaIn hAmpIn hRelIn hAdmIn hClIn)
    hComp hTubeIn

end ThermoBlowup.Dyn.VIIC
