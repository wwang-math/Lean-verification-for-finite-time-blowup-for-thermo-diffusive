/-
Copyright (c) 2026. All rights reserved.

# Track ES (Part b2): Repaired cutoff residual / source definitions and Part VI statements (#13–#22)

This file:
1. Repairs a genuine sign/term discrepancy found during the audit of Lemma `cutresv6:identity`
   in `DynStmt2.lean`'s `cutResU/V` (which carried a spurious `+ c x λ χ' Z` drift-commutator term,
   the wrong sign `+ c (1 - χ) F_a` instead of `- c (1 - χ) F_a`, and omitted the explicit
   `𝒩_exp(V) + χ_s ℒ_h(V)` vs `χ_s 𝒩_exp(Z) - 𝒩_exp(V) + χ_s (ℒ_h(Z) - ℒ_h(V))` split of
   `cutresv6:evolution`–`cutresv6:residual`, paper lines 24915–24932). We define the exact
   paper-faithful `nonlinExpOnlyU/V`, `lawRemLhU/V`, `cutResU'/V'`, `cutRes0U'/V'`, and
   `sourceGU_u'/v'`, and prove the exact algebraic cancellation lemmas (`nonlinExpOnly_add_lawRemLh_eq`,
   `cutRes0U'_eq`, `cutRes0V'_eq`, `sourceGU_u'_eq_nonlinExpU`, `sourceGU_v'_eq_nonlinExpV`).
2. Defines the repaired statements `<label>_statement'` for all 10 Part VI results (#13–#22,
   `paper.txt` lines 24435–25238), with implication lemmas where provable:

13. `filteredprepv6:pinned`        (`filteredprepv6_pinned_statement'`, unchanged — as in paper)
14. `filteredprepv6:columns`       (`filteredprepv6_columns_statement'`, unchanged — as in paper)
15. `filteredprepv6:rawreserve`    (`filteredprepv6_rawreserve_statement'`)
16. `filteredprepv6:theorem`       (`filteredprepv6_theorem_statement'`)
17. `filteredprepv6:nearby`        (`filteredprepv6_nearby_statement'`, + `← statement`)
18. `filteredprepv6:compatibility` (`filteredprepv6_compatibility_statement'`, + `→ statement`)
19. `cutresv6:identity`            (`cutresv6_identity_statement'`)
20. `cutresv6:small`               (`cutresv6_small_statement'`)
21. `trajsourcev6:theorem`         (`trajsourcev6_theorem_statement'`)
22. `trajsourcev6:difference`      (`trajsourcev6_difference_statement'`)
-/
import ThermoBlowup.DynStmtR2

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### 1. Exact paper-faithful nonlinearity split, cutoff residual `ℐ_cut`, and source `𝒢_U` -/

/-- Pure exponential nonlinearity `𝒩_exp(Y) = (-1, L) E { f (e^{v_Y} - 1 - v_Y) + u_Y (e^{v_Y} - 1) }`
(paper lines 24895–24896). -/
noncomputable def nonlinExpOnlyU (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(profEvalE ν β x *
    (profF ν β x * (Real.exp (v x) - 1 - v x) + u x * (Real.exp (v x) - 1)))

noncomputable def nonlinExpOnlyV (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν⁻¹ * profEvalE ν β x *
    (profF ν β x * (Real.exp (v x) - 1 - v x) + u x * (Real.exp (v x) - 1))

/-- Law-remainder nonlinearity `ℒ_h(Y) = (-1, L) E (f + u_Y) e^{v_Y} { e^{Q_B(y_h + v_Y)} - 1 }`
(paper lines 24897–24899). -/
noncomputable def lawRemLhU (ν : ℝ) (ρ : ℕ) (y : ChartState) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(profEvalE ν y.β x * (profF ν y.β x + u x) * Real.exp (v x) *
    (Real.exp (lawQB ρ (y.B ρ) (y.yh ν x + v x)) - 1))

noncomputable def lawRemLhV (ν : ℝ) (ρ : ℕ) (y : ChartState) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν⁻¹ * profEvalE ν y.β x * (profF ν y.β x + u x) * Real.exp (v x) *
    (Real.exp (lawQB ρ (y.B ρ) (y.yh ν x + v x)) - 1)

lemma nonlinExpOnlyU_add_lawRemLhU (ν : ℝ) (ρ : ℕ) (y : ChartState) (u v : ℝ → ℝ) (x : ℝ) :
    nonlinExpOnlyU ν y.β u v x + lawRemLhU ν ρ y u v x =
      -(profEvalE ν y.β x *
        ((profF ν y.β x + u x) * Real.exp (v x + lawQB ρ (y.B ρ) (y.yh ν x + v x)) -
          profF ν y.β x - u x - profF ν y.β x * v x)) := by
  unfold nonlinExpOnlyU lawRemLhU
  rw [Real.exp_add]
  ring

lemma nonlinExpOnlyV_add_lawRemLhV (ν : ℝ) (ρ : ℕ) (y : ChartState) (u v : ℝ → ℝ) (x : ℝ) :
    nonlinExpOnlyV ν y.β u v x + lawRemLhV ν ρ y u v x =
      ν⁻¹ * profEvalE ν y.β x *
        ((profF ν y.β x + u x) * Real.exp (v x + lawQB ρ (y.B ρ) (y.yh ν x + v x)) -
          profF ν y.β x - u x - profF ν y.β x * v x) := by
  unfold nonlinExpOnlyV lawRemLhV
  rw [Real.exp_add]
  ring

lemma chi_mul_nonlin_eq_nonlinExpU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) :
    χ (y.lam ρ * x) *
      (nonlinExpOnlyU ν y.β (y.rawZu ν ρ F) (y.rawZv ν ρ T) x +
        lawRemLhU ν ρ y (y.rawZu ν ρ F) (y.rawZv ν ρ T) x) =
    nonlinExpU ν ρ χ F T y x := by
  rw [nonlinExpOnlyU_add_lawRemLhU]
  unfold nonlinExpU burnDensity
  have hE : √(profEvalE ν y.β x) * √(profEvalE ν y.β x) = profEvalE ν y.β x :=
    Real.mul_self_sqrt (Real.exp_pos _).le
  set sE := √(profEvalE ν y.β x)
  set E := profEvalE ν y.β x
  have hE' : sE * sE = E := hE
  linear_combination
    -(χ (y.lam ρ * x) *
      ((profF ν y.β x + y.rawZu ν ρ F x) *
        Real.exp (y.rawZv ν ρ T x + lawQB ρ (y.B ρ) (y.yh ν x + y.rawZv ν ρ T x)) -
        profF ν y.β x - y.rawZu ν ρ F x - profF ν y.β x * y.rawZv ν ρ T x)) * hE'.symm

lemma chi_mul_nonlin_eq_nonlinExpV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) :
    χ (y.lam ρ * x) *
      (nonlinExpOnlyV ν y.β (y.rawZu ν ρ F) (y.rawZv ν ρ T) x +
        lawRemLhV ν ρ y (y.rawZu ν ρ F) (y.rawZv ν ρ T) x) =
    nonlinExpV ν ρ χ F T y x := by
  rw [nonlinExpOnlyV_add_lawRemLhV]
  unfold nonlinExpV burnDensity
  have hE : √(profEvalE ν y.β x) * √(profEvalE ν y.β x) = profEvalE ν y.β x :=
    Real.mul_self_sqrt (Real.exp_pos _).le
  set sE := √(profEvalE ν y.β x)
  set E := profEvalE ν y.β x
  have hE' : sE * sE = E := hE
  linear_combination
    (χ (y.lam ρ * x) * ν⁻¹ *
      ((profF ν y.β x + y.rawZu ν ρ F x) *
        Real.exp (y.rawZv ν ρ T x + lawQB ρ (y.B ρ) (y.yh ν x + y.rawZv ν ρ T x)) -
        profF ν y.β x - y.rawZu ν ρ F x - profF ν y.β x * y.rawZv ν ρ T x)) * hE'.symm

namespace ChartTraj

/-- **Exact paper-faithful cutoff residual `ℐ_cut`** of equation `(cutresv6:residual)`
(paper lines 24924–24932), using interval-aware `c = y.cVelOn ν I s`:
`ℐ_cut = -d (χ_s'' Z + 2 χ_s' Z_x) + [χ_s 𝒩_exp(Z) - 𝒩_exp(V)] + χ_s [ℒ_h(Z) - ℒ_h(V)]`
`        - (1 - χ_s) { c F_a + 2 μ b F_0 + R_geo - 2 ε h J_T }`. -/
noncomputable def cutResU' (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let lam := ys.lam ρ
  let c := y.cVelOn ν I s
  let Zu := ys.rawZu ν ρ F
  let Zv := ys.rawZv ν ρ T
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  let chi := χ (lam * x)
  let chi' := deriv χ (lam * x)
  let chi'' := deriv (deriv χ) (lam * x)
  (-(ν * (lam ^ 2 * chi'' * Zu x + 2 * lam * chi' * deriv Zu x))) +
    (chi * nonlinExpOnlyU ν (y.β s) Zu Zv x - nonlinExpOnlyU ν (y.β s) Vu Vv x) +
    chi * (lawRemLhU ν ρ ys Zu Zv x - lawRemLhU ν ρ ys Vu Vv x) -
    (1 - chi) * (c * refFaU ν (y.β s) x + 2 * ys.mu ν * ys.b * refF0U ν (y.β s) x +
      ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x))

noncomputable def cutResV' (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let lam := ys.lam ρ
  let c := y.cVelOn ν I s
  let Zu := ys.rawZu ν ρ F
  let Zv := ys.rawZv ν ρ T
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  let chi := χ (lam * x)
  let chi' := deriv χ (lam * x)
  let chi'' := deriv (deriv χ) (lam * x)
  (-(lam ^ 2 * chi'' * Zv x + 2 * lam * chi' * deriv Zv x)) +
    (chi * nonlinExpOnlyV ν (y.β s) Zu Zv x - nonlinExpOnlyV ν (y.β s) Vu Vv x) +
    chi * (lawRemLhV ν ρ ys Zu Zv x - lawRemLhV ν ρ ys Vu Vv x) -
    (1 - chi) * (c * refFaV ν (y.β s) x +
      ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x)

/-- Exact `c`-free cutoff residual `ℐ^0_cut = ℐ_cut + c (1 - χ_s) F_a` (paper line 30280). -/
noncomputable def cutRes0U' (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  y.cutResU' ν ρ χ F T I s x + y.cVelOn ν I s * (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x

noncomputable def cutRes0V' (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  y.cutResV' ν ρ χ F T I s x + y.cVelOn ν I s * (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x

/-- Exact cancellation: `cutRes0U'` is genuinely independent of `c = y.cVelOn ν I s`. -/
lemma cutRes0U'_eq (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let lam := ys.lam ρ
    let Zu := ys.rawZu ν ρ F
    let Zv := ys.rawZv ν ρ T
    let Vu := ys.cutVu ν ρ χ F
    let Vv := ys.cutVv ν ρ χ T
    let chi := χ (lam * x)
    let chi' := deriv χ (lam * x)
    let chi'' := deriv (deriv χ) (lam * x)
    y.cutRes0U' ν ρ χ F T I s x =
      -(ν * (lam ^ 2 * chi'' * Zu x + 2 * lam * chi' * deriv Zu x)) +
        (chi * nonlinExpOnlyU ν (y.β s) Zu Zv x - nonlinExpOnlyU ν (y.β s) Vu Vv x) +
        chi * (lawRemLhU ν ρ ys Zu Zv x - lawRemLhU ν ρ ys Vu Vv x) -
        (1 - chi) * (2 * ys.mu ν * ys.b * refF0U ν (y.β s) x +
          ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) := by
  unfold cutRes0U' cutResU'
  dsimp only
  ring

/-- Exact cancellation: `cutRes0V'` is genuinely independent of `c = y.cVelOn ν I s`. -/
lemma cutRes0V'_eq (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let lam := ys.lam ρ
    let Zu := ys.rawZu ν ρ F
    let Zv := ys.rawZv ν ρ T
    let Vu := ys.cutVu ν ρ χ F
    let Vv := ys.cutVv ν ρ χ T
    let chi := χ (lam * x)
    let chi' := deriv χ (lam * x)
    let chi'' := deriv (deriv χ) (lam * x)
    y.cutRes0V' ν ρ χ F T I s x =
      -(lam ^ 2 * chi'' * Zv x + 2 * lam * chi' * deriv Zv x) +
        (chi * nonlinExpOnlyV ν (y.β s) Zu Zv x - nonlinExpOnlyV ν (y.β s) Vu Vv x) +
        chi * (lawRemLhV ν ρ ys Zu Zv x - lawRemLhV ν ρ ys Vu Vv x) -
        (1 - chi) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x) := by
  unfold cutRes0V' cutResV'
  dsimp only
  ring

/-- **Exact paper-faithful source `𝒢_U`** of equations `(cutresv6:evolution)` & `(fimiv7:Uequation)`
(paper lines 24916–24921, 25842–25845), using interval-aware `c = y.cVelOn ν I s` and `h_s = derivWithin y.h I s`. -/
noncomputable def sourceGU_u' (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let c := y.cVelOn ν I s
  let hs := derivWithin y.h I s
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  c * dilOp Vu x +
    (nonlinExpOnlyU ν (y.β s) Vu Vv x + χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x) +
    ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
    ys.mu ν * Vu x +
    ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
    ys.b * (2 * hs - ys.eps ν ρ) * refFaU ν (y.β s) x +
    y.cutResU' ν ρ χ F T I s x

noncomputable def sourceGU_v' (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let c := y.cVelOn ν I s
  let hs := derivWithin y.h I s
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  c * dilOp Vv x +
    (nonlinExpOnlyV ν (y.β s) Vu Vv x + χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x) +
    ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x +
    ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
    ys.b * (2 * hs - ys.eps ν ρ) * refFaV ν (y.β s) x +
    y.cutResV' ν ρ χ F T I s x

/-- Algebraic identity showing `sourceGU_u'` combines `𝒩_exp(V) + χ_s ℒ_h(V)` with the nonlinear
part of `cutResU'` into `nonlinExpU = χ_s 𝒩(Z)` plus the diffusion commutator and far term. -/
lemma sourceGU_u'_eq_nonlinExpU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let lam := ys.lam ρ
    let c := y.cVelOn ν I s
    let hs := derivWithin y.h I s
    let Zu := ys.rawZu ν ρ F
    let Vu := ys.cutVu ν ρ χ F
    let chi := χ (lam * x)
    let chi' := deriv χ (lam * x)
    let chi'' := deriv (deriv χ) (lam * x)
    y.sourceGU_u' ν ρ χ F T I s x =
      c * dilOp Vu x + nonlinExpU ν ρ χ F T ys x +
        ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
        ys.mu ν * Vu x +
        ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
        ys.b * (2 * hs - ys.eps ν ρ) * refFaU ν (y.β s) x -
        ν * (lam ^ 2 * chi'' * Zu x + 2 * lam * chi' * deriv Zu x) -
        (1 - chi) * (c * refFaU ν (y.β s) x + 2 * ys.mu ν * ys.b * refF0U ν (y.β s) x +
          ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) := by
  dsimp only
  unfold sourceGU_u' cutResU'
  dsimp only
  rw [← chi_mul_nonlin_eq_nonlinExpU]
  simp only [ChartTraj.state]
  ring

/-- Algebraic identity showing `sourceGU_v'` combines `𝒩_exp(V) + χ_s ℒ_h(V)` with the nonlinear
part of `cutResV'` into `nonlinExpV = χ_s 𝒩(Z)` plus the diffusion commutator and far term. -/
lemma sourceGU_v'_eq_nonlinExpV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let lam := ys.lam ρ
    let c := y.cVelOn ν I s
    let hs := derivWithin y.h I s
    let Zv := ys.rawZv ν ρ T
    let Vv := ys.cutVv ν ρ χ T
    let chi := χ (lam * x)
    let chi' := deriv χ (lam * x)
    let chi'' := deriv (deriv χ) (lam * x)
    y.sourceGU_v' ν ρ χ F T I s x =
      c * dilOp Vv x + nonlinExpV ν ρ χ F T ys x +
        ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x +
        ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
        ys.b * (2 * hs - ys.eps ν ρ) * refFaV ν (y.β s) x -
        (lam ^ 2 * chi'' * Zv x + 2 * lam * chi' * deriv Zv x) -
        (1 - chi) * (c * refFaV ν (y.β s) x +
          ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x) := by
  dsimp only
  unfold sourceGU_v' cutResV'
  dsimp only
  rw [← chi_mul_nonlin_eq_nonlinExpV]
  simp only [ChartTraj.state]
  ring

end ChartTraj

/-! ### 13. Lemma `filteredprepv6:pinned` (paper line 24435) — as in the paper (static) -/

/-- **Lemma `filteredprepv6:pinned` (paper line 24435, static — no dynamics needed).**
The round-10 statement `filteredprepv6_pinned_statement` already matches the paper in full. -/
abbrev filteredprepv6_pinned_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  filteredprepv6_pinned_statement PF C

/-! ### 14. Lemma `filteredprepv6:columns` (paper line 24566) — as in the paper (static) -/

/-- **Lemma `filteredprepv6:columns` (paper line 24566, static — no dynamics needed).**
The round-10 statement `filteredprepv6_columns_statement` already matches the paper in full. -/
abbrev filteredprepv6_columns_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  filteredprepv6_columns_statement PF C

/-! ### 15. Lemma `filteredprepv6:rawreserve` (paper line 24615) -/

/-- **Repaired Lemma `filteredprepv6:rawreserve` (paper line 24615).**
Repairs `filteredprepv6_rawreserve_statement` by adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`
(making `rawZu/rawZv` genuinely `C¹` on `[0, ζ]` so FTC applies and propagating `βstar ≤ y.β s`),
and `ChartGaugeH1'`. -/
def filteredprepv6_rawreserve_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let Vu := ys.cutVu ν ρ χ F
          let Vv := ys.cutVv ν ρ χ T
          (∀ x ≥ 0, |Vu x| + |Vv x| ≤ N.eval a * P * Δ * (1 + x) ^ 2) ∧
          x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ N.eval a * P * Δ ∧
          |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ N.eval a * P * Δ

/-! ### 16. Theorem `filteredprepv6:theorem` (paper line 24679) -/

/-- **Repaired Theorem `filteredprepv6:theorem` (paper line 24679).**
Repairs `filteredprepv6_theorem_statement` by adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`,
`ChartGaugeH1'`, and the regional hypotheses of `rawprepv5_theorem_statement'` (wider strip value
bound on `stripSet P C.M`, hot value bounds through `4 R`, global fuel cap, and initial cold/strip/hot
gradients). -/
def filteredprepv6_theorem_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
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
          (∀ x ≥ cutPoint C.Kh ((y.state s₀).P ν),
            |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
              Ngi.eval ((y.state s₀).a ν) * y.β s₀ *
                ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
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

/-! ### 17. Corollary `filteredprepv6:nearby` (paper line 24782) -/

/-- **Repaired Corollary `filteredprepv6:nearby` (paper line 24782, static — no dynamics needed).**
Repairs `filteredprepv6_nearby_statement` by adding `Measurable gu` and `Measurable gv` so that
all Gaussian `L²` norms in `prepFnNorm` and `x2Norm` are genuine (no junk non-measurable `0`). -/
def filteredprepv6_nearby_statement' (ν : ℝ) (C : CutsData) : Prop :=
  1 / 2 ≤ ν → ν < 1 →
  ∀ (R₀ : ℝ) (Nin : PosPoly), 1 ≤ R₀ →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt →
          |refA ν βs - refA ν βt| ≤ 1 →
          R₀⁻¹ ≤ refP ν βs / refP ν βt → refP ν βs / refP ν βt ≤ R₀ →
          ∀ (gu gv : ℝ → ℝ), Measurable gu → Measurable gv →
            prepFnNorm (refA ν βt) (refP ν βt) C.H C.Jsp C.Kin gu gv ≤ Nin.eval (refA ν βt) →
            (∀ x ≥ 0, |gu x| + |gv x| ≤ Nin.eval (refA ν βt) * (1 + x) ^ 4) →
            prepFnNorm (refA ν βs) (refP ν βs) C.H C.Jsp C.Kout gu gv ≤ N.eval (refA ν βs) ∧
            x2Norm (refA ν βs) (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
              Nq.eval (refA ν βs) / √(refP ν βs)) ∧
      (∀ A : ℝ, 0 < A → ∃ (RA : ℝ) (NA : PosPoly), 0 < RA ∧
        ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt →
          |refA ν βs - refA ν βt| ≤ 1 →
          R₀⁻¹ ≤ refP ν βs / refP ν βt → refP ν βs / refP ν βt ≤ R₀ →
          ∀ (gu gv : ℝ → ℝ), Measurable gu → Measurable gv →
            prepFnNorm (refA ν βt) (refP ν βt) C.H C.Jsp C.Kin gu gv ≤ Nin.eval (refA ν βt) →
            (∀ x ≥ 0, |gu x| + |gv x| ≤ Nin.eval (refA ν βt) * (1 + x) ^ 4) →
            √(∫ x in Ioi RA, (gu x ^ 2 + gv x ^ 2) * gw (refA ν βs) x) ≤
              NA.eval (refA ν βs) * (refP ν βs) ^ (-A))

/-- The round-10 `filteredprepv6_nearby_statement` implies the repaired statement (which adds
measurability hypotheses). -/
theorem filteredprepv6_nearby_statement_imp' (ν : ℝ) (C : CutsData) :
    filteredprepv6_nearby_statement ν C → filteredprepv6_nearby_statement' ν C := by
  intro h hν1 hν2 R₀ Nin hR₀
  obtain ⟨N, βstar, hβ, h1, h2⟩ := h hν1 hν2 R₀ Nin hR₀
  refine ⟨N, βstar, hβ, fun q => ?_, fun A hA => ?_⟩
  · obtain ⟨Nq, hq⟩ := h1 q
    exact ⟨Nq, fun βs βt h1' h2' h3' h4' h5' gu gv _ _ => hq βs βt h1' h2' h3' h4' h5' gu gv⟩
  · obtain ⟨RA, NA, hRA, hA'⟩ := h2 A hA
    exact ⟨RA, NA, hRA, fun βs βt h1' h2' h3' h4' h5' gu gv _ _ => hA' βs βt h1' h2' h3' h4' h5' gu gv⟩

/-! ### 18. Proposition `filteredprepv6:compatibility` (paper line 24813) -/

/-- **Repaired Proposition `filteredprepv6:compatibility` (paper line 24813, instantaneous — no
dynamics needed).**
Strengthens `filteredprepv6_compatibility_statement` to include every displayed assertion of paper
lines 24813–24839:
- `|δ_G - 1| ≤ N(a) μ` and `|δ_G|⁻¹ ≤ 2`,
- exact Gram solution `b = (k + σ V) / δ_G` and `q_i = ψ_i(V) + b ψ_i(F_a)` (`filteredprepv6:Gram`),
- under `(filteredprepv6:rawbound)`, `|k| ≤ N_k Δ → |b| ≤ N' Δ` and conversely `|b| ≤ N_b Δ → |k| ≤ N' Δ`,
- exact filter identity `Φ_k = P ℓ W = P ℓ V`, `|Φ_k| ≤ N' Δ` when `sup_{I_M} |V| ≤ N_V Δ`, and
  initial matching `k = ℓ R ↔ ℓ V = 0`. -/
def filteredprepv6_compatibility_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      |S.deltaG - 1| ≤ N.eval a * μ ∧
      |S.deltaG|⁻¹ ≤ 2 ∧
      ∀ (y : ChartState) (F T : ℝ → ℝ → ℝ) (hβy : βmin ≤ y.β),
        y.β = β →
        let Vu := y.cutVu ν ρ χ F
        let Vv := y.cutVv ν ρ χ T
        let Sy := PF.five y.β hβy
        (y.gaugeG PF ρ χ F T hβy = 0 ↔
          y.b = (y.k + Sy.sigmaFn Vu Vv) / Sy.deltaG) ∧
        (∀ i ∈ centralModes,
          y.modeQ PF ρ χ F T hβy i =
            Sy.psiFn i Vu Vv + y.b * Sy.psiFn i (refFaU ν y.β) (refFaV ν y.β)) ∧
        (∀ (M₀ Nr : PosPoly),
          x2Norm a Vu Vv ≤ Nr.eval a * P * deltaScale M₀ ρ a β →
          y.gaugeG PF ρ χ F T hβy = 0 →
          |y.b| ≤ 2 * (|y.k| + N.eval a * Nr.eval a * deltaScale M₀ ρ a β) ∧
          |y.k| ≤ |y.b| + N.eval a * (Nr.eval a + μ * |y.b|) * deltaScale M₀ ρ a β +
            N.eval a * μ * |y.b|) ∧
        (y.gaugeG PF ρ χ F T hβy = 0 →
          y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν β (y.filtWu PF ρ χ F T hβy)
            (y.filtWv PF ρ χ F T hβy) ∧
          y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν β Vu Vv ∧
          (∀ (Δ : ℝ), stripSupFn P C.M Vu Vv ≤ Δ →
            |y.phik PF ρ χ F T hβy| ≤ N.eval a * Δ) ∧
          (y.k = pinFnAt wPin ν β (y.remRu PF ρ χ F T hβy) (y.remRv PF ρ χ F T hβy) ↔
            pinFnAt wPin ν β Vu Vv = 0))

/-- The repaired `filteredprepv6_compatibility_statement'` implies the round-10 statement. -/
theorem filteredprepv6_compatibility_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    filteredprepv6_compatibility_statement' PF ρ C χ →
      filteredprepv6_compatibility_statement PF ρ C χ := by
  intro h hχ
  obtain ⟨N, βstar, hβ, hall⟩ := h hχ
  refine ⟨N, βstar, hβ, fun β hβm hβs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall β hβm hβs
  refine ⟨h1, h2, fun y F T hβy hyβ => ?_⟩
  obtain ⟨g1, _, _, g4⟩ := h3 y F T hβy hyβ
  exact ⟨g1, fun hg => let ⟨f1, f2, _, f4⟩ := g4 hg; ⟨f1, f2, f4⟩⟩

/-! ### 19. Lemma `cutresv6:identity` (paper line 24913) -/

/-- **Repaired Lemma `cutresv6:identity` (paper line 24913).**
Repairs `cutresv6_identity_statement` by:
- replacing the buggy `sourceGU_u/v` with the exact paper-faithful `sourceGU_u'/v'` (which uses
  `cutResU'/V'` matching equations `(cutresv6:evolution)`–`(cutresv6:residual)` verbatim),
- adding `ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S` and the family parameter threshold `∃ βstar > 1`
  so the constructed family's steady equations and `β ∂_β F_a` differentiability hold. -/
def cutresv6_identity_statement' (ν : ℝ) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
  ∃ βstar : ℝ, 1 < βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) →
      ∀ s ∈ Ioo s₀ S, ∀ x : ℝ,
        let ys := y.state s
        let Uu := fun t yx => (y.state t).augUu ν ρ χ F yx
        let Uv := fun t yx => (y.state t).augUv ν ρ χ T yx
        HasDerivAt (fun t => Uu t x)
          (linOpPtU ν (y.β s) (Uu s) (Uv s) x + ys.eps ν ρ * Uu s x +
            y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x) s ∧
        HasDerivAt (fun t => Uv t x)
          (linOpPtV ν (y.β s) (Uu s) (Uv s) x + ys.eps ν ρ * Uv s x +
            y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x) s

/-! ### 20. Theorem `cutresv6:small` (paper line 24969) -/

/-- **Repaired Theorem `cutresv6:small` (paper line 24969).**
Repairs `cutresv6_small_statement` by:
- bounding the exact paper-faithful `cutResU'` / `cutResV'` (using interval-aware `cVelWithin`),
- adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, `ChartGaugeH1'`, and the regional
  hypotheses of `rawprepv5_theorem_statement'` (wider strip, `4 R` hot region, global fuel cap,
  initial cold/strip/hot gradients),
- adding `IntegrableOn` and the common Gaussian bound `x2Norm a Iu Iv ≤ ...` (paper L24980). -/
def cutresv6_small_statement' (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi : PosPoly) (Cstar CF S0 Ccap H : ℝ) (j : ℕ),
    0 < Cstar → 0 < CF → 4 ≤ S0 → 0 < Ccap → 0 < H →
    ∃ (Cj cj βstar : ℝ), 0 < Cj ∧ 0 < cj ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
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
        (∀ x ≥ cutPoint C.Kh ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Ngi.eval ((y.state s₀).a ν) * y.β s₀ *
              ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Xi := ys.Xi ρ C.R
          let Iu := fun x => (1 + x) ^ j * y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x
          let Iv := fun x => (1 + x) ^ j * y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x
          IntegrableOn (fun x => Iu x ^ 2 * gwHalf a x) (Ioi 0) ∧
          IntegrableOn (fun x => Iv x ^ 2 * gwHalf a x) (Ioi 0) ∧
          √(xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2) ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) ∧
          x2Norm a Iu Iv ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) ∧
          Real.exp (Cj * B - cj * a * Xi ^ 2) ≤ P ^ (-H)

/-! ### 21. Theorem `trajsourcev6:theorem` (paper line 25086) -/

/-- **Repaired Theorem `trajsourcev6:theorem` (paper line 25086).**
Repairs `trajsourcev6_theorem_statement` by:
- replacing `IsSlowPath` with `IsSlowPathOn` on `[s₀, s₁]` (`s₀ < s₁`),
- adding joint measurability of `Gu, Gv` and `h` (paper L25088),
- asserting `IntegrableOn` of the weighted norms and covering arbitrary measurable subsets
  `E ⊆ Icc s₀ s₁` (paper L25126). -/
def trajsourcev6_theorem_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (Cv CA Mexp : ℝ) (m : ℕ) (N : PosPoly), 0 < Cv → 0 ≤ CA → 0 ≤ Mexp →
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          IsSlowPathOn ν ρ Cv CA β Afn s₀ s₁ →
          -- (1) Prepared inputs
          (∀ (Gu Gv : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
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

/-! ### 22. Corollary `trajsourcev6:difference` (paper line 25202) -/

/-- **Repaired Corollary `trajsourcev6:difference` (paper line 25202).**
Repairs `trajsourcev6_difference_statement` by:
- using an interval `[s₀, s₁]` (`s₀ < s₁`) with `ContinuousOn β (Icc s₀ s₁)` and interval-aware
  `DifferentiableWithinAt` / `derivWithin` for `a(β(t))` (no junk boundary derivatives),
- adding joint measurability of `Wu, Wv` (paper L25203),
- asserting `IntegrableOn` of the weighted output norms. -/
def trajsourcev6_difference_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (Cv : ℝ) (M₀ N : PosPoly), 0 < Cv →
    ∃ (K σ βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          s₀ < s₁ →
          ContinuousOn β (Icc s₀ s₁) →
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
            |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
              Cv * (refA ν (β t)) ^ 2 * (refP ν (β t)) ^ (-pExp ρ)) →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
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
            -- `(trajsourcev6:differenceY)`
            (∫ t in Icc s₀ s₁, intY t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) ∧
            -- `(trajsourcev6:differenceX)`
            (∫ t in Icc s₀ s₁, intX t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))

end ThermoBlowup.Dyn
