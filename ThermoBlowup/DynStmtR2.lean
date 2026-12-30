/-
Copyright (c) 2026. All rights reserved.

# Track ES (Part b1): Repaired dynamic statements for Part V (#1–#12)

This file defines the repaired statements `<label>_statement'` for all 12 unfinished numbered
results of Part V (`paper.txt` lines 21051–24263), together with implication lemmas relating
primed and round-10 statements wherever provable:

1.  `coldtrajv5:depth`       (`coldtrajv5_depth_statement'`)
2.  `coldtrajv5:scalarcut`   (`coldtrajv5_scalarcut_statement'`, + `→ coldtrajv5_scalarcut_statement`)
3.  `coldgradv5:theorem`     (`coldgradv5_theorem_statement'`)
4.  `coldgradv5:strip`       (`coldgradv5_strip_statement'`)
5.  `coldgradv5:physical`    (`coldgradv5_physical_statement'`)
6.  `reactbridgev5:near`     (`reactbridgev5_near_statement'`)
7.  `reactbridgev5:convolution` (`reactbridgev5_convolution_statement'`)
8.  `hotflatv5:reference`    (`hotflatv5_reference_statement'`)
9.  `hottempv5:reserve`      (`hottempv5_reserve_statement'`)
10. `hottempv5:initialdata`  (`hottempv5_initialdata_statement'`, + `→ hottempv5_initialdata_statement`)
11. `hotfuelgradv5:prepared` (`hotfuelgradv5_prepared_statement'`)
12. `rawprepv5:theorem`      (`rawprepv5_theorem_statement'`)
-/
import ThermoBlowup.DynStmtR1

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Helper predicates for Part V -/

/-- Interval-aware slow time-path hypothesis (`allpairv4:speed`, paper line 20633) on a
nondegenerate interval `I = Icc s₀ s₁` (`s₀ < s₁`), avoiding junk two-sided derivatives and
ensuring regularity of `β` and `Afn`. -/
def IsSlowPathOn (ν : ℝ) (ρ : ℕ) (Cv CA : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop :=
  s₀ < s₁ ∧
  ContinuousOn β (Icc s₀ s₁) ∧
  (∀ t ∈ Icc s₀ s₁, 1 < β t ∧ 0 < refA ν (β t) ∧ 0 < Afn (refA ν (β t))) ∧
  (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
    |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
      Cv * (refA ν (β t)) ^ 2 * (refP ν (β t)) ^ (-pExp ρ)) ∧
  ContDiffOn ℝ 1 Afn (Ici 1) ∧
  (∀ a ≥ 1, 0 < Afn a ∧ |derivWithin Afn (Ici 1) a / Afn a| ≤ CA)

/-- Chart-only context on `[s₀, s₁]` (used by reference-profile path results such as
`hotflatv5:reference` that do not involve the physical solution `(F, T)`). -/
structure ChartPathCtx (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  s₀_lt_s₁ : s₀ < s₁
  β_gt_one : ∀ s ∈ Icc s₀ s₁, 1 < y.β s
  K_pos : ∀ s ∈ Icc s₀ s₁, 0 < y.K s
  denom_pos : ∀ s ∈ Icc s₀ s₁, calWdot (y.β s) < pExp ρ * (y.state s).B ρ
  deriv_β : ∀ s ∈ Icc s₀ s₁, HasDerivWithinAt y.β ((y.state s).phiBeta ν ρ) (Icc s₀ s₁) s
  deriv_K : ∀ s ∈ Icc s₀ s₁, HasDerivWithinAt y.K ((y.state s).phiK ν) (Icc s₀ s₁) s
  contDiff_h : ContDiffOn ℝ 1 y.h (Icc s₀ s₁)

/-- Every `ChartCtx` immediately yields a `ChartPathCtx`. -/
lemma ChartCtx.toChartPathCtx {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    ChartPathCtx ν ρ y s₀ s₁ :=
  ⟨h.s₀_lt_s₁, h.β_gt_one, h.K_pos, h.denom_pos, h.deriv_β, h.deriv_K, h.contDiff_h⟩

/-! ### 1. Theorem `coldtrajv5:depth` (paper line 21051) -/

/-- **Repaired Theorem `coldtrajv5:depth` (paper line 21051).**
Repairs `coldtrajv5_depth_statement` by:
- replacing bare `IsClassicalSolution` with `ChartCtx` (adding chart ODEs, evenness, nonnegativity,
  so the exact raw equations `coldtrajv5:raw` hold on `[s₀, s₁]`),
- replacing `ChartGaugeH1` with `ChartGaugeH1'` (interval-aware `cVelWithin`),
- allowing any fixed cold cut `K_c ≥ K_{c,0}` (matching paper L21054 and `ColdDepthFamily.lean`),
- adding the uniform smallness conclusion `|y_h + v| ≤ δ B` for every prescribed `δ > 0`
  (paper L21080), with `N_dep` fixed before `δ` and `β_*`. -/
def coldtrajv5_depth_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nbd Nin : PosPoly) (Cf J : ℝ), 0 < Cf → 0 < J →
    ∃ Kc₀ : ℝ, 0 < Kc₀ ∧ ∀ Kc ≥ Kc₀,
      ∃ Ndep : PosPoly, ∀ δ > 0, ∃ βstar : ℝ, 1 < βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          βstar ≤ y.β s₀ →
          ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
          (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
            0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
          (∀ s ∈ Icc s₀ s₁,
            let a := (y.state s).a ν
            let P := (y.state s).P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            |(y.state s).rawZv ν ρ T (cutPoint (-Kc) P)| ≤ Nbd.eval a * Δ) →
          (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
            let a₀ := (y.state s₀).a ν
            let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
            |(y.state s₀).rawZv ν ρ T x| ≤ Nin.eval a₀ * Δ₀ * (1 + refDepth ν (y.β s₀) x)) →
          ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            |ys.rawZv ν ρ T x| ≤ Ndep.eval a * Δ * (1 + refDepth ν (y.β s) x) ∧
            |rawReactRem ν ρ F T ys x| ≤ P ^ (-J) ∧
            |ys.yh ν x + ys.rawZv ν ρ T x| ≤ δ * ys.B ρ ∧
            -(ys.B ρ) ≤ ys.yh ν x + ys.rawZv ν ρ T x

/-! ### 2. Lemma `coldtrajv5:scalarcut` (paper line 21225) -/

/-- **Repaired Lemma `coldtrajv5:scalarcut` (paper line 21225, instantaneous — no dynamics needed).**
Strengthens `coldtrajv5_scalarcut_statement` by including the remaining displayed assertions of
paper lines 21238–21243 & 21274–21279: `d ≥ 0`, `|A_0| = |w_f - 𝒲_h| ≤ N_0(a)`, and the
pointwise depth-observation upgrade (`depthobsv4:point`) for the reference argument `z = y_h`
on `𝒱 = [0, C_cut Ξ]`. -/
def coldtrajv5_scalarcut_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Nh : PosPoly) (Rphys Ccut : ℝ), 0 < Rphys → 0 < Ccut →
    ∃ (N0 : PosPoly) (βstar : ℝ), 1 < βstar ∧
      (∀ (y : ChartState),
        βstar ≤ y.β → Kminus ≤ y.K → y.K ≤ Kplus →
        |y.h| ≤ Nh.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β →
        (∀ x ∈ Icc 0 (Ccut * y.Xi ρ Rphys), -(y.B ρ) ≤ y.yh ν x) ∧
        (∀ x ≥ 0, 0 ≤ refDepth ν y.β x) ∧
        |sSup (profW ν y.β '' Ici 0) - y.Wh| ≤ N0.eval (y.a ν)) ∧
      (∀ (j : ℕ) (c₀ H' : ℝ), 0 ≤ c₀ → 0 < H' →
        ∃ (NH : PosPoly) (βH : ℝ), βstar ≤ βH ∧
          ∀ (y : ChartState),
            βH ≤ y.β → Kminus ≤ y.K → y.K ≤ Kplus →
            |y.h| ≤ Nh.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β →
            let a := y.a ν
            let P := y.P ν
            let B := y.B ρ
            let Δ := deltaScale M₀ ρ a y.β
            let E := profEvalE ν y.β
            let d := refDepth ν y.β
            ∀ x ∈ Icc 0 (Ccut * y.Xi ρ Rphys),
              √(E x) * Real.exp (lawQB ρ B (y.yh ν x)) * (1 + d x) ^ j *
                Real.exp (c₀ * Δ * d x) ≤ NH.eval a * √(E x) + P ^ (-H'))

/-- The repaired `coldtrajv5_scalarcut_statement'` directly implies the round-10 statement. -/
theorem coldtrajv5_scalarcut_statement'_imp (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    coldtrajv5_scalarcut_statement' ν ρ Kminus Kplus →
      coldtrajv5_scalarcut_statement ν ρ Kminus Kplus := by
  intro h hν1 hν2 hρ hpL hKm hKmp M₀ Nh Rphys Ccut hR hC
  obtain ⟨_, βstar, hβ, hmain, _⟩ := h hν1 hν2 hρ hpL hKm hKmp M₀ Nh Rphys Ccut hR hC
  exact ⟨βstar, hβ, fun y hy1 hy2 hy3 hy4 => (hmain y hy1 hy2 hy3 hy4).1⟩

/-! ### 3. Theorem `coldgradv5:theorem` (paper line 21294) -/

/-- **Repaired Theorem `coldgradv5:theorem` (paper line 21294, self-contained parabolic PDE).**
Repairs `coldgradv5_theorem_statement` (aligned with `TRACK_G_gradient_transport.md`):
- requires `s₀ < s₁` and `ContDiffOn ℝ 1 _ (Icc s₀ s₁)` for `a, ζ, H` and the respective `F_r`
  with interval-aware `derivWithin _ (Icc s₀ s₁)` (no junk endpoint derivatives),
- requires smoothness `ContDiffOn ℝ ⊤ (Function.uncurry z) U` on an open neighborhood `U` of
  the closed moving region `{(s, x) : s ∈ [s₀, s₁], x ∈ [0, ζ(s)]}` (paper: "a smooth scalar field"),
- separates the `r = 1` (`F1`) and `r = ∞` (`Finf`) forcing hypotheses into independent conjuncts
  (paper L21330: "The two conclusions use their respective forcing hypotheses"). -/
def coldgradv5_theorem_statement' : Prop :=
  ∀ (d k γ M : ℝ), 0 < d → d ≤ k → 0 < γ → 0 ≤ M →
    ∃ (a₀ c : ℝ) (N : PosPoly), 1 ≤ a₀ ∧ 0 < c ∧
      ∀ (s₀ s₁ : ℝ) (a ζ A ε H : ℝ → ℝ) (z G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)),
        s₀ < s₁ →
        IsOpen U →
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U →
        ContDiffOn ℝ ⊤ (Function.uncurry z) U →
        ContDiffOn ℝ 1 a (Icc s₀ s₁) →
        ContDiffOn ℝ 1 ζ (Icc s₀ s₁) →
        ContDiffOn ℝ 1 H (Icc s₀ s₁) →
        ContinuousOn A (Icc s₀ s₁) →
        ContinuousOn ε (Icc s₀ s₁) →
        (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 1 / 2 ≤ ζ s ∧ ζ s ≤ 2 ∧ 0 < H s ∧
          |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
            |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
          deriv (fun t => z t x) s =
            d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x) →
        (∀ s ∈ Icc s₀ s₁, deriv (z s) 0 = 0 ∧ |deriv (z s) (ζ s)| ≤ H s) →
        -- Independent `r = 1` conclusion (`coldL1Norm`)
        (∀ F1 : ℝ → ℝ,
          ContDiffOn ℝ 1 F1 (Icc s₀ s₁) →
          (∀ s ∈ Icc s₀ s₁, 0 < F1 s ∧
            |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin F1 (Icc s₀ s₁) s / F1 s| ≤
              (a s) ^ M * Real.exp (-(γ * a s)) ∧
            coldL1Norm (a s) k (ζ s) (G s) ≤ F1 s) →
          ∀ s ∈ Icc s₀ s₁,
            coldL1Norm (a s) k (ζ s) (deriv (z s)) ≤
              N.eval (a s) * (F1 s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
              N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                coldL1Norm (a s₀) k (ζ s₀) (deriv (z s₀))) ∧
        -- Independent `r = ∞` conclusion (`coldSupNorm`)
        (∀ Finf : ℝ → ℝ,
          ContDiffOn ℝ 1 Finf (Icc s₀ s₁) →
          (∀ s ∈ Icc s₀ s₁, 0 < Finf s ∧
            |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
              (a s) ^ M * Real.exp (-(γ * a s)) ∧
            (∀ x ∈ Icc 0 (ζ s), Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ Finf s)) →
          ∀ s ∈ Icc s₀ s₁,
            coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤
              N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
              N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)))

/-! ### 4. Lemma `coldgradv5:strip` (paper line 21474) -/

/-- **Repaired Lemma `coldgradv5:strip` (paper line 21474).**
Repairs `coldgradv5_strip_statement` by adding `ChartCtx` (exact raw equations + evenness +
nonnegativity), `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀` (so initial spatial derivatives at `τ(s₀) = 0`
are genuine, not Mathlib junk values), and `ChartGaugeH1'`. -/
def coldgradv5_strip_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nval Ninit : PosPoly) (Kin Kout : ℝ), 0 < Kin → Kin < Kout →
    ∃ (Ngrad : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kout,
          |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
            Nval.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ stripSet ((y.state s₀).P ν) Kout,
          |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ninit.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kin,
          |deriv ((y.state s).rawZu ν ρ F) x| + |deriv ((y.state s).rawZv ν ρ T) x| ≤
            Ngrad.eval ((y.state s).a ν) * (y.state s).P ν *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s)

/-! ### 5. Corollary `coldgradv5:physical` (paper line 21536) -/

/-- **Repaired Corollary `coldgradv5:physical` (paper line 21536).**
Repairs `coldgradv5_physical_statement` by adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`,
`ChartGaugeH1'`, and quantifying `∃ Kc₀ > 0, ∀ Kc ≥ Kc₀, ...` so a common large cold cut can be
shared across Part V–VII consumers. -/
def coldgradv5_physical_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nbd Nin Ntr Ngi : PosPoly) (Cf : ℝ), 0 < Cf →
    ∃ Kc₀ : ℝ, 0 < Kc₀ ∧ ∀ Kc ≥ Kc₀,
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
          (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
            0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
          (∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let ζ := cutPoint (-Kc) P
            |ys.rawZv ν ρ T ζ| ≤ Nbd.eval a * Δ ∧
            |deriv (ys.rawZu ν ρ F) ζ| + |deriv (ys.rawZv ν ρ T) ζ| ≤ Ntr.eval a * P * Δ) →
          (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
            let ys₀ := y.state s₀
            let a₀ := ys₀.a ν
            let P₀ := ys₀.P ν
            let μ₀ := ys₀.mu ν
            let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
            |ys₀.rawZv ν ρ T x| ≤ Nin.eval a₀ * Δ₀ * (1 + refDepth ν (y.β s₀) x) ∧
            gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
            gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) →
          ∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let μ := ys.mu ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let ζ := cutPoint (-Kc) P
            let Du := dilOp (ys.rawZu ν ρ F)
            let Dv := dilOp (ys.rawZv ν ρ T)
            -- `(coldgradv5:physicalpoint)`
            (∀ x ∈ Icc 0 ζ,
              |Du x| ≤ N.eval a * μ * P * Δ / gwNu a ν x ∧
              |Dv x| ≤ N.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
            -- `(coldgradv5:physicalmass)`
            √(∫ x in Icc 0 ζ, (Du x ^ 2 + Dv x ^ 2) * gw a x) ≤ N.eval a * √P * Δ ∧
            (∫ x in Icc 0 ζ, gwNu a ν x * |Du x|) ≤ N.eval a * μ * P * Δ ∧
            √(∫ x in Icc 0 ζ, Du x ^ 2 * gwNu a ν x) ≤ N.eval a * √μ * P * Δ

/-! ### 6. Theorem `reactbridgev5:near` (paper line 21741) -/

/-- **Repaired Theorem `reactbridgev5:near` (paper line 21741, instantaneous — no dynamics needed).**
Repairs `reactbridgev5_near_statement` by making the paper's finiteness hypothesis on
`𝔷_{H, K, t}(W)` explicit (`BddAbove` of `|W_v|` on `stripSet` + `IntegrableOn` of
`(√E_t W_u)² m_t` and `W_u², W_v²` against `m_t^{1/2}`), preventing junk `sSup = 0` or `∫ = 0`
values, and asserting `IntegrableOn` of `H_{t,s}(W)² m_s` in the conclusion. -/
def reactbridgev5_near_statement' (ν : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 →
  ∀ H : ℝ, 0 < H →
    ∃ (KH : ℝ) (NH : PosPoly) (βstar : ℝ), 0 < KH ∧ 1 < βstar ∧
      ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
        ∀ (Wu Wv : ℝ → ℝ),
          let as := refA ν βs
          let at' := refA ν βt
          let Ps := refP ν βs
          let Pt := refP ν βt
          let Es := profEvalE ν βs
          let Et := profEvalE ν βt
          let fs := profF ν βs
          let ft := profF ν βt
          BddAbove ((fun x => |Wv x|) '' stripSet Pt KH) →
          IntegrableOn (fun x => (√(Et x) * Wu x) ^ 2 * gw at' x) (Ioi 0) →
          IntegrableOn (fun x => Wu x ^ 2 * gwHalf at' x) (Ioi 0) →
          IntegrableOn (fun x => Wv x ^ 2 * gwHalf at' x) (Ioi 0) →
          let δ := |Real.log βt - Real.log βs|
          let Hts := fun x => (√(Es x))⁻¹ * ((Et x - Es x) * Wu x + (Et x * ft x - Es x * fs x) * Wv x)
          IntegrableOn (fun x => Hts x ^ 2 * gw as x) (Ioi 0) ∧
          xNorm as Hts ≤
            NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv

/-! ### 7. Corollary `reactbridgev5:convolution` (paper line 21904) -/

/-- **Repaired Corollary `reactbridgev5:convolution` (paper line 21904).**
Repairs `reactbridgev5_convolution_statement` by:
- replacing `IsSlowPath` with `IsSlowPathOn` on `[s₀, s₁]` (`s₀ < s₁`, interval-aware derivatives),
- adding joint measurability of `Wu, Wv` (paper L21908: "Let `W(t, x)` be jointly measurable"),
- asserting `IntegrableOn` of the weighted kernel output norm so the Bochner integrals are genuine. -/
def reactbridgev5_convolution_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (Cv CA B0 : ℝ) (m : ℕ) (N : PosPoly), 0 < Cv → 0 ≤ CA → 0 ≤ B0 →
    ∃ (K : ℝ) (σ : ℝ) (βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J : ℝ), 0 < J → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          IsSlowPathOn ν ρ Cv CA β Afn s₀ s₁ →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
          (∀ t ∈ Icc s₀ s₁,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            sSup ((fun x => |Wv t x|) '' stripSet Pt K) +
              xNorm at' (fun x => √(Et x) * Wu t x) ≤ N.eval at' * Afn at' ∧
            ∀ x ≥ 0, |Wu t x| + |Wv t x| ≤
              N.eval at' * Afn at' * Pt ^ B0 * (1 + x) ^ m) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
            let as := refA ν (β s)
            let Ps := refP ν (β s)
            let Es := profEvalE ν (β s)
            let fs := profF ν (β s)
            let Ss := PF.five (β s) hβs
            let outOf := fun t =>
              let Et := profEvalE ν (β t)
              let ft := profF ν (β t)
              let r := fun x => (Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x
              let src : H2Space as :=
                (R10.toLpOU as (fun x => (-(r x) : ℂ)),
                 R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
              Ss.splitKernel (s - t) (src, 0)
            let integrand := fun t =>
              |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
            IntegrableOn integrand (Icc s₀ s₁) ∧
            (∫ t in Icc s₀ s₁, integrand t) ≤
              Nq.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) ∧
            (∫ t in Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}, integrand t) ≤
              NqJ.eval as * Afn as / (Ps ^ J * as ^ q)

/-! ### 8. Lemma `hotflatv5:reference` (paper line 22828) -/

/-- **Repaired Lemma `hotflatv5:reference` (paper line 22828).**
Repairs `hotflatv5_reference_statement` by replacing the disconnected interior-only chart hypotheses
with `ChartPathCtx ν ρ y s₀ s₁` (so `β` is `C¹` on `[s₀, s₁]` and nondecreasing under `e ≥ 0`,
propagating `βε ≤ y.β s₀` to all `s ∈ [s₀, s₁]`) and `ChartGaugeH1'`. -/
def hotflatv5_reference_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nδ : PosPoly) (R Kh : ℝ), 0 < R → 0 < Kh →
    ∃ (Cconst : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Cconst ∧ 1 < βstar ∧
      ∀ (ε : ℝ), 0 < ε → ∃ βε ≥ βstar,
        ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartPathCtx ν ρ y s₀ s₁ →
          βε ≤ y.β s₀ →
          ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
          ∀ s ∈ Ioo s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let B := ys.B ρ
            let e := ys.speedE ν ρ
            let lam := ys.lam ρ
            let δ := fun t => Nδ.eval ((y.state t).a ν) * (y.β t) ^ (1 - pExp ρ)
            let bh := fun t => cutPoint Kh ((y.state t).P ν)
            -- `(hotflatv5:depth)` and `(hotflatv5:spatial)` on `[4R/λ, 6R/λ]`
            (∀ x ∈ Icc (4 * R / lam) (6 * R / lam),
              |ys.yh ν x - (-B + 2 * Real.log P - 2 * Real.log (lam * x))| ≤ Cconst ∧
              |profW' ν (y.β s) x| + x * |deriv (profW' ν (y.β s)) x| ≤ Cconst / x ∧
              |x * profW' ν (y.β s) x + 2| ≤ ε ∧
              |refSdotV ν (y.β s) x| ≤ Cconst) ∧
            -- Clock ratios and `(hotflatv5:slow)`
            |y.aEffWithin ν s₀ s₁ s / a - 1| ≤ ε ∧
            |deriv (fun t => (y.state t).Wh) s| ≤ ε * a ∧
            |deriv (fun t => (y.state t).B ρ) s / a - 2| ≤ ε ∧
            δ s ≤ ε ∧
            |deriv δ s| ≤ Cconst * e * δ s ∧
            |deriv bh s / bh s| ≤ N.eval a * e

/-! ### 9. Corollary `hottempv5:reserve` (paper line 23332) -/

/-- **Repaired Corollary `hottempv5:reserve` (paper line 23332).**
Repairs `hottempv5_reserve_statement` by:
- adding `ChartCtx` and `ChartGaugeH1'` (providing the physical classical solution, evenness,
  nonnegativity, and monotonicity `βstar ≤ y.β s` across `[s₀, s₁]`),
- requiring `Measurable χs` and asserting `IntegrableOn` for the wider Gaussian norm,
- including the paper's third assertion (paper L23349–23350): for every fixed `H > 2 p`,
  `P^{-H} ‖χ_s U‖_{\widetilde X²} ≤ N(a) Δ` once `β` is large enough. -/
def hottempv5_reserve_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nδ Ndep Nstr : PosPoly) (R Kc Kh Ccut Fstar : ℝ),
    0 < R → 0 < Kc → 0 < Kh → 0 < Ccut → 0 < Fstar →
    ∃ (Ccap : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Ccap ∧ 1 < βstar ∧
      ∀ (H : ℝ), 2 * pExp ρ < H → ∃ βH ≥ βstar,
        ∀ (ell : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          IsHotFlattening R ell →
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          βH ≤ y.β s₀ →
          ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
          (∀ s ∈ Icc s₀ s₁, ∀ X : ℝ, F (y.τ s) X ≤ Fstar) →
          (∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let δ := Nδ.eval a * Δ
            let ζ := cutPoint (-Kc) P
            let bh := cutPoint Kh P
            let Vplus := fun z => δ * (2 - √(bh / z))
            (∀ x ∈ Icc 0 ζ, |ys.rawZv ν ρ T x| ≤ Ndep.eval a * Δ * (1 + refDepth ν (y.β s) x)) ∧
            (∀ x ∈ Icc ζ bh, |ys.rawZv ν ρ T x| ≤ Nstr.eval a * Δ) ∧
            (∀ X ≥ ys.lam ρ * bh,
              let z := ell X / ys.lam ρ
              T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + Vplus z) / ys.q)) →
          ∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            -- `(hottempv5:physicalcap)`
            (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * ys.Theta ρ) ∧
            -- `(hottempv5:rawreserve)` and reserve term in `(reactbridgev5:Z)`
            ∀ χs : ℝ → ℝ, Measurable χs → (∀ x, 0 ≤ χs x ∧ χs x ≤ 1) →
              (∀ x, Ccut * ys.Xi ρ R < x → χs x = 0) →
              let Uu := fun x => χs x * ys.rawZu ν ρ F x
              let Uv := fun x => χs x * ys.rawZv ν ρ T x
              (∀ x ≥ 0, |Uu x| + |Uv x| ≤ N.eval a * P ^ pExp ρ * (1 + x)) ∧
              IntegrableOn (fun x => Uu x ^ 2 * gwHalf a x) (Ioi 0) ∧
              IntegrableOn (fun x => Uv x ^ 2 * gwHalf a x) (Ioi 0) ∧
              √(xTildeNorm a Uu ^ 2 + xTildeNorm a Uv ^ 2) ≤ N.eval a * P ^ pExp ρ ∧
              P ^ (-H) * √(xTildeNorm a Uu ^ 2 + xTildeNorm a Uv ^ 2) ≤ N.eval a * Δ

/-! ### 10. Proposition `hottempv5:initialdata` (paper line 23386) -/

/-- **Repaired Proposition `hottempv5:initialdata` (paper line 23386, instantaneous — no dynamics
needed).**
Strengthens `hottempv5_initialdata_statement` by adding the explicit initial fuel domination
`0 ≤ ℱ₀(x) ≤ f₀(x)` (paper L23435, feeding into `hotfuelv5:initial`). -/
def hottempv5_initialdata_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  0 < R → IsPhysCutoff R χ →
  ∀ (M₀ Nh Nδ : PosPoly) (Kh Cminus : ℝ), 0 < Kh → 1 ≤ Cminus →
    ∃ (Cbd : ℝ) (βstar : ℝ), 0 < Cbd ∧ 1 < βstar ∧
      ∀ (ell : ℝ → ℝ), IsHotFlattening R ell →
        ∀ (β₀ K₀ h₀ : ℝ), βstar ≤ β₀ → Kminus ≤ K₀ → K₀ ≤ Kplus →
          |h₀| ≤ Nh.eval (refA ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀ →
          let F₀ := baseF0 ν ρ χ β₀ K₀ h₀
          let T₀ := baseT0Fn ν ρ χ β₀ K₀ h₀
          let y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
          let a₀ := y₀.a ν
          let P₀ := y₀.P ν
          let Δ₀ := deltaScale M₀ ρ a₀ β₀
          let δ₀ := Nδ.eval a₀ * Δ₀
          let bh₀ := cutPoint Kh P₀
          let Fconst := fun (_ : ℝ) X => F₀ X
          let Tconst := fun (_ : ℝ) X => T₀ X
          IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
          (∀ X : ℝ, F₀ X ≤ Cbd ∧ T₀ X ≤ Cbd * y₀.Theta ρ) ∧
          -- Exterior initial fuel domination `0 ≤ ℱ₀(x) ≤ f₀(x)` (paper L23435)
          (∀ x ≥ 0, 0 ≤ y₀.fullFuel ν ρ Fconst x ∧ y₀.fullFuel ν ρ Fconst x ≤ profF ν β₀ x) ∧
          -- Far initial condition `(hotflatv5:initial)` and hot barrier inequalities
          (∀ X ≥ 4 * R, T₀ X ≤ (1 / 2) * (1 - 1 / (ρ : ℝ)) * y₀.Theta ρ) ∧
          (∀ X ≥ y₀.lam ρ * bh₀,
            let z := ell X / y₀.lam ρ
            T₀ X ≤ y₀.Theta ρ + (y₀.yh ν z + δ₀ * (2 - √(bh₀ / z))) / y₀.q) ∧
          (∀ x ∈ Icc bh₀ (4 * y₀.Xi ρ R),
            -(Cminus * δ₀ * √(x / bh₀)) ≤ y₀.rawZv ν ρ Tconst x) ∧
          -- Cold & reaction-strip raw perturbations and derivatives vanish on `0 ≤ x < R / λ₀`
          (∀ x ∈ Ico 0 (y₀.Xi ρ R),
            y₀.rawZu ν ρ Fconst x = 0 ∧ y₀.rawZv ν ρ Tconst x = 0 ∧
            deriv (y₀.rawZu ν ρ Fconst) x = 0 ∧ deriv (y₀.rawZv ν ρ Tconst) x = 0)

/-- The repaired `hottempv5_initialdata_statement'` directly implies the round-10 statement. -/
theorem hottempv5_initialdata_statement'_imp (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) :
    hottempv5_initialdata_statement' ν ρ Kminus Kplus R χ →
      hottempv5_initialdata_statement ν ρ Kminus Kplus R χ := by
  intro h hν1 hν2 hρ hpL hKm hKmp hR hχ M₀ Nh Nδ Kh Cminus hKh hCm
  obtain ⟨Cbd, βstar, hCbd, hβ, hall⟩ :=
    h hν1 hν2 hρ hpL hKm hKmp hR hχ M₀ Nh Nδ Kh Cminus hKh hCm
  refine ⟨Cbd, βstar, hCbd, hβ, fun ell hell β₀ K₀ h₀ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, a2, a3, _, a5, a6, a7, a8⟩ := hall ell hell β₀ K₀ h₀ h1 h2 h3 h4
  exact ⟨a1, a2, a3, a5, a6, a7, a8⟩

/-! ### 11. Corollary `hotfuelgradv5:prepared` (paper line 24089) -/

/-- **Repaired Corollary `hotfuelgradv5:prepared` (paper line 24089).**
Repairs `hotfuelgradv5_prepared_statement` by:
- adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, and `ChartGaugeH1'`,
- covering arbitrary fixed `σ_ρ ∈ (0, 1)` for Setting 2 (paper L24110),
- placing the Setting 2 far temperature hypothesis `∀ t ∈ Icc s₀ s₁, ∀ X ≥ 4 R, T(τ(t), X) ≤ σ_ρ Θ(t)`
  on the ENTIRE interval `[s₀, s₁]` rather than at a single time `s`. -/
def hotfuelgradv5_prepared_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  0 < R → IsPhysCutoff R χ →
  ∀ (H Jsp : ℝ) (M₀ Ng Nδ Ninit : PosPoly) (Cstar CF σρ : ℝ),
    0 < H → 4 ≤ Jsp → 0 < Cstar → 0 < CF → 0 < σρ → σρ < 1 →
    ∃ (Jf Kcut : ℝ) (N : PosPoly) (βstar : ℝ),
      H ≤ Jf ∧ 0 < Kcut ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        -- Hot fuel barrier + temperature potential hypotheses on `[b_h, 4 Ξ]`
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let bh := cutPoint Kcut P
          (∀ x ∈ Icc bh (4 * ys.Xi ρ R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x))
            0 ≤ ys.fullFuel ν ρ F x ∧
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-Jf) * E0⁻¹ * √(bh / x) ∧
            ys.rawZv ν ρ T x ≤ 2 * δ) ∧
          (∀ X : ℝ, (y.state s).q * ν * F (y.τ s) X ≤ CF * y.β s)) →
        -- Initial hot fuel gradient bound
        (∀ x ≥ cutPoint Kcut ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Ninit.eval ((y.state s₀).a ν) * y.β s₀ *
              ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
        -- Setting 1: cutoff fuel `V_u = χ(λ x) u` on `[s₀, s₁]`
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let xK := cutPoint Kcut P
          let guCut := fun x => dilOp (ys.cutVu ν ρ χ F) x / (P * Δ)
          (∀ x ≥ xK, P ^ H * (1 + x) ^ (-Jsp) * |guCut x| ≤ N.eval a) ∧
          (∀ x ∈ Icc xK 3, |guCut x| ≤ N.eval a) ∧
          √(∫ x in Ioi xK, guCut x ^ 2 * gw a x) ≤ N.eval a / √P) ∧
        -- Setting 2: uncut raw fuel `u` under global far temperature cap on `[s₀, s₁]`
        ((∀ t ∈ Icc s₀ s₁, ∀ X ≥ 4 * R, T (y.τ t) X ≤ σρ * (y.state t).Theta ρ) →
          ∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let xK := cutPoint Kcut P
            let guRaw := fun x => dilOp (ys.rawZu ν ρ F) x / (P * Δ)
            (∀ x ≥ xK, P ^ H * (1 + x) ^ (-Jsp) * |guRaw x| ≤ N.eval a) ∧
            (∀ x ∈ Icc xK 3, |guRaw x| ≤ N.eval a) ∧
            √(∫ x in Ioi xK, guRaw x ^ 2 * gw a x) ≤ N.eval a / √P)

/-! ### 12. Theorem `rawprepv5:theorem` (paper line 24221) -/

/-- **Repaired Theorem `rawprepv5:theorem` (paper line 24221).**
Repairs `rawprepv5_theorem_statement` by:
- adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, and `ChartGaugeH1'`,
- adding the three missing paper hypotheses of lines 24224–24231:
  (i) hot value/fuel bounds extending through physical radius `4 R` (`Icc bh (4 * Ξ)`),
  (ii) wider reaction-strip value bound `|(u, v)| ≤ N_n(a) Δ` on `stripSet P C.M`,
  (iii) initial hot fuel gradient bound `|∂_x ℱ(s₀, x)| ≤ N_gi(a₀) β₀ (P₀ + a₀ x)` and global
  physical fuel cap `ℱ ≤ C_F β`. -/
def rawprepv5_theorem_statement' (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi : PosPoly) (Cstar CF S0 Ccap : ℝ),
    0 < Cstar → 0 < CF → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          -- Wider strip value bound on `stripSet P C.M` and hot value bounds through `4 R`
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
          -- Initial cold, strip, and hot gradient bounds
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
            let μ := ys.mu ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let DVu := dilOp (ys.cutVu ν ρ χ F)
            let DVv := dilOp (ys.cutVv ν ρ χ T)
            let gu := fun x => DVu x / (P * Δ)
            let gv := fun x => DVv x / (P * Δ)
            prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N.eval a ∧
            x2Norm a DVu DVv ≤ N.eval a * √P * Δ ∧
            (∀ x ∈ Icc 0 3, |DVu x| + |DVv x| ≤ N.eval a * P * Δ) ∧
            xNuMass a ν DVu ≤ N.eval a * μ * P * Δ ∧
            xNuNorm a ν DVu ≤ N.eval a * √μ * P * Δ ∧
            (∀ x ≥ 0, |gu x| + |gv x| ≤ N.eval a * (1 + x) ^ 4) ∧
            x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
              Nq.eval a / √P)

end ThermoBlowup.Dyn
