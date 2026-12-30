/-
Copyright (c) 2026. All rights reserved.

# Track D (D2, Parts V–VI): Regional comparisons, preparation, cutoff residual, and frozen trajectory convolutions

This file formalizes the exact Lean statements (`def <label>_statement : Prop`) of all **22**
unfinished numbered results in Parts V–VI of the paper (`paper.txt` lines 21051–25238):

1.  `coldtrajv5:depth`             (`coldtrajv5_depth_statement`)
2.  `coldtrajv5:scalarcut`         (`coldtrajv5_scalarcut_statement`)
3.  `coldgradv5:theorem`           (`coldgradv5_theorem_statement`)
4.  `coldgradv5:strip`             (`coldgradv5_strip_statement`)
5.  `coldgradv5:physical`          (`coldgradv5_physical_statement`)
6.  `reactbridgev5:near`           (`reactbridgev5_near_statement`)
7.  `reactbridgev5:convolution`    (`reactbridgev5_convolution_statement`)
8.  `hotflatv5:reference`          (`hotflatv5_reference_statement`)
9.  `hottempv5:reserve`            (`hottempv5_reserve_statement`)
10. `hottempv5:initialdata`        (`hottempv5_initialdata_statement`)
11. `hotfuelgradv5:prepared`       (`hotfuelgradv5_prepared_statement`) -- stated only, not proved
12. `rawprepv5:theorem`            (`rawprepv5_theorem_statement`)
13. `filteredprepv6:pinned`        (`filteredprepv6_pinned_statement`)
14. `filteredprepv6:columns`       (`filteredprepv6_columns_statement`)
15. `filteredprepv6:rawreserve`    (`filteredprepv6_rawreserve_statement`)
16. `filteredprepv6:theorem`       (`filteredprepv6_theorem_statement`)
17. `filteredprepv6:nearby`        (`filteredprepv6_nearby_statement`)
18. `filteredprepv6:compatibility` (`filteredprepv6_compatibility_statement`)
19. `cutresv6:identity`            (`cutresv6_identity_statement`)
20. `cutresv6:small`               (`cutresv6_small_statement`)
21. `trajsourcev6:theorem`         (`trajsourcev6_theorem_statement`)
22. `trajsourcev6:difference`      (`trajsourcev6_difference_statement`)
-/
import ThermoBlowup.DynStmt5

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Helper norms & expressions for Parts V–VI -/

/-- The reaction-bridge input quantity
`𝔷_{H, K, b}(W) = sup_{I_{K,b}} |W_v| + ‖√E_b W_u‖_{X_b} + P_b^{-H} ‖W‖_{\widetilde X_b²}`
(`reactbridgev5:Z`, paper line 21676). -/
noncomputable def reactBridgeZ (ν β H K : ℝ) (Wu Wv : ℝ → ℝ) : ℝ :=
  let a := refA ν β
  let P := refP ν β
  let E := profEvalE ν β
  sSup ((fun x => |Wv x|) '' stripSet P K) +
    xNorm a (fun x => √(E x) * Wu x) +
    P ^ (-H) * √(xTildeNorm a Wu ^ 2 + xTildeNorm a Wv ^ 2)

/-- The raw reaction remainder `ℜ = E [ (f + u) exp(v + Q_B(y_h + v)) - f ]` of the raw
equations (`coldtrajv5:u`, `coldtrajv5:v`, paper lines 21007–21011). -/
noncomputable def rawReactRem (ν : ℝ) (ρ : ℕ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  let f := profF ν y.β x
  let u := y.rawZu ν ρ F x
  let v := y.rawZv ν ρ T x
  let yh := y.yh ν x
  profEvalE ν y.β x * ((f + u) * Real.exp (v + lawQB ρ (y.B ρ) (yh + v)) - f)

/-- Weighted `L¹` norm `‖g‖_{1, s} = ∫_0^{ζ} e^{-a x² / (2k)} |g(x)| dx` on `[0, ζ]`
(`coldgradv5:theorem`, paper line 21311). -/
noncomputable def coldL1Norm (a k ζ : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Icc 0 ζ, Real.exp (-(a * x ^ 2 / (2 * k))) * |g x|

/-- Weighted `L^∞` norm `‖g‖_{∞, s} = sup_{[0, ζ]} e^{-a x² / (2k)} |g(x)|` on `[0, ζ]`
(`coldgradv5:theorem`, paper line 21312). -/
noncomputable def coldSupNorm (a k ζ : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x => Real.exp (-(a * x ^ 2 / (2 * k))) * |g x|) '' Icc 0 ζ)

/-- Smooth spatial flattening `ℓ(X)` of Theorem `hotflatv5:theorem` (paper line 22910):
`ℓ(X) = X` on `[0, 4R]`, `ℓ(X) = 6R` for `X ≥ 8R`, `0 ≤ ℓ' ≤ 1`, `|ℓ''| ≤ C / R`. -/
def IsHotFlattening (R : ℝ) (ell : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ell ∧
  (∀ X ∈ Icc 0 (4 * R), ell X = X) ∧
  (∀ X ≥ 8 * R, ell X = 6 * R) ∧
  (∀ X ≥ 0, 0 ≤ deriv ell X ∧ deriv ell X ≤ 1) ∧
  ∃ C : ℝ, ∀ X ≥ 0, |deriv (deriv ell) X| ≤ C / R

/-- Admissible slow time-path hypothesis (`allpairv4:speed`, paper line 20633) with positive
amplitude `𝒜(a)` having bounded logarithmic `a`-derivative. -/
def IsSlowPath (ν : ℝ) (ρ : ℕ) (Cv CA : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, 1 < β t ∧ 0 < refA ν (β t) ∧ 0 < Afn (refA ν (β t))) ∧
  (∀ t ∈ I, |deriv (fun r => refA ν (β r)) t| ≤
    Cv * (refA ν (β t)) ^ 2 * (refP ν (β t)) ^ (-pExp ρ)) ∧
  (∀ a ≥ 1, 0 < Afn a ∧ |deriv Afn a / Afn a| ≤ CA)

/-! ### 1. Theorem `coldtrajv5:depth` (paper line 21051) -/

/-- **Theorem `coldtrajv5:depth` (Cold depth from phase, strip, and initial values,
paper line 21051).**
Under `(H1)` (`ChartGaugeH1`), the raw equations on `[0, ζ(s)]` (`ζ = cutPoint (-K_c) P_b`),
fuel cap `0 ≤ f + u ≤ C β`, boundary bound `|v(s, ζ(s))| ≤ N_bd(a) Δ`, and initial bound
`|v(s₀, x)| ≤ N_in(a₀) Δ₀ (1 + d(s₀, x))`:
for sufficiently large fixed cold cut `K_c` (depending on prescribed `J > 0`) and large `β(s₀)`
(independent of the time horizon `s₁`), there is a fixed polynomial `N_dep` such that on
`0 ≤ x ≤ ζ(s)`:
* `(coldtrajv5:depthbound)` `|v(s, x)| ≤ N_dep(a) Δ (1 + d(s, x))`,
* `(coldtrajv5:smallreaction)` `|ℜ(s, x)| ≤ P(s)^{-J}`,
* `y_h(s, x) + v(s, x) ≥ -B(s)`. -/
def coldtrajv5_depth_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nbd Nin : PosPoly) (Cf J : ℝ), 0 < Cf → 0 < J →
    ∃ (Kc : ℝ) (Ndep : PosPoly) (βstar : ℝ), 0 < Kc ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
        (∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s ∧ y.τ s < τmax) →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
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
          -(ys.B ρ) ≤ ys.yh ν x + ys.rawZv ν ρ T x

/-! ### 2. Lemma `coldtrajv5:scalarcut` (paper line 21225) -/

/-- **Lemma `coldtrajv5:scalarcut` (Reference scalar validity through a fixed physical cutoff,
paper line 21225).**
For `K ∈ [K_-, K_+]`, `|h| ≤ N(a) Δ`, fixed `R_phys > 0` and `C_cut > 0`, with
`Ξ = R_phys / λ` and `𝒱 = [0, C_cut Ξ]`, for all sufficiently large `β`:
`y_h(x) = w_0(x) - 𝒲(β) - 2h ≥ -B` on `𝒱` (`coldtrajv5:refvalid`). -/
def coldtrajv5_scalarcut_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Nh : PosPoly) (Rphys Ccut : ℝ), 0 < Rphys → 0 < Ccut →
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (y : ChartState),
        βstar ≤ y.β → Kminus ≤ y.K → y.K ≤ Kplus →
        |y.h| ≤ Nh.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β →
        ∀ x ∈ Icc 0 (Ccut * y.Xi ρ Rphys),
          -(y.B ρ) ≤ y.yh ν x

/-! ### 3. Theorem `coldgradv5:theorem` (paper line 21294) -/

/-- **Theorem `coldgradv5:theorem` (Gradient estimates from undifferentiated forcing on a moving
cold interval, paper line 21294).**
For fixed `0 < d ≤ k`, `γ > 0`, `M ≥ 0`, slow `C¹` parameters `a, ζ` (`1/2 ≤ ζ ≤ 2`,
`|A - a| + |ε| + |a_s| + |ζ_s| ≤ a^M e^{-γ a}`), and a smooth scalar field `z(s, x)` solving
`z_s = d z_{xx} - A(s) x z_x + ε(s) z + G` with `z_x(s, 0) = 0`, `|z_x(s, ζ(s))| ≤ H(s)`, and
slowly varying envelopes `H, F_r > 0` (`‖G(s)‖_{r, s} ≤ F_r(s)`, `r ∈ {1, ∞}`):
for sufficiently large `a₀`, there exist a polynomial `N` and `c > 0` such that `(coldgradv5:bound)`
holds for both `r = 1` (`coldL1Norm`) and `r = ∞` (`coldSupNorm`). -/
def coldgradv5_theorem_statement : Prop :=
  ∀ (d k γ M : ℝ), 0 < d → d ≤ k → 0 < γ → 0 ≤ M →
    ∃ (a₀ c : ℝ) (N : PosPoly), 1 ≤ a₀ ∧ 0 < c ∧
      ∀ (s₀ s₁ : ℝ) (a ζ A ε H F1 Finf : ℝ → ℝ) (z G : ℝ → ℝ → ℝ),
        s₀ ≤ s₁ →
        (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 1 / 2 ≤ ζ s ∧ ζ s ≤ 2 ∧
          0 < H s ∧ 0 < F1 s ∧ 0 < Finf s ∧
          |A s - a s| + |ε s| + |deriv a s| + |deriv ζ s| ≤ (a s) ^ M * Real.exp (-(γ * a s)) ∧
          |deriv H s / H s| + |deriv F1 s / F1 s| + |deriv Finf s / Finf s| ≤
            (a s) ^ M * Real.exp (-(γ * a s))) →
        ContinuousOn a (Icc s₀ s₁) → ContinuousOn ζ (Icc s₀ s₁) →
        ContinuousOn A (Icc s₀ s₁) → ContinuousOn ε (Icc s₀ s₁) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
          HasDerivAt (fun t => z t x)
            (d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x) s) →
        (∀ s ∈ Icc s₀ s₁, deriv (z s) 0 = 0 ∧ |deriv (z s) (ζ s)| ≤ H s) →
        -- `r = 1` (`coldL1Norm`)
        ((∀ s ∈ Icc s₀ s₁, coldL1Norm (a s) k (ζ s) (G s) ≤ F1 s) →
          ∀ s ∈ Icc s₀ s₁,
            coldL1Norm (a s) k (ζ s) (deriv (z s)) ≤
              N.eval (a s) * (F1 s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
              N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                coldL1Norm (a s₀) k (ζ s₀) (deriv (z s₀))) ∧
        -- `r = ∞` (`coldSupNorm`)
        ((∀ s ∈ Icc s₀ s₁, coldSupNorm (a s) k (ζ s) (G s) ≤ Finf s) →
          ∀ s ∈ Icc s₀ s₁,
            coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤
              N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
              N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)))

/-! ### 4. Lemma `coldgradv5:strip` (paper line 21474) -/

/-- **Lemma `coldgradv5:strip` (The derivative trace follows from wider strip values,
paper line 21474).**
For nested logarithmic strips `I_in(s) ⋐ I_out(s)` (`K_in < K_out`), if `|(u, v)| ≤ N(a) Δ` on
`I_out(s)` and `|∂_x (u, v)(s₀)| ≤ N(a₀) P₀ Δ₀` on `I_out(s₀)`, then
`sup_{I_in(s)} |∂_x (u, v)| ≤ N'(a) P Δ` uniformly down to `s = s₀`. -/
def coldgradv5_strip_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nval Ninit : PosPoly) (Kin Kout : ℝ), 0 < Kin → Kin < Kout →
    ∃ (Ngrad : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
        (∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s ∧ y.τ s < τmax) →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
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

/-- **Corollary `coldgradv5:physical` (The actual cold raw forcing and gradients,
paper line 21536).**
Under the hypotheses of `coldtrajv5:depth`, derivative trace `|u_x(ζ)| + |v_x(ζ)| ≤ N(a) P Δ`,
and initial weighted gradient bounds `sup m_ν |u_x(s₀)| ≤ N(a₀) μ₀ P₀ Δ₀`,
`sup m |v_x(s₀)| ≤ N(a₀) Δ₀`, on `[0, ζ(s)]` uniformly in `s₁`:
* `(coldgradv5:physicalpoint)` `|D u| ≤ N(a) μ P Δ / m_ν`, `|D v| ≤ N(a) Δ (1 + x² / m₁)`,
* `(coldgradv5:physicalmass)` `‖D(u, v)‖_{L²(m₁; (0, ζ))} ≤ N(a) √P Δ`,
  `∫_0^ζ m_ν |D u| dx ≤ N(a) μ P Δ`, `‖D u‖_{L²(m_ν; (0, ζ))} ≤ N(a) √μ P Δ`. -/
def coldgradv5_physical_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nbd Nin Ntr Ngi : PosPoly) (Cf : ℝ), 0 < Cf →
    ∃ (Kc : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Kc ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
        (∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s ∧ y.τ s < τmax) →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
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

/-- **Theorem `reactbridgev5:near` (Nearby unknown-field reaction difference, paper line 21741).**
For fixed `H > 0`, there exists `K = K_H` and `N_H` such that for every sufficiently large pair
`(β_s, β_t)` with `|a_s - a_t| ≤ 1`, with `δ = |log β_t - log β_s|` and
`H_{t,s}(W) = E_s^{-1/2} [(E_t - E_s) W_u + (E_t f_t - E_s f_s) W_v]`,
`‖H_{t,s}(W)‖_{X_s} ≤ N_H(a_s) δ e^{N_H(a_s) P_s δ} 𝔷_{H, K, t}(W)`. -/
def reactbridgev5_near_statement (ν : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 →
  ∀ H : ℝ, 0 < H →
    ∃ (KH : ℝ) (NH : PosPoly) (βstar : ℝ), 0 < KH ∧ 1 < βstar ∧
      ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
        ∀ (Wu Wv : ℝ → ℝ),
          IntegrableOn (fun x => (Wu x ^ 2 + Wv x ^ 2) * gwHalf (refA ν βt) x) (Ioi 0) →
          let as := refA ν βs
          let Ps := refP ν βs
          let Es := profEvalE ν βs
          let Et := profEvalE ν βt
          let fs := profF ν βs
          let ft := profF ν βt
          let δ := |Real.log βt - Real.log βs|
          let Hts := fun x => (√(Es x))⁻¹ * ((Et x - Es x) * Wu x + (Et x * ft x - Es x * fs x) * Wv x)
          xNorm as Hts ≤
            NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv

/-! ### 7. Corollary `reactbridgev5:convolution` (paper line 21904) -/

/-- **Corollary `reactbridgev5:convolution` (Conditional all-pair reaction feedback,
paper line 21904).**
Along a slow path `β(t)` with positive amplitude `𝒜(a)`, for a jointly measurable field `W(t, x)`
satisfying `(reactbridgev5:smallinput)` and `(reactbridgev5:coarseinput)` on a sufficiently wide
strip `I_{K,t}`, the frozen convolution of `𝒟^{reac}_{t,s} W(t)` obeys
`(reactbridgev5:convolutionbound)` (and arbitrary `P_s^{-J}` decay on separated pairs `|a_t - a_s| > 1`). -/
def reactbridgev5_convolution_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (Cv CA B0 : ℝ) (m : ℕ) (N : PosPoly), 0 < Cv → 0 ≤ CA → 0 ≤ B0 →
    ∃ (K : ℝ) (σ : ℝ) (βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J : ℝ), 0 < J → ∃ (Nq NqJ : PosPoly),
        ∀ (I : Set ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          (∀ t ∈ I, βstar ≤ β t) →
          IsSlowPath ν ρ Cv CA β Afn I →
          (∀ t ∈ I,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            sSup ((fun x => |Wv t x|) '' stripSet Pt K) +
              xNorm at' (fun x => √(Et x) * Wu t x) ≤ N.eval at' * Afn at' ∧
            ∀ x ≥ 0, |Wu t x| + |Wv t x| ≤
              N.eval at' * Afn at' * Pt ^ B0 * (1 + x) ^ m) →
          ∀ s ∈ I, ∀ hβs : βmin ≤ β s,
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
            (∫ t in I, |s - t| ^ q * Real.exp (σ * as * |s - t|) *
              Ss.augYNorm C.M (outOf t)) ≤
              Nq.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) ∧
            (∫ t in I ∩ {t | 1 < |refA ν (β t) - as|},
              |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                Ss.augYNorm C.M (outOf t)) ≤
              NqJ.eval as * Afn as / (Ps ^ J * as ^ q)

/-! ### 8. Lemma `hotflatv5:reference` (paper line 22828) -/

/-- **Lemma `hotflatv5:reference` (Reference estimates on a fixed physical annulus,
paper line 22828).**
Uniformly on `4 R / λ(s) ≤ x ≤ 6 R / λ(s)`:
* `(hotflatv5:depth)` `|y_h(s, x) - (-B + 2 log P_b - 2 log (λ x))| ≤ C`,
* `(hotflatv5:spatial)` `|w₀'| + x |w₀''| ≤ C / x`, `|x w₀' + 2| → 0`, `|ẇ₀| ≤ C`,
* `a_eff / a → 1`, `(𝒲_h)_s / a → 0`, `B_s / a → 2`,
* `(hotflatv5:slow)` `δ → 0`, `|δ_s| ≤ C e δ`, `|(b_h)_s / b_h| ≤ N(a) e`. -/
def hotflatv5_reference_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nδ : PosPoly) (R Kh : ℝ), 0 < R → 0 < Kh →
    ∃ (Cconst : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Cconst ∧ 1 < βstar ∧
      ∀ (ε : ℝ), 0 < ε → ∃ βε ≥ βstar,
        ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
          s₀ ≤ s₁ → βε ≤ y.β s₀ →
          ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
          (∀ s ∈ Ioo s₀ s₁,
            HasDerivAt y.β ((y.state s).phiBeta ν ρ) s ∧
            HasDerivAt y.K ((y.state s).phiK ν) s ∧
            DifferentiableAt ℝ y.h s) →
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
            |y.aEff ν s / a - 1| ≤ ε ∧
            |deriv (fun t => (y.state t).Wh) s| ≤ ε * a ∧
            |deriv (fun t => (y.state t).B ρ) s / a - 2| ≤ ε ∧
            δ s ≤ ε ∧
            |deriv δ s| ≤ Cconst * e * δ s ∧
            |deriv bh s / bh s| ≤ N.eval a * e

/-! ### 9. Corollary `hottempv5:reserve` (paper line 23332) -/

/-- **Corollary `hottempv5:reserve` (A coarse bound in the wider Gaussian space,
paper line 23332).**
Under the hot value comparison (`v ≤ 2 δ` on `[b_h, 4 Ξ]`, `T ≤ T̄` on `X ≥ λ b_h`), cold depth
bound (`|v| ≤ N(a) Δ (1 + d)` on `[0, ζ]`), and strip bound (`|v| ≤ N(a) Δ` on `[ζ, b_h]`):
* `(hottempv5:physicalcap)` `0 ≤ T(τ, X) ≤ C Θ(s)` for all `X ∈ ℝ`;
* `(hottempv5:rawreserve)` for any physical cutoff `0 ≤ χ_s ≤ 1` supported in `[0, C_cut Ξ]`,
  `|χ_s U(s, x)| ≤ N(a) P_b^p (1 + x)` and `‖χ_s U‖_{\widetilde X²} ≤ N(a) P_b^p`. -/
def hottempv5_reserve_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng Nδ Ndep Nstr : PosPoly) (R Kc Kh Ccut Fstar : ℝ),
    0 < R → 0 < Kc → 0 < Kh → 0 < Ccut → 0 < Fstar →
    ∃ (Ccap : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Ccap ∧ 1 < βstar ∧
      ∀ (ell : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        IsHotFlattening R ell →
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ X : ℝ,
          F (y.τ s) (-X) = F (y.τ s) X ∧ T (y.τ s) (-X) = T (y.τ s) X ∧
          0 ≤ F (y.τ s) X ∧ F (y.τ s) X ≤ Fstar ∧ 0 ≤ T (y.τ s) X) →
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
          -- `(hottempv5:physicalcap)`
          (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * ys.Theta ρ) ∧
          -- `(hottempv5:rawreserve)`
          ∀ χs : ℝ → ℝ, (∀ x, 0 ≤ χs x ∧ χs x ≤ 1) →
            (∀ x, Ccut * ys.Xi ρ R < x → χs x = 0) →
            let Uu := fun x => χs x * ys.rawZu ν ρ F x
            let Uv := fun x => χs x * ys.rawZv ν ρ T x
            (∀ x ≥ 0, |Uu x| + |Uv x| ≤ N.eval a * P ^ pExp ρ * (1 + x)) ∧
            √(xTildeNorm a Uu ^ 2 + xTildeNorm a Uv ^ 2) ≤ N.eval a * P ^ pExp ρ

/-! ### 10. Proposition `hottempv5:initialdata` (paper line 23386) -/

/-- **Proposition `hottempv5:initialdata` (Nonnegative compact initial data for the comparisons,
paper line 23386).**
For the base datum `F₀ = (L / q₀) χ f₀(|X| / λ₀)`, `T₀ = χ (Θ₀ + y_{h,0}(|X| / λ₀) / q₀)`
(`hottempv5:basedata`) with `|h₀| ≤ N_h(a₀) Δ₀`:
`F₀, T₀` are smooth, even, nonnegative, compactly supported (`IsAdmissibleDatum`),
`‖F₀‖_∞ ≤ C`, `‖T₀‖_∞ ≤ C Θ₀`, `T₀` satisfies all initial hot comparisons (`T₀ ≤ T̄`, `v₀ ≥ V_-`,
`sup_{X ≥ 4R} T₀(X) ≤ σ_- Θ₀`), and on `|X| ≤ R` the raw perturbations `(u₀, v₀)` and their first
spatial derivatives vanish identically. -/
def hottempv5_initialdata_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) : Prop :=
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

/-! ### 11. Corollary `hotfuelgradv5:prepared` (paper line 24089) — STATED ONLY, NOT PROVED -/

/-- **Corollary `hotfuelgradv5:prepared` (Completion of the prepared hot fuel tail,
paper line 24089).**
*(Note: Track D states this corollary cleanly and does NOT prove it.)*
For fixed tail order `H > 0` and prepared exponent `J_sp ≥ 4`, choosing the suppression order `J`
and hot cuts suitably, `g_u = D V_u / (P Δ)` (setting 1: smooth physical cutoff `V_u = χ(λ x) u`
supported inside the value/gradient region `[b₁, R_g / λ]`) and `g_u = D u / (P Δ)` (setting 2:
uncut raw chart with global cap `ℱ ≤ C_F β`, flattened temperature comparison, and coarse initial
derivative bound `|∂_x ℱ(s₀, x)| ≤ N(a₀) β₀ (P₀ + a₀ x)`) satisfy the prepared fuel tail, bounded
compact hot supremum, and hot common Gaussian norm `≤ N(a) / √P`. -/
def hotfuelgradv5_prepared_statement (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  0 < R → IsPhysCutoff R χ →
  ∀ (H Jsp : ℝ) (M₀ Ng Nδ Ninit : PosPoly) (Cstar CF : ℝ),
    0 < H → 4 ≤ Jsp → 0 < Cstar → 0 < CF →
    ∃ (Jf Kcut : ℝ) (N : PosPoly) (βstar : ℝ),
      H ≤ Jf ∧ 0 < Kcut ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
        (∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s ∧ y.τ s < τmax) →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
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
          (∀ X : ℝ, 0 ≤ F (y.τ s) X ∧ (y.state s).q * F (y.τ s) X / ν⁻¹ ≤ CF * y.β s)) →
        -- Initial hot fuel gradient bound
        (∀ x ≥ cutPoint Kcut ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Ninit.eval ((y.state s₀).a ν) * y.β s₀ *
              ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let xK := cutPoint Kcut P
          let guCut := fun x => dilOp (ys.cutVu ν ρ χ F) x / (P * Δ)
          let guRaw := fun x => dilOp (ys.rawZu ν ρ F) x / (P * Δ)
          -- Setting 1: cutoff fuel `V_u = χ(λ x) u`
          ((∀ x ≥ xK, P ^ H * (1 + x) ^ (-Jsp) * |guCut x| ≤ N.eval a) ∧
           (∀ x ∈ Icc xK 3, |guCut x| ≤ N.eval a) ∧
           √(∫ x in Ioi xK, guCut x ^ 2 * gw a x) ≤ N.eval a / √P) ∧
          -- Setting 2: uncut raw fuel `u` (when flattened far cap holds)
          ((∀ X ≥ 4 * R, T (y.τ s) X ≤ (1 - 1 / (2 * (ρ : ℝ))) * ys.Theta ρ) →
            (∀ x ≥ xK, P ^ H * (1 + x) ^ (-Jsp) * |guRaw x| ≤ N.eval a) ∧
            (∀ x ∈ Icc xK 3, |guRaw x| ≤ N.eval a) ∧
            √(∫ x in Ioi xK, guRaw x ^ 2 * gw a x) ≤ N.eval a / √P)

/-! ### 12. Theorem `rawprepv5:theorem` (paper line 24221) -/

/-- **Theorem `rawprepv5:theorem` (The actual cutoff raw dilation is prepared,
paper line 24221).**
Under `(H1)` and the regional hypotheses `(R1)–(R8)` (encoded by `NonlinearInputsN1_N5` plus the
strip and initial gradient hypotheses), for `U^χ = χ(λ x) Z` and `g_s = D U^χ / (P_s Δ_s)`:
* `(rawprepv5:prepared)` `‖g_s‖_{𝒢_s^{H, J_sp, K}} ≤ N(a_s)`,
* `(rawprepv5:ordinary)` `‖D U^χ‖_{X²} ≤ N(a) √P Δ`, `sup_{[0,3]} |D U^χ| ≤ N(a) P Δ`,
* `(rawprepv5:natural)` `∫_0^∞ m_ν |D U^χ_u| dx ≤ N(a) μ P Δ`, `‖D U^χ_u‖_{L²(m_ν)} ≤ N(a) √μ P Δ`,
* `(rawprepv5:envelope)` `|g_s(x)| ≤ N(a_s) (1 + x)^4`,
* weighted moments `‖(1 + x)^q g_s‖_{X²} ≤ N_q(a_s) / √P_s` for every `q : ℕ`. -/
def rawprepv5_theorem_statement (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi : PosPoly) (Cstar S0 Ccap : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          s₀ ≤ s₁ → βstar ≤ y.β s₀ →
          IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
          (∀ s ∈ Icc s₀ s₁, 0 ≤ y.τ s ∧ y.τ s < τmax) →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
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

/-! ### 13. Lemma `filteredprepv6:pinned` (paper line 24435) -/

/-- **Lemma `filteredprepv6:pinned` (Prepared spatial derivatives of the actual pinned columns,
paper line 24435).**
For both actual pinned central columns `χ_i` (`i ∈ {s, amp}`):
* `(filteredprepv6:pinnedprepared)` `‖D χ_i‖_{𝒢^{H, J_sp, K}} ≤ N(a)`,
* `(filteredprepv6:pinnedgaussian)` `‖(1 + x)^q D χ_i‖_{X²} ≤ N_q(a) / √P` for every `q : ℕ`,
* `(filteredprepv6:pinnedenvelope)` `|D χ_i(x)| ≤ N(a) (1 + x)^3`, `sup_{[0,3]} |D χ_i| ≤ N(a)`,
* `(filteredprepv6:pinnedtail)` `|(D χ_i)_u(x)| ≤ N(a) P^{-H} (1 + x)^3` for `x ≥ x(K)`,
* `(filteredprepv6:pinnednatural)` `∫ m_ν |(D χ_i)_u| ≤ N(a) μ`, `‖(D χ_i)_u‖_{L²(m_ν)} ≤ N(a) √μ`. -/
def filteredprepv6_pinned_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let μ := refMu ν β
        let S := PF.five β hβ
        ∀ i ∈ centralModes,
          let Dcu := dilOp (S.chiU i)
          let Dcv := dilOp (S.chiV i)
          prepFnNorm a P C.H C.Jsp C.Kin Dcu Dcv ≤ N.eval a ∧
          x2Norm a (fun x => (1 + x) ^ q * Dcu x) (fun x => (1 + x) ^ q * Dcv x) ≤
            Nq.eval a / √P ∧
          (∀ x ≥ 0, |Dcu x| + |Dcv x| ≤ N.eval a * (1 + x) ^ 3) ∧
          (∀ x ∈ Icc 0 3, |Dcu x| + |Dcv x| ≤ N.eval a) ∧
          (∀ x ≥ cutPoint C.Kin P, |Dcu x| ≤ N.eval a * P ^ (-C.H) * (1 + x) ^ 3) ∧
          xNuMass a ν Dcu ≤ N.eval a * μ ∧
          xNuNorm a ν Dcu ≤ N.eval a * √μ

/-! ### 14. Lemma `filteredprepv6:columns` (paper line 24566) -/

/-- **Lemma `filteredprepv6:columns` (Physical envelopes of the pinned and geometric columns,
paper line 24566).**
For `i ∈ {s, amp}`:
* `(filteredprepv6:chivalues)` `|χ_i(x)| ≤ N(a) (1 + x)^{1/2}`, `‖χ_i‖_{\widetilde X²} ≤ N(a)`,
  `‖χ_i‖_{Y₀} ≤ N(a) / P`;
* `(filteredprepv6:Favalues)` `|F_a(x)| ≤ N(a) P (1 + x)`, `‖F_a‖_{\widetilde X²} ≤ N(a) P`,
  `‖F_a‖_{Y₀} ≤ N(a) P`. -/
def filteredprepv6_columns_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let E := profEvalE ν β
      let S := PF.five β hβ
      -- `(filteredprepv6:chivalues)`
      (∀ i ∈ centralModes,
        (∀ x ≥ 0, |S.chiU i x| + |S.chiV i x| ≤ N.eval a * √(1 + x)) ∧
        √(xTildeNorm a (S.chiU i) ^ 2 + xTildeNorm a (S.chiV i) ^ 2) ≤ N.eval a ∧
        y0FnNorm a P C.M E (S.chiU i) (S.chiV i) ≤ N.eval a / P) ∧
      -- `(filteredprepv6:Favalues)`
      (∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ N.eval a * P * (1 + x)) ∧
      √(xTildeNorm a (refFaU ν β) ^ 2 + xTildeNorm a (refFaV ν β) ^ 2) ≤ N.eval a * P ∧
      y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤ N.eval a * P

/-! ### 15. Lemma `filteredprepv6:rawreserve` (paper line 24615) -/

/-- **Lemma `filteredprepv6:rawreserve` (A raw reserve and the ordinary modal budget,
paper line 24615).**
Under the regional hypotheses of `rawprepv5:theorem`:
* `(filteredprepv6:rawbound)` `|V(x)| ≤ N(a) P Δ (1 + x)²` and
  `‖V‖_{X²} + ‖V‖_{\widetilde X²} ≤ N(a) P Δ`;
* `(filteredprepv6:modalbudget)` if `|b| ≤ N_b(a) Δ`, then `∑_{i ∈ {s,amp}} |q_i| ≤ N(a) P Δ`. -/
def filteredprepv6_rawreserve_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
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

/-- **Theorem `filteredprepv6:theorem` (Prepared filtered dilation with its exact defect budget,
paper line 24679).**
With `Q_coef = |q_s| + |q_amp|`, defect `d = G(y) = b - k - σ(U)`, and
`𝔅 = 1 + Q_coef / (P Δ) + P |d| / Δ`:
* `(filteredprepv6:transfer)` `‖D W / (P Δ)‖_{𝒢} ≤ N(a) 𝔅`,
* `(filteredprepv6:transfermoments)` `‖(1 + x)^q D W / (P Δ)‖_{X²} ≤ N_q(a) 𝔅 / √P`,
* `(filteredprepv6:transferenvelope)` `|D W(x) / (P Δ)| ≤ N(a) 𝔅 (1 + x)^4`,
* `(filteredprepv6:reserve)` `‖W‖_{\widetilde X²} ≤ N(a) (P Δ + Q_coef + P |d|)`,
* `(filteredprepv6:valueenvelope)` `|W(x)| ≤ N(a) (P Δ + Q_coef + P |d|) (1 + x)²`,
* `(filteredprepv6:observation)` `‖W‖_{Y₀} ≤ ‖V‖_{Y₀} + N(a) Q_coef / P + N(a) P |d|`,
* `(filteredprepv6:filterednatural)` when `|d| ≤ N_d(a) Δ / P`,
  `∫ m_ν |D W_u| ≤ N(a) μ P Δ` and `‖D W_u‖_{L²(m_ν)} ≤ N(a) √μ P Δ`. -/
def filteredprepv6_theorem_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Nd : PosPoly) (Cstar S0 Ccap : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          s₀ ≤ s₁ → βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
          ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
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

/-- **Corollary `filteredprepv6:nearby` (Nearby transfer of the unchanged filtered source,
paper line 24782).**
For nearby profiles `|a_s - a_t| ≤ 1` with `R₀⁻¹ ≤ P_s / P_t ≤ R₀`, the unchanged function
`g_t = D W(t) / (P_t Δ_t)` is prepared in the profile-`s` space at output cut `K_out`:
`‖g_t‖_{𝒢_s^{H, J_sp, K_out}} ≤ N(a_s)`, `‖(1 + x)^q g_t‖_{X_s²} ≤ N_q(a_s) / √P_s`, and for
every fixed `A > 0` its remote Gaussian tail beyond a sufficiently large radius is `≤ N_A(a_s) P_s^{-A}`. -/
def filteredprepv6_nearby_statement (ν : ℝ) (C : CutsData) : Prop :=
  1 / 2 ≤ ν → ν < 1 →
  ∀ (R₀ : ℝ) (Nin : PosPoly), 1 ≤ R₀ →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt →
          |refA ν βs - refA ν βt| ≤ 1 →
          R₀⁻¹ ≤ refP ν βs / refP ν βt → refP ν βs / refP ν βt ≤ R₀ →
          ∀ (gu gv : ℝ → ℝ),
            prepFnNorm (refA ν βt) (refP ν βt) C.H C.Jsp C.Kin gu gv ≤ Nin.eval (refA ν βt) →
            (∀ x ≥ 0, |gu x| + |gv x| ≤ Nin.eval (refA ν βt) * (1 + x) ^ 4) →
            prepFnNorm (refA ν βs) (refP ν βs) C.H C.Jsp C.Kout gu gv ≤ N.eval (refA ν βs) ∧
            x2Norm (refA ν βs) (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
              Nq.eval (refA ν βs) / √(refP ν βs)) ∧
      (∀ A : ℝ, 0 < A → ∃ (RA : ℝ) (NA : PosPoly), 0 < RA ∧
        ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt →
          |refA ν βs - refA ν βt| ≤ 1 →
          R₀⁻¹ ≤ refP ν βs / refP ν βt → refP ν βs / refP ν βt ≤ R₀ →
          ∀ (gu gv : ℝ → ℝ),
            prepFnNorm (refA ν βt) (refP ν βt) C.H C.Jsp C.Kin gu gv ≤ Nin.eval (refA ν βt) →
            (∀ x ≥ 0, |gu x| + |gv x| ≤ Nin.eval (refA ν βt) * (1 + x) ^ 4) →
            √(∫ x in Ioi RA, (gu x ^ 2 + gv x ^ 2) * gw (refA ν βs) x) ≤
              NA.eval (refA ν βs) * (refP ν βs) ^ (-A))

/-! ### 18. Proposition `filteredprepv6:compatibility` (paper line 24813) -/

/-- **Proposition `filteredprepv6:compatibility` (Exact Gram compatibility and the scalar filter,
paper line 24813).**
At profile `β`: `|δ_G - 1| ≤ N(a) μ` and `|δ_G|⁻¹ ≤ 2`; `b = k + σ(V + b F_a)` iff
`b = (k + σ(V)) / δ_G` with `q_i = ψ_i(V) + b d_i` (`filteredprepv6:Gram`); under
`(filteredprepv6:rawbound)`, `|k| ≤ N(a) Δ` iff `|b| ≤ N'(a) Δ`; and under the filter equation,
`k_s = P (ℓ R - k) = P ℓ W = P ℓ V` with `|k_s| ≤ N(a) Δ`, and `k₀ = ℓ R₀ ↔ ℓ V₀ = 0`. -/
def filteredprepv6_compatibility_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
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
        (y.gaugeG PF ρ χ F T hβy = 0 ↔
          y.b = (y.k + (PF.five y.β hβy).sigmaFn Vu Vv) / (PF.five y.β hβy).deltaG) ∧
        (y.gaugeG PF ρ χ F T hβy = 0 →
          y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν β (y.filtWu PF ρ χ F T hβy)
            (y.filtWv PF ρ χ F T hβy) ∧
          y.phik PF ρ χ F T hβy = P * pinFnAt wPin ν β Vu Vv ∧
          (y.k = pinFnAt wPin ν β (y.remRu PF ρ χ F T hβy) (y.remRv PF ρ χ F T hβy) ↔
            pinFnAt wPin ν β Vu Vv = 0))

/-! ### 19. Lemma `cutresv6:identity` (paper line 24913) -/

/-- **Lemma `cutresv6:identity` (The exact localized equation, paper line 24913).**
Under the exact chart identities, `U = χ(λ x) Z + b F_a` solves
`U_s = (𝓛_β + ε I) U + c D V + 𝒩_exp(V) + χ_s ℒ_h(V) + R_geo - μ E_{11} V + b e Ḟ_a + b(2 h_s - ε) F_a - 2 ε h J_T + ℐ_cut`
(`cutresv6:evolution`), where `ℐ_cut` is the exact localized residual (`cutresv6:residual`,
including the far reference term on `x ≥ Ξ`). -/
def cutresv6_identity_statement (ν : ℝ) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
  ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
    s₀ < S → IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T →
    (∀ s ∈ Icc s₀ S, 1 < y.β s ∧ 0 < y.K s ∧ 0 < y.τ s ∧ y.τ s < τmax) →
    (∀ s ∈ Ioo s₀ S,
      HasDerivAt y.β ((y.state s).phiBeta ν ρ) s ∧
      HasDerivAt y.K ((y.state s).phiK ν) s ∧
      HasDerivAt y.τ ((y.state s).phiTau ρ) s ∧
      DifferentiableAt ℝ y.h s) →
    ∀ s ∈ Ioo s₀ S, ∀ x : ℝ,
      let ys := y.state s
      let Uu := fun t yx => (y.state t).augUu ν ρ χ F yx
      let Uv := fun t yx => (y.state t).augUv ν ρ χ T yx
      HasDerivAt (fun t => Uu t x)
        (linOpPtU ν (y.β s) (Uu s) (Uv s) x + ys.eps ν ρ * Uu s x +
          y.sourceGU_u ν ρ χ F T s x) s ∧
      HasDerivAt (fun t => Uv t x)
        (linOpPtV ν (y.β s) (Uu s) (Uv s) x + ys.eps ν ρ * Uv s x +
          y.sourceGU_v ν ρ χ F T s x) s

/-! ### 20. Theorem `cutresv6:small` (paper line 24969) -/

/-- **Theorem `cutresv6:small` (Cutoff error in the actual Gaussian source spaces,
paper line 24969).**
Under the conditional regional hypotheses of `rawprepv5:theorem` and the physical temperature cap
of `hottempv5:reserve`, for every fixed `j : ℕ` and `H > 0`, after increasing the initial
threshold:
`‖(1 + x)^j ℐ_cut‖_{\widetilde X²} ≤ exp(C_j B - c_j a Ξ²) ≤ P^{-H}` (`cutresv6:smallbound`). -/
def cutresv6_small_statement (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H : ℝ) (j : ℕ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H →
    ∃ (Cj cj βstar : ℝ), 0 < Cj ∧ 0 < cj ∧ 1 < βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Xi := ys.Xi ρ C.R
          let Iu := fun x => (1 + x) ^ j * y.cutResU ν ρ χ F s x
          let Iv := fun x => (1 + x) ^ j * y.cutResV ν ρ χ T s x
          √(xTildeNorm a Iu ^ 2 + xTildeNorm a Iv ^ 2) ≤ Real.exp (Cj * B - cj * a * Xi ^ 2) ∧
          Real.exp (Cj * B - cj * a * Xi ^ 2) ≤ P ^ (-H)

/-! ### 21. Theorem `trajsourcev6:theorem` (paper line 25086) -/

/-- **Theorem `trajsourcev6:theorem` (Prepared and burning inputs with physical envelopes,
paper line 25086).**
Along a slow path `β(t)` with amplitude `𝒜(a)` having bounded logarithmic `a`-derivative:
(1) for a prepared input `G_t` obeying `(trajsourcev6:preparedinputs)`, the frozen convolution
against `K_s` obeys `(trajsourcev6:preparedY)` (`≤ N_q 𝒜 / (P_s a_s^q)` in `𝒴_s`) and
`(trajsourcev6:preparedX)` (`≤ N_q 𝒜 / a_s^q` in `X_s²`);
(2) for a scalar burning input `h_t` obeying `(trajsourcev6:burninputs)`, the frozen convolution
of `C_{r,t} h_t = (-1, L) √E_t h_t` obeys `(trajsourcev6:burning)` (`≤ N_q 𝒜 / a_s^q` in both
`𝒴_s` and `X_s²`);
(3) in both cases, the separated part `|a_t - a_s| > 1` is `≤ N_{q, J'} 𝒜 / (P_s^{J'} a_s^q)` for
every fixed `J' > 0`. -/
def trajsourcev6_theorem_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (Cv CA Mexp : ℝ) (m : ℕ) (N : PosPoly), 0 < Cv → 0 ≤ CA → 0 ≤ Mexp →
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (I : Set ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ I, βstar ≤ β t) →
          IsSlowPath ν ρ Cv CA β Afn I →
          -- (1) Prepared inputs
          (∀ (Gu Gv : ℝ → ℝ → ℝ),
            (∀ t ∈ I,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
                N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ s ∈ I, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              (∫ t in I, |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                Ss.augYNorm C.M (outOf t)) ≤ Nq.eval as * Afn as / (Ps * as ^ q) ∧
              (∫ t in I, |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                ‖(outOf t).1‖) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in I ∩ {t | 1 < |refA ν (β t) - as|},
                |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                  (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q)) ∧
          -- (2) Burning inputs
          (∀ (h : ℝ → ℝ → ℝ),
            (∀ t ∈ I,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              xNorm at' (h t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |h t x| ≤ N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ s ∈ I, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let Et := profEvalE ν (β t)
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (-(√(Et x) * h t x) : ℂ)),
                   R10.toLpOU as (fun x => (ν⁻¹ * √(Et x) * h t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              (∫ t in I, |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)) ≤
                Nq.eval as * Afn as / as ^ q ∧
              (∫ t in I ∩ {t | 1 < |refA ν (β t) - as|},
                |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                  (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q))

/-! ### 22. Corollary `trajsourcev6:difference` (paper line 25202) -/

/-- **Corollary `trajsourcev6:difference` (The principal operator difference on a controlled field,
paper line 25202).**
For a controlled field `W_t` satisfying `(trajsourcev6:Wobservation)–(trajsourcev6:Wderivative)`
along a slow path `β(t)`, the frozen convolution of `(𝓛_t - 𝓛_s) W_t` obeys:
* `(trajsourcev6:differenceY)` `≤ (N_q(a_s) Δ_s / a_s^{q+1}) (P_s^{-p} + μ_s P_s^{2-p})` in `𝒴_s`,
* `(trajsourcev6:differenceX)` `≤ (N_q(a_s) Δ_s / a_s^{q+1}) (P_s^{1-p} + μ_s P_s^{2-p})` in `X_s²`. -/
def trajsourcev6_difference_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (Cv : ℝ) (M₀ N : PosPoly), 0 < Cv →
    ∃ (K σ βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (I : Set ℝ) (β : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          (∀ t ∈ I, βstar ≤ β t) →
          (∀ t ∈ I, |deriv (fun r => refA ν (β r)) t| ≤
            Cv * (refA ν (β t)) ^ 2 * (refP ν (β t)) ^ (-pExp ρ)) →
          (∀ t ∈ I,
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
          ∀ s ∈ I, ∀ hβs : βmin ≤ β s,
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
            -- `(trajsourcev6:differenceY)`
            (∫ t in I, |s - t| ^ q * Real.exp (σ * as * |s - t|) *
              Ss.augYNorm C.M (outOf t)) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) ∧
            -- `(trajsourcev6:differenceX)`
            (∫ t in I, |s - t| ^ q * Real.exp (σ * as * |s - t|) *
              ‖(outOf t).1‖) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))

end ThermoBlowup.Dyn
