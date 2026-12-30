/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 2): Shared Calculus & Scale Engine, Central ODE, and D4 Central Barriers

Delivers 3 of the 19 Part VIIB statements from `DynStmtR5.lean` (including 2 D4 priorities):
- `#51` `uc8_centralODE_of` (`uc8:centralODE`, `uc8_centralODE_statement''` adding `0 < R → IsPhysCutoff R χ`)
- `#52` `uc8_weak_of`       (`uc8:weak`,       `DynStmtR5.uc8_weak_statement'` **[D4 PRIORITY]**)
- `#53` `uc8_amp_of`        (`uc8:amp`,        `DynStmtR5.uc8_amp_statement'`  **[D4 PRIORITY]**)

Also provides reusable calculus, moving-barrier, profile-scale, chart-speed, burning-density,
nonlinear-commutator, and `toLpOU` linearity tools used by `DynVIIB3.lean` and `DynVIIB4.lean`.
-/
import ThermoBlowup.DynVIIB1
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.ThermalShape
import ThermoBlowup.BurnDensity
import ThermoBlowup.F0Family
import ThermoBlowup.ProjectedEvolution
import ThermoBlowup.CoefficientBarriers
import ThermoBlowup.StabilityDeriv
import ThermoBlowup.FluxFamily

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Repaired `#51 uc8:centralODE` statement & `Need.*` predicates for central rows/pairings -/

/-- **Repaired Lemma `uc8:centralODE` (paper line 27884).**
Adds `0 < R → IsPhysCutoff R χ` (matching `fimiv7_projected_statement'` and
`fimiv7_unstableODE_statement'` in `DynStmtR4.lean`), which was omitted in
`DynStmtR5.uc8_centralODE_statement'` and is necessary for the cutoff field `V = χ_s Z` to solve
`(uc8:Ueq)` (`cutresv6:evolution`) without moving-boundary jump terms. -/
def uc8_centralODE_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < R → IsPhysCutoff R χ →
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
        psiDotFn PF (y.β s) .amp (Ss.phiU .amp) (Ss.phiV .amp) = -modeGamma PF (y.β s) .amp ∧
        |modeGamma PF (y.β s) .amp| ≤ N.eval as * μs * Ps ∧
        |psiDotFn PF (y.β s) .amp (Ss.phiU .weak) (Ss.phiV .weak)| +
          |psiDotFn PF (y.β s) .weak (Ss.phiU .weak) (Ss.phiV .weak)| +
          |psiDotFn PF (y.β s) .weak (Ss.phiU .amp) (Ss.phiV .amp)| ≤ N.eval as ∧
        (∀ i ∈ centralModes, |psiDotFn PF (y.β s) i Ru Rv| ≤ N.eval as * nR) ∧
        ∀ i ∈ centralModes,
          let qi := fun t =>
            if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0
          HasDerivAt qi
            ((Ss.eig i + εs) * qi s + uc8ForcingCentral PF ρ χ F T y (Icc s₀ S) s hβ i) s

namespace Need

/-- **Theorems `centralgraphv4:rows`, `weakgaugev4:bounds`, `ampdiagv4:theorem`, `ampparamv4:domain`
(`paper.txt` lines 6750–7360, 27880–27902, uncounted Track R) aligned with `PF`**:
1. Static central-mode norms, diagonal connection bound `|γ_amp| ≤ N(a) μ P`,
   biorthogonal identity `ψ̇_amp(φ_amp) = -γ_amp`, and bounded linear row-derivative functional
   `ψ̇_i : X² →L[ℝ] ℝ` of norm `≤ N(a)` on `PF`.
2. Eigenrow pairing on `dom(𝓛_β)`: for `u = u_c + b F_{a,u}`, `v = v_c + b F_{a,v}` with even
   `C²_c` compactly supported `(u_c, v_c)`, `linOpPt(u, v) ∈ X²` and
   `ψ_i(linOpPt(u, v)) = λ_i ψ_i(u, v)`.
3. Parameter `C¹` continuity & moving-row product rule on `PF`: for any continuous/differentiable
   parameter curve `β(t) ≥ βstar` and dominated pointwise-`C¹` family `(u(t), v(t))`,
   `t ↦ ψ_i^{(β(t))}(u(t), v(t))` is continuous, satisfies
   `(ψ_i(u, v))' = ψ_i(u', v') + e ψ̇_i(u, v)` on `(s₀, S)`, and `λ_i`, `ψ_i`, `ψ̇_i` preserve
   right-limits at `s₀`.
4. Parameter `C¹` profile envelopes (`rc9:reg` / `ampparamv4:domain`): `F_a, F_0, Ṡ, Ḟ_a, w_0, φ_i`
   are pointwise continuous in `β` with polynomial-in-`x` envelopes on compact `β`-intervals. -/
def centralgraphv4_rows {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    -- (1) Static central mode bounds & row-derivative CLM
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      (∀ i ∈ centralModes, ‖S.psi i‖ ≤ N.eval a ∧ ‖(S.phi i : H2Space a)‖ ≤ N.eval a ∧
        (R10.toLpOU a (fun x => (S.phiU i x : ℂ)),
         R10.toLpOU a (fun x => (S.phiV i x : ℂ))) = (S.phi i : H2Space a)) ∧
      |modeGamma PF β .amp| ≤ N.eval a * μ * P ∧
      psiDotFn PF β .amp (S.phiU .amp) (S.phiV .amp) = -modeGamma PF β .amp ∧
      (∀ i ∈ centralModes, ∃ ψdot : H2Space a →L[ℝ] ℝ,
        ‖ψdot‖ ≤ N.eval a ∧
        ∀ u v : ℝ → ℝ,
          psiDotFn PF β i u v =
            ψdot (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))))) ∧
    -- (2) Eigenrow pairing on even `C²_c` perturbations plus `b F_a`
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let S := PF.five β hβ
      ∀ (u_c v_c : ℝ → ℝ) (b : ℝ),
        (∀ x, u_c (-x) = u_c x) → (∀ x, v_c (-x) = v_c x) →
        ContDiff ℝ 2 u_c → ContDiff ℝ 2 v_c →
        HasCompactSupport u_c → HasCompactSupport v_c →
        let u := fun x => u_c x + b * refFaU ν β x
        let v := fun x => v_c x + b * refFaV ν β x
        MemLp (fun x => (linOpPtU ν β u v x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (linOpPtV ν β u v x : ℂ)) 2 (ouMeasure a) ∧
        ∀ i ∈ centralModes,
          S.psiFn i (linOpPtU ν β u v) (linOpPtV ν β u v) = S.eig i * S.psiFn i u v) ∧
    -- (3) Moving-row continuity, product rule, and right-limit preservation
    (∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
      (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
      -- Continuity of eigenvalues and `ψ̇_i(φ_{i'})`
      (∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).eig i else 0) (Icc s₀ S) ∧
        ∀ i' ∈ centralModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then
            psiDotFn PF (β t) i ((PF.five (β t) ht).phiU i') ((PF.five (β t) ht).phiV i')
            else 0) (Icc s₀ S)) ∧
      -- Continuity of `t ↦ ψ_i(u t, v t)` under pointwise continuity + uniform polynomial envelope
      (∀ (u v : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧
          ContinuousOn (fun t => v t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
        ∀ i ∈ centralModes,
          ContinuousOn (fun t =>
            if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn i (u t) (v t) else 0) (Icc s₀ S)) ∧
      -- Moving-row product rule at interior points `s ∈ (s₀, S)`
      (∀ (s e δ : ℝ) (u v du dv : ℝ → ℝ → ℝ),
        s ∈ Ioo s₀ S → 0 < δ → Icc (s - δ) (s + δ) ⊆ Ioo s₀ S →
        HasDerivAt β (β s * e) s →
        (∀ t ∈ Icc (s - δ) (s + δ), Measurable (u t) ∧ Measurable (v t)) →
        Measurable (du s) → Measurable (dv s) →
        (∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
          HasDerivAt (fun τ => u τ x) (du t x) t ∧ HasDerivAt (fun τ => v τ x) (dv t x) t) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
          |u t x| + |v t x| + |du t x| + |dv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ : βmin ≤ β s), ∀ i ∈ centralModes,
          HasDerivAt (fun t =>
            if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn i (u t) (v t) else 0)
            ((PF.five (β s) hβ).psiFn i (du s) (dv s) + e * psiDotFn PF (β s) i (u s) (v s)) s) ∧
      -- Right-limit preservation at `s₀` for `ψ_i` and `ψ̇_i`
      (∀ (gu gv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
        (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
        (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
          ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ i ∈ centralModes,
          Tendsto (fun t =>
            if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn i (gu t) (gv t) else 0)
            (𝓝[>] s₀) (𝓝 ((PF.five (β s₀) hβ₀).psiFn i (gu s₀) (gv s₀))) ∧
          Tendsto (fun t => psiDotFn PF (β t) i (gu t) (gv t))
            (𝓝[>] s₀) (𝓝 (psiDotFn PF (β s₀) i (gu s₀) (gv s₀))))) ∧
    -- (4) Static profile `β`-continuity & compact-interval polynomial envelopes (`rc9:reg`)
    (∀ (β₁ β₂ : ℝ), βstar ≤ β₁ → β₁ ≤ β₂ →
      (∀ x ≥ 0,
        ContinuousOn (fun β => profF ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => profW ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaV ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refSdotU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refSdotV ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaDotU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaDotV ν β x) (Icc β₁ β₂) ∧
        ∀ i ∈ centralModes,
          ContinuousOn (fun β => if h : βmin ≤ β then (PF.five β h).phiU i x else 0) (Icc β₁ β₂) ∧
          ContinuousOn (fun β => if h : βmin ≤ β then (PF.five β h).phiV i x else 0) (Icc β₁ β₂)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ β ∈ Icc β₁ β₂, ∀ x ≥ 0,
        |profF ν β x| + |profW ν β x| + |profF' ν β x| + |profW' ν β x| +
        |refFaU ν β x| + |refFaV ν β x| + |refSdotU ν β x| + |refSdotV ν β x| +
        |refFaDotU ν β x| + |refFaDotV ν β x| ≤ M * (1 + x) ^ 4 ∧
        ∀ (hβ : βmin ≤ β), ∀ i ∈ centralModes,
          |(PF.five β hβ).phiU i x| + |(PF.five β hβ).phiV i x| ≤ M * (1 + x) ^ 4)

/-- **Lemma `uc8:pairings` (`paper.txt` lines 28015–28029) & `uc8:Fanorm` / profile `X²` bounds
aligned with `PF`** (already proved for the constructed family in
`UC8PairingsFamily.uc8_pairings_family`, `F0Family`, `SdotFamily`, `WdotFamily`, `UC8ProfileLp`;
Track E0 aligns `canonPF` with them). -/
def uc8_pairings_PF {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let xc := cutPoint (-C.K) P
      -- (1) `(uc8:pairD)`
      (∀ (gu gv : ℝ → ℝ) (G : ℝ), 0 ≤ G → Measurable gu → Measurable gv →
        (∀ x ∈ Icc 0 xc, |gu x| ≤ G * μ * P / gwNu a ν x ∧ |gv x| ≤ G * (1 + x ^ 2 / gw a x)) →
        (∀ x ≥ xc, |gu x| + |gv x| ≤ G * P * (1 + x) ^ 4) →
        |S.psiFn .weak gu gv| ≤ N.eval a * G ∧
        |S.psiFn .amp gu gv| ≤ N.eval a * μ * P * G) ∧
      -- (2) `(uc8:pairprofile)`
      (|S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
        |S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β)| ≤ N.eval a * μ * P ^ 2) ∧
      (∀ h : ℝ, |h| ≤ 1 →
        |S.psiFn .amp (fun _ => 0) (fun x => profW ν β x - (calW β + 2 * h))| ≤
          N.eval a * μ * P ^ 2) ∧
      (∀ i ∈ centralModes, |S.psiFn i (refFaU ν β) (refFaV ν β)| ≤ N.eval a * μ * P) ∧
      (∀ h : HSpace a,
        ‖S.psi .weak (R10.burnSource ν D.prof h)‖ ≤ N.eval a / P * ‖h‖ ∧
        ‖S.psi .amp (R10.burnSource ν D.prof h)‖ ≤ N.eval a * μ * ‖h‖) ∧
      -- (3) Profile `X²` bounds & `MemLp` (`uc8:Fanorm`, `fimiv7:P32profiles`)
      (MemLp (fun x => ((refF0U ν β x - refSdotU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       MemLp (fun x => ((-(refSdotV ν β x) : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       MemLp (fun x => ((refFaDotU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       MemLp (fun x => ((refFaDotV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       MemLp (fun x => ((refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       MemLp (fun x => ((refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       MemLp (fun x => ((refF0U ν β x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
       x2Norm a (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) ≤ N.eval a * P ∧
       x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ∧
       x2Norm a (refFaU ν β) (refFaV ν β) ≤ N.eval a * √P)

end Need

/-! ### 2. Pure Calculus, Moving-Barrier & Classical-Derivative Tools -/

section CalculusTools

/-- Convert `HasDerivWithinAt f f' (Icc s₀ s₁) s` to `HasDerivWithinAt f f' (Ici s) s`
whenever `s₀ ≤ s < s₁`. -/
lemma hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc {f : ℝ → ℝ} {f' s₀ s s₁ : ℝ}
    (hs₀ : s₀ ≤ s) (hs₁ : s < s₁) (hd : HasDerivWithinAt f f' (Icc s₀ s₁) s) :
    HasDerivWithinAt f f' (Ici s) s := by
  have hsub : Icc s s₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc hs₀ le_rfl
  have hd' : HasDerivWithinAt f f' (Icc s s₁) s := hd.mono hsub
  have hmem : Icc s s₁ ∈ 𝓝[Ici s] s := by
    rw [mem_nhdsWithin]
    refine ⟨Iio s₁, isOpen_Iio, hs₁, ?_⟩
    intro x hx
    exact ⟨hx.2, hx.1.le⟩
  exact hd'.mono_of_mem_nhdsWithin hmem

/-- **Right derivative at `s₀` from interior derivative + right-limit** (by Mean Value Theorem). -/
lemma hasDerivWithinAt_Ici_of_tendsto_Ioo {f f' : ℝ → ℝ} {s₀ s₁ d : ℝ}
    (h01 : s₀ < s₁) (hcont : ContinuousOn f (Icc s₀ s₁))
    (hderiv : ∀ t ∈ Ioo s₀ s₁, HasDerivAt f (f' t) t)
    (hlim : Tendsto f' (𝓝[>] s₀) (𝓝 d)) :
    HasDerivWithinAt f d (Ici s₀) s₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ici s₀ \ {s₀} = Ioi s₀ := by
    ext x; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, ne_of_gt h⟩⟩
  rw [hdiff]
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hlim ε hε
  refine ⟨min δ₁ (s₁ - s₀), lt_min hδ₁ (sub_pos.mpr h01), ?_⟩
  intro x hx hxdist
  have hx_gt : s₀ < x := mem_Ioi.mp hx
  have hx_le : x < s₁ := by
    have hlt : x - s₀ < s₁ - s₀ := by
      have h1 : |x - s₀| < min δ₁ (s₁ - s₀) := by simpa [Real.dist_eq] using hxdist
      rw [abs_of_pos (sub_pos.mpr hx_gt)] at h1
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    linarith
  have hsub : Icc s₀ x ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hx_le.le
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hx_gt (hcont.mono hsub)
    (fun t ht => hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 hx_le.le⟩)
  have hslope : slope f s₀ x = f' ξ := by
    rw [slope_def_field, hξ_eq]
  rw [hslope]
  refine hδ₁_bd hξ_mem.1 ?_
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
  have h1 : |x - s₀| < min δ₁ (s₁ - s₀) := by simpa [Real.dist_eq] using hxdist
  rw [abs_of_pos (sub_pos.mpr hx_gt)] at h1
  exact lt_trans (sub_lt_sub_right hξ_mem.2 s₀) (lt_of_lt_of_le h1 (min_le_left _ _))

/-- **Moving barrier with interior `Ioo` derivatives and nonincreasing positive radius.**
If `y, r` are continuous on `[s₀, s₁]` and differentiable on `(s₀, s₁)` with `y' = c y + g`,
`0 < r`, `0 ≤ κ`, `r' ≤ 0`, `c ≤ -κ`, `|g| - κ r < r'` on `(s₀, s₁)`, and `|y(s₀)| ≤ r(s₀)`,
then `|y(t)| ≤ r(t)` for all `t ∈ [s₀, s₁]`. -/
lemma moving_barrier_Ioo {y c g κ r r' : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hcontY : ContinuousOn y (Icc s₀ s₁)) (hcontR : ContinuousOn r (Icc s₀ s₁))
    (hy : ∀ t ∈ Ioo s₀ s₁, HasDerivAt y (c t * y t + g t) t)
    (hr : ∀ t ∈ Ioo s₀ s₁, HasDerivAt r (r' t) t)
    (hr0 : ∀ t ∈ Icc s₀ s₁, 0 < r t)
    (hκ0 : ∀ t ∈ Ioo s₀ s₁, 0 ≤ κ t)
    (hr' : ∀ t ∈ Ioo s₀ s₁, r' t ≤ 0)
    (hc : ∀ t ∈ Ioo s₀ s₁, c t ≤ -κ t)
    (hbar : ∀ t ∈ Ioo s₀ s₁, |g t| - κ t * r t < r' t)
    (h0 : |y s₀| ≤ r s₀) : ∀ t ∈ Icc s₀ s₁, |y t| ≤ r t := by
  intro t ht
  by_contra hbad
  push Not at hbad
  have hs₀t : s₀ < t := lt_of_le_of_ne ht.1 (fun heq => by subst heq; linarith)
  let φ : ℝ → ℝ := fun x => y x ^ 2 - r x ^ 2
  have hcontφ : ContinuousOn φ (Icc s₀ t) :=
    ((hcontY.mono (Icc_subset_Icc le_rfl ht.2)).pow 2).sub
      ((hcontR.mono (Icc_subset_Icc le_rfl ht.2)).pow 2)
  have hφ0 : φ s₀ ≤ 0 := by
    have h1 : y s₀ ^ 2 = |y s₀| ^ 2 := (sq_abs _).symm
    have h2 : |y s₀| ^ 2 ≤ r s₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    show y s₀ ^ 2 - r s₀ ^ 2 ≤ 0; linarith
  have hφt : 0 < φ t := by
    have hrt : 0 < r t := hr0 t ht
    have h1 : y t ^ 2 = |y t| ^ 2 := (sq_abs _).symm
    have h2 : r t ^ 2 < |y t| ^ 2 := by nlinarith
    show 0 < y t ^ 2 - r t ^ 2; linarith
  let S : Set ℝ := {x ∈ Icc s₀ t | φ x ≤ 0}
  have hSne : S.Nonempty := ⟨s₀, ⟨le_rfl, hs₀t.le⟩, hφ0⟩
  have hSbdd : BddAbove S := ⟨t, fun x hx => hx.1.2⟩
  have hSclosed : IsClosed S := hcontφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let xs : ℝ := sSup S
  have hxs_mem : xs ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hxs_lt : xs < t := lt_of_le_of_ne hxs_mem.1.2 (fun heq => by
    have := hxs_mem.2; rw [heq] at this; linarith)
  have hφ_pos_after : ∀ ξ ∈ Ioo xs t, 0 < φ ξ := by
    intro ξ hξ
    by_contra hle
    push Not at hle
    have hξS : ξ ∈ S := ⟨⟨le_trans hxs_mem.1.1 hξ.1.le, hξ.2.le⟩, hle⟩
    have hle_sup : ξ ≤ xs := le_csSup hSbdd hξS
    linarith [hξ.1]
  have hsub_xst : Icc xs t ⊆ Icc s₀ t := Icc_subset_Icc hxs_mem.1.1 le_rfl
  let φ' : ℝ → ℝ := fun ξ => 2 * y ξ * (c ξ * y ξ + g ξ) - 2 * r ξ * r' ξ
  have hderivφ : ∀ ξ ∈ Ioo xs t, HasDerivAt φ (φ' ξ) ξ := by
    intro ξ hξ
    have hξIoo : ξ ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt hxs_mem.1.1 hξ.1, lt_of_lt_of_le hξ.2 ht.2⟩
    have h1 : HasDerivAt (fun x => y x ^ 2) (2 * y ξ ^ 1 * (c ξ * y ξ + g ξ)) ξ := by
      simpa using (hy ξ hξIoo).fun_pow 2
    have h2 : HasDerivAt (fun x => r x ^ 2) (2 * r ξ ^ 1 * r' ξ) ξ := by
      simpa using (hr ξ hξIoo).fun_pow 2
    refine (h1.sub h2).congr_deriv ?_
    simp only [φ', pow_one]
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hxs_lt (hcontφ.mono hsub_xst) hderivφ
  have hφ'_pos : 0 < φ' ξ := by
    rw [hξ_eq]
    exact div_pos (by linarith [hxs_mem.2]) (sub_pos.mpr hxs_lt)
  have hξIoo : ξ ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt hxs_mem.1.1 hξ_mem.1, lt_of_lt_of_le hξ_mem.2 ht.2⟩
  have hξIcc : ξ ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hξIoo
  have hrξ : 0 < r ξ := hr0 ξ hξIcc
  have hφξ : 0 < φ ξ := hφ_pos_after ξ hξ_mem
  have hy_gt_r : r ξ < |y ξ| := by
    have h1 : r ξ ^ 2 < |y ξ| ^ 2 := by
      have : y ξ ^ 2 = |y ξ| ^ 2 := (sq_abs _).symm
      show r ξ ^ 2 < |y ξ| ^ 2; linarith [show 0 < y ξ ^ 2 - r ξ ^ 2 from hφξ]
    nlinarith [abs_nonneg (y ξ)]
  have hcy : c ξ * y ξ ^ 2 ≤ -(κ ξ * |y ξ| * r ξ) := by
    have h1 : c ξ * y ξ ^ 2 ≤ (-κ ξ) * y ξ ^ 2 :=
      mul_le_mul_of_nonneg_right (hc ξ hξIoo) (sq_nonneg _)
    have h2 : κ ξ * (|y ξ| * r ξ) ≤ κ ξ * (|y ξ| * |y ξ|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_gt_r.le (abs_nonneg _)) (hκ0 ξ hξIoo)
    have h3 : |y ξ| * |y ξ| = y ξ ^ 2 := by rw [← sq, sq_abs]
    rw [h3] at h2
    calc c ξ * y ξ ^ 2 ≤ (-κ ξ) * y ξ ^ 2 := h1
      _ = -(κ ξ * y ξ ^ 2) := by ring
      _ ≤ -(κ ξ * (|y ξ| * r ξ)) := by linarith
      _ = -(κ ξ * |y ξ| * r ξ) := by ring
  have hgy : y ξ * g ξ ≤ |y ξ| * |g ξ| := by
    calc y ξ * g ξ ≤ |y ξ * g ξ| := le_abs_self _
      _ = |y ξ| * |g ξ| := abs_mul _ _
  have hbar' : |y ξ| * (|g ξ| - κ ξ * r ξ) < |y ξ| * r' ξ :=
    mul_lt_mul_of_pos_left (hbar ξ hξIoo) (lt_trans hrξ hy_gt_r)
  have hr'le : |y ξ| * r' ξ ≤ r ξ * r' ξ := by
    have hneg : 0 ≤ -r' ξ := by linarith [hr' ξ hξIoo]
    have := mul_le_mul_of_nonneg_right hy_gt_r.le hneg
    linarith
  have hφ'_neg : φ' ξ < 0 := by
    show 2 * y ξ * (c ξ * y ξ + g ξ) - 2 * r ξ * r' ξ < 0
    have e1 : 2 * y ξ * (c ξ * y ξ + g ξ) = 2 * (c ξ * y ξ ^ 2 + y ξ * g ξ) := by ring
    linarith
  linarith

/-- **Time-dependent weak trap with interior `Ioo` derivatives.**
If `y' = c y + g` on `(s₀, s₁)` with `c ≤ -κ < 0` and `|g| ≤ κ B`, then `|y| ≤ max |y(s₀)| B`
on `[s₀, s₁]`. -/
lemma weak_trap_Ioo {y c g κ : ℝ → ℝ} {s₀ s₁ B : ℝ}
    (hcontY : ContinuousOn y (Icc s₀ s₁))
    (hy : ∀ t ∈ Ioo s₀ s₁, HasDerivAt y (c t * y t + g t) t)
    (hκ : ∀ t ∈ Ioo s₀ s₁, 0 < κ t)
    (hc : ∀ t ∈ Ioo s₀ s₁, c t ≤ -κ t)
    (hg : ∀ t ∈ Ioo s₀ s₁, |g t| ≤ κ t * B) :
    ∀ t ∈ Icc s₀ s₁, |y t| ≤ max |y s₀| B := by
  intro t ht
  have hM0 : 0 ≤ max |y s₀| B := le_trans (abs_nonneg _) (le_max_left _ _)
  have hBM : B ≤ max |y s₀| B := le_max_right _ _
  have hy0 : |y s₀| ≤ max |y s₀| B := le_max_left _ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine moving_barrier_Ioo (r := fun _ => max |y s₀| B + ε) (r' := fun _ => 0) (κ := κ)
    hcontY continuousOn_const hy (fun _ _ => hasDerivAt_const _ _)
    (fun _ _ => by linarith) (fun x hx => (hκ x hx).le) (fun _ _ => le_rfl) hc
    (fun x hx => ?_) (by linarith) t ht
  have hκx := hκ x hx
  have hgx := hg x hx
  have h1 : κ x * B < κ x * (max |y s₀| B + ε) :=
    mul_lt_mul_of_pos_left (by linarith) hκx
  linarith

/-- An admissible datum is `C1Data` with its derivative. -/
lemma c1Data_of_isAdmissibleDatum {φ : ℝ → ℝ} (hφ : IsAdmissibleDatum φ) :
    ∃ M₀ M₁ : ℝ, C1Data M₀ M₁ φ (deriv φ) := by
  have hcont0 : Continuous φ := hφ.smooth.continuous
  have hcont1 : Continuous (deriv φ) := (hφ.smooth.continuous_deriv (by simp))
  have hcs1 : HasCompactSupport (deriv φ) := hφ.compactSupport.deriv
  obtain ⟨M₀, hM₀⟩ := hcont0.bounded_above_of_compact_support hφ.compactSupport
  obtain ⟨M₁, hM₁⟩ := hcont1.bounded_above_of_compact_support hcs1
  refine ⟨max M₀ 0, max M₁ 0, hcont0, fun x => (hφ.smooth.differentiable (by simp) x).hasDerivAt,
    hcont1, fun x => ?_, fun x => ?_⟩
  · have := hM₀ x; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
  · have := hM₁ x; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)

/-- Single-component helper for `dSpace_cont_zero_of_admissible`. -/
lemma dSpace_cont_zero_of_duhamel {d τ' M Mf Kr M₀ M₁ : ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {φ₀ φ₀' : ℝ → ℝ} (hd : 0 < d) (hτ'0 : 0 < τ')
    (hD : DuhamelHyp d τ' M Mf u h) (hsrc : SourceHyp τ' Kr h)
    (hu0 : ∀ x, u 0 x = φ₀ x) (hC : C1Data M₀ M₁ φ₀ φ₀') :
    ContinuousOn (Function.uncurry (dSpace u)) (Icc 0 τ' ×ˢ univ) := by
  let clamp : ℝ → ℝ := fun s => max 0 (min s τ')
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s, clamp s ∈ Icc 0 τ' := fun s =>
    ⟨le_max_left _ _, max_le hτ'0.le (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc 0 τ', clamp s = s := fun s hs => by
    simp only [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let hext : ℝ → ℝ → ℝ := fun s y => h (clamp s) y
  have hG : GSource Kr hext :=
    ⟨hsrc.cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hclamp_mem p.1, mem_univ p.2⟩),
     fun s y => hsrc.bdd (clamp s) (hclamp_mem s) y⟩
  have hC0 : C1Data M₀ M₁ (u 0) φ₀' := by
    have heq : u 0 = φ₀ := funext hu0
    rwa [heq]
  have hduh_eq : ∀ t ∈ Icc 0 τ', ∀ x, duhOpX d hext t x = duhOpX d h t x := by
    intro t ht x; unfold duhOpX
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hcl : clamp s = s := hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩
    have hfn : hext s = h s := funext fun y => by simp [hext, hcl]
    rw [hfn]
  have hcont : Continuous (fun p : ℝ × ℝ => freeEvol d φ₀' p.1 p.2 + duhOpX d hext p.1 p.2) :=
    (freeEvol_continuous hd hC.derivCB).add (duhOpX_continuous hd hG)
  refine hcont.continuousOn.congr fun ⟨t, x⟩ hp => ?_
  rcases eq_or_lt_of_le hp.1.1 with h0 | hpos
  · have ht0 : t = 0 := h0.symm
    subst ht0
    simp only [Function.uncurry_apply_pair, dSpace]
    have heq : u 0 = φ₀ := funext hu0
    rw [heq, (hC.deriv x).deriv, freeEvol_of_nonpos le_rfl, duhOpX_nonpos hd.le le_rfl, add_zero]
  · simp only [Function.uncurry_apply_pair, dSpace]
    rw [(hD.hasDerivAt_x hsrc hC0 hpos hp.1.2 x).deriv, freeEvol_of_pos hpos, hduh_eq t hp.1 x]

/-- For a bounded classical solution with admissible initial data `(F₀, T₀)`, the spatial
derivatives `dSpace F, dSpace T` are jointly continuous up to `τ = 0` on `[0, τ'] × ℝ`. -/
lemma dSpace_cont_zero_of_admissible {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} (hν : 0 < ν) (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T)
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀)
    {τ' : ℝ} (hτ'0 : 0 < τ') (hτ' : τ' < τmax) :
    ContinuousOn (Function.uncurry (dSpace F)) (Icc 0 τ' ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dSpace T)) (Icc 0 τ' ×ˢ univ) := by
  obtain ⟨MF0, MF1, hCF⟩ := c1Data_of_isAdmissibleDatum hF₀
  obtain ⟨MT0, MT1, hCT⟩ := c1Data_of_isAdmissibleDatum hT₀
  have hgc : Continuous (expPow ρ) := by unfold expPow; fun_prop
  obtain ⟨MF, MfF, hDF⟩ := hsol.duhamelHyp_F0 hν hgc hτ'0 hτ'
  obtain ⟨MT, MfT, hDT⟩ := hsol.duhamelHyp_T0 hgc hτ'0 hτ'
  obtain ⟨Mb, hMb⟩ := hsol.bounded τ' ⟨hτ'0.le, hτ'⟩
  have hKreact : ∃ K ≥ 0, ∀ s ∈ Icc 0 τ', ∀ y, |F s y * expPow ρ (T s y)| ≤ K := by
    obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc Mb
    refine ⟨|Mb| * G, mul_nonneg (abs_nonneg _) hG0, fun s hs y => ?_⟩
    obtain ⟨h1, h2⟩ := hMb s hs y
    rw [abs_mul]
    exact mul_le_mul (h1.trans (le_abs_self _)) (hG _ h2) (abs_nonneg _) (abs_nonneg _)
  obtain ⟨Kr, _, hKr⟩ := hKreact
  have hsrcT : SourceHyp τ' Kr (fun s y => F s y * expPow ρ (T s y)) :=
    ⟨hsol.react_cont hgc hτ', hKr⟩
  have hsrcF : SourceHyp τ' Kr (fun s y => -(F s y * expPow ρ (T s y))) :=
    ⟨(hsol.react_cont hgc hτ').neg, fun s hs y => by rw [abs_neg]; exact hKr s hs y⟩
  exact ⟨dSpace_cont_zero_of_duhamel hν hτ'0 hDF hsrcF hsol.initial_F hCF,
    dSpace_cont_zero_of_duhamel one_pos hτ'0 hDT hsrcT hsol.initial_T hCT⟩

end CalculusTools

/-! ### 3. Canonical Profile & Chart-Scale Engine -/

section ProfileAndChartScales

lemma pExp_gt_one {ρ : ℕ} (hρ : 2 ≤ ρ) : 1 < pExp ρ := by
  unfold pExp
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  rw [one_lt_div (by linarith)]
  linarith

lemma ouW_eq_gw (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; congr 1; ring

/-- Standard large-`β` scalar profile bounds and derivatives for `(refA, refP, refMu)`
(proved directly from `ColdDepthFacts.cold_facts`, `AmpGamma.fixedCut_sharp`, `Pstar_bounds`,
`assembled_mu`, and `hasDerivAt_Pstar`, with zero `Need.*`). -/
lemma ref_profile_scales {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β ≥ β₁,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      50000 ≤ a ∧ Real.log β ≤ a ∧ a ≤ 3 * Real.log β ∧ 10 ^ 6 ≤ Real.log β ∧
      10 ^ 8 ≤ P ∧ β ≤ P ∧ P ≤ 2 * β * a ∧ Real.exp (a / 2) ≤ P ∧
      P ≤ 4 * √a * Real.exp (a / 2) ∧ Real.log P ≤ a ∧
      0 < μ ∧ μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) ∧
      μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 ∧
      (∃ a' : ℝ, HasDerivAt (refA ν) a' β ∧ 9 / 5 ≤ β * a' ∧ β * a' ≤ 11 / 5 ∧
        |β * a' - 2| ≤ 4 * 10 ^ 4 / a) ∧
      (∃ P' : ℝ, HasDerivAt (refP ν) P' β ∧ |β * P'| ≤ 3 * P ∧
        |β * P' / P - 1| ≤ 4 * 10 ^ 4 / a) := by
  have hνIcc : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βc, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βs, hsharp⟩ := fixedCut_sharp canonColdFamily
  obtain ⟨βm, hmu_asm⟩ := assembled_mu canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  -- For large `β`, `10^34 * (log β + 1)^7 / β ≤ 1 / (3 * log β)` (so `vErr β ≤ 4 * 10^4 / a`)
  have hv_small : ∀ᶠ β : ℝ in atTop,
      10 ^ 34 * (Real.log β + 1) ^ 7 / β ≤ 1 / (3 * Real.log β) := by
    have ht : Tendsto (fun β : ℝ => 3 * Real.log β * (10 ^ 34 * (Real.log β + 1) ^ 7 / β)) atTop (𝓝 0) := by
      have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).const_mul
        (3 * 10 ^ 34 * 2 ^ 7 : ℝ)
      rw [mul_zero] at hl
      refine squeeze_zero' ?_ ?_ hl
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        have := Real.log_nonneg hβ; positivity
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with β hβ
        have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos 1) hβ
        have hl1 : 1 ≤ Real.log β := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hβ
        have hp : (Real.log β + 1) ^ 7 ≤ 2 ^ 7 * Real.log β ^ 7 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 7
        have h8 : Real.log β * Real.log β ^ 7 = Real.log β ^ 8 := by ring
        calc 3 * Real.log β * (10 ^ 34 * (Real.log β + 1) ^ 7 / β)
            ≤ 3 * Real.log β * (10 ^ 34 * (2 ^ 7 * Real.log β ^ 7) / β) := by gcongr
          _ = 3 * 10 ^ 34 * 2 ^ 7 * (Real.log β ^ 8 / (1 * β + 0)) := by
              rw [← h8]; ring
    filter_upwards [ht.eventually (gt_mem_nhds one_pos), eventually_gt_atTop (1 : ℝ)] with β hβ1 hβgt
    have hlogpos : 0 < Real.log β := Real.log_pos hβgt
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log β)]
    linarith
  obtain ⟨βv, hβv⟩ := eventually_atTop.mp hv_small
  let β₁ : ℝ := max (max (max βc βs) (max βm βZ)) (max βv 2)
  refine ⟨β₁, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (le_trans (le_max_right _ _) (le_max_right _ _)), fun β hβ => ?_⟩
  have hβc : βc ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβs : βs ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβm : βm ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβv' : βv ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have CF := hcold β hβc ν hνIcc
  obtain ⟨a', z', μ', ha', _, _, _, _, ha'err, _, _⟩ := hsharp β hβs ν hνIcc
  obtain ⟨hy, _⟩ := hZ β hβZ ν hνIcc
  have hμ_est := hmu_asm β hβm ν hνIcc _ hy
  have ha_eq : refA ν β = famA canonK canonK' ν β := rfl
  have hP_eq : refP ν β = Pstar (famA canonK canonK' ν β) := rfl
  have hμ_eq : refMu ν β = famMu canonK canonK' ν β := rfl
  have ha0 : 0 < refA ν β := by linarith [CF.ha]
  have hP0 : 0 < refP ν β := by linarith [CF.hPb]
  have hPb_up : refP ν β ≤ 4 * √(refA ν β) * Real.exp (refA ν β / 2) :=
    (Pstar_bounds (by linarith [CF.ha])).2
  have hlogpos : 0 < Real.log β := by linarith [CF.hlogβ]
  -- `vErr β ≤ 4 * 10^4 / a`
  have hvErr_le : vErr β ≤ 4 * 10 ^ 4 / refA ν β := by
    unfold vErr
    have h1 : 10 ^ 34 * (Real.log β + 1) ^ 7 / β ≤ 1 / (3 * Real.log β) := hβv β hβv'
    have h2 : 1 / (3 * Real.log β) ≤ 1 / refA ν β :=
      div_le_div_of_nonneg_left (by norm_num) ha0 CF.halog
    have h3 : 10 ^ 4 / Real.log β ≤ 3 * 10 ^ 4 / refA ν β := by
      rw [div_le_div_iff₀ hlogpos ha0]
      nlinarith [CF.halog]
    have h4 : 1 / refA ν β ≤ 10 ^ 4 / refA ν β := by
      exact div_le_div_of_nonneg_right (by norm_num) ha0.le
    have hsum : 3 * 10 ^ 4 / refA ν β + 10 ^ 4 / refA ν β = 4 * 10 ^ 4 / refA ν β := by ring
    linarith
  -- `μ * P^{1/ν} ≤ 1024 * a^3`
  have hμPL : refMu ν β * refP ν β ^ (1 / ν) ≤ 1024 * refA ν β ^ 3 := by
    set a := refA ν β
    set P := refP ν β
    set μ := refMu ν β
    set M := a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))
    have h5 : 5 / a ≤ 1 := by rw [div_le_one ha0]; linarith [CF.ha]
    have hμ2 : μ ≤ 2 * M := by
      have hsub := (abs_le.mp hμ_est).2
      change μ - M ≤ 5 / a * M at hsub
      have hM0 : 0 ≤ M := by positivity
      nlinarith
    have hsq : √(2 * a / (Real.pi * ν)) ≤ 2 * √a := by
      have hπ := Real.pi_gt_three
      have h1 : 2 * a / (Real.pi * ν) ≤ 4 * a := by
        rw [div_le_iff₀ (by positivity)]
        have hπν : 3 / 2 ≤ Real.pi * ν := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hπν ha0.le]
      calc √(2 * a / (Real.pi * ν)) ≤ √(4 * a) := Real.sqrt_le_sqrt h1
        _ = 2 * √a := by
          rw [show (4 : ℝ) * a = 2 ^ 2 * a by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
    have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
    have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
    have hPpow : P ^ (1 / ν) ≤ (4 * √a) ^ (1 / ν) * Real.exp (a / (2 * ν)) := by
      have h1 : P ^ (1 / ν) ≤ (4 * √a * Real.exp (a / 2)) ^ (1 / ν) :=
        Real.rpow_le_rpow hP0.le hPb_up (by positivity)
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul] at h1
      have e : a / 2 * (1 / ν) = a / (2 * ν) := by ring
      rwa [e] at h1
    have h4a : (4 * √a) ^ (1 / ν) ≤ (4 * √a) ^ (2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le ?_ hL2
      have : (1 : ℝ) ≤ √a := by rw [Real.le_sqrt' one_pos]; linarith [CF.ha]
      linarith
    have h4a' : (4 * √a) ^ (2 : ℝ) = 16 * a := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
        Real.sq_sqrt ha0.le]; ring
    have hexp1 : Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hMle : 2 * M ≤ 4 * a * √a * Real.exp (-(a / (2 * ν))) := by
      have h1 : 2 * M = (2 * a * √(2 * a / (Real.pi * ν))) * Real.exp (-(a / (2 * ν))) := by
        simp only [M]; ring
      rw [h1]
      have h2 : 2 * a * √(2 * a / (Real.pi * ν)) ≤ 4 * a * √a := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * a)
        linarith
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hsa_le : √a ≤ a := by
      rw [Real.sqrt_le_left ha0.le]
      have ha1 : 1 ≤ a := by linarith [show 50000 ≤ a from CF.ha]
      have hsq' : a * 1 ≤ a * a := mul_le_mul_of_nonneg_left ha1 ha0.le
      rw [mul_one, ← sq] at hsq'; exact hsq'
    calc μ * P ^ (1 / ν)
        ≤ (4 * a * √a * Real.exp (-(a / (2 * ν)))) *
            ((16 * a) * Real.exp (a / (2 * ν))) :=
          mul_le_mul (hμ2.trans hMle) (hPpow.trans (mul_le_mul_of_nonneg_right (h4a.trans_eq h4a')
            (Real.exp_pos _).le)) (by positivity) (by positivity)
      _ = 64 * a ^ 2 * √a * (Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν))) := by ring
      _ = 64 * a ^ 2 * √a := by rw [hexp1, mul_one]
      _ ≤ 64 * a ^ 2 * a := mul_le_mul_of_nonneg_left hsa_le (by positivity)
      _ = 64 * a ^ 3 := by ring
      _ ≤ 1024 * a ^ 3 := by linarith [pow_nonneg ha0.le 3]
  -- Derivative of `refA` and `refP`
  obtain ⟨a'c, hda'c, ha1c, ha2c⟩ := CF.hda
  have ha'_eq : a' = a'c := ha'.unique hda'c
  subst ha'_eq
  have hPderiv : HasDerivAt (refP ν)
      ((refP ν β * (1 / 2 + 1 / (2 * refA ν β)) + 1) * a') β :=
    (hasDerivAt_Pstar ha0).comp β ha'
  obtain ⟨P'c, hdP'c, hP'b⟩ := CF.hdP
  have hP'_eq : (refP ν β * (1 / 2 + 1 / (2 * refA ν β)) + 1) * a' = P'c := hPderiv.unique hdP'c
  have hPerr : |β * ((refP ν β * (1 / 2 + 1 / (2 * refA ν β)) + 1) * a') / refP ν β - 1| ≤
      4 * 10 ^ 4 / refA ν β := by
    have hsplit : β * ((refP ν β * (1 / 2 + 1 / (2 * refA ν β)) + 1) * a') / refP ν β - 1 =
        (β * a' - 2) / 2 + (β * a') * (1 / (2 * refA ν β) + 1 / refP ν β) := by
      field_simp [hP0.ne', ha0.ne']; ring
    rw [hsplit]
    have h1 : |(β * a' - 2) / 2| ≤ 2 * 10 ^ 4 / refA ν β := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbd := ha'err.trans hvErr_le
      have he : 4 * 10 ^ 4 / refA ν β / 2 = 2 * 10 ^ 4 / refA ν β := by ring
      linarith [div_le_div_of_nonneg_right hbd (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : |(β * a') * (1 / (2 * refA ν β) + 1 / refP ν β)| ≤ 5 / refA ν β := by
      have hba_pos : 0 ≤ β * a' := by linarith
      rw [abs_mul, abs_of_nonneg hba_pos, abs_of_pos (by positivity)]
      have hPa : refA ν β ≤ refP ν β := by
        have h1 : refA ν β ≤ 3 * Real.log β := CF.halog
        have h2 : 3 * Real.log β ≤ β := by
          have hβ100 : 100 ≤ β := by
            have h1 : (100 : ℝ) ≤ Real.exp 6 := by
              have := exp_nat_ge 6; norm_num at this ⊢; linarith
            have h2 : Real.exp 6 ≤ Real.exp (Real.log β) :=
              Real.exp_le_exp.mpr (by linarith [CF.hlogβ])
            rw [Real.exp_log (by linarith [CF.hβ])] at h2
            linarith
          have hlog6 : Real.log (β / 6) ≤ β / 6 - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
          have hdiv6 : Real.log (β / 6) = Real.log β - Real.log 6 :=
            Real.log_div (by linarith) (by norm_num)
          have hl6 : Real.log 6 ≤ 5 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
          linarith
        linarith [CF.hPβ]
      have hinv : 1 / refP ν β ≤ 1 / refA ν β :=
        div_le_div_of_nonneg_left zero_le_one ha0 hPa
      have hsum : 1 / (2 * refA ν β) + 1 / refP ν β ≤ 3 / (2 * refA ν β) := by
        have e : 1 / refA ν β = 2 / (2 * refA ν β) := by ring
        have e2 : 1 / (2 * refA ν β) + 2 / (2 * refA ν β) = 3 / (2 * refA ν β) := by ring
        linarith
      calc β * a' * (1 / (2 * refA ν β) + 1 / refP ν β)
          ≤ (11 / 5) * (3 / (2 * refA ν β)) :=
            mul_le_mul ha2c hsum (by positivity) (by norm_num)
        _ ≤ 5 / refA ν β := by
            rw [show (11 / 5 : ℝ) * (3 / (2 * refA ν β)) = (33 / 10) / refA ν β by ring]
            exact div_le_div_of_nonneg_right (by norm_num) ha0.le
    calc |(β * a' - 2) / 2 + β * a' * (1 / (2 * refA ν β) + 1 / refP ν β)|
        ≤ |(β * a' - 2) / 2| + |β * a' * (1 / (2 * refA ν β) + 1 / refP ν β)| := abs_add_le _ _
      _ ≤ 2 * 10 ^ 4 / refA ν β + 5 / refA ν β := add_le_add h1 h2
      _ ≤ 4 * 10 ^ 4 / refA ν β := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) ha0.le
  refine ⟨CF.ha, CF.hloga, CF.halog, CF.hlogβ, CF.hPb, CF.hPβ, CF.hPβa, CF.hexpP, hPb_up,
    CF.hlogP, CF.hmu, CF.hmuP, hμPL, ⟨a', ha', ha1c, ha2c, ha'err.trans hvErr_le⟩,
    ⟨_, hPderiv, hP'_eq ▸ hP'b, hPerr⟩⟩

/-- For any `p : PosPoly` and `α > 0`, `p.eval (refA ν β) * β ^ (-α) → 0` as `β → ∞`. -/
lemma poly_rpow_neg_tendsto {ν α : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hα : 0 < α)
    (p : PosPoly) :
    Tendsto (fun β : ℝ => p.eval (refA ν β) * β ^ (-α)) atTop (𝓝 0) := by
  obtain ⟨β₁, hβ₁, hsc⟩ := ref_profile_scales hν1 hν2
  -- `p.eval (3 * log β) ≤ C * (log β)^d` for large `β`
  let C : ℝ := ∑ k ∈ Finset.range (p.deg + 1), p.coeff k * (3 : ℝ) ^ k
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => mul_nonneg (p.nonneg k) (by positivity)
  have hlog_lim : Tendsto (fun β : ℝ => C * (Real.log β ^ p.deg * β ^ (-α))) atTop (𝓝 0) := by
    cases hd : p.deg with
    | zero =>
      have ht : Tendsto (fun β : ℝ => C * (1 * β ^ (-α))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
      exact ht.congr fun β => by simp
    | succ d =>
      have h0 := (isLittleO_log_rpow_atTop (show 0 < α / (((d + 1 : ℕ) : ℝ) + 1) by positivity)).tendsto_div_nhds_zero
      have h1 : Tendsto (fun β : ℝ => (Real.log β / β ^ (α / (((d + 1 : ℕ) : ℝ) + 1))) ^ (d + 1)) atTop (𝓝 0) := by
        simpa [zero_pow (Nat.succ_ne_zero d)] using h0.pow (d + 1)
      have ht : Tendsto (fun β : ℝ => C * (Real.log β / β ^ (α / (((d + 1 : ℕ) : ℝ) + 1))) ^ (d + 1))
          atTop (𝓝 0) := by simpa [mul_zero] using h1.const_mul C
      refine squeeze_zero' ?_ ?_ ht
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
        have := Real.log_nonneg hβ; positivity
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with β hβ
        have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos 1) hβ
        have hβ1' : 1 ≤ β := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hβ
        have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ1'
        rw [div_pow, ← Real.rpow_natCast (β ^ _), ← Real.rpow_mul hβ0.le, div_eq_mul_inv,
          ← Real.rpow_neg hβ0.le]
        have hexp : -α ≤ -(α / (((d + 1 : ℕ) : ℝ) + 1) * ((d + 1 : ℕ) : ℝ)) := by
          have hdpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
          have hlt : ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hdpos]; linarith
          have hmul : α * (((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) ≤ α * 1 :=
            mul_le_mul_of_nonneg_left hlt hα.le
          have e : α / (((d + 1 : ℕ) : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) =
              α * (((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) := by ring
          linarith
        have hrp := Real.rpow_le_rpow_of_exponent_le hβ1' hexp
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp (pow_nonneg hlog0 _)) hC0
  refine squeeze_zero' ?_ ?_ hlog_lim
  · filter_upwards [eventually_ge_atTop β₁] with β hβ
    have ha0 : 0 ≤ refA ν β := by linarith [(hsc β hβ).1]
    have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβ₁ hβ)
    exact mul_nonneg (p.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
  · filter_upwards [eventually_ge_atTop (max β₁ (Real.exp 1))] with β hβ
    have hβ1' : β₁ ≤ β := le_trans (le_max_left _ _) hβ
    have hβe : Real.exp 1 ≤ β := le_trans (le_max_right _ _) hβ
    have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos 1) hβe
    have hl1 : 1 ≤ Real.log β := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hβe
    have ha3 : refA ν β ≤ 3 * Real.log β := (hsc β hβ1').2.2.1
    have ha0 : 0 ≤ refA ν β := by linarith [(hsc β hβ1').1]
    have hpe : p.eval (refA ν β) ≤ C * Real.log β ^ p.deg := by
      have h1 : p.eval (refA ν β) ≤ p.eval (3 * Real.log β) := p.eval_mono ha0 ha3
      refine h1.trans ?_
      unfold PosPoly.eval C
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_pow, mul_assoc]
      have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : Real.log β ^ k ≤ Real.log β ^ p.deg := pow_le_pow_right₀ hl1 hk_le
      have hc0 : 0 ≤ p.coeff k * (3 : ℝ) ^ k := mul_nonneg (p.nonneg k) (by positivity)
      calc p.coeff k * (3 ^ k * Real.log β ^ k) = (p.coeff k * 3 ^ k) * Real.log β ^ k := by ring
        _ ≤ (p.coeff k * 3 ^ k) * Real.log β ^ p.deg := mul_le_mul_of_nonneg_left hpow hc0
        _ = p.coeff k * (3 ^ k * Real.log β ^ p.deg) := by ring
    calc p.eval (refA ν β) * β ^ (-α) ≤ (C * Real.log β ^ p.deg) * β ^ (-α) :=
          mul_le_mul_of_nonneg_right hpe (Real.rpow_nonneg hβ0.le _)
      _ = C * (Real.log β ^ p.deg * β ^ (-α)) := by ring

/-- `p.eval (refA ν β) * β ^ (-α) ≤ c` eventually for any `p : PosPoly`, `α > 0`, `c > 0`. -/
lemma eventually_poly_rpow_neg_le {ν α c : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hα : 0 < α) (hc : 0 < c) (p : PosPoly) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, p.eval (refA ν β) * β ^ (-α) ≤ c := by
  have ht := (poly_rpow_neg_tendsto hν1 hν2 hα p).eventually (gt_mem_nhds hc)
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp ht
  exact ⟨β₀, fun β hβ => (hβ₀ β hβ).le⟩

set_option maxHeartbeats 600000 in
/-- **Explicit chart-speed bounds** along `ChartGaugeH1On` with constants `c_e, C_e, C_eP`
depending ONLY on `(ρ, Kminus, Kplus)` (INDEPENDENT of `M₀, Ng, sp`)! -/
lemma chart_speed_bounds_explicit {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) :
    let c_e : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ
    let C_e : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ
    let C_eP : ℝ := 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ
    0 < c_e ∧ 0 < C_e ∧ 0 < C_eP ∧
    ∃ β₁ : ℝ, 1 < β₁ ∧
      ∀ (y : ChartTraj) (I : Set ℝ) (s₀ s : ℝ),
        ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y I s₀ s →
        ∀ t ∈ Icc s₀ s, β₁ ≤ y.β t →
          let yt := y.state t
          let a := yt.a ν
          let P := yt.P ν
          let B := yt.B ρ
          let e := yt.speedE ν ρ
          let Δ := deltaScale M₀ ρ a (y.β t)
          |y.h t| ≤ 1 / 4 ∧ 1 / 2 ≤ yt.A ∧ yt.A ≤ 2 ∧
          (y.β t / ((ρ : ℝ) * Kplus)) ^ pExp ρ ≤ B ∧
          B ≤ (y.β t / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ ∧
          c_e * a * (y.β t) ^ (-pExp ρ) ≤ e ∧
          e ≤ C_e * a * (y.β t) ^ (-pExp ρ) ∧
          e * P ≤ C_eP * a ^ 2 * Δ / M₀.eval a := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp0 : 0 < pExp ρ := by linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hν0 : 0 < ν := by linarith
  have hinv_eq : ν⁻¹ = 1 / ν := one_div ν |>.symm
  dsimp only
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν1 hν2
  -- Thresholds for `Ng * M₀ * β^{1-p} ≤ 1/4`, `p B μ ≤ a`, and `2 𝒲̇ ≤ p B`
  obtain ⟨βh, hβh⟩ := eventually_poly_rpow_neg_le hν1 hν2 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 4)
    (Ng.mul M₀)
  have hαμ : 0 < 1 / ν - pExp ρ := by linarith [hinv_eq]
  let CμB : ℝ := pExp ρ * ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ) * (16 * Real.exp 7)
  have hCμB : 0 < CμB := by positivity
  obtain ⟨βμ, hβμ⟩ := eventually_poly_rpow_neg_le hν1 hν2 hαμ (inv_pos.mpr hCμB)
    (PosPoly.oneAddPow 1 one_pos 2)
  let CB : ℝ := pExp ρ * ((ρ : ℝ) * Kplus) ^ (-pExp ρ)
  have hCB : 0 < CB := by positivity
  obtain ⟨βW, hβW⟩ := eventually_poly_rpow_neg_le hν1 hν2 hp0 (show 0 < CB / 8 by positivity)
    (PosPoly.const 1 one_pos)
  let β₁ : ℝ := max (max βsc βh) (max βμ (max βW 2))
  refine ⟨β₁, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))), ?_⟩
  intro y I s₀ s hH1 t ht hβt
  have hβsc' : βsc ≤ y.β t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβt
  have hβh' : βh ≤ y.β t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβt
  have hβμ' : βμ ≤ y.β t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβt
  have hβW' : βW ≤ y.β t := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβt
  have hβ2 : 2 ≤ y.β t := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβt
  have hβpos : 0 < y.β t := by linarith
  obtain ⟨hKlo, hKhi, _, _, hgauge⟩ := hH1 t ht
  obtain ⟨ha50, hloga, ha3, hlog6, hP8, hPβ, hP2, _, _, _, hμ0, hμP, _, _, _⟩ := hsc (y.β t) hβsc'
  have ha0 : 0 < (y.state t).a ν := by show 0 < refA ν (y.β t); linarith
  -- `|y.h t| ≤ 1/4`
  have hh14 : |y.h t| ≤ 1 / 4 := by
    have h1 : |y.h t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      have hg' : |(y.state t).b| + |y.h t| + |y.cVelOn ν I t| ≤
          Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := hgauge
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν I t)]
    refine h1.trans ?_
    unfold deltaScale
    have e : Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * y.β t ^ (1 - pExp ρ)) =
        (Ng.mul M₀).eval (refA ν (y.β t)) * y.β t ^ (-(pExp ρ - 1)) := by
      rw [PosPoly.eval_mul, mul_assoc, show 1 - pExp ρ = -(pExp ρ - 1) by ring]
    rw [e]
    exact hβh (y.β t) hβh'
  -- `1/2 ≤ A ≤ 2`
  have hAlo : 1 / 2 ≤ (y.state t).A := by
    unfold ChartState.A
    have h1 : -(1 / 2 : ℝ) ≤ 2 * y.h t := by linarith [(abs_le.mp hh14).1]
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hAhi : (y.state t).A ≤ 2 := by
    unfold ChartState.A
    have h1 : 2 * y.h t ≤ 1 / 2 := by linarith [(abs_le.mp hh14).2]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans h2
  -- Bounds on `B = (β / (ρ K))^p`
  have hKpos : 0 < y.K t := by linarith
  have hBlo : (y.β t / ((ρ : ℝ) * Kplus)) ^ pExp ρ ≤ (y.state t).B ρ := by
    unfold ChartState.B chartB
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    exact div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 hKpos) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
  have hBhi : (y.state t).B ρ ≤ (y.β t / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ := by
    unfold ChartState.B chartB
    refine Real.rpow_le_rpow (div_nonneg hβpos.le (mul_pos hρ0 hKpos).le) ?_ hp0.le
    exact div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 (by positivity)) (mul_le_mul_of_nonneg_left hKlo hρ0.le)
  have hBlo_fac : ((ρ : ℝ) * Kplus) ^ (-pExp ρ) * (y.β t) ^ pExp ρ ≤ (y.state t).B ρ := by
    refine le_trans ?_ hBlo
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  have hBhi_fac : (y.state t).B ρ ≤ ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ) * (y.β t) ^ pExp ρ := by
    refine hBhi.trans ?_
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  -- `p * B * μ ≤ a`
  have hsmall : pExp ρ * (y.state t).B ρ * (y.state t).mu ν ≤ (y.state t).a ν := by
    have hμle : refMu ν (y.β t) ≤ 16 * Real.exp 7 * refA ν (y.β t) ^ 3 * (y.β t) ^ (-1 / ν) := by
      have h1 := div_le_div_of_nonneg_right hμP (by linarith [hPβ] : (0 : ℝ) ≤ y.β t)
      have h2 : refMu ν (y.β t) ≤ refMu ν (y.β t) * refP ν (y.β t) / y.β t := by
        rw [le_div_iff₀ hβpos]; exact mul_le_mul_of_nonneg_left hPβ hμ0.le
      have h3 : (y.β t) ^ (1 - 1 / ν) / y.β t = (y.β t) ^ (-1 / ν) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hβpos]; congr 1; ring
      calc refMu ν (y.β t) ≤ 16 * Real.exp 7 * refA ν (y.β t) ^ 3 * (y.β t) ^ (1 - 1 / ν) / y.β t :=
            h2.trans h1
        _ = 16 * Real.exp 7 * refA ν (y.β t) ^ 3 * ((y.β t) ^ (1 - 1 / ν) / y.β t) := by ring
        _ = 16 * Real.exp 7 * refA ν (y.β t) ^ 3 * (y.β t) ^ (-1 / ν) := by rw [h3]
    have hpow : (y.β t) ^ pExp ρ * (y.β t) ^ (-1 / ν) = (y.β t) ^ (-(1 / ν - pExp ρ)) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    have ha2 : refA ν (y.β t) ^ 2 ≤ (PosPoly.oneAddPow 1 one_pos 2).eval (refA ν (y.β t)) := by
      rw [PosPoly.eval_oneAddPow, one_mul]
      have h1 : (1 + refA ν (y.β t)) ^ 2 = 1 + 2 * refA ν (y.β t) + refA ν (y.β t) ^ 2 := by ring
      rw [h1]; linarith [show 0 < refA ν (y.β t) from ha0]
    have hbound := hβμ (y.β t) hβμ'
    have hCμ : CμB * (refA ν (y.β t) ^ 2 * (y.β t) ^ (-(1 / ν - pExp ρ))) ≤ 1 := by
      have h1 : refA ν (y.β t) ^ 2 * (y.β t) ^ (-(1 / ν - pExp ρ)) ≤ CμB⁻¹ :=
        (mul_le_mul_of_nonneg_right ha2 (Real.rpow_nonneg hβpos.le _)).trans hbound
      calc CμB * (refA ν (y.β t) ^ 2 * (y.β t) ^ (-(1 / ν - pExp ρ)))
          ≤ CμB * CμB⁻¹ := mul_le_mul_of_nonneg_left h1 hCμB.le
        _ = 1 := mul_inv_cancel₀ hCμB.ne'
    calc pExp ρ * (y.state t).B ρ * (y.state t).mu ν
        ≤ pExp ρ * (((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ) * (y.β t) ^ pExp ρ) *
            (16 * Real.exp 7 * refA ν (y.β t) ^ 3 * (y.β t) ^ (-1 / ν)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBhi_fac hp0.le) hμle hμ0.le (by positivity)
      _ = CμB * (refA ν (y.β t) ^ 2 * ((y.β t) ^ pExp ρ * (y.β t) ^ (-1 / ν))) * refA ν (y.β t) := by
          simp only [CμB]; ring
      _ = CμB * (refA ν (y.β t) ^ 2 * (y.β t) ^ (-(1 / ν - pExp ρ))) * refA ν (y.β t) := by rw [hpow]
      _ ≤ 1 * refA ν (y.β t) := mul_le_mul_of_nonneg_right hCμ ha0.le
      _ = (y.state t).a ν := one_mul _
  -- `2 * calWdot ≤ p * B`
  have hWd2 : 2 * calWdot (y.β t) ≤ pExp ρ * (y.state t).B ρ := by
    have hW4 : calWdot (y.β t) ≤ 4 := by
      unfold calWdot
      have h1 : 2 / Real.log (y.β t) ≤ 2 := by
        rw [div_le_iff₀ (by linarith : 0 < Real.log (y.β t))]; linarith
      linarith
    have hβW_le := hβW (y.β t) hβW'
    rw [PosPoly.eval_const, one_mul] at hβW_le
    have h8 : 8 ≤ CB * (y.β t) ^ pExp ρ := by
      have h1 : (y.β t) ^ (-pExp ρ) * (y.β t) ^ pExp ρ = 1 := by
        rw [← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero]
      have h2 := mul_le_mul_of_nonneg_right hβW_le (Real.rpow_nonneg hβpos.le (pExp ρ))
      rw [h1] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 8)
      linarith
    calc 2 * calWdot (y.β t) ≤ 8 := by linarith
      _ ≤ CB * (y.β t) ^ pExp ρ := h8
      _ = pExp ρ * (((ρ : ℝ) * Kplus) ^ (-pExp ρ) * (y.β t) ^ pExp ρ) := by simp only [CB]; ring
      _ ≤ pExp ρ * (y.state t).B ρ := mul_le_mul_of_nonneg_left hBlo_fac hp0.le
  have hWd0 : 0 ≤ calWdot (y.β t) := (calWdot_pos (by linarith)).le
  have hpB0 : 0 < pExp ρ * (y.state t).B ρ := by
    have hB0 : 0 < (y.state t).B ρ := lt_of_lt_of_le (by positivity) hBlo
    exact mul_pos hp0 hB0
  have hApos : 0 < (y.state t).A := lt_of_lt_of_le (by norm_num) hAlo
  have hBpos : 0 < (y.state t).B ρ := lt_of_lt_of_le (by positivity) hBlo
  obtain ⟨he_lo, he_hi⟩ := chart_speed_bounds hApos ha0 hpB0 hμ0.le hsmall hWd0 hWd2
  have he_lo' : (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ *
      (y.state t).a ν * (y.β t) ^ (-pExp ρ) ≤ (y.state t).speedE ν ρ := by
    refine le_trans ?_ he_lo
    have hBinv : ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ * (y.β t) ^ (-pExp ρ) ≤ ((y.state t).B ρ)⁻¹ := by
      have h1 : ((y.state t).B ρ)⁻¹ ≥ (((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ) * (y.β t) ^ pExp ρ)⁻¹ :=
        inv_anti₀ hBpos hBhi_fac
      refine le_trans ?_ h1
      rw [mul_inv, ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_neg hβpos.le]
    have hAa : (1 / 2) * (y.state t).a ν ≤ (y.state t).A * (y.state t).a ν :=
      mul_le_mul_of_nonneg_right hAlo ha0.le
    calc (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ * (y.state t).a ν *
            (y.β t) ^ (-pExp ρ)
        = (1 / 2 * (y.state t).a ν) * ((pExp ρ)⁻¹ * (((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ *
            (y.β t) ^ (-pExp ρ))) := by ring
      _ ≤ ((y.state t).A * (y.state t).a ν) * ((pExp ρ)⁻¹ * ((y.state t).B ρ)⁻¹) :=
          mul_le_mul hAa (mul_le_mul_of_nonneg_left hBinv (inv_nonneg.mpr hp0.le))
            (by positivity) (by positivity)
      _ = (y.state t).A * (y.state t).a ν / (pExp ρ * (y.state t).B ρ) := by
          rw [← mul_inv, ← div_eq_mul_inv]
  have he_hi' : (y.state t).speedE ν ρ ≤
      8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * (y.state t).a ν * (y.β t) ^ (-pExp ρ) := by
    refine he_hi.trans ?_
    have hBinv : ((y.state t).B ρ)⁻¹ ≤ ((ρ : ℝ) * Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ) := by
      have h1 : ((y.state t).B ρ)⁻¹ ≤ (((ρ : ℝ) * Kplus) ^ (-pExp ρ) * (y.β t) ^ pExp ρ)⁻¹ :=
        inv_anti₀ (by positivity) hBlo_fac
      refine h1.trans ?_
      rw [mul_inv, ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_neg hβpos.le]
    have h4A : 4 * (y.state t).A * (y.state t).a ν ≤ 8 * (y.state t).a ν := by
      have := mul_le_mul_of_nonneg_right hAhi ha0.le; linarith
    calc 4 * (y.state t).A * (y.state t).a ν / (pExp ρ * (y.state t).B ρ)
        = (4 * (y.state t).A * (y.state t).a ν) * ((pExp ρ)⁻¹ * ((y.state t).B ρ)⁻¹) := by
            rw [← mul_inv, ← div_eq_mul_inv]
      _ ≤ (8 * (y.state t).a ν) * ((pExp ρ)⁻¹ * (((ρ : ℝ) * Kplus) ^ pExp ρ *
            (y.β t) ^ (-pExp ρ))) :=
          mul_le_mul h4A (mul_le_mul_of_nonneg_left hBinv (inv_nonneg.mpr hp0.le))
            (mul_nonneg (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hBpos.le)) (by positivity)
      _ = 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * (y.state t).a ν *
            (y.β t) ^ (-pExp ρ) := by ring
  have heP : (y.state t).speedE ν ρ * (y.state t).P ν ≤
      16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * (y.state t).a ν ^ 2 *
        deltaScale M₀ ρ ((y.state t).a ν) (y.β t) / M₀.eval ((y.state t).a ν) := by
    have hM0pos : 0 < M₀.eval (refA ν (y.β t)) := M₀.eval_pos ha0.le
    have hΔ_div : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) / M₀.eval (refA ν (y.β t)) =
        (y.β t) ^ (1 - pExp ρ) := by
      unfold deltaScale; exact mul_div_cancel_left₀ _ hM0pos.ne'
    have hpow1 : (y.β t) ^ (-pExp ρ) * y.β t = (y.β t) ^ (1 - pExp ρ) := by
      calc (y.β t) ^ (-pExp ρ) * y.β t
          = (y.β t) ^ (-pExp ρ) * (y.β t) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (y.β t) ^ (-pExp ρ + 1) := (Real.rpow_add hβpos _ _).symm
        _ = (y.β t) ^ (1 - pExp ρ) := by congr 1; ring
    have hPpos : 0 < (y.state t).P ν := by change 0 < refP ν (y.β t); linarith
    calc (y.state t).speedE ν ρ * (y.state t).P ν
        ≤ (8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * refA ν (y.β t) * (y.β t) ^ (-pExp ρ)) *
            (2 * y.β t * refA ν (y.β t)) :=
          mul_le_mul he_hi' hP2 hPpos.le (by positivity)
      _ = 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * refA ν (y.β t) ^ 2 *
            ((y.β t) ^ (-pExp ρ) * y.β t) := by ring
      _ = 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * refA ν (y.β t) ^ 2 *
            (y.β t) ^ (1 - pExp ρ) := by rw [hpow1]
      _ = 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * (y.state t).a ν ^ 2 *
            deltaScale M₀ ρ ((y.state t).a ν) (y.β t) / M₀.eval ((y.state t).a ν) := by
          rw [mul_div_assoc]
          change _ = 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * Kplus) ^ pExp ρ * refA ν (y.β t) ^ 2 *
            (deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) / M₀.eval (refA ν (y.β t)))
          rw [hΔ_div]
  exact ⟨hh14, hAlo, hAhi, hBlo, hBhi, he_lo', he_hi', heP⟩

/-- Along `ChartCtx` + `ChartGaugeH1On`, `y.β` is monotone nondecreasing on `[s₀, s]`. -/
lemma beta_monoOn_of_chartGaugeH1 {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s s₁ Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hs₁ : s ≤ s₁)
    (hH1 : ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y (Icc s₀ s₁) s₀ s) :
    MonotoneOn y.β (Icc s₀ s) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s) (hCtx.cont_β.mono (Icc_subset_Icc le_rfl hs₁))
    ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact ((hCtx.deriv_β t ⟨ht.1.le, le_trans ht.2.le hs₁⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs₁))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht_cc : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
    have hd : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hCtx.deriv_β t ⟨ht.1.le, le_trans ht.2.le hs₁⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs₁))
    rw [hd.deriv]
    unfold ChartState.phiBeta
    have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hCtx.β_gt_one t ⟨ht.1.le, le_trans ht.2.le hs₁⟩)
    exact mul_nonneg hβ0.le (hH1 t ht_cc).2.2.1

/-- **Derivative of `P(t) * Δ(t)` along `ChartCtx`** (both at interior points `t ∈ (s₀, s₁)` and
as a right derivative on `Ici t` for `t ∈ [s₀, s₁)`):
`(P Δ)' / (P Δ) = e (2 - p + err)` with `|err| ≤ (4 * 10^4 + 3 * M₀.deg) / a`. -/
lemma hasDerivWithinAt_P_mul_delta {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ} {M₀ : PosPoly}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (_hρ : 2 ≤ ρ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    ∃ β₁ : ℝ, 1 < β₁ ∧
      ∀ t ∈ Ico s₀ s₁, β₁ ≤ y.β t →
        let yt := y.state t
        let a := yt.a ν
        let P := yt.P ν
        let e := yt.speedE ν ρ
        let Δ := deltaScale M₀ ρ a (y.β t)
        ∃ (err : ℝ) (a' : ℝ),
          |err| ≤ (4 * 10 ^ 4 + 3 * (M₀.deg : ℝ)) / a ∧
          9 / 5 ≤ y.β t * a' ∧ y.β t * a' ≤ 11 / 5 ∧
          HasDerivWithinAt (fun τ => (y.state τ).a ν) (e * (y.β t * a')) (Ici t) t ∧
          HasDerivWithinAt (fun τ => (y.state τ).P ν * deltaScale M₀ ρ ((y.state τ).a ν) (y.β τ))
            (e * (2 - pExp ρ + err) * (P * Δ)) (Ici t) t ∧
          (t ∈ Ioo s₀ s₁ →
            HasDerivAt (fun τ => (y.state τ).a ν) (e * (y.β t * a')) t ∧
            HasDerivAt (fun τ => (y.state τ).P ν * deltaScale M₀ ρ ((y.state τ).a ν) (y.β τ))
              (e * (2 - pExp ρ + err) * (P * Δ)) t) := by
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν1 hν2
  refine ⟨βsc, hβsc1, fun t ht hβt => ?_⟩
  obtain ⟨ha50, _, _, _, _, hPβ, _, _, _, _, _, _, _, ⟨a', ha', ha1, ha2, _⟩,
    ⟨P', hP', _, hPerr⟩⟩ := hsc (y.β t) hβt
  have hβpos : 0 < y.β t := lt_trans zero_lt_one (lt_of_lt_of_le hβsc1 hβt)
  have ha0 : 0 < refA ν (y.β t) := by linarith
  have hP0 : 0 < refP ν (y.β t) := by linarith
  have hM0pos : 0 < M₀.eval (refA ν (y.β t)) := M₀.eval_pos ha0.le
  have hβ_Ici : HasDerivWithinAt y.β ((y.state t).phiBeta ν ρ) (Ici t) t :=
    hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc ht.1 ht.2 (hCtx.deriv_β t ⟨ht.1, ht.2.le⟩)
  -- Differentiate the pure `β`-function `g(β) = refP ν β * (M₀.eval (refA ν β) * β^(1 - p))`
  have hM0_d : HasDerivAt (fun β => M₀.eval (refA ν β)) (M₀.derivEval (refA ν (y.β t)) * a') (y.β t) :=
    (M₀.hasDerivAt_eval (refA ν (y.β t))).comp (y.β t) ha'
  have hrpow_d : HasDerivAt (fun β => β ^ (1 - pExp ρ))
      ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)) (y.β t) :=
    ((hasDerivAt_id (y.β t)).rpow_const (Or.inl hβpos.ne')).congr_deriv (by simp only [id_eq]; ring)
  have hΔ_d : HasDerivAt (fun β => deltaScale M₀ ρ (refA ν β) β)
      ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
        M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) (y.β t) :=
    hM0_d.mul hrpow_d
  have hPΔ_d : HasDerivAt (fun β => refP ν β * deltaScale M₀ ρ (refA ν β) β)
      (P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) +
        refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
          M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) (y.β t) :=
    hP'.mul hΔ_d
  set err : ℝ := (y.β t * P' / refP ν (y.β t) - 1) +
    (y.β t * a') * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t))) with herr_def
  have herr_bd : |err| ≤ (4 * 10 ^ 4 + 3 * (M₀.deg : ℝ)) / refA ν (y.β t) := by
    have hMlog : M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)) ≤
        (M₀.deg : ℝ) / refA ν (y.β t) := M₀.derivEval_div_eval_le ha0
    have hMnn : 0 ≤ M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)) :=
      div_nonneg (M₀.derivEval_nonneg ha0.le) hM0pos.le
    have hba0 : 0 ≤ y.β t * a' := by linarith
    have h2 : |(y.β t * a') * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)))| ≤
        3 * (M₀.deg : ℝ) / refA ν (y.β t) := by
      rw [abs_of_nonneg (mul_nonneg hba0 hMnn)]
      calc y.β t * a' * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)))
          ≤ (11 / 5) * ((M₀.deg : ℝ) / refA ν (y.β t)) :=
            mul_le_mul ha2 hMlog hMnn (by norm_num)
        _ ≤ 3 * (M₀.deg : ℝ) / refA ν (y.β t) := by
            rw [show (11 / 5 : ℝ) * ((M₀.deg : ℝ) / refA ν (y.β t)) =
              ((11 / 5 : ℝ) * (M₀.deg : ℝ)) / refA ν (y.β t) by ring]
            exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ M₀.deg by positivity]) ha0.le
    calc |err| ≤ |y.β t * P' / refP ν (y.β t) - 1| +
            |(y.β t * a') * (M₀.derivEval (refA ν (y.β t)) / M₀.eval (refA ν (y.β t)))| :=
          abs_add_le _ _
      _ ≤ 4 * 10 ^ 4 / refA ν (y.β t) + 3 * (M₀.deg : ℝ) / refA ν (y.β t) :=
          add_le_add hPerr h2
      _ = (4 * 10 ^ 4 + 3 * (M₀.deg : ℝ)) / refA ν (y.β t) := by rw [← add_div]
  have hrpow_mul : y.β t * (y.β t) ^ (1 - pExp ρ - 1) = (y.β t) ^ (1 - pExp ρ) := by
    calc y.β t * (y.β t) ^ (1 - pExp ρ - 1)
        = (y.β t) ^ (1 : ℝ) * (y.β t) ^ (1 - pExp ρ - 1) := by rw [Real.rpow_one]
      _ = (y.β t) ^ (1 + (1 - pExp ρ - 1)) := (Real.rpow_add hβpos _ _).symm
      _ = (y.β t) ^ (1 - pExp ρ) := by congr 1; ring
  have halg : (P' * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) +
        refP ν (y.β t) * ((M₀.derivEval (refA ν (y.β t)) * a') * (y.β t) ^ (1 - pExp ρ) +
          M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) *
      ((y.state t).phiBeta ν ρ) =
      (y.state t).speedE ν ρ * (2 - pExp ρ + err) *
        ((y.state t).P ν * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) := by
    have hphi : (y.state t).phiBeta ν ρ = y.β t * (y.state t).speedE ν ρ := rfl
    have hPeq : (y.state t).P ν = refP ν (y.β t) := rfl
    have haeq : (y.state t).a ν = refA ν (y.β t) := rfl
    rw [hphi, hPeq, haeq, herr_def]
    unfold deltaScale
    set e := (y.state t).speedE ν ρ
    have hmul : refP ν (y.β t) * (M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) *
        (y.β t * e) = refP ν (y.β t) * M₀.eval (refA ν (y.β t)) * (1 - pExp ρ) *
          (y.β t) ^ (1 - pExp ρ) * e := by
      rw [← hrpow_mul]; ring
    have hLHS : (P' * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) +
          refP ν (y.β t) * (M₀.derivEval (refA ν (y.β t)) * a' * (y.β t) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β t)) * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) * (y.β t * e) =
        P' * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) * (y.β t * e) +
        refP ν (y.β t) * (M₀.derivEval (refA ν (y.β t)) * a' * (y.β t) ^ (1 - pExp ρ)) * (y.β t * e) +
        refP ν (y.β t) * M₀.eval (refA ν (y.β t)) * (1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ) * e := by
      rw [← hmul]; ring
    rw [hLHS]
    field_simp [hP0.ne', hM0pos.ne']
    ring
  have halg_a : a' * (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * (y.β t * a') := by
    have hphi : (y.state t).phiBeta ν ρ = y.β t * (y.state t).speedE ν ρ := rfl
    rw [hphi]; ring
  refine ⟨err, a', herr_bd, ha1, ha2, ?_, ?_, fun ht_oo => ?_⟩
  · exact (ha'.comp_hasDerivWithinAt t hβ_Ici).congr_deriv halg_a
  · exact (hPΔ_d.comp_hasDerivWithinAt t hβ_Ici).congr_deriv halg
  · have hβ_at : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hCtx.deriv_β t (Ioo_subset_Icc_self ht_oo)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
    exact ⟨(ha'.comp t hβ_at).congr_deriv halg_a, (hPΔ_d.comp t hβ_at).congr_deriv halg⟩

/-- `MemLp` in `ouMeasure a` from measurability and polynomial growth `|g x| ≤ M * (1 + x)^k`. -/
lemma memLp_of_poly_bound {a M : ℝ} {k : ℕ} (ha : 0 < a) (_hM : 0 ≤ M) {g : ℝ → ℝ}
    (hmeas : Measurable g) (hbd : ∀ x ≥ 0, |g x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := by
  have hI : IntegrableOn (fun x => (M * (1 + x) ^ k) ^ 2 * gw a x) (Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => (1 + x) ^ (((2 * k : ℕ) : ℝ)) * gw a x) (Ioi 0) :=
      integrableOn_poly_gw' (by positivity) ha
    have h2 : IntegrableOn (fun x : ℝ => M ^ 2 * ((1 + x) ^ (((2 * k : ℕ) : ℝ)) * gw a x)) (Ioi 0) :=
      h1.const_mul (M ^ 2)
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2]; ring
  have hmeasC : AEStronglyMeasurable (fun x => (g x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeasC]
  have heq : Integrable (fun x => ‖(g x : ℂ)‖ ^ 2) (ouMeasure a) ↔
      IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integrableOn_congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_comm]
  rw [heq]
  refine hI.mono' ((hmeas.pow_const 2).mul (measurable_gw' a)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx.le) 2) (gw_pos a x).le

/-- `MemLp` in `ouMeasure a` from measurability + `IntegrableOn (g^2 * gw a) (Ioi 0)`. -/
lemma memLp_of_integrableOn_sq {a : ℝ} {g : ℝ → ℝ} (hmeas : Measurable g)
    (hint : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0)) :
    MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := by
  have hmeasC : AEStronglyMeasurable (fun x => (g x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeasC, ouMeasure,
    integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_comm]

lemma norm_toLpOU_eq_xNorm {a : ℝ} {g : ℝ → ℝ}
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => (g x : ℂ))‖ = xNorm a g := by
  have hsq : ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 = ∫ x in Ioi 0, g x ^ 2 * gw a x := by
    have h1 : ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 =
        ∫ x, ‖((R10.toLpOU a (fun x => (g x : ℂ)) : HSpace a) : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) := by
      have hc : (inner ℂ (R10.toLpOU a (fun x => (g x : ℂ))) (R10.toLpOU a (fun x => (g x : ℂ)))).re =
          ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hc, L2.inner_def]
      have hre := Complex.reCLM.integral_comp_comm (L2.integrable_inner
        (R10.toLpOU a (fun x => (g x : ℂ))) (R10.toLpOU a (fun x => (g x : ℂ))))
      simp only [Complex.reCLM_apply] at hre
      rw [← hre]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1]
    have hae : (fun x => ‖((R10.toLpOU a (fun x => (g x : ℂ)) : HSpace a) : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
        fun x => g x ^ 2 := by
      filter_upwards [R10.toLpOU_coeFn_of_memLp hg] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [smul_eq_mul, ouW_eq_gw, mul_comm]
  unfold xNorm
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- `‖toLpOU a g‖ ≤ xNorm a g` for EVERY `g : ℝ → ℝ` (with equality when `MemLp`). -/
lemma norm_toLpOU_le_xNorm (a : ℝ) (g : ℝ → ℝ) :
    ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ≤ xNorm a g := by
  classical
  by_cases h : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)
  · exact (norm_toLpOU_eq_xNorm h).le
  · unfold R10.toLpOU; simp only [h, ↓reduceDIte, norm_zero]; exact xNorm_nonneg a g

/-- `‖(toLpOU a u, toLpOU a v)‖ ≤ x2Norm a u v` when `u, v` are `MemLp`. -/
lemma xNorm_le_x2Norm_left {a : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0)) :
    xNorm a u ≤ x2Norm a u v := by
  unfold xNorm x2Norm
  refine Real.sqrt_le_sqrt (setIntegral_mono_on hu ?_ measurableSet_Ioi fun x _ => ?_)
  · exact IntegrableOn.congr_fun (hu.add hv) (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  · have : 0 ≤ v x ^ 2 * gw a x := mul_nonneg (sq_nonneg _) (gw_pos a x).le
    nlinarith

lemma xNorm_le_x2Norm_right {a : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0)) :
    xNorm a v ≤ x2Norm a u v := by
  unfold xNorm x2Norm
  refine Real.sqrt_le_sqrt (setIntegral_mono_on hv ?_ measurableSet_Ioi fun x _ => ?_)
  · exact IntegrableOn.congr_fun (hu.add hv) (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  · have : 0 ≤ u x ^ 2 * gw a x := mul_nonneg (sq_nonneg _) (gw_pos a x).le
    nlinarith

lemma integrableOn_sq_of_memLp {a : ℝ} {g : ℝ → ℝ}
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) :
    IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) := by
  have h1 : IntegrableOn (fun x => ‖(g x : ℂ)‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) := by
    have h0 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h0
    exact h0
  refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

lemma norm_pair_toLpOU_le_x2Norm {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    ‖(R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ ≤ x2Norm a u v := by
  rw [Prod.norm_def]
  exact max_le
    ((norm_toLpOU_le_xNorm a u).trans (xNorm_le_x2Norm_left (integrableOn_sq_of_memLp hu)
      (integrableOn_sq_of_memLp hv)))
    ((norm_toLpOU_le_xNorm a v).trans (xNorm_le_x2Norm_right (integrableOn_sq_of_memLp hu)
      (integrableOn_sq_of_memLp hv)))

/-- `x2Norm a u v ≤ √2 * ‖(toLpOU u, toLpOU v)‖` (actually `x2Norm ≤ xNorm u + xNorm v ≤ 2 * ‖pair‖`). -/
lemma x2Norm_le_two_mul_norm_pair {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    x2Norm a u v ≤ 2 * ‖(R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ := by
  have hIu := integrableOn_sq_of_memLp hu
  have hIv := integrableOn_sq_of_memLp hv
  have hu_eq : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ = xNorm a u := norm_toLpOU_eq_xNorm hu
  have hv_eq : ‖R10.toLpOU a (fun x => (v x : ℂ))‖ = xNorm a v := norm_toLpOU_eq_xNorm hv
  have hsplit : x2Norm a u v ≤ xNorm a u + xNorm a v := by
    unfold x2Norm xNorm
    have e : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x =
        (∫ x in Ioi 0, u x ^ 2 * gw a x) + (∫ x in Ioi 0, v x ^ 2 * gw a x) := by
      rw [← integral_add hIu hIv]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [e]
    exact sqrt_add_le_add
      (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
      (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
  rw [Prod.norm_def, hu_eq, hv_eq]
  linarith [le_max_left (xNorm a u) (xNorm a v), le_max_right (xNorm a u) (xNorm a v)]

/-- `√P * x2Norm a gu gv ≤ prepFnNorm a P H J Kc gu gv` whenever `P > 0` and `cutPoint Kc P ≥ 0`. -/
lemma sqrt_mul_x2Norm_le_prepFnNorm {a P H J Kc : ℝ} (hP : 0 < P)
    (hcut : 0 ≤ cutPoint Kc P) (gu gv : ℝ → ℝ) :
    √P * x2Norm a gu gv ≤ prepFnNorm a P H J Kc gu gv := by
  unfold prepFnNorm prepNorm x2Norm
  have h1 : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h2 : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (Kc * Real.log P - innerC0) / P)) :=
    Real.sSup_nonneg fun _ ⟨x, hx, hfx⟩ => by
      rw [← hfx]
      have hx0 : 0 ≤ x := le_trans hcut hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
  have h3 : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (Kc * Real.log P - innerC0) / P)) :=
    mul_nonneg (Real.rpow_nonneg hP.le H) h2
  linarith

/-- Static `X`-norm bound `xNorm a (profW - (calW β + 2 h)) ≤ C_y * P` and `MemLp` for `|h| ≤ 1`,
proved directly from `ColdDepthFacts.cold_facts` and `MixedThermalStated.mixedreactv4_thermal_stated`. -/
lemma yh_xNorm_le {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (Cy : ℝ) (β₁ : ℝ), 0 < Cy ∧ 1 < β₁ ∧
      ∀ β ≥ β₁, ∀ h : ℝ, |h| ≤ 1 →
        let a := refA ν β
        let P := refP ν β
        let yh := fun x => profW ν β x - (calW β + 2 * h)
        Measurable yh ∧
        (∀ x ≥ 0, |yh x| ≤ 3 * P * (1 + x)) ∧
        MemLp (fun x => (yh x : ℂ)) 2 (ouMeasure a) ∧
        xNorm a yh ≤ Cy * P := by
  have hνIcc : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βc, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βt, htherm⟩ := thermal_shapes canonColdFamily
  obtain ⟨βs, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨M4, hM4⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := ⟨_, rfl⟩
  have hM4_nn : 0 ≤ M4 := by
    rw [hM4]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (by positivity [show (0 : ℝ) < x from hx]) (gw_pos 1 x).le
  refine ⟨3 * √(2 * M4) + 1, max (max βc βt) (max βs 2), by positivity,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun β hβ h hh => ?_⟩
  have hβc : βc ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβt : βt ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβs : βs ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have CF := hcold β hβc ν hνIcc
  obtain ⟨_, _, hhot⟩ := htherm β hβt ν hνIcc
  have hSP := hst β hβs ν hνIcc
  have hν0 : 0 < ν := by linarith
  have ha50 : 50000 ≤ refA ν β := CF.ha
  have hPb8 : (10 ^ 8 : ℝ) ≤ refP ν β := CF.hPb
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < refP ν β := by linarith
  have hw_cont : Continuous (profW ν β) :=
    continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt
  have hmeas : Measurable (fun x => profW ν β x - (calW β + 2 * h)) :=
    hw_cont.measurable.sub measurable_const
  have hpt : ∀ x ≥ 0, |profW ν β x - (calW β + 2 * h)| ≤ 3 * refP ν β * (1 + x) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have hsh := CF.hshape x (by rwa [abs_of_nonneg hx])
      have hd0 : 0 ≤ refWmax canonK canonK' ν β - profW ν β x := CF.hd0 x
      have hdep : depth (refA ν β) 1 x ≤ refP ν β := CF.hdepth0 x ⟨hx, hx1⟩
      have hW := CF.hW
      have hdiff : profW ν β x - (calW β + 2 * h) =
          (refWmax canonK canonK' ν β - calW β) - (refWmax canonK canonK' ν β - profW ν β x) - 2 * h := by
        ring
      rw [hdiff]
      have hd_le : refWmax canonK canonK' ν β - profW ν β x ≤ refP ν β + 10 := by
        rw [abs_of_nonneg hx] at hsh
        have hsh' : refWmax canonK canonK' ν β - profW ν β x ≤ depth (refA ν β) 1 x + 10 := hsh.2
        linarith
      have h1 : |refWmax canonK canonK' ν β - calW β - (refWmax canonK canonK' ν β - profW ν β x) - 2 * h| ≤
          5 + (refP ν β + 10) + 2 := by
        have ha1 := abs_le.mp hW
        have ha2 := abs_le.mp hh
        rw [abs_le]; constructor <;> linarith
      nlinarith
    · obtain ⟨hlo, hhi⟩ := hhot x hx1.le
      have hEeq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        unfold profW; rw [abs_of_nonneg hx]
      rw [hEeq]
      have hlo' : refP ν β ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
          Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := hlo
      have hhi' : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤
          24 * refP ν β ^ 2 / (1 + x) ^ 2 := hhi
      have hloglo : 2 * Real.log (refP ν β) - 4 * Real.log 10 - 2 * Real.log (1 + x) ≤
          asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        have hpos : 0 < refP ν β ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := by positivity
        have := Real.log_le_log hpos hlo'
        rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
        push_cast at this; linarith
      have hloghi : asmW canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
          Real.log 24 + 2 * Real.log (refP ν β) - 2 * Real.log (1 + x) := by
        have := Real.log_le_log (Real.exp_pos _) hhi'
        rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) (pow_ne_zero 2 hP0.ne'), Real.log_pow, Real.log_pow] at this
        push_cast at this; linarith
      have hcalW_hi : calW β ≤ 2 * Real.log (refP ν β) + 10 := by
        have h1 := (abs_le.mp CF.hW).1
        have h2 : refWmax canonK canonK' ν β ≤ Real.log 2 + 2 * Real.log (refP ν β) := by
          have hEmax : Real.exp (refWmax canonK canonK' ν β) ≤ 2 * refP ν β ^ 2 := CF.hEmax
          have := Real.log_le_log (Real.exp_pos _) hEmax
          rw [Real.log_exp, Real.log_mul (by norm_num) (pow_ne_zero 2 hP0.ne'), Real.log_pow] at this
          push_cast at this; linarith
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hcalW_lo : 0 ≤ calW β := by
        unfold calW
        have h1 : 1 ≤ Real.log β := by linarith [CF.hlogβ]
        have h2 : 0 ≤ Real.log (Real.log β) := Real.log_nonneg h1
        linarith
      have hlP_le : Real.log (refP ν β) ≤ refP ν β := by
        have := Real.log_le_sub_one_of_pos hP0; linarith
      have hl1x : 0 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ 1 + x :=
        ⟨Real.log_nonneg (by linarith), by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)]⟩
      have hl104 : 4 * Real.log (10 : ℝ) ≤ 40 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
      have hl24 : Real.log (24 : ℝ) ≤ 24 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)]
      have ha2 := abs_le.mp hh
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith
  have hmem : MemLp (fun x => ((profW ν β x - (calW β + 2 * h) : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_of_poly_bound (M := 3 * refP ν β) (k := 1) ha0 (by positivity) hmeas
      (fun x hx => by simpa [pow_one] using hpt x hx)
  have hxnorm : xNorm (refA ν β) (fun x => profW ν β x - (calW β + 2 * h)) ≤ (3 * √(2 * M4) + 1) * refP ν β := by
    obtain ⟨hm4I, hm4, _, _⟩ := burn_moments (by linarith : (1 : ℝ) ≤ refA ν β)
    rw [← hM4] at hm4
    have hsqI : IntegrableOn (fun x => (profW ν β x - (calW β + 2 * h)) ^ 2 * gw (refA ν β) x) (Ioi 0) :=
      integrableOn_sq_of_memLp hmem
    have hle : ∫ x in Ioi 0, (profW ν β x - (calW β + 2 * h)) ^ 2 * gw (refA ν β) x ≤
        (3 * refP ν β) ^ 2 * (2 * M4) := by
      have h1 : ∫ x in Ioi 0, (profW ν β x - (calW β + 2 * h)) ^ 2 * gw (refA ν β) x ≤
          ∫ x in Ioi 0, (3 * refP ν β) ^ 2 * ((1 + x) ^ 4 * gw (refA ν β) x) := by
        refine setIntegral_mono_on hsqI (hm4I.const_mul _) measurableSet_Ioi fun x hx => ?_
        have h1x : 1 ≤ 1 + x := by linarith [show (0 : ℝ) < x from hx]
        have hsq : (profW ν β x - (calW β + 2 * h)) ^ 2 ≤ (3 * refP ν β) ^ 2 * (1 + x) ^ 4 := by
          have hp := pow_le_pow_left₀ (abs_nonneg _) (hpt x (le_of_lt hx)) 2
          rw [sq_abs, mul_pow] at hp
          have h24 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
          calc (profW ν β x - (calW β + 2 * h)) ^ 2 ≤ (3 * refP ν β) ^ 2 * (1 + x) ^ 2 := hp
            _ ≤ (3 * refP ν β) ^ 2 * (1 + x) ^ 4 := mul_le_mul_of_nonneg_left h24 (sq_nonneg _)
        calc (profW ν β x - (calW β + 2 * h)) ^ 2 * gw (refA ν β) x
            ≤ ((3 * refP ν β) ^ 2 * (1 + x) ^ 4) * gw (refA ν β) x :=
              mul_le_mul_of_nonneg_right hsq (gw_pos _ _).le
          _ = (3 * refP ν β) ^ 2 * ((1 + x) ^ 4 * gw (refA ν β) x) := by ring
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hm4 (sq_nonneg _))
    unfold xNorm
    calc √(∫ x in Ioi 0, (profW ν β x - (calW β + 2 * h)) ^ 2 * gw (refA ν β) x)
        ≤ √((3 * refP ν β) ^ 2 * (2 * M4)) := Real.sqrt_le_sqrt hle
      _ = 3 * refP ν β * √(2 * M4) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ (3 * √(2 * M4) + 1) * refP ν β := by nlinarith [hP0]
  exact ⟨hmeas, hpt, hmem, hxnorm⟩

/-- Explicit polynomial-in-`N` version of `BurnDensity.burning_density` (reusing `pt_u`, `pt_Eu`,
`pt_h`, `pt_env`, `burn_moments`, `int_env`, `int_indicator_Icc`, `burn_fin1/2/3`). -/
lemma burning_density_poly {ρ : ℝ} (hρ : 2 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N a P Δ δ B μ L ζ bh Xe J S0 wf A0 : ℝ} {u u' v f w0 χ : ℝ → ℝ},
      1 ≤ N →
      BurnInputs ρ N (burnΛ ρ N) a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ →
      IntegrableOn (fun x => hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x) ≤
        C * N ^ 8 * (Δ ^ 2 + 1 / B) ∧
      (∀ x ≥ 0, |hChi ρ B A0 wf χ f u v w0 x| ≤ C * N ^ 8 * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)) := by
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (by positivity [show (0 : ℝ) < x from hx]) (gw_pos 1 x).le
  set Kr := Kρ ρ with hKr
  have hKr0 : 0 ≤ Kr := Kρ_nonneg hρ1
  set E2 := Real.exp (2 ^ ρ) + 4 with hE2
  have hE2_0 : 0 < E2 := by positivity
  set C3 : ℝ := 4 * Real.exp 4 * (20 * M + 1) * (1 + Kr) ^ 2 +
    8 * Real.exp 4 * (1 + Kr) ^ 2 + 2 * M * E2 ^ 2 with hC3
  have hC3_0 : 0 < C3 := by positivity
  set C4 : ℝ := 198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) + E2 with hC4
  have hC4_0 : 0 < C4 := by positivity
  refine ⟨√C3 + C4 + 1, by positivity, fun {N a P Δ δ B μ L ζ bh Xe J S0 wf A0 u u' v f w0 χ} hN H => ?_⟩
  obtain ⟨hP0, hδ0, hδs, hΔ1, hNB, hB0, -⟩ := H.basic hρ hN
  obtain ⟨hm4I, hm4, hgI, hg2⟩ := burn_moments H.ha1
  rw [← hM] at hm4 hg2
  have mχ := H.mχ; have mu := H.mu; have mv := H.mv; have mf := H.mf; have mw := H.mw
  have mg := measurable_gw' a
  set Ch := N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) with hCh
  have hCh0 : 0 ≤ Ch := by positivity
  set c1 := 2 * M * (4 * N ^ 8 + N ^ 12) with hc1
  set c2 := 8 * M * N ^ 8 + N ^ 5 + 2 * M * N ^ 10 with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  -- (1) coarse fuel
  have hmeas1 : Measurable (fun x => (χ x * u x) ^ 2 * gw a x) := by fun_prop
  have hE1I : IntegrableOn (fun x => (2 * N ^ 4 * P * Δ) ^ 2 * gw a x +
      (N ^ 4 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
    (hgI.const_mul _).add (hm4I.const_mul _)
  obtain ⟨hI1, hI1b⟩ := int_env hmeas1 (fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
    (fun x hx => H.pt_u hρ hN hx) hE1I
  have hI1v : ∫ x in Ioi 0, (χ x * u x) ^ 2 * gw a x ≤ c1 * (P * Δ) ^ 2 := by
    rw [integral_add (hgI.const_mul _) (hm4I.const_mul _), integral_const_mul, integral_const_mul] at hI1b
    have h1 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg (2 * N ^ 4 * P * Δ))
    have h2 := mul_le_mul_of_nonneg_left hm4 (sq_nonneg (N ^ 4 * δ ^ 2))
    have h3 := burn_fin1 hN hM0 H.hP H.hΔ.le hΔ1 hδ0.le H.hδN
    linarith
  -- (2) weighted fuel
  have hmeas2 : Measurable (fun x => Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) := by fun_prop
  obtain ⟨hindI, hindb⟩ := int_indicator_Icc (c := N ^ 4 * P * Δ ^ 2) (by have := H.hΔ; positivity)
    (le_trans H.hζ1 H.hbh1)
  have hE2I : IntegrableOn (fun x => (2 * N ^ 4 * Δ) ^ 2 * gw a x +
      (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x +
      (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
    ((hgI.const_mul _).add hindI).add (hm4I.const_mul _)
  obtain ⟨hI2, hI2b⟩ := int_env hmeas2
    (fun x _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (gw_pos a x).le)
    (fun x hx => H.pt_Eu hρ hN hx) hE2I
  have hI2v : ∫ x in Ioi 0, Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x ≤ c2 * Δ ^ 2 := by
    have k1 : IntegrableOn (fun x => (2 * N ^ 4 * Δ) ^ 2 * gw a x) (Ioi 0) := hgI.const_mul _
    have k12 : IntegrableOn (fun x => (2 * N ^ 4 * Δ) ^ 2 * gw a x +
        (Icc ζ bh).indicator (fun _ => N ^ 4 * P * Δ ^ 2) x) (Ioi 0) := k1.add hindI
    have k3 : IntegrableOn (fun x => (N ^ 3 * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
      hm4I.const_mul _
    rw [integral_add k12 k3, integral_add k1 hindI, integral_const_mul, integral_const_mul] at hI2b
    have h1 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg (2 * N ^ 4 * Δ))
    have h2 := mul_le_mul_of_nonneg_left hm4 (sq_nonneg (N ^ 3 * δ ^ 2))
    have h3 := burn_fin2 hN hM0 hP0 H.hΔ.le hΔ1 hδ0.le H.hδN H.hstrip
    linarith
  -- (3) burning density
  have hmeas3 : Measurable (fun x => hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x) := by
    unfold hChi QBf; fun_prop
  set α := N * δ + Kr * N ^ 2 / B with hα
  set β' := N ^ 2 * δ ^ 2 + Kr * N ^ 2 / B with hβ'
  have hE3I : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
      (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
      4 * Real.exp 4 * N ^ 2 * β' ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
      4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x) +
      4 * Real.exp 4 * β' ^ 2 / P ^ 2 * (f x ^ 2 * gw a x) +
      (Ch * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
    ((((hI2.const_mul _).add (H.N5E.const_mul _)).add (hI1.const_mul _)).add
      (H.N5f.const_mul _)).add (hm4I.const_mul _)
  obtain ⟨hI3, hI3b⟩ := int_env hmeas3 (fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
    (fun x hx => by have h := H.pt_h hρ hN hx; refine h.trans (le_of_eq ?_); ring) hE3I
  have hI3v : ∫ x in Ioi 0, hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x ≤
      C3 * N ^ 16 * (Δ ^ 2 + 1 / B) ^ 2 := by
    have j1 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
        (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x)) (Ioi 0) := hI2.const_mul _
    have j2 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * β' ^ 2 *
        (Real.exp (w0 x) * f x ^ 2 * gw a x)) (Ioi 0) := H.N5E.const_mul _
    have j3 : IntegrableOn (fun x => 4 * Real.exp 4 * α ^ 2 / P ^ 2 *
        ((χ x * u x) ^ 2 * gw a x)) (Ioi 0) := hI1.const_mul _
    have j4 : IntegrableOn (fun x => 4 * Real.exp 4 * β' ^ 2 / P ^ 2 *
        (f x ^ 2 * gw a x)) (Ioi 0) := H.N5f.const_mul _
    have j5 : IntegrableOn (fun x => (Ch * δ ^ 2) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 0) :=
      hm4I.const_mul _
    have j12 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
        (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * N ^ 2 * β' ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x)) (Ioi 0) :=
      j1.add j2
    have j123 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
        (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * N ^ 2 * β' ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
        4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x)) (Ioi 0) := j12.add j3
    have j1234 : IntegrableOn (fun x => 4 * Real.exp 4 * N ^ 2 * α ^ 2 *
        (Real.exp (w0 x) * (χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * N ^ 2 * β' ^ 2 * (Real.exp (w0 x) * f x ^ 2 * gw a x) +
        4 * Real.exp 4 * α ^ 2 / P ^ 2 * ((χ x * u x) ^ 2 * gw a x) +
        4 * Real.exp 4 * β' ^ 2 / P ^ 2 * (f x ^ 2 * gw a x)) (Ioi 0) := j123.add j4
    rw [integral_add j1234 j5, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hI3b
    have hf3 := burn_fin3 (α := α) (β := β') (Kr := Kr) hN hM0 hP0 H.hΔ.le hΔ1 hδ0.le H.hδN hB0 hKr0 hCh0 hc10 hc20
      (by rw [hα, hKr]) (by rw [hβ', hKr]) hI1v hI2v H.N5fb H.N5Eb hm4
    have hpow : ∀ k ≤ 16, N ^ k ≤ N ^ 16 := fun k hk => pow_le_pow_right₀ hN hk
    have hNpow : ∀ k ≤ 12, N ^ k ≤ N ^ 12 := fun k hk => pow_le_pow_right₀ hN hk
    have hc1_le : c1 ≤ 10 * M * N ^ 12 := by
      have h8 := hNpow 8 (by omega)
      have hm := mul_le_mul_of_nonneg_left (show 4 * N ^ 8 + N ^ 12 ≤ 5 * N ^ 12 by linarith) (by linarith : 0 ≤ 2 * M)
      calc c1 = 2 * M * (4 * N ^ 8 + N ^ 12) := rfl
        _ ≤ 2 * M * (5 * N ^ 12) := hm
        _ = 10 * M * N ^ 12 := by ring
    have hN2c2_le : N ^ 2 * c2 ≤ (10 * M + 1) * N ^ 12 := by
      have h10 := hNpow 10 (by omega)
      have h7 := hNpow 7 (by omega)
      have hm1 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ 8 * M)
      calc N ^ 2 * c2 = 8 * M * N ^ 10 + N ^ 7 + 2 * M * N ^ 12 := by simp only [c2]; ring
        _ ≤ 8 * M * N ^ 12 + N ^ 12 + 2 * M * N ^ 12 := by linarith
        _ = (10 * M + 1) * N ^ 12 := by ring
    have hCh_le : Ch ≤ E2 * N ^ 4 := by
      have h1 : Real.exp (2 ^ ρ) + N + 3 ≤ E2 * N := by
        have : Real.exp (2 ^ ρ) + 3 ≤ (Real.exp (2 ^ ρ) + 3) * N :=
          le_mul_of_one_le_right (by positivity) hN
        change Real.exp (2 ^ ρ) + N + 3 ≤ (Real.exp (2 ^ ρ) + 4) * N
        linarith
      calc Ch = N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) := rfl
        _ ≤ N ^ 3 * (E2 * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = E2 * N ^ 4 := by ring
    have hCh2 : Ch ^ 2 * N ^ 4 ≤ E2 ^ 2 * N ^ 12 := by
      have hsq := pow_le_pow_left₀ hCh0 hCh_le 2
      have h1 : Ch ^ 2 * N ^ 4 ≤ (E2 * N ^ 4) ^ 2 * N ^ 4 :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      exact h1.trans_eq (by ring)
    have h12_16 : N ^ 12 ≤ N ^ 16 := hpow 12 (by omega)
    have hcoeff : 4 * Real.exp 4 * (N ^ 2 * c2 + c1) * (N ^ 2 + Kr * N ^ 2) ^ 2 +
        8 * Real.exp 4 * N ^ 4 * (N ^ 4 + Kr * N ^ 2) ^ 2 + 2 * M * Ch ^ 2 * N ^ 4 ≤ C3 * N ^ 16 := by
      have hterm1 : 4 * Real.exp 4 * (N ^ 2 * c2 + c1) * (N ^ 2 + Kr * N ^ 2) ^ 2 ≤
          4 * Real.exp 4 * (20 * M + 1) * (1 + Kr) ^ 2 * N ^ 16 := by
        have hsum : N ^ 2 * c2 + c1 ≤ (20 * M + 1) * N ^ 12 := by linarith
        have hsq : (N ^ 2 + Kr * N ^ 2) ^ 2 = (1 + Kr) ^ 2 * N ^ 4 := by ring
        rw [hsq]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4))
          (by positivity : (0 : ℝ) ≤ (1 + Kr) ^ 2 * N ^ 4)
        exact h1.trans_eq (by ring)
      have hterm2 : 8 * Real.exp 4 * N ^ 4 * (N ^ 4 + Kr * N ^ 2) ^ 2 ≤
          8 * Real.exp 4 * (1 + Kr) ^ 2 * N ^ 12 := by
        have hN24 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by omega)
        have hbase : N ^ 4 + Kr * N ^ 2 ≤ (1 + Kr) * N ^ 4 := by
          have := mul_le_mul_of_nonneg_left hN24 hKr0; linarith
        have hsq := pow_le_pow_left₀ (by positivity) hbase 2
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 8 * Real.exp 4 * N ^ 4)
        exact h1.trans_eq (by ring)
      have hterm2' : 8 * Real.exp 4 * (1 + Kr) ^ 2 * N ^ 12 ≤
          8 * Real.exp 4 * (1 + Kr) ^ 2 * N ^ 16 :=
        mul_le_mul_of_nonneg_left h12_16 (by positivity)
      have hterm3 : 2 * M * Ch ^ 2 * N ^ 4 ≤ 2 * M * E2 ^ 2 * N ^ 16 := by
        have h1 : 2 * M * Ch ^ 2 * N ^ 4 = 2 * M * (Ch ^ 2 * N ^ 4) := by ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hCh2 (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h12_16 (by positivity))
      calc 4 * Real.exp 4 * (N ^ 2 * c2 + c1) * (N ^ 2 + Kr * N ^ 2) ^ 2 +
              8 * Real.exp 4 * N ^ 4 * (N ^ 4 + Kr * N ^ 2) ^ 2 + 2 * M * Ch ^ 2 * N ^ 4
          ≤ 4 * Real.exp 4 * (20 * M + 1) * (1 + Kr) ^ 2 * N ^ 16 +
              8 * Real.exp 4 * (1 + Kr) ^ 2 * N ^ 16 + 2 * M * E2 ^ 2 * N ^ 16 := by linarith
        _ = C3 * N ^ 16 := by simp only [C3]; ring
    exact hI3b.trans (hf3.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)))
  refine ⟨hI3, ?_, fun x hx => ?_⟩
  · have h1 : √(∫ x in Ioi 0, hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x) ≤
        √C3 * N ^ 8 * (Δ ^ 2 + 1 / B) := by
      calc √(∫ x in Ioi 0, hChi ρ B A0 wf χ f u v w0 x ^ 2 * gw a x)
          ≤ √(C3 * N ^ 16 * (Δ ^ 2 + 1 / B) ^ 2) := Real.sqrt_le_sqrt hI3v
        _ = √(C3 * (N ^ 8 * (Δ ^ 2 + 1 / B)) ^ 2) := by congr 1; ring
        _ = √C3 * (N ^ 8 * (Δ ^ 2 + 1 / B)) := by
            rw [Real.sqrt_mul hC3_0.le, Real.sqrt_sq (by positivity)]
        _ = √C3 * N ^ 8 * (Δ ^ 2 + 1 / B) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by positivity))
  · have hpt := H.pt_env hρ hN hx
    have hCh_le : Ch ≤ E2 * N ^ 4 := by
      have h1 : Real.exp (2 ^ ρ) + N + 3 ≤ E2 * N := by
        have : Real.exp (2 ^ ρ) + 3 ≤ (Real.exp (2 ^ ρ) + 3) * N :=
          le_mul_of_one_le_right (by positivity) hN
        change Real.exp (2 ^ ρ) + N + 3 ≤ (Real.exp (2 ^ ρ) + 4) * N
        linarith
      calc Ch = N ^ 3 * (Real.exp (2 ^ ρ) + N + 3) := rfl
        _ ≤ N ^ 3 * (E2 * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = E2 * N ^ 4 := by ring
    have hN68 : N ^ 6 ≤ N ^ 8 := pow_le_pow_right₀ hN (by omega)
    have hN78 : N ^ 7 ≤ N ^ 8 := pow_le_pow_right₀ hN (by omega)
    have hcoeff : 198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) * N ^ 7 + Ch * N ^ 2 ≤
        (√C3 + C4 + 1) * N ^ 8 := by
      have h1 : Ch * N ^ 2 ≤ E2 * N ^ 6 := by
        calc Ch * N ^ 2 ≤ (E2 * N ^ 4) * N ^ 2 := mul_le_mul_of_nonneg_right hCh_le (sq_nonneg _)
          _ = E2 * N ^ 6 := by ring
      have h2 : E2 * N ^ 6 ≤ E2 * N ^ 8 := mul_le_mul_of_nonneg_left hN68 hE2_0.le
      have h3 : 198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) * N ^ 7 ≤
          198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) * N ^ 8 :=
        mul_le_mul_of_nonneg_left hN78 (by positivity)
      have h4 : 0 ≤ (√C3 + 1) * N ^ 8 := by positivity
      show _ ≤ (√C3 + (198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) + E2) + 1) * N ^ 8
      linarith
    refine hpt.trans ?_
    have hfac : 0 ≤ P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by positivity
    calc (198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) * N ^ 7 + Ch * N ^ 2) *
            P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)
        = (198 * Real.exp 2 * Real.exp (1 / 8) * (1 + Kr) * N ^ 7 + Ch * N ^ 2) *
            (P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)) := by ring
      _ ≤ ((√C3 + C4 + 1) * N ^ 8) * (P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x)) :=
            mul_le_mul_of_nonneg_right hcoeff hfac
      _ = (√C3 + C4 + 1) * N ^ 8 * P ^ 2 * (Δ ^ 2 + 1 / B) * (1 + x) := by ring


end ProfileAndChartScales

end ThermoBlowup.Dyn.VIIB
