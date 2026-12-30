/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 8): Proof of `rc9:reg` (#71)

* `rc9_reg_of` (`#71`, paper line 30118 — consumed by `rc9:chart` and `rc9:cont`): proves
  `rc9_reg_statement' PF` chaining:
  - `RieszC1.{rieszP_pert_C1, rank_one_eigenvalue}`, `RieszPerturb.{pert_isResolventOn,
    pert_open_diff, finrank_range_eq_of_idem}`, `RieszProj.riesz_package`, and
    `PinColumns.ring_inverse_hasDerivAt` to construct the local `C¹` fixed-space Riesz
    projections `Pi0 : ℝ → (H2Space a₀ →L[ℂ] H2Space a₀)` mapping into `𝒟₀` AND prove
    `C¹` regularity of every eigenvalue `λ_i` (`DifferentiableAt` + `ContinuousOn (deriv λ_i)`);
  - Compactness (`IsCompact.exists_bound_of_continuousOn`) for the uniform `(1 + x)^3`
    envelope `CI` of `F_a, Ḟ_a` on `[β₁, β₂]`;
  - Dominated differentiation under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    + `MeasureTheory.continuousOn_of_dominated`) to prove part `(d)` (`β ↦ pinFnAt wPin ν β Yu Yv`
    is `C¹` on `[β₁, β₂]` for every `Yv` continuous on `[1/2, 2]`).
-/
import ThermoBlowup.DynVIIC7
import ThermoBlowup.RieszC1

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIC

/-! ### 1. Literal Parts III–IV inputs for `#71 rc9:reg` -/

namespace Need

/-- Literal Parts III–IV inputs for **Lemma `rc9:reg` (#71)** (paper lines 30118–30205):
1. Part III (`assemblev3:parameter-scalars`, `assemblev3:theorem`, `geomprepv4:*`):
   `a, μ, P` are `C¹` on `(βstar, ∞)` with `deriv a > 0` and `P ≥ 8 (|c₀| + 1)`;
   `(β, x) ↦ (f, f', w₀, w₀', ḟ, ẇ₀)` is jointly continuous on `(βstar, ∞) × [0, ∞)`;
   `β ↦ profW' ν β x` has jointly continuous `β`-derivative on `(βstar, ∞) × [1/2, 2]`;
   `E_β` is `C¹` into `L^∞`; `|F_a| + |Ḟ_a| ≤ N(a) P^2 (1 + x)^3`; and `pinNormDenom ≠ 0`.
2. Part IV (`ampparamv4:domain`, `uc8:pinned`, `uc8:fastcol`, `filteredprepv6:chivalues`):
   At each `β₀ > βstar`, there is a fixed-domain realization `Tβ` of `𝓛_β` on
   `𝒟₀ = (ouDomain D₀.ha).prod (ouDomain D₀.ha)` with `Tβ β₀ = D₀.linOp`, `z₀ ∈ nonEig D₀.linOp`,
   and `C¹` relative perturbation `K β = (Tβ β - D₀.linOp) R₀(z₀)` near `β₀`; together with
   domain-inclusion identification (matching `lamI` with the perturbed eigenvalue of `Tβ` inside
   `C(λ_i(β₀), r_i(β₀))` and matching `rieszP (pertRes ...)` with `rieszP D.res` on `ℋ₀ ∩ X_β²`)
   and the uniform `Cpol * (1 + x)` bound on `Π^0_{i,β} φ_{i,β₀}` and its derivative. -/
def RegInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Nenv : PosPoly) (βstar : ℝ), βmin < βstar ∧
    -- (1) Part III scalar & profile `C¹` regularity on `Ioi βstar`
    (∀ β > βstar,
      (∃ da > 0, HasDerivAt (refA ν) da β) ∧
      DifferentiableAt ℝ (refMu ν) β ∧
      DifferentiableAt ℝ (refP ν) β ∧
      0 ≤ refA ν β ∧
      8 * (|innerC0| + 1) ≤ refP ν β ∧
      R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≠ 0) ∧
    ContinuousOn (refA ν) (Ioi βstar) ∧
    ContinuousOn (deriv (refA ν)) (Ioi βstar) ∧
    ContinuousOn (refMu ν) (Ioi βstar) ∧
    ContinuousOn (deriv (refMu ν)) (Ioi βstar) ∧
    ContinuousOn (refP ν) (Ioi βstar) ∧
    ContinuousOn (deriv (refP ν)) (Ioi βstar) ∧
    ContinuousOn (fun p : ℝ × ℝ => profF ν p.1 p.2) (Ioi βstar ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (profF ν p.1) p.2) (Ioi βstar ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => profW ν p.1 p.2) (Ioi βstar ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => profW' ν p.1 p.2) (Ioi βstar ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => refSdotU ν p.1 p.2) (Ioi βstar ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => refSdotV ν p.1 p.2) (Ioi βstar ×ˢ Ici 0) ∧
    (∃ dw' : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => dw' p.1 p.2) (Ioi βstar ×ˢ Icc (1 / 2) 2) ∧
      ∀ β > βstar, ∀ x ∈ Icc (1 / 2 : ℝ) 2,
        HasDerivAt (fun β' => profW' ν β' x) (dw' β x) β) ∧
    (∀ β₁ β₂ : ℝ, βstar < β₁ → β₁ ≤ β₂ →
      ∀ β₀ ∈ Icc β₁ β₂, ∀ ε > 0, ∃ δ > 0, ∀ β ∈ Icc β₁ β₂, |β - β₀| < δ → ∀ x ≥ 0,
        |profEvalE ν β x - profEvalE ν β₀ x| < ε ∧
        |refDot (fun β' => profEvalE ν β' x) β - refDot (fun β' => profEvalE ν β' x) β₀| < ε) ∧
    (∀ β > βstar, ∀ x ≥ 0,
      |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤
        Nenv.eval (refA ν β) * (refP ν β) ^ 2 * (1 + x) ^ 3) ∧
    -- (2) Part IV fixed-domain realization `Tβ` & domain-inclusion identification near each `β₀ > βstar`
    (∀ (β₀ : ℝ) (hβ₀ : βmin ≤ β₀), βstar < β₀ →
      let a₀ := refA ν β₀
      let D₀ := PF.coupled β₀ hβ₀
      let S₀ := PF.five β₀ hβ₀
      ∃ (z₀ : ℂ) (hz₀ : z₀ ∈ nonEig D₀.linOp)
        (Tβ : ℝ → (ouDomain D₀.ha).prod (ouDomain D₀.ha) →ₗ[ℂ] H2Space a₀)
        (K Kd : ℝ → (H2Space a₀ →L[ℂ] H2Space a₀)),
        Tβ β₀ = D₀.linOp ∧
        (∀ β g, K β g =
          Tβ β ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩ -
          D₀.linOp ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩) ∧
        (∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β ∧ ContinuousAt Kd β) ∧
        ∀ i : ModeIdx,
          let Pi0 := fun β => rieszP (pertRes D₀.res (K β) z₀) (S₀.eig i : ℂ) (S₀.rad i)
          -- Eigenvalue identification with `Tβ` inside `C(λ_i(β₀), r_i(β₀))`
          (∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
            let lam := ((PF.five β hβ).eig i : ℂ)
            dist lam (S₀.eig i : ℂ) < S₀.rad i ∧
            ∃ u : (ouDomain D₀.ha).prod (ouDomain D₀.ha), (u : H2Space a₀) ≠ 0 ∧
              Tβ β u = lam • (u : H2Space a₀)) ∧
          -- Agreement of `Pi0` with `rieszP D.res` on `ℋ₀ ∩ X_β²` + uniform `(1 + x)` bound
          ∃ (δid Cpol : ℝ), 0 < δid ∧ 0 < Cpol ∧
            ∀ β (hβ : βmin ≤ β), β ∈ Ioo (β₀ - δid) (β₀ + δid) →
              let D := PF.coupled β hβ
              let S := PF.five β hβ
              (∀ (gu gv : ℝ → ℝ),
                MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a₀) →
                MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a₀) →
                MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure (refA ν β)) →
                MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure (refA ν β)) →
                let u₀ : H2Space a₀ :=
                  (R10.toLpOU a₀ (fun x => (gu x : ℂ)), R10.toLpOU a₀ (fun x => (gv x : ℂ)))
                let uβ : H2Space (refA ν β) :=
                  (R10.toLpOU (refA ν β) (fun x => (gu x : ℂ)),
                   R10.toLpOU (refA ν β) (fun x => (gv x : ℂ)))
                ∀ x ≥ 0,
                  ouRep D₀.ha (Pi0 β u₀).1 x =
                    ouRep D.ha (rieszP D.res (S.eig i : ℂ) (S.rad i) uβ).1 x ∧
                  ouRep D₀.ha (Pi0 β u₀).2 x =
                    ouRep D.ha (rieszP D.res (S.eig i : ℂ) (S.rad i) uβ).2 x) ∧
              (let phiImg := Pi0 β (S₀.phi i : H2Space a₀)
               ∀ x ≥ 0,
                 ‖ouRep D₀.ha phiImg.1 x‖ + ‖ouRep D₀.ha phiImg.2 x‖ +
                   ‖deriv (ouRep D₀.ha phiImg.1) x‖ + ‖deriv (ouRep D₀.ha phiImg.2) x‖ ≤
                   Cpol * (1 + x)))

end Need

/-! ### 2. Modular operator-theory & Leibniz-rule lemmas for `#71 rc9:reg` -/

/-- Unconditional proof from `FiveModeData` that the Riesz projection of each of the five modes
has rank one (`Module.finrank ℂ (LinearMap.range (rieszP D.res (S.eig i) (S.rad i))) = 1`). -/
private lemma rank_one_rieszP_of_fiveMode {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    Module.finrank ℂ
      (LinearMap.range ((rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →L[ℂ] H2Space a) :
        H2Space a →ₗ[ℂ] H2Space a)) = 1 := by
  set φ : H2Space a := (S.phi i : H2Space a)
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 := S.hbiorth i i
    simp only [↓reduceIte] at h1
    change S.psi i φ = 1 at h1
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hrange : LinearMap.range
      ((rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →L[ℂ] H2Space a) :
        H2Space a →ₗ[ℂ] H2Space a) = Submodule.span ℂ ({φ} : Set (H2Space a)) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      change rieszP D.res (S.eig i : ℂ) (S.rad i) u ∈ Submodule.span ℂ ({φ} : Set (H2Space a))
      rw [S.hpsi_riesz i u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton φ))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨φ, ?_⟩
      change rieszP D.res (S.eig i : ℂ) (S.rad i) φ = φ
      rw [S.hpsi_riesz i φ]
      have h1 := S.hbiorth i i
      simp only [↓reduceIte] at h1
      change S.psi i φ = 1 at h1
      rw [h1, one_smul]
  rw [hrange, finrank_span_singleton hφ_ne]

/-- Helper: if `f : ℝ → E` has `HasDerivAt f (f' β) β` and `ContinuousAt f' β` on an open interval
`Ioo a b`, then `ContDiffOn ℝ 1 f (Ioo a b)`. -/
private lemma contDiffOn_one_of_hasDerivAt_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {a b : ℝ}
    (h : ∀ β ∈ Ioo a b, HasDerivAt f (f' β) β ∧ ContinuousAt f' β) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun β hβ => (h β hβ).1.differentiableAt.differentiableWithinAt, fun β hβ => ?_⟩
  have hfeq : derivWithin f (Ioo a b) =ᶠ[𝓝 β] f' := by
    filter_upwards [isOpen_Ioo.mem_nhds hβ] with t ht
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), (h t ht).1.deriv]
  exact ((h β hβ).2.congr hfeq.symm).continuousWithinAt

/-- Pure complex/real quotient rule for a simple real eigenvalue branch `lamI` satisfying
`(z₁ - lamI β) * den β = num β` with `num, den` `C¹` near `β₀` and `num β₀ ≠ 0`. -/
private lemma real_eig_C1_of_quotient {β₀ : ℝ} {z₁ : ℂ} {lamI : ℝ → ℝ}
    {num dnum den dden : ℝ → ℂ}
    (hnum : ∀ᶠ β in 𝓝 β₀, HasDerivAt num (dnum β) β ∧ ContinuousAt dnum β)
    (hden : ∀ᶠ β in 𝓝 β₀, HasDerivAt den (dden β) β ∧ ContinuousAt dden β)
    (hrel : ∀ᶠ β in 𝓝 β₀, (z₁ - (lamI β : ℂ)) * den β = num β)
    (hnum0 : num β₀ ≠ 0) :
    DifferentiableAt ℝ lamI β₀ ∧ ContinuousAt (deriv lamI) β₀ := by
  have hden0_ne : den β₀ ≠ 0 := by
    intro h0
    have hr0 := hrel.self_of_nhds
    rw [h0, mul_zero] at hr0
    exact hnum0 hr0.symm
  have hev_den_ne : ∀ᶠ β in 𝓝 β₀, den β ≠ 0 :=
    hden.self_of_nhds.1.continuousAt.eventually_ne hden0_ne
  let qfn : ℝ → ℝ := fun β => (z₁ - num β / den β).re
  let dqfn : ℝ → ℝ := fun β => (-((dnum β * den β - num β * dden β) / (den β) ^ 2)).re
  have hlam_eq_q : lamI =ᶠ[𝓝 β₀] qfn := by
    filter_upwards [hrel, hev_den_ne] with β h1 h2
    have hc : (lamI β : ℂ) = z₁ - num β / den β := by
      rw [← h1, mul_div_cancel_right₀ _ h2]; ring
    have := congrArg Complex.re hc
    simpa only [Complex.ofReal_re] using this
  have hq_C1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt qfn (dqfn β) β ∧ ContinuousAt dqfn β := by
    filter_upwards [hnum, hden, hev_den_ne] with β hn hd hne
    have hdiv : HasDerivAt (fun t => z₁ - num t / den t)
        (-((dnum β * den β - num β * dden β) / (den β) ^ 2)) β :=
      (hn.1.div hd.1 hne).const_sub z₁
    have hre : HasDerivAt qfn (dqfn β) β :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β hdiv
    refine ⟨hre, ?_⟩
    have hc_num : ContinuousAt (fun t => dnum t * den t - num t * dden t) β :=
      (hn.2.mul hd.1.continuousAt).sub (hn.1.continuousAt.mul hd.2)
    have hc_den : ContinuousAt (fun t => (den t) ^ 2) β := hd.1.continuousAt.pow 2
    have hc_div : ContinuousAt (fun t => -((dnum t * den t - num t * dden t) / (den t) ^ 2)) β :=
      (hc_num.div hc_den (pow_ne_zero 2 hne)).neg
    exact Complex.continuous_re.continuousAt.comp hc_div
  have hlam_diff : HasDerivAt lamI (dqfn β₀) β₀ :=
    hq_C1.self_of_nhds.1.congr_of_eventuallyEq hlam_eq_q
  have hderiv_eq : deriv lamI =ᶠ[𝓝 β₀] dqfn := by
    have hq_eq_ev : ∀ᶠ β in 𝓝 β₀, deriv lamI β = deriv qfn β :=
      (hlam_eq_q.eventuallyEq_nhds).mono fun β hβ => hβ.deriv_eq
    filter_upwards [hq_eq_ev, hq_C1] with β heq hq
    rw [heq, hq.1.deriv]
  exact ⟨hlam_diff.differentiableAt, hq_C1.self_of_nhds.2.congr hderiv_eq.symm⟩

/-- Polymorphic local `C¹` Riesz projection branch and `C¹` eigenvalue branch at `β₀` from
`RieszC1` & `RieszPerturb` (abstract over any complex Banach space `E`, avoiding `Lp` unfolding):
1. `Pi0 β := rieszP (pertRes R (K β) z₀) c r` is `C¹` on `Ioo (β₀ - δ) (β₀ + δ)` and maps `E` into `D`;
2. `lamI` is differentiable at `β₀` with `deriv lamI` continuous at `β₀`. -/
private lemma riesz_branch_C1_and_eig_C1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (hres : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : Metric.sphere c r ⊆ U)
    (hrank0 : Module.finrank ℂ (LinearMap.range ((rieszP R c r : E →L[ℂ] E) : E →ₗ[ℂ] E)) = 1)
    {φ : E} {ψ : E →L[ℂ] ℂ} (hψP : ψ (rieszP R c r φ) ≠ 0)
    {β₀ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {Tβ : ℝ → D →ₗ[ℂ] E} {K Kd : ℝ → (E →L[ℂ] E)}
    (hT0 : Tβ β₀ = T)
    (hK : ∀ β g, K β g = Tβ β ⟨R z₀ g, hres.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, hres.mem z₀ hz₀ g⟩)
    (hKC1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β ∧ ContinuousAt Kd β)
    {lamI : ℝ → ℝ}
    (hEigId : ∀ᶠ β in 𝓝 β₀,
      dist (lamI β : ℂ) c < r ∧
      ∃ u : D, (u : E) ≠ 0 ∧ Tβ β u = (lamI β : ℂ) • (u : E)) :
    let Pi0 : ℝ → (E →L[ℂ] E) := fun β => rieszP (pertRes R (K β) z₀) c r
    (∃ δ > 0,
      ContDiffOn ℝ 1 Pi0 (Ioo (β₀ - δ) (β₀ + δ)) ∧
      ∀ β ∈ Ioo (β₀ - δ) (β₀ + δ), ∀ u : E, Pi0 β u ∈ D) ∧
    (DifferentiableAt ℝ lamI β₀ ∧ ContinuousAt (deriv lamI) β₀) := by
  set Pi0 : ℝ → (E →L[ℂ] E) := fun β => rieszP (pertRes R (K β) z₀) c r
  have hRc : ContinuousOn R (Metric.sphere c r) := hRd.continuousOn.mono hS
  have hK0 : K β₀ = 0 := by ext g; simp [hK, hT0]
  have hPiC1 := rieszP_pert_C1 hr hRc z₀ hK0 (hKC1.mono fun _ h => h.1) (hKC1.mono fun _ h => h.2)
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (Metric.sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKc0 : Tendsto K (𝓝 β₀) (𝓝 0) := by
    have := hKC1.self_of_nhds.1.continuousAt.tendsto
    rwa [hK0] at this
  have hev_small : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < 1 / (2 * max N 1) := by
    have h := hKc0.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have hbase : pertRes R (K β₀) z₀ = R := by
    funext z; simp [pertRes, relComp, hK0]
  have hPi_cont0 : Tendsto Pi0 (𝓝 β₀) (𝓝 (rieszP R c r)) := by
    have := hPiC1.self_of_nhds.1.continuousAt.tendsto
    rwa [hbase] at this
  have hev_idem : ∀ᶠ β in 𝓝 β₀, ‖Pi0 β - rieszP R c r‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hPi_cont0).eventually (gt_mem_nhds one_pos)
  have hev_sphere : ∀ᶠ β in 𝓝 β₀,
      Metric.sphere c r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)} := by
    filter_upwards [hev_small] with β hβ z hz
    refine ⟨hS hz, isUnit_one_sub_of_norm_lt_one ?_⟩
    calc ‖relComp R (K β) z₀ z‖
        ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
      _ ≤ ‖K β‖ * max N 1 :=
          mul_le_mul_of_nonneg_left ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _)
      _ < 1 / (2 * max N 1) * max N 1 := mul_lt_mul_of_pos_right hβ hN1
      _ = 1 / 2 := by field_simp [hN1.ne']
      _ < 1 := by norm_num
  -- Part 1: extract `δ > 0` for `ContDiffOn ℝ 1 Pi0` and range in `D`
  have hcomb1 := hPiC1.and hev_sphere
  rw [Metric.eventually_nhds_iff] at hcomb1
  obtain ⟨δ, hδ, hball1⟩ := hcomb1
  have hPart1 : ContDiffOn ℝ 1 Pi0 (Ioo (β₀ - δ) (β₀ + δ)) ∧
      ∀ β ∈ Ioo (β₀ - δ) (β₀ + δ), ∀ u : E, Pi0 β u ∈ D := by
    have hmem_ball : ∀ β ∈ Ioo (β₀ - δ) (β₀ + δ), dist β β₀ < δ := fun β hβ => by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [hβ.1], by linarith only [hβ.2]⟩
    refine ⟨contDiffOn_one_of_hasDerivAt_continuousAt (fun β hβ => (hball1 (hmem_ball β hβ)).1),
      fun β hβ u => ?_⟩
    have hsph := (hball1 (hmem_ball β hβ)).2
    obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU hRd hcpt z₀ (K β)
    have hpkg := riesz_package (pert_isResolventOn hres hz₀ (hK β)) hVo hVd hVc hr hsph
    exact hpkg.2.2.2.1 u
  -- Part 2: `C¹` regularity of `lamI` at `β₀` via `rank_one_eigenvalue` and Rayleigh-resolvent quotient
  have hPart2 : DifferentiableAt ℝ lamI β₀ ∧ ContinuousAt (deriv lamI) β₀ := by
    set z₁ : ℂ := c + r
    have hz₁_sph : z₁ ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
    set G₁ : E →L[ℂ] E := 1 + (z₀ - z₁) • R z₁
    set A : ℝ → (E →L[ℂ] E) := fun β => 1 - K β * G₁
    set Rz : ℝ → (E →L[ℂ] E) := fun β => pertRes R (K β) z₀ z₁
    have hidem0 := (riesz_package hres hU hRd hcpt hr hS).1
    have hRz_C1 : ∀ᶠ β in 𝓝 β₀,
        HasDerivAt Rz (R z₁ * (-(Ring.inverse (A β) * (-(Kd β * G₁)) * Ring.inverse (A β)))) β ∧
        ContinuousAt (fun t => R z₁ * (-(Ring.inverse (A t) * (-(Kd t * G₁)) * Ring.inverse (A t)))) β := by
      filter_upwards [hKC1, hev_sphere] with β hKβ hsph
      have hu : IsUnit (A β) := (hsph hz₁_sph).2
      obtain ⟨u, hu_eq⟩ := hu
      have hAd : HasDerivAt A (-(Kd β * G₁)) β := (hKβ.1.mul_const G₁).const_sub 1
      have hinv_d : HasDerivAt (fun t => Ring.inverse (A t)) (-(↑u⁻¹ * (-(Kd β * G₁)) * ↑u⁻¹)) β :=
        ring_inverse_hasDerivAt u hAd hu_eq.symm
      have hu_inv : (↑u⁻¹ : E →L[ℂ] E) = Ring.inverse (A β) := by
        rw [← hu_eq, Ring.inverse_unit]
      rw [hu_inv] at hinv_d
      refine ⟨hinv_d.const_mul (R z₁), ?_⟩
      have hinv_c : ContinuousAt (fun t => Ring.inverse (A t)) β := by
        have hAc : ContinuousAt A β := hAd.continuousAt
        have hri : ContinuousAt Ring.inverse (A β) := by
          rw [← hu_eq]; exact NormedRing.inverse_continuousAt u
        exact hri.comp hAc
      have hKd_c : ContinuousAt (fun t => -(Kd t * G₁)) β := (hKβ.2.mul continuousAt_const).neg
      exact continuousAt_const.mul ((hinv_c.mul hKd_c).mul hinv_c).neg
    set num : ℝ → ℂ := fun β => ψ (Pi0 β φ)
    set den : ℝ → ℂ := fun β => ψ (Rz β (Pi0 β φ))
    set dnum : ℝ → ℂ := fun β => ψ (pdotInt R (K β) (Kd β) z₀ c r φ)
    set dRz : ℝ → (E →L[ℂ] E) :=
      fun β => R z₁ * (-(Ring.inverse (A β) * (-(Kd β * G₁)) * Ring.inverse (A β)))
    set dden : ℝ → ℂ := fun β => ψ ((dRz β * Pi0 β + Rz β * pdotInt R (K β) (Kd β) z₀ c r) φ)
    have hnum_C1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt num (dnum β) β ∧ ContinuousAt dnum β := by
      filter_upwards [hPiC1] with β hβ
      have h1 : HasDerivAt (fun t => Pi0 t φ) (pdotInt R (K β) (Kd β) z₀ c r φ) β :=
        ((ContinuousLinearMap.apply ℂ E φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hβ.1
      refine ⟨(ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β h1, ?_⟩
      have hc1 : ContinuousAt (fun t => pdotInt R (K t) (Kd t) z₀ c r φ) β :=
        ((ContinuousLinearMap.apply ℂ E φ).continuous.continuousAt).comp hβ.2
      exact ψ.continuous.continuousAt.comp hc1
    have hden_C1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt den (dden β) β ∧ ContinuousAt dden β := by
      filter_upwards [hPiC1, hRz_C1] with β hP hR
      have hprod : HasDerivAt (fun t => Rz t * Pi0 t)
          (dRz β * Pi0 β + Rz β * pdotInt R (K β) (Kd β) z₀ c r) β := hR.1.mul hP.1
      have h1 : HasDerivAt (fun t => (Rz t * Pi0 t) φ)
          ((dRz β * Pi0 β + Rz β * pdotInt R (K β) (Kd β) z₀ c r) φ) β :=
        ((ContinuousLinearMap.apply ℂ E φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hprod
      refine ⟨(ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β h1, ?_⟩
      have hc0 : ContinuousAt (fun t => dRz t * Pi0 t + Rz t * pdotInt R (K t) (Kd t) z₀ c r) β :=
        (hR.2.mul hP.1.continuousAt).add (hR.1.continuousAt.mul hP.2)
      have hc1 : ContinuousAt (fun t => (dRz t * Pi0 t + Rz t * pdotInt R (K t) (Kd t) z₀ c r) φ) β :=
        ((ContinuousLinearMap.apply ℂ E φ).continuous.continuousAt).comp hc0
      exact ψ.continuous.continuousAt.comp hc1
    have hrel : ∀ᶠ β in 𝓝 β₀, (z₁ - (lamI β : ℂ)) * den β = num β := by
      filter_upwards [hev_sphere, hev_idem, hEigId] with β hsph hid hId
      obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU hRd hcpt z₀ (K β)
      have hresβ := pert_isResolventOn hres hz₀ (hK β)
      have hidemβ := (riesz_package hresβ hVo hVd hVc hr hsph).1
      have hrankβ : Module.finrank ℂ
          (LinearMap.range ((Pi0 β : E →L[ℂ] E) : E →ₗ[ℂ] E)) = 1 := by
        rw [finrank_range_eq_of_idem hidemβ hidem0 hid, hrank0]
      obtain ⟨lamβ, _, honly, haction⟩ := rank_one_eigenvalue hresβ hVo hVd hVc hr hsph hrankβ
      obtain ⟨hdist, u, hu_ne, hu_eig⟩ := hId
      have heq_lam : (lamI β : ℂ) = lamβ := honly u _ hu_ne hu_eig hdist
      have hact := congrArg ψ (haction φ z₁ (hsph hz₁_sph))
      rw [map_smul, smul_eq_mul, ← heq_lam] at hact
      exact hact
    have hnum0 : num β₀ ≠ 0 := by
      change ψ (Pi0 β₀ φ) ≠ 0
      have hPi0 : Pi0 β₀ = rieszP R c r := by simp only [Pi0, hbase]
      rw [hPi0]; exact hψP
    exact real_eig_C1_of_quotient hnum_C1 hden_C1 hrel hnum0
  exact ⟨⟨δ, hδ, hPart1⟩, hPart2⟩

/-- Outside `[1/2, 2]`, `wPin (c₀ + P * (x - 1))` and its derivative vanish once `P ≥ 8(|c₀| + 1)`. -/
private lemma pinWeight_zero_outside {wPin : ℝ → ℝ} (hw : IsPinWeight wPin) {P x : ℝ}
    (hP8 : 8 * (|innerC0| + 1) ≤ P) (hx : x ∉ Icc (1 / 2 : ℝ) 2) :
    wPin (innerC0 + P * (x - 1)) = 0 ∧ deriv wPin (innerC0 + P * (x - 1)) = 0 := by
  have hP0 : 0 < P := by linarith only [hP8, abs_nonneg innerC0]
  have hx_far : 1 / 2 < |x - 1| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith only [hlt])]; linarith only [hlt]
    · rw [abs_of_pos (by linarith only [hgt])]; linarith only [hgt]
  have hη_gt1 : 1 < |innerC0 + P * (x - 1)| := by
    have h1 : P * |x - 1| - |innerC0| ≤ |innerC0 + P * (x - 1)| := by
      have htri := abs_sub_abs_le_abs_sub (P * (x - 1)) (-innerC0)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos hP0] at htri
      linarith only [htri]
    have h2 : P * (1 / 2) < P * |x - 1| := mul_lt_mul_of_pos_left hx_far hP0
    linarith only [h1, h2, hP8, abs_nonneg innerC0]
  refine ⟨hw.2.1 _ hη_gt1.le, ?_⟩
  have hev : wPin =ᶠ[𝓝 (innerC0 + P * (x - 1))] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {η : ℝ | 1 < |η|} := isOpen_lt continuous_const continuous_abs
    exact Filter.mem_of_superset (hopen.mem_nhds hη_gt1) fun η hη => hw.2.1 η (le_of_lt hη)
  rw [hev.deriv_eq]; simp

private lemma continuousOn_slice_snd {G : ℝ → ℝ → ℝ} {S T : Set ℝ} {β : ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (S ×ˢ T)) (hβ : β ∈ S) :
    ContinuousOn (G β) T :=
  hG.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hβ, hx⟩)

private lemma continuousOn_slice_fst {G : ℝ → ℝ → ℝ} {S T : Set ℝ} {x : ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (S ×ˢ T)) (hx : x ∈ T) :
    ContinuousOn (fun β => G β x) S :=
  hG.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hβ => ⟨hβ, hx⟩)

private lemma aestronglyMeasurable_of_continuousOn_support {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (1 / 2 : ℝ) 2))
    (hzero : ∀ x, x ∉ Icc (1 / 2 : ℝ) 2 → f x = 0) :
    AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
  have hsupp : f = (Icc (1 / 2 : ℝ) 2).indicator f := by
    funext x
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  rw [hsupp]
  have hvol : AEStronglyMeasurable ((Icc (1 / 2 : ℝ) 2).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hcont.aestronglyMeasurable measurableSet_Icc)
  exact hvol.mono_measure Measure.restrict_le_self

/-- Dominated differentiation under the integral for `β ↦ pinRaw wPin (refP ν β) (g β)` on
`[β₁, β₂]` whenever `refP ν` is `C¹` and `≥ 8(|c₀| + 1)` on an open neighborhood of `[β₁, β₂]` and
`(β, x) ↦ (g β x, ∂_β g β x)` are jointly continuous on `Ioo a b ×ˢ Icc (1/2) 2`. -/
private lemma pinRaw_param_C1 {wPin : ℝ → ℝ} {Pfn : ℝ → ℝ} {g dg : ℝ → ℝ → ℝ} {a b β₁ β₂ : ℝ}
    (hw : IsPinWeight wPin) (ha1 : a < β₁) (_h12 : β₁ ≤ β₂) (h2b : β₂ < b)
    (hP_diff : ∀ β ∈ Ioo a b, DifferentiableAt ℝ Pfn β)
    (hP_cont : ContinuousOn Pfn (Ioo a b))
    (hP'_cont : ContinuousOn (deriv Pfn) (Ioo a b))
    (hP_ge : ∀ β ∈ Ioo a b, 8 * (|innerC0| + 1) ≤ Pfn β)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Icc (1 / 2) 2))
    (hdg_cont : ContinuousOn (fun p : ℝ × ℝ => dg p.1 p.2) (Ioo a b ×ˢ Icc (1 / 2) 2))
    (hg_diff : ∀ β ∈ Ioo a b, ∀ x ∈ Icc (1 / 2 : ℝ) 2, HasDerivAt (fun β' => g β' x) (dg β x) β) :
    (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (fun β' => pinRaw wPin (Pfn β') (g β')) β) ∧
    ContinuousOn (deriv (fun β' => pinRaw wPin (Pfn β') (g β'))) (Icc β₁ β₂) := by
  have hw_cont : Continuous wPin := hw.1.continuous
  have hw'_cont : Continuous (deriv wPin) := (hw.1.continuous_deriv (by simp))
  have hw_diff : ∀ η, HasDerivAt wPin (deriv wPin η) η := fun η =>
    (hw.1.differentiable (by simp) η).hasDerivAt
  have hw_zero_out : ∀ β ∈ Ioo a b, ∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) 2 →
      wPin (innerC0 + Pfn β * (x - 1)) = 0 ∧ deriv wPin (innerC0 + Pfn β * (x - 1)) = 0 :=
    fun β hβ _ hx => pinWeight_zero_outside hw (hP_ge β hβ) hx
  set F : ℝ → ℝ → ℝ := fun β x => wPin (innerC0 + Pfn β * (x - 1)) * g β x
  set F' : ℝ → ℝ → ℝ := fun β x =>
    deriv wPin (innerC0 + Pfn β * (x - 1)) * (deriv Pfn β * (x - 1)) * g β x +
      wPin (innerC0 + Pfn β * (x - 1)) * dg β x
  -- Compact neighborhood `[a', b'] ⊂ (a, b)` covering `[β₁, β₂]`
  set a' : ℝ := (a + β₁) / 2
  set b' : ℝ := (β₂ + b) / 2
  have ha_lt_a' : a < a' := by dsimp only [a']; linarith only [ha1]
  have ha'_lt_1 : a' < β₁ := by dsimp only [a']; linarith only [ha1]
  have h2_lt_b' : β₂ < b' := by dsimp only [b']; linarith only [h2b]
  have hb'_lt_b : b' < b := by dsimp only [b']; linarith only [h2b]
  have hKsub : Icc a' b' ⊆ Ioo a b := fun β hβ =>
    ⟨lt_of_lt_of_le ha_lt_a' hβ.1, lt_of_le_of_lt hβ.2 hb'_lt_b⟩
  have hP'_contK : ContinuousOn (deriv Pfn) (Icc a' b') := hP'_cont.mono hKsub
  have hg_contK : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
    hg_cont.mono (prod_mono hKsub subset_rfl)
  have hdg_contK : ContinuousOn (fun p : ℝ × ℝ => dg p.1 p.2) (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
    hdg_cont.mono (prod_mono hKsub subset_rfl)
  have hF_contK : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc a' b' ×ˢ Icc (1 / 2) 2) := by
    have harg : ContinuousOn (fun p : ℝ × ℝ => innerC0 + Pfn p.1 * (p.2 - 1))
        (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
      continuousOn_const.add
        (((hP_cont.mono hKsub).comp continuousOn_fst (fun p (hp : p ∈ Icc a' b' ×ˢ Icc (1 / 2) 2) => hp.1)).mul
          (continuousOn_snd.sub continuousOn_const))
    exact (hw_cont.comp_continuousOn harg).mul hg_contK
  have hF'_contK : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Icc a' b' ×ˢ Icc (1 / 2) 2) := by
    have harg : ContinuousOn (fun p : ℝ × ℝ => innerC0 + Pfn p.1 * (p.2 - 1))
        (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
      continuousOn_const.add
        (((hP_cont.mono hKsub).comp continuousOn_fst (fun p (hp : p ∈ Icc a' b' ×ˢ Icc (1 / 2) 2) => hp.1)).mul
          (continuousOn_snd.sub continuousOn_const))
    have hdP : ContinuousOn (fun p : ℝ × ℝ => deriv Pfn p.1) (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
      hP'_contK.comp continuousOn_fst (fun p (hp : p ∈ Icc a' b' ×ˢ Icc (1 / 2) 2) => hp.1)
    have hsub1 : ContinuousOn (fun p : ℝ × ℝ => p.2 - 1) (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
      continuousOn_snd.sub continuousOn_const
    have h1 : ContinuousOn
        (fun p : ℝ × ℝ => deriv wPin (innerC0 + Pfn p.1 * (p.2 - 1)) * (deriv Pfn p.1 * (p.2 - 1)) * g p.1 p.2)
        (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
      ((hw'_cont.comp_continuousOn harg).mul (hdP.mul hsub1)).mul hg_contK
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ => wPin (innerC0 + Pfn p.1 * (p.2 - 1)) * dg p.1 p.2)
        (Icc a' b' ×ˢ Icc (1 / 2) 2) :=
      (hw_cont.comp_continuousOn harg).mul hdg_contK
    exact h1.add h2
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_contK
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_contK
  set B₁ : ℝ := max M₁ 0
  set bound : ℝ → ℝ := (Icc (1 / 2 : ℝ) 2).indicator (fun _ => B₁)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have hint : Integrable bound volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    exact hint.integrableOn
  -- Pointwise bounds & measurability on `Icc a' b'`
  have hF_meas : ∀ β ∈ Icc a' b', AEStronglyMeasurable (F β) (volume.restrict (Ioi 0)) := fun β hβ =>
    aestronglyMeasurable_of_continuousOn_support (continuousOn_slice_snd hF_contK hβ)
      (fun x hx => by simp only [F, (hw_zero_out β (hKsub hβ) x hx).1, zero_mul])
  have hF'_meas : ∀ β ∈ Icc a' b', AEStronglyMeasurable (F' β) (volume.restrict (Ioi 0)) := fun β hβ =>
    aestronglyMeasurable_of_continuousOn_support (continuousOn_slice_snd hF'_contK hβ)
      (fun x hx => by have hz := hw_zero_out β (hKsub hβ) x hx; simp only [F', hz.1, hz.2, zero_mul, add_zero])
  have hF_int : ∀ β ∈ Icc a' b', IntegrableOn (F β) (Ioi (0 : ℝ)) := by
    intro β hβ
    set B₀ : ℝ := max M₀ 0
    have hb0 : IntegrableOn ((Icc (1 / 2 : ℝ) 2).indicator (fun _ => B₀)) (Ioi (0 : ℝ)) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).integrableOn
    refine Integrable.mono' hb0 (hF_meas β hβ) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · rw [Set.indicator_of_mem hx]
      exact (hM₀ (β, x) ⟨hβ, hx⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]
      simp [F, (hw_zero_out β (hKsub hβ) x hx).1]
  have hF'_bound : ∀ x : ℝ, ∀ β ∈ Icc a' b', ‖F' β x‖ ≤ bound x := by
    intro x β hβ
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM₁ (β, x) ⟨hβ, hx⟩).trans (le_max_left _ _)
    · have hz := hw_zero_out β (hKsub hβ) x hx
      simp only [bound, Set.indicator_of_notMem hx, F', hz.1, hz.2, zero_mul, add_zero, norm_zero,
        le_rfl]
  have hF_deriv_pt : ∀ x : ℝ, ∀ β ∈ Ioo a' b', HasDerivAt (fun β' => F β' x) (F' β x) β := by
    intro x β hβ
    have hβo : β ∈ Ioo a b := hKsub (Ioo_subset_Icc_self hβ)
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · have harg : HasDerivAt (fun β' => innerC0 + Pfn β' * (x - 1)) (deriv Pfn β * (x - 1)) β := by
        simpa using ((hP_diff β hβo).hasDerivAt.mul_const (x - 1)).const_add innerC0
      have hw_d : HasDerivAt (fun β' => wPin (innerC0 + Pfn β' * (x - 1)))
          (deriv wPin (innerC0 + Pfn β * (x - 1)) * (deriv Pfn β * (x - 1))) β :=
        (hw_diff _).comp β harg
      exact hw_d.mul (hg_diff β hβo x hx)
    · have hev : (fun β' => F β' x) =ᶠ[𝓝 β] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hβo] with β' hβ'
        simp [F, (hw_zero_out β' hβ' x hx).1]
      have hz := hw_zero_out β hβo x hx
      have hF'0 : F' β x = 0 := by simp [F', hz.1, hz.2]
      rw [hF'0]
      exact (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq hev
  -- Differentiate the integral at every `β ∈ Icc β₁ β₂`
  set Iint : ℝ → ℝ := fun β => ∫ x in Ioi (0 : ℝ), F β x
  set Iint' : ℝ → ℝ := fun β => ∫ x in Ioi (0 : ℝ), F' β x
  have hI_hasDeriv : ∀ β ∈ Icc β₁ β₂, HasDerivAt Iint (Iint' β) β := by
    intro β hβ
    have hβ_oo : β ∈ Ioo a' b' := ⟨lt_of_lt_of_le ha'_lt_1 hβ.1, lt_of_le_of_lt hβ.2 h2_lt_b'⟩
    have hs : Ioo a' b' ∈ 𝓝 β := isOpen_Ioo.mem_nhds hβ_oo
    have hmeas_ev : ∀ᶠ β' in 𝓝 β, AEStronglyMeasurable (F β') (volume.restrict (Ioi 0)) :=
      Filter.mem_of_superset hs fun β' hβ' => hF_meas β' (Ioo_subset_Icc_self hβ')
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas_ev
      (hF_int β (Ioo_subset_Icc_self hβ_oo)) (hF'_meas β (Ioo_subset_Icc_self hβ_oo))
      (Filter.Eventually.of_forall fun x β' hβ' => hF'_bound x β' (Ioo_subset_Icc_self hβ'))
      hbound_int
      (Filter.Eventually.of_forall fun x β' hβ' => hF_deriv_pt x β' hβ')).2
  have hI'_cont : ContinuousOn Iint' (Icc β₁ β₂) := by
    have hsub12 : Icc β₁ β₂ ⊆ Icc a' b' := Icc_subset_Icc ha'_lt_1.le h2_lt_b'.le
    refine MeasureTheory.continuousOn_of_dominated
      (fun β hβ => hF'_meas β (hsub12 hβ))
      (fun β hβ => Filter.Eventually.of_forall fun x => hF'_bound x β (hsub12 hβ))
      hbound_int
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · exact (continuousOn_slice_fst hF'_contK hx).mono hsub12
    · have hzero : EqOn (fun β => F' β x) (fun _ => 0) (Icc β₁ β₂) := by
        intro β hβ
        have hz := hw_zero_out β (hKsub (hsub12 hβ)) x hx
        simp [F', hz.1, hz.2]
      exact continuousOn_const.congr hzero
  -- Multiply by the constant normalization `(∫ η, wPin η * deriv innerTheta η)⁻¹`
  set cPin : ℝ := (∫ η, wPin η * deriv innerTheta η)⁻¹
  have hpin_eq : (fun β' => pinRaw wPin (Pfn β') (g β')) = fun β' => cPin * Iint β' := rfl
  rw [hpin_eq]
  refine ⟨fun β hβ => ((hI_hasDeriv β hβ).const_mul cPin).differentiableAt, ?_⟩
  have hderiv_eq : EqOn (deriv (fun β' => cPin * Iint β')) (fun β => cPin * Iint' β) (Icc β₁ β₂) := by
    intro β hβ
    exact ((hI_hasDeriv β hβ).const_mul cPin).deriv
  exact (continuousOn_const.mul hI'_cont).congr hderiv_eq

/-! ### 3. Main delivered theorem: Lemma `rc9:reg` (#71, paper line 30118) -/

set_option maxHeartbeats 600000 in
/-- **Lemma `rc9:reg` (#71, paper line 30118 — consumed by `rc9:chart` and `rc9:cont`):**
proves `rc9_reg_statement' PF` chaining `RieszC1.{rieszP_pert_C1, rank_one_eigenvalue}`,
`RieszPerturb.{pert_isResolventOn, pert_open_diff, finrank_range_eq_of_idem}`,
`RieszProj.riesz_package`, `PinColumns.ring_inverse_hasDerivAt`, compactness for `CI`,
dominated differentiation for `(d)`, and literal `Need.RegInputs PF`. -/
theorem rc9_reg_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hIn : Need.RegInputs PF) :
    rc9_reg_statement' PF := by
  intro hν1 hν2
  obtain ⟨Nenv, βstar0, hβmin_lt, hScal, hca, hcda, hcm, hcdm, hcp, hcdp,
      hcf, hcf', hcw, hcw', hcsU, hcsV, ⟨dw', hdw'_cont, hdw'_diff⟩,
      hEC1, hEnv, hPert⟩ := hIn hν1 hν2
  set βstar : ℝ := βstar0 + 1
  have hβmin_le : βmin ≤ βstar := by linarith only [hβmin_lt]
  refine ⟨βstar, hβmin_le, fun β₁ β₂ h1 h2 => ?_⟩
  have hβstar0_lt1 : βstar0 < β₁ := by dsimp only [βstar] at h1; linarith only [h1]
  have hsub_oi : Icc β₁ β₂ ⊆ Ioi βstar0 := fun β hβ => lt_of_lt_of_le hβstar0_lt1 hβ.1
  have hsub_prod : Icc β₁ β₂ ×ˢ Ici (0 : ℝ) ⊆ Ioi βstar0 ×ˢ Ici (0 : ℝ) :=
    prod_mono hsub_oi subset_rfl
  -- Part (b) uniform envelope constant `CI` via compactness on `[β₁, β₂]`
  have hCI_exists : ∃ CI : ℝ, ∀ β ∈ Icc β₁ β₂, ∀ x ≥ 0,
      |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤
        CI * (1 + x) ^ 3 := by
    have hcont_fac : ContinuousOn (fun β => Nenv.eval (refA ν β) * (refP ν β) ^ 2) (Icc β₁ β₂) :=
      (Nenv.continuous_eval.comp_continuousOn (hca.mono hsub_oi)).mul ((hcp.mono hsub_oi).pow 2)
    obtain ⟨CI, hCI⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_fac
    refine ⟨CI, fun β hβ x hx => ?_⟩
    have hle := hEnv β (hsub_oi hβ) x hx
    have hfac_le : Nenv.eval (refA ν β) * (refP ν β) ^ 2 ≤ CI :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCI β hβ)
    exact hle.trans (mul_le_mul_of_nonneg_right hfac_le (by positivity))
  -- Part (c) local `C¹` Riesz projections & `C¹` eigenvalues via `riesz_branch_C1_and_eig_C1`
  have hPart_c_local : ∀ (β₀ : ℝ) (hβ₀ : βmin ≤ β₀), β₀ ∈ Icc β₁ β₂ → ∀ i : ModeIdx,
      let a₀ := refA ν β₀
      let D₀ := PF.coupled β₀ hβ₀
      let S₀ := PF.five β₀ hβ₀
      let lamI := fun β' => if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0
      (DifferentiableAt ℝ lamI β₀ ∧ ContinuousAt (deriv lamI) β₀) ∧
      ∃ (δ : ℝ) (Pi0 : ℝ → (H2Space a₀ →L[ℂ] H2Space a₀)) (Cpol : ℝ),
        0 < δ ∧ 0 < Cpol ∧
        ContDiffOn ℝ 1 Pi0 (Ioo (β₀ - δ) (β₀ + δ)) ∧
        ∀ β (hβ : βmin ≤ β), β ∈ Ioo (β₀ - δ) (β₀ + δ) →
          let D := PF.coupled β hβ
          let S := PF.five β hβ
          (∀ u : H2Space a₀, (Pi0 β u).1 ∈ ouDomain D₀.ha ∧ (Pi0 β u).2 ∈ ouDomain D₀.ha) ∧
          (∀ (gu gv : ℝ → ℝ),
            MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a₀) →
            MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a₀) →
            MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure (refA ν β)) →
            MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure (refA ν β)) →
            let u₀ : H2Space a₀ :=
              (R10.toLpOU a₀ (fun x => (gu x : ℂ)), R10.toLpOU a₀ (fun x => (gv x : ℂ)))
            let uβ : H2Space (refA ν β) :=
              (R10.toLpOU (refA ν β) (fun x => (gu x : ℂ)),
               R10.toLpOU (refA ν β) (fun x => (gv x : ℂ)))
            ∀ x ≥ 0,
              ouRep D₀.ha (Pi0 β u₀).1 x =
                ouRep D.ha (rieszP D.res (S.eig i : ℂ) (S.rad i) uβ).1 x ∧
              ouRep D₀.ha (Pi0 β u₀).2 x =
                ouRep D.ha (rieszP D.res (S.eig i : ℂ) (S.rad i) uβ).2 x) ∧
          (let phiImg := Pi0 β (S₀.phi i : H2Space a₀)
           ∀ x ≥ 0,
             ‖ouRep D₀.ha phiImg.1 x‖ + ‖ouRep D₀.ha phiImg.2 x‖ +
               ‖deriv (ouRep D₀.ha phiImg.1) x‖ + ‖deriv (ouRep D₀.ha phiImg.2) x‖ ≤
               Cpol * (1 + x)) := by
    intro β₀ hβ₀ hβ₀_mem i
    have hβ₀_gt : βstar0 < β₀ := hsub_oi hβ₀_mem
    obtain ⟨z₀, hz₀, Tβ, K, Kd, hT0, hK, hKC1, hMode⟩ := hPert β₀ hβ₀ hβ₀_gt
    obtain ⟨hEigId, δid, Cpol, hδid, hCpol, hId⟩ := hMode i
    set D₀ := PF.coupled β₀ hβ₀
    set S₀ := PF.five β₀ hβ₀
    have hψP : S₀.psi i (rieszP D₀.res (S₀.eig i : ℂ) (S₀.rad i) (S₀.phi i : H2Space (refA ν β₀))) ≠ 0 := by
      rw [S₀.hpsi_riesz i]
      have h1 := S₀.hbiorth i i
      simp only [↓reduceIte] at h1
      rw [h1, one_smul, h1]
      exact one_ne_zero
    have hev_βmin : ∀ᶠ β in 𝓝 β₀, βmin ≤ β :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds (lt_trans hβmin_lt hβ₀_gt)) fun _ h =>
        (Set.mem_Ioi.mp h).le
    have hEigId' : ∀ᶠ β in 𝓝 β₀,
        dist ((if hβ' : βmin ≤ β then (PF.five β hβ').eig i else 0 : ℝ) : ℂ) (S₀.eig i : ℂ) < S₀.rad i ∧
        ∃ u : (ouDomain D₀.ha).prod (ouDomain D₀.ha), (u : H2Space (refA ν β₀)) ≠ 0 ∧
          Tβ β u = ((if hβ' : βmin ≤ β then (PF.five β hβ').eig i else 0 : ℝ) : ℂ) • (u : H2Space (refA ν β₀)) := by
      filter_upwards [hev_βmin, hEigId] with β hβ hIdβ
      simpa only [hβ, ↓reduceDIte] using hIdβ hβ
    obtain ⟨⟨δ₁, hδ₁, hPiC1, hPiDom⟩, hLam⟩ :=
      riesz_branch_C1_and_eig_C1 D₀.hres D₀.hres_open D₀.hres_diff D₀.hres_cpt
        (S₀.hrad_pos i) (S₀.hcirc i) (rank_one_rieszP_of_fiveMode S₀ i) hψP hz₀ hT0 hK hKC1 hEigId'
    set δ := min δ₁ δid
    have hδ : 0 < δ := lt_min hδ₁ hδid
    have hsub1 : Ioo (β₀ - δ) (β₀ + δ) ⊆ Ioo (β₀ - δ₁) (β₀ + δ₁) :=
      Ioo_subset_Ioo (by linarith only [min_le_left δ₁ δid]) (by linarith only [min_le_left δ₁ δid])
    have hsub2 : Ioo (β₀ - δ) (β₀ + δ) ⊆ Ioo (β₀ - δid) (β₀ + δid) :=
      Ioo_subset_Ioo (by linarith only [min_le_right δ₁ δid]) (by linarith only [min_le_right δ₁ δid])
    refine ⟨hLam, δ, fun β => rieszP (pertRes D₀.res (K β) z₀)
      (S₀.eig i : ℂ) (S₀.rad i), Cpol, hδ, hCpol,
      hPiC1.mono hsub1, fun β hβ hβm => ?_⟩
    rcases hId β hβ (hsub2 hβm) with ⟨hId1, hId2⟩
    exact ⟨hPiDom β (hsub1 hβm), hId1, hId2⟩
  -- Part (d) `C¹` of `β ↦ pinFnAt wPin ν β Yu Yv` on `[β₁, β₂]` via `pinRaw_param_C1`
  have hPart_d : ∀ Yu Yv : ℝ → ℝ, ContinuousOn Yv (Icc (1 / 2) 2) →
      (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (fun β' => pinFnAt wPin ν β' Yu Yv) β) ∧
      ContinuousOn (deriv (fun β' => pinFnAt wPin ν β' Yu Yv)) (Icc β₁ β₂) := by
    intro Yu Yv hYv
    have hIoo_sub : Ioo βstar0 (β₂ + 1) ⊆ Ioi βstar0 := fun β hβ => hβ.1
    have hNum := pinRaw_param_C1 (a := βstar0) (b := β₂ + 1)
      (g := fun _ x => Yv x) (dg := fun _ _ => 0) PF.hwPin hβstar0_lt1 h2 (by linarith only)
      (fun β hβ => (hScal β hβ.1).2.2.1)
      (hcp.mono hIoo_sub) (hcdp.mono hIoo_sub)
      (fun β hβ => (hScal β hβ.1).2.2.2.2.1)
      (hYv.comp continuousOn_snd (fun _ hp => hp.2))
      continuousOn_const
      (fun _ _ _ _ => hasDerivAt_const _ _)
    have hIcc_sub_Ici : Icc (1 / 2 : ℝ) 2 ⊆ Ici (0 : ℝ) := fun x hx => by
      have h1 : (1 / 2 : ℝ) ≤ x := hx.1
      change (0 : ℝ) ≤ x
      linarith only [h1]
    have hDen := pinRaw_param_C1 (a := βstar0) (b := β₂ + 1)
      (g := fun β x => -(x * profW' ν β x) - 2) (dg := fun β x => -(x * dw' β x))
      PF.hwPin hβstar0_lt1 h2 (by linarith only)
      (fun β hβ => (hScal β hβ.1).2.2.1)
      (hcp.mono hIoo_sub) (hcdp.mono hIoo_sub)
      (fun β hβ => (hScal β hβ.1).2.2.2.2.1)
      (((continuousOn_snd.mul (hcw'.mono (prod_mono hIoo_sub hIcc_sub_Ici))).neg).sub
        continuousOn_const)
      ((continuousOn_snd.mul (hdw'_cont.mono (prod_mono hIoo_sub subset_rfl))).neg)
      (fun β hβ x hx => ((hdw'_diff β hβ.1 x hx).const_mul x).neg.sub_const 2)
    have hden_ne : ∀ β ∈ Icc β₁ β₂, R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≠ 0 :=
      fun β hβ => (hScal β (hsub_oi hβ)).2.2.2.2.2
    have hnum_cont : ContinuousOn (fun β' => pinRaw wPin (refP ν β') Yv) (Icc β₁ β₂) :=
      fun β hβ => (hNum.1 β hβ).continuousAt.continuousWithinAt
    have hden_cont : ContinuousOn (fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')) (Icc β₁ β₂) :=
      fun β hβ => (hDen.1 β hβ).continuousAt.continuousWithinAt
    refine ⟨fun β hβ => (hNum.1 β hβ).div (hDen.1 β hβ) (hden_ne β hβ), ?_⟩
    set numF : ℝ → ℝ := fun β' => pinRaw wPin (refP ν β') Yv
    set denF : ℝ → ℝ := fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')
    have hderiv_eq : EqOn (deriv (fun β' => pinFnAt wPin ν β' Yu Yv))
        (fun β => (deriv numF β * denF β - numF β * deriv denF β) / (denF β) ^ 2) (Icc β₁ β₂) := by
      intro β hβ
      exact ((hNum.1 β hβ).hasDerivAt.div (hDen.1 β hβ).hasDerivAt (hden_ne β hβ)).deriv
    exact (((hNum.2.mul hden_cont).sub (hnum_cont.mul hDen.2)).div
      (hden_cont.pow 2) (fun β hβ => pow_ne_zero 2 (hden_ne β hβ))).congr hderiv_eq
  -- Assemble all parts (a)–(d) of `rc9_reg_statement'`
  refine ⟨fun β hβ => let s := hScal β (hsub_oi hβ); ⟨s.1, s.2.1, s.2.2.1⟩,
    hca.mono hsub_oi, hcda.mono hsub_oi, hcm.mono hsub_oi, hcdm.mono hsub_oi,
    hcp.mono hsub_oi, hcdp.mono hsub_oi,
    hcf.mono hsub_prod, hcf'.mono hsub_prod, hcw.mono hsub_prod, hcw'.mono hsub_prod,
    hcsU.mono hsub_prod, hcsV.mono hsub_prod,
    hEC1 β₁ β₂ hβstar0_lt1 h2, hCI_exists,
    fun i =>
      ⟨fun β hβ => (hPart_c_local β (le_trans hβmin_le (le_trans h1 hβ.1)) hβ i).1.1,
       fun β hβ => (hPart_c_local β (le_trans hβmin_le (le_trans h1 hβ.1)) hβ i).1.1.continuousAt.continuousWithinAt,
       fun β hβ => (hPart_c_local β (le_trans hβmin_le (le_trans h1 hβ.1)) hβ i).1.2.continuousWithinAt⟩,
    fun β₀ hβ₀ hβ₀_mem i => (hPart_c_local β₀ hβ₀ hβ₀_mem i).2,
    hPart_d⟩

end ThermoBlowup.Dyn.VIIC
