/-
# Complete Corollary `cutv3:global-C1` and Theorem `assemblev3:theorem`

Completes the final two Part I profile-regularity targets (`paper.txt` lines 2783–3120):
1. `physFlow_local_C1`: applies `ode_flow_contDiffOn` (`ProfileC1_7.lean`) to the physical
   steady system `PhysODE` in augmented state `((f, f', w, w'), (a, μ))` on any compact `[0, X]`,
   showing that any `C¹` parameter family of initial data at `ξ = 0` yields a `ContDiffOn ℝ 1`
   solution map into `Icc (0 : ℝ) X →ᵇ ((ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ))`.
2. `local_C1_branch_at` & `refProfile_Icc_contDiffAt`: feeds `cutv3_explicit_beta` into
   `MatchHyp.parameter_C1_stated` at fixed cut `βh = β₀` and identifies the local `C¹` branch
   with `mZero K K' β ν` via `cutv3_overlap` (`ProfileC1_9.lean`), proving `ContDiffAt ℝ 1` of
   `a(β), η_z(β), μ(β), P_b(β)`, `w(β, 0)`, and of `(f, f', w, w')` into `Icc (0 : ℝ) X →ᵇ ℝ`
   for every `X ≥ 0` (automatically smooth across both joins!).
3. `cutv3_global_C1`: complete Corollary `cutv3:global-C1` (`paper.txt:2783–2819`).
4. `contDiffOn_bcf_Ici_of_compact_and_tail` & `assemblev3_step8_Linfty_C1`: proves Step 8
   (`paper.txt:3100–3120`), lifting compact `C¹` continuity + uniform tail decay
   (`|∂_β E| ≤ C / ξ²`, `|∂_β r| ≤ C / √ξ`) to **`ContDiffOn ℝ 1`** of `β ↦ E(β) = e^{w(β, ·)}`
   and `β ↦ r(β) = L e^{w(β, ·)} f(β, ·)` into `Ici (0 : ℝ) →ᵇ ℝ`.
5. `assemblev3_theorem`: complete Theorem `assemblev3:theorem` (`paper.txt:2828–2887`), uniting
   Steps 1–8 (ODE, positivity, centroid, `C^∞` in `ξ`, `htail_asymptotics`, scales & max,
   `μ`-asymptotics, `C¹` scalars & velocity bounds, `C¹` profiles & `assemblev3:parameter-functions`,
   `H3a`–`H3d`, and `ContDiffOn ℝ 1` of `β ↦ E, r` into `Ici (0 : ℝ) →ᵇ ℝ`).
-/
import ThermoBlowup.ProfileC1_10
import ThermoBlowup.MatchParameterC1
import ThermoBlowup.ParamGlobal
import ThermoBlowup.AssemblyHot
import ThermoBlowup.ProfileSmooth
import ThermoBlowup.HotTailAsymptotics

open Real Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped BoundedContinuousFunction

namespace ThermoBlowup.ProfileC1

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Section 1: Reference family abbreviations and augmented `PhysODE` `C¹` flow on `[0, X]` -/

/-- The assembled matching parameter `a(β)`. -/
noncomputable def refA (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  (mZero K K' β ν).2.2.2.1

/-- The assembled matching parameter `η_z(β)`. -/
noncomputable def refZ (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  (mZero K K' β ν).2.2.1

/-- The assembled Kummer rate `μ(β) = μ_K(a(β), η_z(β))`. -/
noncomputable def refMu (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  mMu K ν (refA K K' ν β) (refZ K K' ν β)

/-- The explicit differentiable scale `P_b(β) = P_*(a(β))`. -/
noncomputable def refPb (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  Pstar (refA K K' ν β)

/-- The assembled reference fuel `f(β, ξ)`. -/
noncomputable def refF (K K' : ℝ → ℝ → ℝ) (ν β ξ : ℝ) : ℝ :=
  asmF K K' β ν (mZero K K' β ν) ξ

/-- The assembled reference fuel slope `f'(β, ξ)`. -/
noncomputable def refF' (K K' : ℝ → ℝ → ℝ) (ν β ξ : ℝ) : ℝ :=
  asmF' K K' β ν (mZero K K' β ν) ξ

/-- The assembled reference temperature `w(β, ξ)`. -/
noncomputable def refW (K K' : ℝ → ℝ → ℝ) (ν β ξ : ℝ) : ℝ :=
  asmW K K' β ν (mZero K K' β ν) ξ

/-- The assembled reference temperature slope `w'(β, ξ)`. -/
noncomputable def refW' (K K' : ℝ → ℝ → ℝ) (ν β ξ : ℝ) : ℝ :=
  asmW' K K' β ν (mZero K K' β ν) ξ

/-- The assembled reference exponential `E(β, ξ) = e^{w(β, ξ)}`. -/
noncomputable def refE (K K' : ℝ → ℝ → ℝ) (ν β ξ : ℝ) : ℝ :=
  exp (refW K K' ν β ξ)

/-- The assembled reference reaction `r(β, ξ) = L e^{w(β, ξ)} f(β, ξ)` (`L = 1/ν`). -/
noncomputable def refR (K K' : ℝ → ℝ → ℝ) (ν β ξ : ℝ) : ℝ :=
  1 / ν * exp (refW K K' ν β ξ) * refF K K' ν β ξ

/-- Augmented physical ODE state `((f, f', w, w'), (a, μ))`. -/
abbrev PhysState := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)

private noncomputable def physVec (ν ξ : ℝ) (z : PhysState) : PhysState :=
  ((z.1.2.1,
    (z.2.1 * ξ * z.1.2.1 - (z.2.2 - exp z.1.2.2.1) * z.1.1) / ν,
    z.1.2.2.2,
    z.2.1 * ξ * z.1.2.2.2 - 1 / ν * exp z.1.2.2.1 * z.1.1 + 2 * z.2.1),
   (0, 0))

private noncomputable def pF : PhysState →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def pF' : PhysState →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).comp
    (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def pW : PhysState →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).comp
    (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def pW' : PhysState →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).comp
    (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def pA : PhysState →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)

private noncomputable def pMu : PhysState →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)

private lemma contDiff_physVec (ν : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × PhysState => physVec ν p.1 p.2) := by
  have cξ : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.1) := contDiff_fst
  have cF : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have cF' : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.2.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  have cW : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.2.1.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  have cW' : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.2.1.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  have cA : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have cMu : ContDiff ℝ 1 (fun p : ℝ × PhysState => p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have c2 : ContDiff ℝ 1 (fun p : ℝ × PhysState =>
      (p.2.2.1 * p.1 * p.2.1.2.1 - (p.2.2.2 - exp p.2.1.2.2.1) * p.2.1.1) / ν) :=
    (((cA.mul cξ).mul cF').sub ((cMu.sub cW.exp).mul cF)).div_const ν
  have c4 : ContDiff ℝ 1 (fun p : ℝ × PhysState =>
      p.2.2.1 * p.1 * p.2.1.2.2.2 - 1 / ν * exp p.2.1.2.2.1 * p.2.1.1 + 2 * p.2.2.1) :=
    (((cA.mul cξ).mul cW').sub ((contDiff_const.mul cW.exp).mul cF)).add (contDiff_const.mul cA)
  exact (cF'.prodMk (c2.prodMk (cW'.prodMk c4))).prodMk (contDiff_const.prodMk contDiff_const)

private noncomputable def physVecD (ν ξ : ℝ) (z : PhysState) : PhysState →L[ℝ] PhysState :=
  (fderiv ℝ (fun p : ℝ × PhysState => physVec ν p.1 p.2) (ξ, z)).comp
    (ContinuousLinearMap.inr ℝ ℝ PhysState)

private lemma continuous_physVec (ν : ℝ) : Continuous (fun p : ℝ × PhysState => physVec ν p.1 p.2) :=
  (contDiff_physVec ν).continuous

private lemma hasFDerivAt_physVec (ν ξ : ℝ) (z : PhysState) :
    HasFDerivAt (physVec ν ξ) (physVecD ν ξ z) z := by
  have h1 := ((contDiff_physVec ν).differentiable (by simp) (ξ, z)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : PhysState => (ξ, y)) (ContinuousLinearMap.inr ℝ ℝ PhysState) z :=
    (hasFDerivAt_const ξ z).prodMk (hasFDerivAt_id z)
  exact h1.comp z h2

private lemma continuous_physVecD (ν : ℝ) :
    Continuous (fun p : ℝ × PhysState => physVecD ν p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × PhysState =>
      fderiv ℝ (fun q : ℝ × PhysState => physVec ν q.1 q.2) p) :=
    (contDiff_physVec ν).continuous_fderiv (by simp)
  exact ((ContinuousLinearMap.compL ℝ PhysState (ℝ × PhysState) PhysState).flip
    (ContinuousLinearMap.inr ℝ ℝ PhysState)).continuous.comp h1

/-- **Local `ContDiffOn ℝ 1` flow of `PhysODE` on any compact `[0, X]`** via `ode_flow_contDiffOn`
and Grönwall ODE uniqueness: any `C¹` parameter family of initial data at `ξ = 0` yields a
`ContDiffOn ℝ 1` map into `Icc (0 : ℝ) X →ᵇ PhysState` agreeing with every `PhysODE` solution
matching the initial data. -/
theorem physFlow_local_C1 {ν X β₀ : ℝ} (hX : 0 ≤ X)
    {y0 : ℝ → PhysState} (hy0 : ContDiffAt ℝ 1 y0 β₀)
    {f₀ f₀' w₀ w₀' : ℝ → ℝ}
    (hode₀ : ∀ ξ ∈ Icc 0 X, PhysODE (y0 β₀).2.1 (y0 β₀).2.2 ν f₀ f₀' w₀ w₀' ξ)
    (hinit₀ : ((f₀ 0, f₀' 0, w₀ 0, w₀' 0), (y0 β₀).2) = y0 β₀) :
    ∃ ρ > 0, ∃ Φ : ℝ → (Icc (0 : ℝ) X →ᵇ PhysState),
      ContDiffOn ℝ 1 Φ (ball β₀ ρ) ∧
      ∀ β ∈ ball β₀ ρ, ∀ f f' w w' : ℝ → ℝ,
        (∀ ξ ∈ Icc 0 X, PhysODE (y0 β).2.1 (y0 β).2.2 ν f f' w w' ξ) →
        ((f 0, f' 0, w 0, w' 0), (y0 β).2) = y0 β →
        ∀ x : Icc (0 : ℝ) X, Φ β x = ((f x, f' x, w x, w' x), (y0 β).2) := by
  let y_of : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ × ℝ → ℝ → PhysState :=
    fun f f' w w' par ξ => ((f ξ, f' ξ, w ξ, w' ξ), par)
  have hsol_of : ∀ {f f' w w' : ℝ → ℝ} {par : ℝ × ℝ},
      (∀ ξ ∈ Icc 0 X, PhysODE par.1 par.2 ν f f' w w' ξ) →
      ContinuousOn (y_of f f' w w' par) (Icc 0 X) ∧
      ∀ ξ ∈ Icc 0 X, HasDerivAt (y_of f f' w w' par) (physVec ν ξ (y_of f f' w w' par ξ)) ξ := by
    intro f f' w w' par hode
    have hd : ∀ ξ ∈ Icc 0 X, HasDerivAt (y_of f f' w w' par) (physVec ν ξ (y_of f f' w w' par ξ)) ξ := by
      intro ξ hξ
      obtain ⟨d1, d2, d3, d4⟩ := hode ξ hξ
      exact (d1.prodMk (d2.prodMk (d3.prodMk d4))).prodMk (hasDerivAt_const ξ par)
    exact ⟨fun ξ hξ => (hd ξ hξ).continuousAt.continuousWithinAt, hd⟩
  obtain ⟨hy₀c, hy₀d⟩ := hsol_of hode₀
  obtain ⟨ρ, hρ, _, _, y, Φ, hflow, _, hΦ_eq, _, hΦ_cd, _⟩ :=
    ode_flow_contDiffOn (E := PhysState) (V := ℝ) (G := physVec ν) (DG := physVecD ν) hX
      (continuous_physVec ν) (hasFDerivAt_physVec ν) (continuous_physVecD ν)
      hy₀c (fun ξ hξ => (hy₀d ξ (Ico_subset_Icc_self hξ)).hasDerivWithinAt) hy0 hinit₀.symm
  refine ⟨ρ, hρ, Φ, hΦ_cd, fun β hβ f f' w w' hode hinit x => ?_⟩
  obtain ⟨hyβ0, hyβc, hyβd⟩ := hflow β hβ
  obtain ⟨hzβc, hzβd⟩ := hsol_of hode
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hyβc
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hzβc
  set R : ℝ := max |M₁| |M₂| + 1
  set S : Set PhysState := closedBall 0 R
  have hS_comp : IsCompact S := isCompact_closedBall 0 R
  have hS_conv : Convex ℝ S := convex_closedBall 0 R
  have hyβ_S : ∀ t ∈ Icc (0 : ℝ) X, y t β ∈ S := fun t ht => by
    rw [mem_closedBall_zero_iff]
    have := (hM₁ t ht).trans (le_abs_self M₁)
    have := le_max_left |M₁| |M₂|
    linarith
  have hzβ_S : ∀ t ∈ Icc (0 : ℝ) X, y_of f f' w w' (y0 β).2 t ∈ S := fun t ht => by
    rw [mem_closedBall_zero_iff]
    have := (hM₂ t ht).trans (le_abs_self M₂)
    have := le_max_right |M₁| |M₂|
    linarith
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod hS_comp).exists_bound_of_continuousOn
    (continuous_physVecD ν).continuousOn
  set L' : NNReal := ⟨max L 0, le_max_right L 0⟩
  have hlip : ∀ t ∈ Ico (0 : ℝ) X, LipschitzOnWith L' (physVec ν t) S := by
    intro t ht
    refine hS_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun Y _ => (hasFDerivAt_physVec ν t Y).hasFDerivWithinAt) fun Y hY => ?_
    change ‖physVecD ν t Y‖ ≤ max L 0
    exact (hL (t, Y) ⟨Ico_subset_Icc_self ht, hY⟩).trans (le_max_left L 0)
  have h0eq : y 0 β = y_of f f' w w' (y0 β).2 0 := hyβ0.trans hinit.symm
  have hEq := ODE_solution_unique_of_mem_Icc_right hlip hyβc hyβd
    (fun t ht => hyβ_S t (Ico_subset_Icc_self ht)) hzβc
    (fun t ht => (hzβd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hzβ_S t (Ico_subset_Icc_self ht)) h0eq
  rw [hΦ_eq β hβ x]
  exact hEq x.2

/-! ### Section 2: Complete Corollary `cutv3:global-C1` (`paper.txt:2783–2819`) -/

private lemma assembled_profile_mZero (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ ξ ≥ 0, PhysODE (refA K K' ν β) (refMu K K' ν β) ν
        (refF K K' ν β) (refF' K K' ν β) (refW K K' ν β) (refW' K K' ν β) ξ) ∧
      refF K K' ν β 0 = β * ν ∧ refF' K K' ν β 0 = 0 ∧ refW' K K' ν β 0 = 0 ∧
      (∀ ξ ≥ 0, 0 < refF K K' ν β ξ) ∧
      (∫ ξ in (0 : ℝ)..2, (ξ - 1) * refR K K' ν β ξ) = 0 ∧
      (∀ ξ ≥ aR β (mZero K K' β ν),
        refPb K K' ν β ^ 2 / (50 * ξ ^ 2) ≤ refE K K' ν β ξ ∧
        refE K K' ν β ξ ≤ 6 * refPb K K' ν β ^ 2 / ξ ^ 2) := by
  obtain ⟨βA, hA⟩ := assembled_profile hF
  obtain ⟨βM, hM⟩ := input_matching hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨max (max βA βM) βZ, fun β hβ ν hν => ?_⟩
  obtain ⟨y, hy, hG, hrest⟩ :=
    hA β (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ) ν hν
  obtain ⟨⟨y', -, huniq⟩, -, -, -⟩ :=
    hM β (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ) ν hν
  have hyZ := hZ β (le_trans (le_max_right _ _) hβ) ν hν
  have heq : y = mZero K K' β ν := (huniq y ⟨hy, hG⟩).trans (huniq _ hyZ).symm
  subst heq
  exact hrest

open Classical in
/-- Projection of `PhysState` onto `f, f', w, w'`. -/
noncomputable def refFBcfIcc (K K' : ℝ → ℝ → ℝ) (ν X β : ℝ) : Icc (0 : ℝ) X →ᵇ ℝ :=
  if h : ContinuousOn (refF K K' ν β) (Icc 0 X) then
    BoundedContinuousFunction.mkOfCompact ⟨fun x => refF K K' ν β x,
      continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

open Classical in
noncomputable def refF'BcfIcc (K K' : ℝ → ℝ → ℝ) (ν X β : ℝ) : Icc (0 : ℝ) X →ᵇ ℝ :=
  if h : ContinuousOn (refF' K K' ν β) (Icc 0 X) then
    BoundedContinuousFunction.mkOfCompact ⟨fun x => refF' K K' ν β x,
      continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

open Classical in
noncomputable def refWBcfIcc (K K' : ℝ → ℝ → ℝ) (ν X β : ℝ) : Icc (0 : ℝ) X →ᵇ ℝ :=
  if h : ContinuousOn (refW K K' ν β) (Icc 0 X) then
    BoundedContinuousFunction.mkOfCompact ⟨fun x => refW K K' ν β x,
      continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

open Classical in
noncomputable def refW'BcfIcc (K K' : ℝ → ℝ → ℝ) (ν X β : ℝ) : Icc (0 : ℝ) X →ᵇ ℝ :=
  if h : ContinuousOn (refW' K K' ν β) (Icc 0 X) then
    BoundedContinuousFunction.mkOfCompact ⟨fun x => refW' K K' ν β x,
      continuousOn_iff_continuous_domRestrict.mp h⟩
  else 0

set_option maxHeartbeats 4000000 in
/-- **Local `C¹` branch at any large `β₀` using fixed cut `βh = β₀`**:
feeds `cutv3_explicit_beta` into `MatchHyp.parameter_C1_stated` and identifies the resulting
`C¹` branch with the global reference family via `cutv3_overlap`, yielding `ContDiffAt ℝ 1` of
`refA, refZ, refMu, refPb`, and `β ↦ refW K K' ν β 0`, together with ALL precise velocity
bounds of `matchv3:parameter-C1`. -/
theorem local_C1_branch_at (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let M₀ := matchDataF K K' β₀ β₀ ν
      let y₀ := mZero K K' β₀ ν
      let F : V5 × ℝ → V5 := fun p => (matchDataF K K' p.2 β₀ ν).Gt p.1
      let Rβ : V5 := β₀ • fderiv ℝ F (y₀, β₀) ((0 : V5), (1 : ℝ)) + ((0, 0, 0, 1, 0) : V5)
      let err := ‖Rβ‖ + 100 * (M₀.C * M₀.ε * M₀.Z ^ 5)
      ∃ yb : ℝ → V5, ∃ yd : V5,
        yb β₀ = y₀ ∧
        (∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 yb β) ∧
        (∀ᶠ β in 𝓝 β₀, yb β = mZeroF K K' β β₀ ν) ∧
        HasDerivAt yb yd β₀ ∧
        -- Precise `matchv3:parameter-C1` derivative estimates at the locally fixed cut
        |(β₀ • yd).1| + |(β₀ • yd).2.1| + |(β₀ • yd).2.2.1| ≤ 13 * err ∧
        |(β₀ • yd).2.2.2.1 + 1 / M₀.Λa y₀.2.2.2.1 y₀.2.2.1| ≤ 5 * err ∧
        |M₀.Z * (β₀ • yd).2.2.2.2 - M₀.ws' y₀.2.2.2.1 * (β₀ • yd).2.2.2.1| ≤ 3 * M₀.Z * err ∧
        -- Global `ContDiffAt ℝ 1` of the cut-independent scalars and `w(β, 0)`
        ContDiffAt ℝ 1 (refA K K' ν) β₀ ∧
        ContDiffAt ℝ 1 (refZ K K' ν) β₀ ∧
        ContDiffAt ℝ 1 (refMu K K' ν) β₀ ∧
        ContDiffAt ℝ 1 (refPb K K' ν) β₀ ∧
        ContDiffAt ℝ 1 (fun β => refW K K' ν β 0) β₀ ∧
        -- Scalar velocity bounds (`cutv3:global-C1` / `assemblev3:parameter-scalars`)
        19 / 10 ≤ β₀ * deriv (refA K K' ν) β₀ ∧
        β₀ * deriv (refA K K' ν) β₀ ≤ 21 / 10 ∧
        |β₀ * deriv (refZ K K' ν) β₀| ≤ 13 * err ∧
        |β₀ * deriv (refMu K K' ν) β₀| ≤ 9 * refMu K K' ν β₀ ∧
        |β₀ * deriv (refPb K K' ν) β₀| ≤ 21 / 10 * refPb K K' ν β₀ := by
  obtain ⟨βE, hE⟩ := cutv3_explicit_beta hF
  obtain ⟨βO, hO⟩ := cutv3_overlap hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βA, _, _, hroot⟩ := hF.coldA_spec
  obtain ⟨βU, hU⟩ := hF.cold_region_edge_unif (|innerC0| + 1) (2 * 10 ^ 4)
  obtain ⟨βC, _, hC⟩ := coldregv3_inputs hF innerC0
  obtain ⟨βAF, hAF⟩ := assembled_profileF hF
  refine ⟨max (max (max βE βO) (max βI (βA + 2))) (max (max βU βC) (max βAF 4)) + 2, ?_⟩
  intro β₀ hβ₀ ν hν
  have hm1 := le_max_left (max (max βE βO) (max βI (βA + 2))) (max (max βU βC) (max βAF 4))
  have hm2 := le_max_right (max (max βE βO) (max βI (βA + 2))) (max (max βU βC) (max βAF 4))
  have hβE : βE ≤ β₀ := by linarith [le_max_left (max βE βO) (max βI (βA + 2)), le_max_left βE βO]
  have hβO_lt : βO < β₀ := by linarith [le_max_left (max βE βO) (max βI (βA + 2)), le_max_right βE βO]
  have hβI_lt : βI < β₀ := by linarith [le_max_right (max βE βO) (max βI (βA + 2)), le_max_left βI (βA + 2)]
  have hβA : βA < β₀ := by linarith [le_max_right (max βE βO) (max βI (βA + 2)), le_max_right βI (βA + 2)]
  have hβU_lt : βU < β₀ := by linarith [le_max_left (max βU βC) (max βAF 4), le_max_left βU βC]
  have hβC : βC ≤ β₀ := by linarith [le_max_left (max βU βC) (max βAF 4), le_max_right βU βC]
  have hβAF_lt : βAF < β₀ := by linarith [le_max_right (max βU βC) (max βAF 4), le_max_left βAF 4]
  have hb0 : 0 < β₀ := by linarith [le_max_right (max βU βC) (max βAF 4), le_max_right βAF 4]
  have hν0 : 0 < ν := by linarith [hν.1]
  have I₀ := hI β₀ hβI_lt.le β₀ hb0 (by simp) ν hν
  have H₀ := I₀.matchHyp
  have S₀ := I₀.S
  have hZ₀0 : 0 < cutZ β₀ := S₀.Z_pos
  obtain ⟨hy₀_box, hG₀, hdist₀, _⟩ := mZeroF_spec_of_hyp H₀
  rw [mZeroF_self] at hy₀_box hG₀ hdist₀
  set y₀ := mZero K K' β₀ ν with hy₀_def
  set M₀ := matchDataF K K' β₀ β₀ ν with hM₀_def
  -- Strict interior membership of `y₀` in `M₀.box`
  have hstrict : |y₀.1 - 1| < 1 / 10 ∧ |y₀.2.1| < 1 ∧ |y₀.2.2.1 - innerC0| < 1 ∧
      |y₀.2.2.2.1 - mAc K K' β₀ ν| < 1 ∧ |cutZ β₀ * y₀.2.2.2.2 - mThcF K K' β₀ β₀ ν| < 1 := by
    obtain ⟨d1, d2, d3, d4, d5⟩ := le_dist5 y₀ M₀.yc
    have hκ : M₀.C * M₀.ε * cutZ β₀ ^ 2 ≤ 1 / 10 ^ 9 := H₀.κZ2
    have hdist' : dist y₀ M₀.yc ≤ 20 * (M₀.C * M₀.ε * cutZ β₀) := hdist₀
    have h20 : 20 * (M₀.C * M₀.ε * cutZ β₀) < 1 / 20 := by
      have h1' : M₀.C * M₀.ε * cutZ β₀ ≤ M₀.C * M₀.ε * cutZ β₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [S₀.Z_one]) H₀.κ_nonneg
      linarith
    have h20Z : cutZ β₀ * (20 * (M₀.C * M₀.ε * cutZ β₀)) < 1 / 2 := by
      have e : cutZ β₀ * (20 * (M₀.C * M₀.ε * cutZ β₀)) = 20 * (M₀.C * M₀.ε * cutZ β₀ ^ 2) := by ring
      rw [e]; linarith
    refine ⟨lt_of_le_of_lt (d1.trans hdist') (by linarith),
      lt_of_le_of_lt (by simpa [MatchInputs.yc] using d2.trans hdist') (by linarith),
      lt_of_le_of_lt (d3.trans hdist') (by linarith),
      lt_of_le_of_lt (d4.trans hdist') (by linarith), ?_⟩
    have e : cutZ β₀ * y₀.2.2.2.2 - mThcF K K' β₀ β₀ ν =
        cutZ β₀ * (y₀.2.2.2.2 - mThcF K K' β₀ β₀ ν / cutZ β₀) := by field_simp [hZ₀0.ne']
    rw [e, abs_mul, abs_of_pos hZ₀0]
    have h5 : |y₀.2.2.2.2 - mThcF K K' β₀ β₀ ν / cutZ β₀| ≤ 20 * (M₀.C * M₀.ε * cutZ β₀) :=
      d5.trans hdist'
    have := mul_le_mul_of_nonneg_left h5 hZ₀0.le
    linarith
  -- Apply `cutv3_explicit_beta` at `(y₀, β₀)` with fixed cut `βh = β₀`
  obtain ⟨hF_cd, hF_fd, -, -, -, -, -, -, -, -, -, hβ_eq, -, -, hRβ_sm, herr⟩ :=
    hE β₀ hβE β₀ hb0 (by simp) ν hν y₀ hstrict.1 hstrict.2.1 hstrict.2.2.1 hstrict.2.2.2.1
      hstrict.2.2.2.2
  -- Joint `C^∞` of `LambdaM` in `(a, z)` at `(y₀.2.2.2.1, y₀.2.2.1)`
  obtain ⟨-, -, hz₀, ha₀, -, -⟩ := I₀.box_mem hy₀_box
  have ha0 : 0 < y₀.2.2.2.1 := S₀.a_pos ha₀
  have hP0 : 0 < Pstar y₀.2.2.2.1 := Pstar_pos ha0
  have h400 : (400 : ℝ) ≤ y₀.2.2.2.1 := by linarith [S₀.ac_ge, ha₀.1]
  have hzw : |y₀.2.2.1 - innerC0| ≤ 1 := hy₀_box.2.2.1
  have hxi0 : 1 / 2 ≤ xiM innerC0 y₀.2.2.2.1 y₀.2.2.1 := by
    unfold xiM
    have hP2 : 2 ≤ Pstar y₀.2.2.2.1 := by
      have h1 := (S₀.hPwin _ ha₀).1; have h2 := S₀.hPc₁; have h3 := S₀.ac_ge; have h4 := S₀.hβ
      nlinarith
    have h1' : -1 / Pstar y₀.2.2.2.1 ≤ (y₀.2.2.1 - innerC0) / Pstar y₀.2.2.2.1 :=
      div_le_div_of_nonneg_right (abs_le.mp hzw).1 hP0.le
    have h2' : 1 / Pstar y₀.2.2.2.1 ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 two_pos]; linarith
    rw [neg_div] at h1'; linarith
  have hb1 : 1 < bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1 := by
    have hr20 : 20 ≤ √(y₀.2.2.2.1 / ν) := by
      rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
      apply sqrt_le_sqrt; rw [le_div_iff₀ hν0]; nlinarith [hν.2]
    show 1 < xiM innerC0 y₀.2.2.2.1 y₀.2.2.1 * √(y₀.2.2.2.1 / ν); nlinarith
  have hg0 : 0 < gK K K' (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1) := by
    unfold gK
    have hsp := hF.sigmaOf_spec (by linarith : 1 ≤ bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1)
    have hbz : IsFirstZero (K (ColdFamily.sigmaOf K (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1)))
        (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1) := by
      have := hF.isFirstZero hsp.1.1; rwa [hsp.2] at this
    have hk : 0 < -K' (ColdFamily.sigmaOf K (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1))
        (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1) := by
      have := ((hF _ hsp.1.1).cold_signs hsp.1.1 hbz).2; linarith
    exact div_pos hk (by linarith)
  have hΛ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => M₀.Λ p.1 p.2) (y₀.2.2.2.1, y₀.2.2.1) := by
    have h1 := contDiffAt_LambdaM hF hν0 hb0 ha0 (by linarith) hb1 hg0
    exact ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ => LambdaM K K' q.1 ν innerC0 q.2.1 q.2.2)
      (f := fun p : ℝ × ℝ => (β₀, p.1, p.2)) (y₀.2.2.2.1, y₀.2.2.1) h1
      (contDiffAt_const.prodMk contDiffAt_id)
  have hΛ_fd : HasFDerivAt (fun p : ℝ × ℝ => M₀.Λ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => M₀.Λ p.1 p.2) (y₀.2.2.2.1, y₀.2.2.1)) (y₀.2.2.2.1, y₀.2.2.1) :=
    (hΛ_cd.differentiableAt (by simp)).hasFDerivAt
  -- Apply `MatchHyp.parameter_C1_stated`!
  obtain ⟨yb, yd, hyb0, hyb_zero, _, hyb_c1, hyb_d, hv1, hv2, hv3, ha1, ha2, _, hcoeff, hPvel⟩ :=
    H₀.parameter_C1_stated (F := fun p : V5 × ℝ => (matchDataF K K' p.2 β₀ ν).Gt p.1)
      hy₀_box hG₀ (fun _ => rfl) hF_cd hF_fd hΛ_fd hβ_eq le_rfl (by linarith) herr
  -- Identify `yb β = mZeroF K K' β β₀ ν` for all `β` near `β₀`!
  obtain ⟨-, -, -, -, -, ⟨Dac, hDac, -⟩, -⟩ := hroot ν hν innerC0 β₀ hβA
  have hc_ac : ContinuousAt (fun β => mAc K K' β ν) β₀ := hDac.continuousAt
  have hc_thc : ContinuousAt (fun β => mThcF K K' β β₀ ν) β₀ := by
    unfold mThcF
    have hP_ac : ContinuousAt (fun β => Pstar (mAc K K' β ν)) β₀ :=
      contDiff_Pstar.continuous.continuousAt.comp hc_ac
    have hPac0 : 0 < Pstar (mAc K K' β₀ ν) := S₀.Pc_pos
    exact ((((continuousAt_const.mul (hP_ac.pow 2)).div_const 2).log
      (by show ν * Pstar (mAc K K' β₀ ν) ^ 2 / 2 ≠ 0; positivity)).sub continuousAt_const).sub
      continuousAt_const
  have hc_yb : ContinuousAt yb β₀ := hyb_d.continuousAt
  have hev_eq : ∀ᶠ β in 𝓝 β₀,
      βO ≤ β ∧ βI ≤ β ∧ βU ≤ β ∧ βAF ≤ β ∧ 0 < β ∧ |log β₀ - log β| ≤ 1 / 12 ∧
      yb β ∈ (matchDataF K K' β β₀ ν).box ∧ yb β = mZeroF K K' β β₀ ν := by
    have e_log : ∀ᶠ β in 𝓝 β₀, |log β₀ - log β| < 1 / 12 :=
      ((continuousAt_const.sub (Real.continuousAt_log hb0.ne')).abs).eventually
        (Iio_mem_nhds (by change |log β₀ - log β₀| < 1 / 12; rw [sub_self, abs_zero]; norm_num))
    have e1 := ((continuousAt_fst.comp hc_yb).sub (continuousAt_const (y := (1 : ℝ)))).abs.eventually
      (Iio_mem_nhds (by change |(yb β₀).1 - 1| < 1 / 10; rw [hyb0]; exact hstrict.1))
    have e2 := ((continuousAt_fst.comp (continuousAt_snd.comp hc_yb))).abs.eventually
      (Iio_mem_nhds (by change |(yb β₀).2.1| < 1; rw [hyb0]; exact hstrict.2.1))
    have e3 := (((continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_snd.comp hc_yb)))).sub
      (continuousAt_const (y := innerC0))).abs.eventually
      (Iio_mem_nhds (by change |(yb β₀).2.2.1 - innerC0| < 1; rw [hyb0]; exact hstrict.2.2.1))
    have e4 := (((continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_snd.comp
      (continuousAt_snd.comp hc_yb))))).sub hc_ac).abs.eventually
      (Iio_mem_nhds (by change |(yb β₀).2.2.2.1 - mAc K K' β₀ ν| < 1; rw [hyb0]; exact hstrict.2.2.2.1))
    have e5 := ((continuousAt_const.mul (continuousAt_snd.comp (continuousAt_snd.comp
      (continuousAt_snd.comp (continuousAt_snd.comp hc_yb))))).sub hc_thc).abs.eventually
      (Iio_mem_nhds (by change |cutZ β₀ * (yb β₀).2.2.2.2 - mThcF K K' β₀ β₀ ν| < 1; rw [hyb0]; exact hstrict.2.2.2.2))
    filter_upwards [hyb_zero, Ioi_mem_nhds hβO_lt, Ioi_mem_nhds hβI_lt, Ioi_mem_nhds hβU_lt,
      Ioi_mem_nhds hβAF_lt, Ioi_mem_nhds hb0, e_log, e1, e2, e3, e4, e5]
      with β hFz hOβ hIβ hUβ hAFβ hβpos hlogβ b1 b2 b3 b4 b5
    have hbox : yb β ∈ (matchDataF K K' β β₀ ν).box := by
      refine ⟨b1.le, b2.le, b3.le, b4.le, ?_⟩
      show |(yb β).2.2.2.2 - mThcF K K' β β₀ ν / cutZ β₀| ≤ 1 / cutZ β₀
      have e : (yb β).2.2.2.2 - mThcF K K' β β₀ ν / cutZ β₀ =
          (cutZ β₀ * (yb β).2.2.2.2 - mThcF K K' β β₀ ν) / cutZ β₀ := by field_simp [hZ₀0.ne']
      rw [e, abs_div, abs_of_pos hZ₀0]
      exact div_le_div_of_nonneg_right b5.le hZ₀0.le
    have Hβ := (hI β hIβ.le β₀ hb0 hlogβ.le ν hν).matchHyp
    exact ⟨hOβ.le, hIβ.le, hUβ.le, hAFβ.le, hβpos, hlogβ.le, hbox,
      (mZeroF_spec_of_hyp Hβ).2.2.2 (yb β) hbox hFz⟩
  -- Cut independence via `cutv3_overlap` identifies `refA, refZ, refMu, refPb`, and `refW · 0` near `β₀`!
  have hev_ref : ∀ᶠ β in 𝓝 β₀,
      refA K K' ν β = (yb β).2.2.2.1 ∧
      refZ K K' ν β = (yb β).2.2.1 ∧
      refMu K K' ν β = mMu K ν (yb β).2.2.2.1 (yb β).2.2.1 ∧
      refPb K K' ν β = Pstar (yb β).2.2.2.1 ∧
      refW K K' ν β 0 = coldCanWBcf hF ν innerC0 (cutZ β₀)
        ((yb β).2.2.2.1, (yb β).2.2.1, cutZ β₀ * (yb β).2.2.2.2, β) ⟨0, le_rfl, zero_le_one⟩ := by
    filter_upwards [hev_eq] with β ⟨hOβ, hIβ, hUβ, hAFβ, hβpos, hlogβ, hyb_box, hyb_eq⟩
    obtain ⟨ez, ea, emu, hprof, -, -, -, -⟩ := hO β hOβ ν hν β₀ hb0 hlogβ
    rw [← hyb_eq] at ez ea emu hprof
    refine ⟨ea.symm, ez.symm, emu.symm, congrArg Pstar ea.symm, ?_⟩
    -- At `ξ = 0`, `refW K K' ν β 0 = asmWF ... 0 = (cPieceF ...).2.2.1 0 = coldCanW ... 0`
    have hIβ' := hI β hIβ β₀ hb0 hlogβ ν hν
    have hpC : ((yb β).2.2.2.1, (yb β).2.2.1, cutZ β₀ * (yb β).2.2.2.2, β) ∈
        ColdShootOpen ν innerC0 (cutZ β₀) := coldParam_mem_coldShootOpen_boxF hIβ' hyb_box
    have hAFβ' := hAF β hAFβ β₀ hb0 hlogβ ν hν (yb β) hyb_box
      (hyb_eq ▸ (mZeroF_spec_of_hyp hIβ'.matchHyp).2.1)
    have hCsol := hAFβ'.2.2.2.2.2.2.1
    have hℓ0 : 0 < aEll β₀ (yb β) := hAFβ'.2.2.2.2.2.2.2.2.1
    have hW0_eq : refW K K' ν β 0 = (cPieceF K K' β β₀ ν (yb β)).2.2.1 0 := by
      rw [show refW K K' ν β 0 = asmW K K' β ν (mZero K K' β ν) 0 from rfl,
        ← (hprof 0 le_rfl).2.2.1, (asmFF_cold hℓ0.le).2.2.1]
    have hell_eq : ellC (innerC0 + (cutZ β₀ - cutZ β)) β (yb β).2.2.2.1 =
        ellZ innerC0 (cutZ β₀) (yb β).2.2.2.1 := by unfold ellC ellZ; ring
    have hmu_eq : muK K ν (innerC0 + (cutZ β₀ - cutZ β)) (yb β).2.2.2.1
        ((yb β).2.2.1 + (cutZ β₀ - cutZ β)) = muK K ν innerC0 (yb β).2.2.2.1 (yb β).2.2.1 := by
      rw [muK_shift]
    have hcl : ColdClass ν (yb β).2.2.2.1 (muK K ν innerC0 (yb β).2.2.2.1 (yb β).2.2.1)
        (ellZ innerC0 (cutZ β₀) (yb β).2.2.2.1) β (cutZ β₀ * (yb β).2.2.2.2)
        (cPieceF K K' β β₀ ν (yb β)).1 (cPieceF K K' β β₀ ν (yb β)).2.1
        (cPieceF K K' β β₀ ν (yb β)).2.2.1 (cPieceF K K' β β₀ ν (yb β)).2.2.2 := by
      obtain ⟨c1, c2, c3, c4, c5, c6, -, -, -⟩ := hCsol
      rw [hell_eq, hmu_eq] at c1
      rw [hell_eq] at c5 c6
      refine ⟨c1, c2, c3, c4, c5, fun ξ hξ => ⟨(c6 ξ hξ).1, ?_⟩⟩
      have hq_lt := hpC.2.2.2.2.2.2
      have hq0 : 0 ≤ exp (cutZ β₀ * (yb β).2.2.2.2) / (ν * Pstar (yb β).2.2.2.1 ^ 2) := by positivity
      have h800 : 800 * β * (exp (cutZ β₀ * (yb β).2.2.2.2) / (ν * Pstar (yb β).2.2.2.1 ^ 2)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (by linarith : 800 * β ≤ 20000 * (1 + β)) hq0
        linarith
      exact (c6 ξ hξ).2.trans h800
    have huniq := coldCan_unique hF hν hpC hcl 0 ⟨le_rfl, hℓ0.le⟩
    rw [hW0_eq, huniq.2.2.1]
    simp only [coldCanWBcf, bcfCompCLM_apply, coldCanPB_apply hF hν hpC]
    show coldCanW hF ν innerC0 (cutZ β₀) ((yb β).2.2.2.1, (yb β).2.2.1, cutZ β₀ * (yb β).2.2.2.2, β) 0 =
      coldCanW hF ν innerC0 (cutZ β₀) ((yb β).2.2.2.1, (yb β).2.2.1, cutZ β₀ * (yb β).2.2.2.2, β)
        (ellZ innerC0 (cutZ β₀) (yb β).2.2.2.1 * 0)
    rw [mul_zero]
  -- Deduce `ContDiffAt ℝ 1` of `refA, refZ, refMu, refPb`, and `refW · 0`!
  have hyb_at : ContDiffAt ℝ 1 yb β₀ := hyb_c1.self_of_nhds
  have hA_yb : ContDiffAt ℝ 1 (fun β => (yb β).2.2.2.1) β₀ :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffAt.comp β₀ hyb_at
  have hZ_yb : ContDiffAt ℝ 1 (fun β => (yb β).2.2.1) β₀ :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.comp β₀ hyb_at
  have hT_yb : ContDiffAt ℝ 1 (fun β => cutZ β₀ * (yb β).2.2.2.2) β₀ :=
    contDiffAt_const.mul ((contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffAt.comp β₀ hyb_at)
  have hA_cd : ContDiffAt ℝ 1 (refA K K' ν) β₀ :=
    hA_yb.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.1)
  have hZ_cd : ContDiffAt ℝ 1 (refZ K K' ν) β₀ :=
    hZ_yb.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.2.1)
  have hmu_cd_pt : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2)
      (y₀.2.2.2.1, y₀.2.2.1) := contDiffAt_muK hF hν0 ha0 hb1
  have hMu_yb : ContDiffAt ℝ 1 (fun β => mMu K ν (yb β).2.2.2.1 (yb β).2.2.1) β₀ := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2) ((yb β₀).2.2.2.1, (yb β₀).2.2.1) := by
      rw [hyb0]; exact hmu_cd_pt.of_le (WithTop.coe_le_coe.mpr le_top)
    exact ContDiffAt.comp (g := fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2)
      (f := fun β => ((yb β).2.2.2.1, (yb β).2.2.1)) β₀ h1 (hA_yb.prodMk hZ_yb)
  have hMu_cd : ContDiffAt ℝ 1 (refMu K K' ν) β₀ :=
    hMu_yb.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.2.2.1)
  have hPb_cd : ContDiffAt ℝ 1 (refPb K K' ν) β₀ :=
    ((contDiff_Pstar.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp β₀ hA_yb).congr_of_eventuallyEq
      (hev_ref.mono fun _ h => h.2.2.2.1)
  have hW0_cd : ContDiffAt ℝ 1 (fun β => refW K K' ν β 0) β₀ := by
    let pC : ℝ → ColdParam := fun β => ((yb β).2.2.2.1, (yb β).2.2.1, cutZ β₀ * (yb β).2.2.2.2, β)
    have hpC_cd : ContDiffAt ℝ 1 pC β₀ := hA_yb.prodMk (hZ_yb.prodMk (hT_yb.prodMk contDiffAt_id))
    have hpC0 : pC β₀ ∈ ColdShootOpen ν innerC0 (cutZ β₀) := by
      simp only [pC, hyb0]; exact coldParam_mem_coldShootOpen_boxF I₀ hy₀_box
    have hWBcf_at : ContDiffAt ℝ 1 (coldCanWBcf hF ν innerC0 (cutZ β₀)) (pC β₀) :=
      (coldCan_all_contDiffOn hF hν (c₀ := innerC0) (Z := cutZ β₀)).2.2.1.contDiffAt
        ((isOpen_coldShootOpen hν0 innerC0 (cutZ β₀)).mem_nhds hpC0)
    let ev0 : (Icc (0 : ℝ) 1 →ᵇ ℝ) →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ ⟨0, le_rfl, zero_le_one⟩
    have hcomp : ContDiffAt ℝ 1 (fun β => ev0 (coldCanWBcf hF ν innerC0 (cutZ β₀) (pC β))) β₀ :=
      ev0.contDiff.contDiffAt.comp β₀ (hWBcf_at.comp β₀ hpC_cd)
    exact hcomp.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.2.2.2.2)
  -- Velocity bounds for `refA, refZ, refMu, refPb`
  obtain ⟨-, -, dZ, dA, -⟩ := hasDerivAt_comp5 hyb_d
  have hdA : HasDerivAt (refA K K' ν) yd.2.2.2.1 β₀ :=
    dA.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.1)
  have hdZ : HasDerivAt (refZ K K' ν) yd.2.2.1 β₀ :=
    dZ.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.2.1)
  have hmu_in := (hC β₀ hβC ν hν y₀.2.2.2.1 y₀.2.2.1 hy₀_box.2.2.2.1 hy₀_box.2.2.1).2.2.2.2.2
  have hmu_fd : HasFDerivAt (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2) (y₀.2.2.2.1, y₀.2.2.1))
      (y₀.2.2.2.1, y₀.2.2.1) := (hmu_cd_pt.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hdMu_yb, hBmu⟩ := hcoeff (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2)
    (fderiv ℝ (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2) (y₀.2.2.2.1, y₀.2.2.1))
    (4 * muK K ν innerC0 y₀.2.2.2.1 y₀.2.2.1) hmu_fd hmu_in
  have hdMu : HasDerivAt (refMu K K' ν)
      (fderiv ℝ (fun p : ℝ × ℝ => muK K ν innerC0 p.1 p.2) (y₀.2.2.2.1, y₀.2.2.1) (yd.2.2.2.1, yd.2.2.1)) β₀ :=
    hdMu_yb.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.2.2.1)
  have hP4 : 4 ≤ Pstar y₀.2.2.2.1 := by
    have h1 := (S₀.hPwin _ ha₀).1; have h2 := S₀.hPc₁; have h3 := S₀.ac_ge; have h4 := S₀.hβ
    nlinarith
  obtain ⟨hdPb_yb, hBpb⟩ := hPvel (by linarith) hP4
  have hdPb : HasDerivAt (refPb K K' ν)
      ((Pstar y₀.2.2.2.1 * (1 / 2 + 1 / (2 * y₀.2.2.2.1)) + 1) * yd.2.2.2.1) β₀ :=
    hdPb_yb.congr_of_eventuallyEq (hev_ref.mono fun _ h => h.2.2.2.1)
  refine ⟨yb, yd, hyb0, hyb_c1, hev_eq.mono fun _ h => h.2.2.2.2.2.2.2, hyb_d,
    hv1, hv2, hv3, hA_cd, hZ_cd, hMu_cd, hPb_cd, hW0_cd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdA.deriv]; exact ha1
  · rw [hdA.deriv]; exact ha2
  · rw [hdZ.deriv]
    have := abs_nonneg (β₀ • yd).1; have := abs_nonneg (β₀ • yd).2.1
    change |(β₀ • yd).2.2.1| ≤ _; linarith
  · rw [hdMu.deriv]
    have hmu0 : 0 ≤ refMu K K' ν β₀ := (I₀.hμ _ ha₀ _ hz₀).1.le
    have : refMu K K' ν β₀ = muK K ν innerC0 y₀.2.2.2.1 y₀.2.2.1 := rfl
    rw [this]; linarith
  · rw [hdPb.deriv]; exact hBpb

/-- **Locally uniform `ContDiffAt ℝ 1` of `(f, f', w, w')` on EVERY compact `[0, X]`**
(including across both joins!), directly from `local_C1_branch_at` + `physFlow_local_C1`. -/
theorem refProfile_Icc_contDiffAt (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ X ≥ (0 : ℝ),
      ContDiffAt ℝ 1 (refFBcfIcc K K' ν X) β₀ ∧
      ContDiffAt ℝ 1 (refF'BcfIcc K K' ν X) β₀ ∧
      ContDiffAt ℝ 1 (refWBcfIcc K K' ν X) β₀ ∧
      ContDiffAt ℝ 1 (refW'BcfIcc K K' ν X) β₀ ∧
      (∀ ξ ∈ Icc 0 X,
        ContDiffAt ℝ 1 (fun β => refF K K' ν β ξ) β₀ ∧
        ContDiffAt ℝ 1 (fun β => refF' K K' ν β ξ) β₀ ∧
        ContDiffAt ℝ 1 (fun β => refW K K' ν β ξ) β₀ ∧
        ContDiffAt ℝ 1 (fun β => refW' K K' ν β ξ) β₀) := by
  obtain ⟨βB, hB⟩ := local_C1_branch_at hF
  obtain ⟨βA, hA⟩ := assembled_profile_mZero hF
  refine ⟨max βB βA + 1, fun β₀ hβ₀ ν hν X hX => ?_⟩
  have hβB : βB ≤ β₀ := by linarith [le_max_left βB βA]
  have hβA_lt : βA < β₀ := by linarith [le_max_right βB βA]
  obtain ⟨_, _, _, _, _, _, _, _, _, hA_cd, _, hMu_cd, _, hW0_cd, _, _, _, _, _⟩ :=
    hB β₀ hβB ν hν
  let y0 : ℝ → PhysState := fun β =>
    ((β * ν, 0, refW K K' ν β 0, 0), (refA K K' ν β, refMu K K' ν β))
  have hy0_cd : ContDiffAt ℝ 1 y0 β₀ :=
    ((contDiffAt_id.mul contDiffAt_const).prodMk
      (contDiffAt_const.prodMk (hW0_cd.prodMk contDiffAt_const))).prodMk (hA_cd.prodMk hMu_cd)
  have hasm : ∀ β, βA ≤ β →
      (∀ ξ ≥ 0, PhysODE (refA K K' ν β) (refMu K K' ν β) ν
        (refF K K' ν β) (refF' K K' ν β) (refW K K' ν β) (refW' K K' ν β) ξ) ∧
      ((refF K K' ν β 0, refF' K K' ν β 0, refW K K' ν β 0, refW' K K' ν β 0),
        (refA K K' ν β, refMu K K' ν β)) = y0 β := by
    intro β h1
    obtain ⟨hode, hf0, hf'0, hw'0, -, -, -⟩ := hA β h1 ν hν
    refine ⟨hode, ?_⟩
    show ((refF K K' ν β 0, refF' K K' ν β 0, refW K K' ν β 0, refW' K K' ν β 0), _) = _
    rw [hf0, hf'0, hw'0]
  have hasm₀ := hasm β₀ hβA_lt.le
  obtain ⟨ρ, hρ, Φ, hΦ_cd, hΦ_uniq⟩ := physFlow_local_C1 hX hy0_cd
    (fun ξ hξ => hasm₀.1 ξ hξ.1) hasm₀.2
  have hev : ∀ᶠ β in 𝓝 β₀,
      bcfCompCLM pF (Φ β) = refFBcfIcc K K' ν X β ∧
      bcfCompCLM pF' (Φ β) = refF'BcfIcc K K' ν X β ∧
      bcfCompCLM pW (Φ β) = refWBcfIcc K K' ν X β ∧
      bcfCompCLM pW' (Φ β) = refW'BcfIcc K K' ν X β := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ), Ioi_mem_nhds hβA_lt] with β hball h1
    have hβ := hasm β h1.le
    have hEq := hΦ_uniq β hball (refF K K' ν β) (refF' K K' ν β) (refW K K' ν β) (refW' K K' ν β)
      (fun ξ hξ => hβ.1 ξ hξ.1) hβ.2
    have hcF : ContinuousOn (refF K K' ν β) (Icc 0 X) := fun ξ hξ =>
      (hβ.1 ξ hξ.1).1.continuousAt.continuousWithinAt
    have hcF' : ContinuousOn (refF' K K' ν β) (Icc 0 X) := fun ξ hξ =>
      (hβ.1 ξ hξ.1).2.1.continuousAt.continuousWithinAt
    have hcW : ContinuousOn (refW K K' ν β) (Icc 0 X) := fun ξ hξ =>
      (hβ.1 ξ hξ.1).2.2.1.continuousAt.continuousWithinAt
    have hcW' : ContinuousOn (refW' K K' ν β) (Icc 0 X) := fun ξ hξ =>
      (hβ.1 ξ hξ.1).2.2.2.continuousAt.continuousWithinAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; simp only [bcfCompCLM_apply, hEq x, refFBcfIcc, hcF, ↓reduceDIte]; rfl
    · ext x; simp only [bcfCompCLM_apply, hEq x, refF'BcfIcc, hcF', ↓reduceDIte]; rfl
    · ext x; simp only [bcfCompCLM_apply, hEq x, refWBcfIcc, hcW, ↓reduceDIte]; rfl
    · ext x; simp only [bcfCompCLM_apply, hEq x, refW'BcfIcc, hcW', ↓reduceDIte]; rfl
  have hΦ_at : ContDiffAt ℝ 1 Φ β₀ := hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have cF : ContDiffAt ℝ 1 (refFBcfIcc K K' ν X) β₀ :=
    ((bcfCompCLM pF).contDiff.contDiffAt.comp β₀ hΦ_at).congr_of_eventuallyEq
      (hev.mono fun _ h => h.1.symm)
  have cF' : ContDiffAt ℝ 1 (refF'BcfIcc K K' ν X) β₀ :=
    ((bcfCompCLM pF').contDiff.contDiffAt.comp β₀ hΦ_at).congr_of_eventuallyEq
      (hev.mono fun _ h => h.2.1.symm)
  have cW : ContDiffAt ℝ 1 (refWBcfIcc K K' ν X) β₀ :=
    ((bcfCompCLM pW).contDiff.contDiffAt.comp β₀ hΦ_at).congr_of_eventuallyEq
      (hev.mono fun _ h => h.2.2.1.symm)
  have cW' : ContDiffAt ℝ 1 (refW'BcfIcc K K' ν X) β₀ :=
    ((bcfCompCLM pW').contDiff.contDiffAt.comp β₀ hΦ_at).congr_of_eventuallyEq
      (hev.mono fun _ h => h.2.2.2.symm)
  refine ⟨cF, cF', cW, cW', fun ξ hξ => ?_⟩
  let ev : (Icc (0 : ℝ) X →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ ⟨ξ, hξ⟩
  have hev_pt : ∀ᶠ β in 𝓝 β₀,
      ev (refFBcfIcc K K' ν X β) = refF K K' ν β ξ ∧
      ev (refF'BcfIcc K K' ν X β) = refF' K K' ν β ξ ∧
      ev (refWBcfIcc K K' ν X β) = refW K K' ν β ξ ∧
      ev (refW'BcfIcc K K' ν X β) = refW' K K' ν β ξ := by
    filter_upwards [Ioi_mem_nhds hβA_lt] with β h1
    have hβ := hasm β h1.le
    have hcF : ContinuousOn (refF K K' ν β) (Icc 0 X) := fun x hx =>
      (hβ.1 x hx.1).1.continuousAt.continuousWithinAt
    have hcF' : ContinuousOn (refF' K K' ν β) (Icc 0 X) := fun x hx =>
      (hβ.1 x hx.1).2.1.continuousAt.continuousWithinAt
    have hcW : ContinuousOn (refW K K' ν β) (Icc 0 X) := fun x hx =>
      (hβ.1 x hx.1).2.2.1.continuousAt.continuousWithinAt
    have hcW' : ContinuousOn (refW' K K' ν β) (Icc 0 X) := fun x hx =>
      (hβ.1 x hx.1).2.2.2.continuousAt.continuousWithinAt
    exact ⟨by change refFBcfIcc K K' ν X β ⟨ξ, hξ⟩ = _; simp only [refFBcfIcc, hcF, ↓reduceDIte]; rfl,
      by change refF'BcfIcc K K' ν X β ⟨ξ, hξ⟩ = _; simp only [refF'BcfIcc, hcF', ↓reduceDIte]; rfl,
      by change refWBcfIcc K K' ν X β ⟨ξ, hξ⟩ = _; simp only [refWBcfIcc, hcW, ↓reduceDIte]; rfl,
      by change refW'BcfIcc K K' ν X β ⟨ξ, hξ⟩ = _; simp only [refW'BcfIcc, hcW', ↓reduceDIte]; rfl⟩
  exact ⟨(ev.contDiff.contDiffAt.comp β₀ cF).congr_of_eventuallyEq (hev_pt.mono fun _ h => h.1.symm),
    (ev.contDiff.contDiffAt.comp β₀ cF').congr_of_eventuallyEq (hev_pt.mono fun _ h => h.2.1.symm),
    (ev.contDiff.contDiffAt.comp β₀ cW).congr_of_eventuallyEq (hev_pt.mono fun _ h => h.2.2.1.symm),
    (ev.contDiff.contDiffAt.comp β₀ cW').congr_of_eventuallyEq (hev_pt.mono fun _ h => h.2.2.2.symm)⟩

/-- **Complete Corollary `cutv3:global-C1`** (`paper.txt` lines 2783–2819):
1. The assembled profile is independent of every admissible cut `|log βh - log β| ≤ 1/12`
   (both inward and outward).
2. The global parameter functions `a, η_z, μ, P_b` are **`ContDiffOn ℝ 1` on `Ici β₁`**
   (with `ContDiffAt ℝ 1` at every `β₀ ≥ β₁`), obeying
   `19/10 ≤ β a'(β) ≤ 21/10`, `|β μ'(β)| ≤ 9 μ(β)`, `|β P_b'(β)| ≤ (21/10) P_b(β)`.
3. The assembled profiles `(f, f', w, w')` are **`ContDiffOn ℝ 1` on `Ici β₁` into `Icc 0 X →ᵇ ℝ`**
   for every compact spatial interval `[0, X]` (locally uniform in `ξ`, including at both joins!),
   and pointwise `ContDiffOn ℝ 1` at every fixed `ξ ≥ 0`.
4. At every base point `β₀ ≥ β₁`, at the locally fixed cut `βh = β₀`, the local `C¹` branch `yb`
   satisfies all sharper derivative bounds of Lemma `matchv3:parameter-C1`. -/
theorem cutv3_global_C1 (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      -- (1) Cut independence across the full admissible cut interval
      (∀ β ≥ β₁, ∀ βh > 0, |log βh - log β| ≤ 1 / 12 →
        (mZeroF K K' β βh ν).2.2.2.1 = refA K K' ν β ∧
        (mZeroF K K' β βh ν).2.2.1 = refZ K K' ν β ∧
        (∀ ξ ≥ 0,
          asmFF K K' β βh ν (mZeroF K K' β βh ν) ξ = refF K K' ν β ξ ∧
          asmFF' K K' β βh ν (mZeroF K K' β βh ν) ξ = refF' K K' ν β ξ ∧
          asmWF K K' β βh ν (mZeroF K K' β βh ν) ξ = refW K K' ν β ξ ∧
          asmWF' K K' β βh ν (mZeroF K K' β βh ν) ξ = refW' K K' ν β ξ)) ∧
      -- (2) Global `ContDiffOn ℝ 1` of `a, η_z, μ, P_b` and velocity bounds
      ContDiffOn ℝ 1 (refA K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refZ K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refMu K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refPb K K' ν) (Ici β₁) ∧
      (∀ β ≥ β₁,
        19 / 10 ≤ β * deriv (refA K K' ν) β ∧
        β * deriv (refA K K' ν) β ≤ 21 / 10 ∧
        |β * deriv (refMu K K' ν) β| ≤ 9 * refMu K K' ν β ∧
        |β * deriv (refPb K K' ν) β| ≤ 21 / 10 * refPb K K' ν β) ∧
      -- (3) Locally uniform `ContDiffOn ℝ 1` of `f, f', w, w'` on every compact `[0, X]` & pointwise
      (∀ X ≥ (0 : ℝ),
        ContDiffOn ℝ 1 (refFBcfIcc K K' ν X) (Ici β₁) ∧
        ContDiffOn ℝ 1 (refF'BcfIcc K K' ν X) (Ici β₁) ∧
        ContDiffOn ℝ 1 (refWBcfIcc K K' ν X) (Ici β₁) ∧
        ContDiffOn ℝ 1 (refW'BcfIcc K K' ν X) (Ici β₁)) ∧
      (∀ ξ ≥ (0 : ℝ),
        ContDiffOn ℝ 1 (fun β => refF K K' ν β ξ) (Ici β₁) ∧
        ContDiffOn ℝ 1 (fun β => refW K K' ν β ξ) (Ici β₁)) ∧
      -- (4) At every `β₀ ≥ β₁`, local fixed-cut `C¹` branch with all `matchv3:parameter-C1` bounds
      (∀ β₀ ≥ β₁,
        let M₀ := matchDataF K K' β₀ β₀ ν
        let y₀ := mZero K K' β₀ ν
        let F : V5 × ℝ → V5 := fun p => (matchDataF K K' p.2 β₀ ν).Gt p.1
        let Rβ : V5 := β₀ • fderiv ℝ F (y₀, β₀) ((0 : V5), (1 : ℝ)) + ((0, 0, 0, 1, 0) : V5)
        let err := ‖Rβ‖ + 100 * (M₀.C * M₀.ε * M₀.Z ^ 5)
        ∃ yb : ℝ → V5, ∃ yd : V5,
          yb β₀ = y₀ ∧
          (∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 yb β) ∧
          (∀ᶠ β in 𝓝 β₀, yb β = mZeroF K K' β β₀ ν) ∧
          HasDerivAt yb yd β₀ ∧
          |(β₀ • yd).1| + |(β₀ • yd).2.1| + |(β₀ • yd).2.2.1| ≤ 13 * err ∧
          |(β₀ • yd).2.2.2.1 + 1 / M₀.Λa y₀.2.2.2.1 y₀.2.2.1| ≤ 5 * err ∧
          |M₀.Z * (β₀ • yd).2.2.2.2 - M₀.ws' y₀.2.2.2.1 * (β₀ • yd).2.2.2.1| ≤ 3 * M₀.Z * err) := by
  obtain ⟨βO, hO⟩ := cutv3_overlap hF
  obtain ⟨βB, hB⟩ := local_C1_branch_at hF
  obtain ⟨βP, hP⟩ := refProfile_Icc_contDiffAt hF
  refine ⟨max (max βO βB) βP, fun ν hν => ?_⟩
  have h1 : ∀ β ≥ max (max βO βB) βP, βO ≤ β := fun β h =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h
  have h2 : ∀ β ≥ max (max βO βB) βP, βB ≤ β := fun β h =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  have h3 : ∀ β ≥ max (max βO βB) βP, βP ≤ β := fun β h =>
    le_trans (le_max_right _ _) h
  refine ⟨fun β hβ βh hβh hlog => ?_, ?_, ?_, ?_, ?_, fun β hβ => ?_, fun X hX => ?_,
    fun ξ hξ => ?_, fun β₀ hβ₀ => ?_⟩
  · obtain ⟨ez, ea, _, hprof, -, -, -, -⟩ := hO β (h1 β hβ) ν hν βh hβh hlog
    exact ⟨ea, ez, hprof⟩
  · intro β hβ; exact (hB β (h2 β hβ) ν hν).choose_spec.choose_spec.2.2.2.2.2.2.2.1.contDiffWithinAt
  · intro β hβ; exact (hB β (h2 β hβ) ν hν).choose_spec.choose_spec.2.2.2.2.2.2.2.2.1.contDiffWithinAt
  · intro β hβ; exact (hB β (h2 β hβ) ν hν).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1.contDiffWithinAt
  · intro β hβ; exact (hB β (h2 β hβ) ν hν).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1.contDiffWithinAt
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ha1, ha2, _, hmu, hpb⟩ := hB β (h2 β hβ) ν hν
    exact ⟨ha1, ha2, hmu, hpb⟩
  · exact ⟨fun β hβ => (hP β (h3 β hβ) ν hν X hX).1.contDiffWithinAt,
      fun β hβ => (hP β (h3 β hβ) ν hν X hX).2.1.contDiffWithinAt,
      fun β hβ => (hP β (h3 β hβ) ν hν X hX).2.2.1.contDiffWithinAt,
      fun β hβ => (hP β (h3 β hβ) ν hν X hX).2.2.2.1.contDiffWithinAt⟩
  · exact ⟨fun β hβ => ((hP β (h3 β hβ) ν hν ξ hξ).2.2.2.2 ξ ⟨hξ, le_rfl⟩).1.contDiffWithinAt,
      fun β hβ => ((hP β (h3 β hβ) ν hν ξ hξ).2.2.2.2 ξ ⟨hξ, le_rfl⟩).2.2.1.contDiffWithinAt⟩
  · obtain ⟨yb, yd, a1, a2, a3, a4, a5, a6, a7, _⟩ := hB β₀ (h2 β₀ hβ₀) ν hν
    exact ⟨yb, yd, a1, a2, a3, a4, a5, a6, a7⟩

/-! ### Section 3: Step 8 (`ContDiffOn ℝ 1` of `β ↦ E(β)` and `β ↦ r(β)` into `Ici (0 : ℝ) →ᵇ ℝ`) -/

/-- Restriction bounded linear operator from `Ici (0 : ℝ) →ᵇ ℝ` to `Icc (0 : ℝ) X →ᵇ ℝ`. -/
noncomputable def bcfRestrictIciToIcc (X : ℝ) : (Ici (0 : ℝ) →ᵇ ℝ) →L[ℝ] (Icc (0 : ℝ) X →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun x : Icc (0 : ℝ) X => f ⟨x.1, x.2.1⟩,
          f.continuous.comp (continuous_subtype_val.subtype_mk fun x => x.2.1)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => ?_
      exact f.norm_coe_le_norm ⟨x.1, x.2.1⟩)

lemma bcfRestrictIciToIcc_apply (X : ℝ) (f : Ici (0 : ℝ) →ᵇ ℝ) (x : Icc (0 : ℝ) X) :
    bcfRestrictIciToIcc X f x = f ⟨x.1, x.2.1⟩ := rfl

/-- **Abstract Step 8 Banach-space lifting lemma** (`paper.txt:3113–3120`):
If `F, DF : ℝ → (Ici (0 : ℝ) →ᵇ ℝ)` on an open set `U ⊆ ℝ` satisfy:
1. Pointwise derivative `HasDerivAt (fun t => F t ξ) (DF β ξ) β` for all `β ∈ U, ξ ≥ 0`;
2. Compact continuity: for every `β₀ ∈ U` and `X ≥ 0`, `β ↦ bcfRestrictIciToIcc X (DF β)` is
   continuous at `β₀` in `Icc (0 : ℝ) X →ᵇ ℝ`;
3. Uniform tail decay: for every `β₀ ∈ U` and `ε > 0`, there exists `X ≥ 0` such that
   `|DF β ξ| ≤ ε` for all `β` near `β₀` and all `ξ ≥ X`;
then `DF` is continuous on `U` in `Ici (0 : ℝ) →ᵇ ℝ`, `HasDerivAt F (DF β) β` holds in
`Ici (0 : ℝ) →ᵇ ℝ` for every `β ∈ U`, and hence **`ContDiffOn ℝ 1 F U`** into `Ici (0 : ℝ) →ᵇ ℝ`! -/
theorem contDiffOn_bcf_Ici_of_compact_and_tail {U : Set ℝ} (hU : IsOpen U)
    {F DF : ℝ → (Ici (0 : ℝ) →ᵇ ℝ)}
    (hpt : ∀ β ∈ U, ∀ ξ : Ici (0 : ℝ), HasDerivAt (fun t => F t ξ) (DF β ξ) β)
    (hcomp : ∀ β₀ ∈ U, ∀ X ≥ (0 : ℝ), ContinuousAt (fun β => bcfRestrictIciToIcc X (DF β)) β₀)
    (htail : ∀ β₀ ∈ U, ∀ ε > 0, ∃ X ≥ (0 : ℝ),
      ∀ᶠ β in 𝓝 β₀, ∀ ξ : Ici (0 : ℝ), X ≤ (ξ : ℝ) → |DF β ξ| ≤ ε) :
    ContDiffOn ℝ 1 F U ∧ ∀ β ∈ U, HasDerivAt F (DF β) β := by
  -- 1. Continuity of `DF` on `U` in `Ici (0 : ℝ) →ᵇ ℝ`
  have hDF_cont : ∀ β₀ ∈ U, ContinuousAt DF β₀ := by
    intro β₀ hβ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨X, hX, htail_ev⟩ := htail β₀ hβ₀ (ε / 3) (by positivity)
    have htail₀ : ∀ ξ : Ici (0 : ℝ), X ≤ (ξ : ℝ) → |DF β₀ ξ| ≤ ε / 3 :=
      htail_ev.self_of_nhds
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp htail_ev
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp (hcomp β₀ hβ₀ X hX) (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun β hβ => ?_⟩
    have h1 : dist β β₀ < δ₁ := hβ.trans_le (min_le_left _ _)
    have h2 : dist β β₀ < δ₂ := hβ.trans_le (min_le_right _ _)
    have hcomp_bd : ‖bcfRestrictIciToIcc X (DF β) - bcfRestrictIciToIcc X (DF β₀)‖ ≤ ε / 2 := by
      have := hball₂ h2; rw [dist_eq_norm] at this; exact this.le
    rw [dist_eq_norm]
    have hle : ‖DF β - DF β₀‖ ≤ 2 * ε / 3 := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ξ => ?_
      change |DF β ξ - DF β₀ ξ| ≤ 2 * ε / 3
      by_cases hξX : (ξ : ℝ) ≤ X
      · have hpt_bd := (bcfRestrictIciToIcc X (DF β) - bcfRestrictIciToIcc X (DF β₀)).norm_coe_le_norm
          ⟨ξ.1, ξ.2, hξX⟩
        rw [Real.norm_eq_abs] at hpt_bd
        change |DF β ξ - DF β₀ ξ| ≤ _ at hpt_bd
        linarith
      · push Not at hξX
        have ha := hball₁ h1 ξ hξX.le
        have hb := htail₀ ξ hξX.le
        have htri := abs_sub (DF β ξ) (DF β₀ ξ)
        linarith
    linarith
  -- 2. `HasDerivAt F (DF β₀) β₀` in `Ici (0 : ℝ) →ᵇ ℝ` via pointwise MVT
  have hF_deriv : ∀ β₀ ∈ U, HasDerivAt F (DF β₀) β₀ := by
    intro β₀ hβ₀
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU β₀ hβ₀
    obtain ⟨δ₂, hδ₂, hballDF⟩ := Metric.continuousAt_iff.mp (hDF_cont β₀ hβ₀) c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ hδ₂)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have h1 : |h| < δ₁ := hh.trans_le (min_le_left _ _)
    have h2 : |h| < δ₂ := hh.trans_le (min_le_right _ _)
    rw [Real.norm_eq_abs]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (abs_nonneg h))).mpr fun ξ => ?_
    change |F (β₀ + h) ξ - F β₀ ξ - h * DF β₀ ξ| ≤ c * |h|
    let g : ℝ → ℝ := fun s => F s ξ - (s - β₀) * DF β₀ ξ
    have hg_d : ∀ s ∈ Icc (min β₀ (β₀ + h)) (max β₀ (β₀ + h)),
        HasDerivAt g (DF s ξ - DF β₀ ξ) s := by
      intro s hs
      have hs_dist : dist s β₀ < δ₁ := by
        rw [Real.dist_eq]
        rcases le_total 0 h with hh0 | hh0
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
          rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2, abs_of_nonneg hh0]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hs
          rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1, abs_of_nonpos hh0]
      have hd1 := hpt s (hballU hs_dist) ξ
      have hd2 : HasDerivAt (fun t : ℝ => (t - β₀) * DF β₀ ξ) (DF β₀ ξ) s := by
        simpa using ((hasDerivAt_id s).sub_const β₀).mul_const (DF β₀ ξ)
      exact hd1.sub hd2
    have hg_bd : ∀ s ∈ Icc (min β₀ (β₀ + h)) (max β₀ (β₀ + h)), |DF s ξ - DF β₀ ξ| ≤ c := by
      intro s hs
      have hs_dist : dist s β₀ < δ₂ := by
        rw [Real.dist_eq]
        rcases le_total 0 h with hh0 | hh0
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
          rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2, abs_of_nonneg hh0]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hs
          rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1, abs_of_nonpos hh0]
      have hnorm := hballDF hs_dist
      rw [dist_eq_norm] at hnorm
      have hcoe := (DF s - DF β₀).norm_coe_le_norm ξ
      rw [Real.norm_eq_abs] at hcoe
      exact hcoe.trans hnorm.le
    have hmvt := abs_sub_le_of_deriv_Icc hg_d hg_bd
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hdiff : g (β₀ + h) - g β₀ = F (β₀ + h) ξ - F β₀ ξ - h * DF β₀ ξ := by
      simp only [g]; ring
    rw [hdiff, add_sub_cancel_left] at hmvt
    exact hmvt
  -- 3. Combine into `ContDiffOn ℝ 1 F U`
  refine ⟨?_, hF_deriv⟩
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hU.uniqueDiffOn]
  refine ⟨fun β hβ => (hF_deriv β hβ).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp), ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have hcongr : EqOn (derivWithin F U) DF U := fun β hβ =>
    (hF_deriv β hβ).hasDerivWithinAt.derivWithin (hU.uniqueDiffOn β hβ)
  have hDF_on : ContinuousOn DF U := fun β hβ => (hDF_cont β hβ).continuousWithinAt
  exact hDF_on.congr hcongr

open Classical in
/-- Global bounded-continuous exponential profile `E(β) = e^{w(β, ·)} ∈ (Ici (0 : ℝ) →ᵇ ℝ)`. -/
noncomputable def refEBcf (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : Ici (0 : ℝ) →ᵇ ℝ :=
  if h : ContinuousOn (refE K K' ν β) (Ici 0) ∧ ∃ C, ∀ ξ ≥ (0 : ℝ), |refE K K' ν β ξ| ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ : Ici (0 : ℝ) => refE K K' ν β ξ)
      (continuousOn_iff_continuous_domRestrict.mp h.1)
      (Classical.choose h.2)
      (fun ξ => by rw [Real.norm_eq_abs]; exact Classical.choose_spec h.2 ξ.1 ξ.2)
  else 0

open Classical in
/-- Global bounded-continuous reaction profile `r(β) = L e^{w(β, ·)} f(β, ·) ∈ (Ici (0 : ℝ) →ᵇ ℝ)`. -/
noncomputable def refRBcf (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : Ici (0 : ℝ) →ᵇ ℝ :=
  if h : ContinuousOn (refR K K' ν β) (Ici 0) ∧ ∃ C, ∀ ξ ≥ (0 : ℝ), |refR K K' ν β ξ| ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ : Ici (0 : ℝ) => refR K K' ν β ξ)
      (continuousOn_iff_continuous_domRestrict.mp h.1)
      (Classical.choose h.2)
      (fun ξ => by rw [Real.norm_eq_abs]; exact Classical.choose_spec h.2 ξ.1 ξ.2)
  else 0

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Theorem `assemblev3:theorem`, Step 8 (`L^∞([0, ∞))` `C¹` regularity)**:
For every `ν ∈ [1/2, 1]`, the maps `β ↦ refEBcf K K' ν β` (`ξ ↦ e^{w(β, ξ)}`) and
`β ↦ refRBcf K K' ν β` (`ξ ↦ L e^{w(β, ξ)} f(β, ξ)`) are **`ContDiffOn ℝ 1` on `Ici β₁`**
into `Ici (0 : ℝ) →ᵇ ℝ`, with pointwise values `refEBcf K K' ν β ξ = exp (refW K K' ν β ξ)` and
`refRBcf K K' ν β ξ = 1 / ν * exp (refW K K' ν β ξ) * refF K K' ν β ξ`. -/
theorem assemblev3_step8_Linfty_C1 (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContDiffOn ℝ 1 (refEBcf K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refRBcf K K' ν) (Ici β₁) ∧
      (∀ β ≥ β₁, ∀ ξ : Ici (0 : ℝ),
        refEBcf K K' ν β ξ = refE K K' ν β ξ ∧
        refRBcf K K' ν β ξ = refR K K' ν β ξ) := by
  obtain ⟨βP, hP⟩ := refProfile_Icc_contDiffAt hF
  obtain ⟨βPF, hPF⟩ := param_functions hF
  obtain ⟨βA, hA⟩ := assembled_profile_mZero hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βB, hB⟩ := local_C1_branch_at hF
  set β_lo : ℝ := max (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4)
  refine ⟨β_lo + 1, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβP : ∀ β > β_lo, βP ≤ β := fun β h => by
    linarith [le_max_left (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_left (max βP βPF) (max βA βZ), le_max_left βP βPF]
  have hβPF : ∀ β > β_lo, βPF ≤ β := fun β h => by
    linarith [le_max_left (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_left (max βP βPF) (max βA βZ), le_max_right βP βPF]
  have hβA : ∀ β > β_lo, βA ≤ β := fun β h => by
    linarith [le_max_left (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_right (max βP βPF) (max βA βZ), le_max_left βA βZ]
  have hβZ : ∀ β > β_lo, βZ ≤ β := fun β h => by
    linarith [le_max_left (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_right (max βP βPF) (max βA βZ), le_max_right βA βZ]
  have hβI : ∀ β > β_lo, βI ≤ β := fun β h => by
    linarith [le_max_right (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_left (max βI βB) 4, le_max_left βI βB]
  have hβB : ∀ β > β_lo, βB ≤ β := fun β h => by
    linarith [le_max_right (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_left (max βI βB) 4, le_max_right βI βB]
  have hβpos : ∀ β > β_lo, 0 < β := fun β h => by
    linarith [le_max_right (max (max βP βPF) (max βA βZ)) (max (max βI βB) 4),
      le_max_right (max βI βB) 4]
  -- (1) Hot tail bounds for `refE`, `refR`, and their pointwise `β`-derivatives for ALL `β > β_lo`, `ξ ≥ 2`
  have htail_pt : ∀ β > β_lo,
      10 ≤ refPb K K' ν β ∧
      (∀ ξ ≥ (2 : ℝ),
        refE K K' ν β ξ ≤ 6 * refPb K K' ν β ^ 2 / ξ ^ 2 ∧
        refR K K' ν β ξ ≤ (12 * refPb K K' ν β ^ 2 / ν) / (ξ * √ξ) ∧
        |deriv (fun t => refE K K' ν t ξ) β| ≤ (1200 * refPb K K' ν β ^ 2 / β) / ξ ^ 2 ∧
        |deriv (fun t => refR K K' ν t ξ) β| ≤ (370000 * refPb K K' ν β ^ 3 / (β * ν)) / √ξ) := by
    intro β hβ
    obtain ⟨hy, hG⟩ := hZ β (hβZ β hβ) ν hν
    have I := hI β (hβI β hβ) ν hν
    obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
    have hμ := I.hμ _ ha _ hz
    have hreg : HotReg 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
        (mZero K K' β ν).1 (mZero K K' β ν).2.1 := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
    have hH := hotSol_spec hreg
    have hRle : hotR innerC0 β (refA K K' ν β) ≤ 11 / 10 := hreg.facts.2.2.2.2.2.1
    have hℓR : aEll β (mZero K K' β ν) < aR β (mZero K K' β ν) := by
      have ha0 := I.S.a_pos ha; have hP0 := Pstar_pos ha0
      have hZ0 := I.S.Z_pos
      unfold aEll ellZ aR hotR
      have : 0 < (cutZ β + innerC0) / Pstar (mZero K K' β ν).2.2.2.1 +
          (cutZ β - innerC0) / Pstar (mZero K K' β ν).2.2.2.1 := by
        have := innerC0_bounds
        exact add_pos (div_pos (by linarith [I.S.Z_ge]) hP0) (div_pos (by linarith [I.S.Z_ge]) hP0)
      linarith
    have hPb10 : 10 ≤ refPb K K' ν β := by
      have := hreg.facts.2.2.2.1; have := hreg.facts.2.2.1
      show 10 ≤ Pstar (refA K K' ν β); nlinarith
    have hPb0 : 0 < refPb K K' ν β := by linarith
    have hA_le2 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 2 := by
      have h1' := hotA_le I.S.Z_one h1 h2
      have h2' : exp (-(9 / 10 * (cutZ β - 1) / √2)) ≤ 1 :=
        exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by linarith [I.S.Z_one]) (Real.sqrt_nonneg 2)))
      linarith
    have hμa_le : refMu K K' ν β / refA K K' ν β ≤ 1 / 2 := by
      have ha0 : 0 < refA K K' ν β := by linarith [hreg.facts.2.2.1]
      rw [div_le_iff₀ ha0]; linarith [hreg.facts.2.2.2.2.2.2.2.2.2.1, hreg.facts.2.2.1]
    refine ⟨hPb10, fun ξ hξ => ?_⟩
    have hξ0 : 0 < ξ := by linarith
    have hξgtR : aR β (mZero K K' β ν) < ξ := by
      show hotR innerC0 β (refA K K' ν β) < ξ; linarith
    have hE_eq : refE K K' ν β ξ =
        exp ((hotSol 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
          (mZero K K' β ν).1 (mZero K K' β ν).2.1).2.2.1 ξ) := by
      unfold refE refW asmW
      rw [glue3_right hℓR.le hξgtR]; rfl
    have hF_eq : refF K K' ν β ξ =
        (hotSol 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
          (mZero K K' β ν).1 (mZero K K' β ν).2.1).1 ξ := by
      unfold refF asmF
      rw [glue3_right hℓR.le hξgtR]; rfl
    have hE_bd : refE K K' ν β ξ ≤ 6 * refPb K K' ν β ^ 2 / ξ ^ 2 := by
      rw [hE_eq]; exact (hH.2.2.2.2.2.2.1 ξ hξgtR.le).2
    have hF_pos : 0 < refF K K' ν β ξ := by
      rw [hF_eq]; exact hH.2.2.2.2.2.2.2.1 ξ hξgtR.le
    have hF_bd : refF K K' ν β ξ ≤ 2 * √ξ := by
      rw [hF_eq]
      have hf1 := hH.2.2.2.2.2.2.2.2.2.1 ξ hξ
      have hexp1 : exp (-(refPb K K' ν β / 25)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hrp : (ξ / 2) ^ (refMu K K' ν β / refA K K' ν β) ≤ √ξ := by
        calc (ξ / 2) ^ (refMu K K' ν β / refA K K' ν β)
            ≤ (ξ / 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hμa_le
          _ ≤ ξ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = √ξ := (Real.sqrt_eq_rpow ξ).symm
      have hA0 : 0 ≤ hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 := (innerTheta_pos _).le
      calc (hotSol 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
              (mZero K K' β ν).1 (mZero K K' β ν).2.1).1 ξ
          ≤ hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 *
              exp (-(refPb K K' ν β / 25)) * (ξ / 2) ^ (refMu K K' ν β / refA K K' ν β) := hf1
        _ ≤ 2 * 1 * √ξ :=
            mul_le_mul (mul_le_mul hA_le2 hexp1 (exp_pos _).le (by norm_num)) hrp
              (Real.rpow_nonneg (by positivity) _) (by norm_num)
        _ = 2 * √ξ := by ring
    have hR_bd : refR K K' ν β ξ ≤ (12 * refPb K K' ν β ^ 2 / ν) / (ξ * √ξ) := by
      unfold refR
      have hsq : √ξ * √ξ = ξ := Real.mul_self_sqrt hξ0.le
      have h1 : 1 / ν * refE K K' ν β ξ * refF K K' ν β ξ ≤
          1 / ν * (6 * refPb K K' ν β ^ 2 / ξ ^ 2) * (2 * √ξ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hE_bd (by positivity)) hF_bd hF_pos.le
          (by positivity)
      have h2 : 1 / ν * (6 * refPb K K' ν β ^ 2 / ξ ^ 2) * (2 * √ξ) =
          (12 * refPb K K' ν β ^ 2 / ν) / (ξ * √ξ) := by
        have hsq0 : √ξ ≠ 0 := (Real.sqrt_pos.mpr hξ0).ne'
        field_simp [hν0.ne', hξ0.ne', hsq0]
        rw [Real.sq_sqrt hξ0.le]; ring
      show 1 / ν * refE K K' ν β ξ * refF K K' ν β ξ ≤ _
      linarith
    -- Derivative bounds from `param_functions`
    obtain ⟨wd, fd, rd, dW, -, dR, bW, -, bR⟩ := hPF β (hβPF β hβ) ν hν ξ (by linarith)
    change |β * wd| ≤ 200 * (1 + max 0 (-(innerC0 + refPb K K' ν β * (ξ - 1)))) at bW
    change |β * rd| ≤ 10200 * (1 + |innerC0 + refPb K K' ν β * (ξ - 1)|) * refR K K' ν β ξ at bR
    have hβ0 := hβpos β hβ
    have hζ_pos : 0 < innerC0 + refPb K K' ν β * (ξ - 1) := by
      have := innerC0_bounds.1; nlinarith
    have hmax0 : max 0 (-(innerC0 + refPb K K' ν β * (ξ - 1))) = 0 :=
      max_eq_left (by linarith)
    have hdE : HasDerivAt (fun t => refE K K' ν t ξ) (refE K K' ν β ξ * wd) β := dW.exp
    have hE'_bd : |deriv (fun t => refE K K' ν t ξ) β| ≤ (1200 * refPb K K' ν β ^ 2 / β) / ξ ^ 2 := by
      rw [hdE.deriv, abs_mul, show |refE K K' ν β ξ| = refE K K' ν β ξ from abs_of_pos (exp_pos _)]
      have hwd : |wd| ≤ 200 / β := by
        rw [hmax0, add_zero, mul_one, abs_mul, abs_of_pos hβ0] at bW
        rw [le_div_iff₀ hβ0]; linarith
      calc refE K K' ν β ξ * |wd|
          ≤ (6 * refPb K K' ν β ^ 2 / ξ ^ 2) * (200 / β) :=
            mul_le_mul hE_bd hwd (abs_nonneg _) (by positivity)
        _ = (1200 * refPb K K' ν β ^ 2 / β) / ξ ^ 2 := by ring
    have hR'_bd : |deriv (fun t => refR K K' ν t ξ) β| ≤
        (370000 * refPb K K' ν β ^ 3 / (β * ν)) / √ξ := by
      have hdR : HasDerivAt (fun t => refR K K' ν t ξ) rd β := dR
      rw [hdR.deriv]
      rw [abs_mul, abs_of_pos hβ0] at bR
      have hrd : |rd| ≤ (10200 / β) * (1 + |innerC0 + refPb K K' ν β * (ξ - 1)|) * refR K K' ν β ξ := by
        rw [show (10200 / β) * (1 + |innerC0 + refPb K K' ν β * (ξ - 1)|) * refR K K' ν β ξ =
          (10200 * (1 + |innerC0 + refPb K K' ν β * (ξ - 1)|) * refR K K' ν β ξ) / β by ring,
          le_div_iff₀ hβ0]
        linarith
      have hζ_up : 1 + |innerC0 + refPb K K' ν β * (ξ - 1)| ≤ 3 * refPb K K' ν β * ξ := by
        rw [abs_of_pos hζ_pos]; nlinarith [innerC0_bounds.2]
      have h1 : (10200 / β) * (1 + |innerC0 + refPb K K' ν β * (ξ - 1)|) * refR K K' ν β ξ ≤
          (10200 / β) * (3 * refPb K K' ν β * ξ) * ((12 * refPb K K' ν β ^ 2 / ν) / (ξ * √ξ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hζ_up (by positivity)) hR_bd
          (by unfold refR; positivity) (by positivity)
      have h2 : (10200 / β) * (3 * refPb K K' ν β * ξ) *
          ((12 * refPb K K' ν β ^ 2 / ν) / (ξ * √ξ)) =
          (367200 * refPb K K' ν β ^ 3 / (β * ν)) / √ξ := by
        field_simp [hβ0.ne', hν0.ne', hξ0.ne', (Real.sqrt_pos.mpr hξ0).ne']; ring
      have h3 : (367200 * refPb K K' ν β ^ 3 / (β * ν)) / √ξ ≤
          (370000 * refPb K K' ν β ^ 3 / (β * ν)) / √ξ :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
          (Real.sqrt_nonneg _)
      linarith
    exact ⟨hE_bd, hR_bd, hE'_bd, hR'_bd⟩
  -- (2) `refEBcf` and `refRBcf` agree pointwise with `refE` and `refR` on `Ioi β_lo`
  have hER_val : ∀ β > β_lo, ∀ ξ : Ici (0 : ℝ),
      refEBcf K K' ν β ξ = refE K K' ν β ξ ∧ refRBcf K K' ν β ξ = refR K K' ν β ξ := by
    intro β hβ
    obtain ⟨hode, -, -, -, hfpos, -, -⟩ := hA β (hβA β hβ) ν hν
    have hcE : ContinuousOn (refE K K' ν β) (Ici 0) := fun ξ hξ =>
      (hode ξ hξ).2.2.1.continuousAt.rexp.continuousWithinAt
    have hcR : ContinuousOn (refR K K' ν β) (Ici 0) := fun ξ hξ =>
      ((continuousAt_const.mul (hode ξ hξ).2.2.1.continuousAt.rexp).mul
        (hode ξ hξ).1.continuousAt).continuousWithinAt
    obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcE.mono (fun x hx => hx.1 : Icc (0 : ℝ) 2 ⊆ Ici 0))
    obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcR.mono (fun x hx => hx.1 : Icc (0 : ℝ) 2 ⊆ Ici 0))
    obtain ⟨hPb10, ht⟩ := htail_pt β hβ
    have hbdE : ∃ C, ∀ ξ ≥ (0 : ℝ), |refE K K' ν β ξ| ≤ C := by
      refine ⟨max ME (6 * refPb K K' ν β ^ 2), fun ξ hξ => ?_⟩
      by_cases h2 : ξ ≤ 2
      · have h := hME ξ ⟨hξ, h2⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      · push Not at h2
        rw [show |refE K K' ν β ξ| = refE K K' ν β ξ from abs_of_pos (exp_pos _)]
        have h1 := (ht ξ h2.le).1
        have hsq : (1 : ℝ) ≤ ξ ^ 2 := by nlinarith
        exact (h1.trans (div_le_self (by positivity) hsq)).trans (le_max_right _ _)
    have hbdR : ∃ C, ∀ ξ ≥ (0 : ℝ), |refR K K' ν β ξ| ≤ C := by
      refine ⟨max MR (12 * refPb K K' ν β ^ 2 / ν), fun ξ hξ => ?_⟩
      by_cases h2 : ξ ≤ 2
      · have h := hMR ξ ⟨hξ, h2⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      · push Not at h2
        have hR0 : 0 ≤ refR K K' ν β ξ := by
          unfold refR
          have := hfpos ξ hξ; positivity
        rw [abs_of_nonneg hR0]
        have h1 := (ht ξ h2.le).2.1
        have hsq : (1 : ℝ) ≤ ξ * √ξ := by
          have : 1 ≤ √ξ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
          nlinarith
        exact (h1.trans (div_le_self (by positivity) hsq)).trans (le_max_right _ _)
    intro ξ
    have hEcond : ContinuousOn (refE K K' ν β) (Ici 0) ∧ ∃ C, ∀ x ≥ (0 : ℝ), |refE K K' ν β x| ≤ C :=
      ⟨hcE, hbdE⟩
    have hRcond : ContinuousOn (refR K K' ν β) (Ici 0) ∧ ∃ C, ∀ x ≥ (0 : ℝ), |refR K K' ν β x| ≤ C :=
      ⟨hcR, hbdR⟩
    exact ⟨by unfold refEBcf; rw [dite_eq_left_of_eq_true (eq_true hEcond)]; rfl,
      by unfold refRBcf; rw [dite_eq_left_of_eq_true (eq_true hRcond)]; rfl⟩
  -- (3) Compact `C¹` of `E` and `r` on `[0, X]` into `Icc (0 : ℝ) X →ᵇ ℝ`
  have hER_Icc : ∀ β₀ > β_lo, ∀ X ≥ (0 : ℝ),
      ContDiffAt ℝ 1 (fun β => bcfRestrictIciToIcc X (refEBcf K K' ν β)) β₀ ∧
      ContDiffAt ℝ 1 (fun β => bcfRestrictIciToIcc X (refRBcf K K' ν β)) β₀ := by
    intro β₀ hβ₀ X hX
    obtain ⟨cF, -, cW, -, -⟩ := hP β₀ (hβP β₀ hβ₀) ν hν X hX
    let E_loc : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ) := fun β =>
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x => exp (refWBcfIcc K K' ν X β x), Real.continuous_exp.comp (refWBcfIcc K K' ν X β).continuous⟩
    have hE_loc_cd : ContDiffAt ℝ 1 E_loc β₀ := by
      set M := ‖refWBcfIcc K K' ν X β₀‖ + 1
      refine contDiffAt_bcf_comp (L₀ := -M) (U₀ := M) cW
        (Real.contDiff_exp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        (fun x => by
          have hb : |refWBcfIcc K K' ν X β₀ x| ≤ ‖refWBcfIcc K K' ν X β₀‖ := by
            simpa [Real.norm_eq_abs] using (refWBcfIcc K K' ν X β₀).norm_coe_le_norm x
          exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩)
        (Eventually.of_forall fun _ _ => rfl)
    let R_loc : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ) := fun β => (1 / ν) • (E_loc β * refFBcfIcc K K' ν X β)
    have hR_loc_cd : ContDiffAt ℝ 1 R_loc β₀ := (hE_loc_cd.mul cF).const_smul (1 / ν)
    have hev : ∀ᶠ β in 𝓝 β₀,
        bcfRestrictIciToIcc X (refEBcf K K' ν β) = E_loc β ∧
        bcfRestrictIciToIcc X (refRBcf K K' ν β) = R_loc β := by
      filter_upwards [Ioi_mem_nhds hβ₀] with β hβ
      obtain ⟨hode, -, -, -, -, -, -⟩ := hA β (hβA β hβ) ν hν
      have hcF : ContinuousOn (refF K K' ν β) (Icc 0 X) := fun x hx =>
        (hode x hx.1).1.continuousAt.continuousWithinAt
      have hcW : ContinuousOn (refW K K' ν β) (Icc 0 X) := fun x hx =>
        (hode x hx.1).2.2.1.continuousAt.continuousWithinAt
      refine ⟨?_, ?_⟩
      · ext x
        rw [bcfRestrictIciToIcc_apply, (hER_val β hβ ⟨x.1, x.2.1⟩).1]
        simp only [E_loc, refWBcfIcc, hcW, ↓reduceDIte]; rfl
      · ext x
        rw [bcfRestrictIciToIcc_apply, (hER_val β hβ ⟨x.1, x.2.1⟩).2]
        change 1 / ν * exp (refW K K' ν β x.1) * refF K K' ν β x.1 =
          1 / ν * (exp (refWBcfIcc K K' ν X β x) * refFBcfIcc K K' ν X β x)
        simp only [refWBcfIcc, refFBcfIcc, hcW, hcF, ↓reduceDIte]
        show 1 / ν * exp (refW K K' ν β x.1) * refF K K' ν β x.1 =
          1 / ν * (exp (refW K K' ν β x.1) * refF K K' ν β x.1)
        ring
    exact ⟨hE_loc_cd.congr_of_eventuallyEq (hev.mono fun _ h => h.1),
      hR_loc_cd.congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩
  -- (4) Build `DE, DR : ℝ → (Ici (0 : ℝ) →ᵇ ℝ)` and verify (i), (ii), (iii) on `U = Ioi β_lo`!
  let DE_fn : ℝ → ℝ → ℝ := fun β ξ => deriv (fun t => refE K K' ν t ξ) β
  let DR_fn : ℝ → ℝ → ℝ := fun β ξ => deriv (fun t => refR K K' ν t ξ) β
  have hDE_props : ∀ β > β_lo,
      ContinuousOn (DE_fn β) (Ici 0) ∧ (∃ C, ∀ ξ ≥ (0 : ℝ), |DE_fn β ξ| ≤ C) ∧
      ∀ X ≥ (0 : ℝ), ∀ x : Icc (0 : ℝ) X,
        DE_fn β x.1 = deriv (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t)) β x := by
    intro β hβ
    have hcomp_eq : ∀ X ≥ (0 : ℝ), ∀ x : Icc (0 : ℝ) X,
        DE_fn β x.1 = deriv (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t)) β x := by
      intro X hX x
      have hcd := (hER_Icc β hβ X hX).1
      have hd := (hcd.differentiableAt (by simp)).hasDerivAt
      let ev : (Icc (0 : ℝ) X →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
      have hpt_d : HasDerivAt (fun t => ev (bcfRestrictIciToIcc X (refEBcf K K' ν t)))
          (ev (deriv (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t)) β)) β :=
        ev.hasFDerivAt.comp_hasDerivAt β hd
      have hev_pt : (fun t => refE K K' ν t x.1) =ᶠ[𝓝 β]
          fun t => ev (bcfRestrictIciToIcc X (refEBcf K K' ν t)) := by
        filter_upwards [Ioi_mem_nhds hβ] with t ht
        exact (hER_val t ht ⟨x.1, x.2.1⟩).1.symm
      exact (hpt_d.congr_of_eventuallyEq hev_pt).deriv
    have hcont : ContinuousOn (DE_fn β) (Ici 0) := by
      intro ξ hξ
      have hξ0 : (0 : ℝ) ≤ ξ := hξ
      have hX : 0 ≤ ξ + 1 := by linarith
      have hc := (deriv (fun t => bcfRestrictIciToIcc (ξ + 1) (refEBcf K K' ν t)) β).continuous
      have hev_ξ : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] ξ,
          DE_fn β x = deriv (fun t => bcfRestrictIciToIcc (ξ + 1) (refEBcf K K' ν t)) β
            (Set.projIcc 0 (ξ + 1) hX x) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : ξ < ξ + 1)),
          self_mem_nhdsWithin] with x hx1 hx0
        have hxI : x ∈ Icc 0 (ξ + 1) := ⟨hx0, hx1.le⟩
        rw [Set.projIcc_of_mem hX hxI]
        exact hcomp_eq (ξ + 1) hX ⟨x, hxI⟩
      exact ((hc.comp continuous_projIcc).continuousAt.continuousWithinAt).congr_of_eventuallyEq
        hev_ξ (by
          dsimp only [Function.comp_apply]
          rw [Set.projIcc_of_mem hX ⟨hξ0, by linarith⟩]
          exact hcomp_eq (ξ + 1) hX ⟨ξ, hξ0, by linarith⟩)
    obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.mono (fun x hx => hx.1 : Icc (0 : ℝ) 2 ⊆ Ici 0))
    obtain ⟨_, ht⟩ := htail_pt β hβ
    refine ⟨hcont, ⟨max ME (1200 * refPb K K' ν β ^ 2 / β), fun ξ hξ => ?_⟩, hcomp_eq⟩
    by_cases h2 : ξ ≤ 2
    · have h := hME ξ ⟨hξ, h2⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · push Not at h2
      have h1 := (ht ξ h2.le).2.2.1
      have hβ0 := hβpos β hβ
      exact (h1.trans (div_le_self (by positivity) (by nlinarith : (1 : ℝ) ≤ ξ ^ 2))).trans
        (le_max_right _ _)
  have hDR_props : ∀ β > β_lo,
      ContinuousOn (DR_fn β) (Ici 0) ∧ (∃ C, ∀ ξ ≥ (0 : ℝ), |DR_fn β ξ| ≤ C) ∧
      ∀ X ≥ (0 : ℝ), ∀ x : Icc (0 : ℝ) X,
        DR_fn β x.1 = deriv (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t)) β x := by
    intro β hβ
    have hcomp_eq : ∀ X ≥ (0 : ℝ), ∀ x : Icc (0 : ℝ) X,
        DR_fn β x.1 = deriv (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t)) β x := by
      intro X hX x
      have hcd := (hER_Icc β hβ X hX).2
      have hd := (hcd.differentiableAt (by simp)).hasDerivAt
      let ev : (Icc (0 : ℝ) X →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
      have hpt_d : HasDerivAt (fun t => ev (bcfRestrictIciToIcc X (refRBcf K K' ν t)))
          (ev (deriv (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t)) β)) β :=
        ev.hasFDerivAt.comp_hasDerivAt β hd
      have hev_pt : (fun t => refR K K' ν t x.1) =ᶠ[𝓝 β]
          fun t => ev (bcfRestrictIciToIcc X (refRBcf K K' ν t)) := by
        filter_upwards [Ioi_mem_nhds hβ] with t ht
        exact (hER_val t ht ⟨x.1, x.2.1⟩).2.symm
      exact (hpt_d.congr_of_eventuallyEq hev_pt).deriv
    have hcont : ContinuousOn (DR_fn β) (Ici 0) := by
      intro ξ hξ
      have hξ0 : (0 : ℝ) ≤ ξ := hξ
      have hX : 0 ≤ ξ + 1 := by linarith
      have hc := (deriv (fun t => bcfRestrictIciToIcc (ξ + 1) (refRBcf K K' ν t)) β).continuous
      have hev_ξ : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] ξ,
          DR_fn β x = deriv (fun t => bcfRestrictIciToIcc (ξ + 1) (refRBcf K K' ν t)) β
            (Set.projIcc 0 (ξ + 1) hX x) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : ξ < ξ + 1)),
          self_mem_nhdsWithin] with x hx1 hx0
        have hxI : x ∈ Icc 0 (ξ + 1) := ⟨hx0, hx1.le⟩
        rw [Set.projIcc_of_mem hX hxI]
        exact hcomp_eq (ξ + 1) hX ⟨x, hxI⟩
      exact ((hc.comp continuous_projIcc).continuousAt.continuousWithinAt).congr_of_eventuallyEq
        hev_ξ (by
          dsimp only [Function.comp_apply]
          rw [Set.projIcc_of_mem hX ⟨hξ0, by linarith⟩]
          exact hcomp_eq (ξ + 1) hX ⟨ξ, hξ0, by linarith⟩)
    obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.mono (fun x hx => hx.1 : Icc (0 : ℝ) 2 ⊆ Ici 0))
    obtain ⟨_, ht⟩ := htail_pt β hβ
    refine ⟨hcont, ⟨max MR (370000 * refPb K K' ν β ^ 3 / (β * ν)), fun ξ hξ => ?_⟩, hcomp_eq⟩
    by_cases h2 : ξ ≤ 2
    · have h := hMR ξ ⟨hξ, h2⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · push Not at h2
      have h1 := (ht ξ h2.le).2.2.2
      have hβ0 := hβpos β hβ
      have hsq1 : (1 : ℝ) ≤ √ξ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact (h1.trans (div_le_self (by positivity) hsq1)).trans (le_max_right _ _)
  let DE : ℝ → (Ici (0 : ℝ) →ᵇ ℝ) := fun β =>
    if h : ContinuousOn (DE_fn β) (Ici 0) ∧ ∃ C, ∀ ξ ≥ (0 : ℝ), |DE_fn β ξ| ≤ C then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun ξ : Ici (0 : ℝ) => DE_fn β ξ)
        (continuousOn_iff_continuous_domRestrict.mp h.1) (Classical.choose h.2)
        (fun ξ => by rw [Real.norm_eq_abs]; exact Classical.choose_spec h.2 ξ.1 ξ.2)
    else 0
  let DR : ℝ → (Ici (0 : ℝ) →ᵇ ℝ) := fun β =>
    if h : ContinuousOn (DR_fn β) (Ici 0) ∧ ∃ C, ∀ ξ ≥ (0 : ℝ), |DR_fn β ξ| ≤ C then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun ξ : Ici (0 : ℝ) => DR_fn β ξ)
        (continuousOn_iff_continuous_domRestrict.mp h.1) (Classical.choose h.2)
        (fun ξ => by rw [Real.norm_eq_abs]; exact Classical.choose_spec h.2 ξ.1 ξ.2)
    else 0
  have hDE_val : ∀ β > β_lo, ∀ ξ : Ici (0 : ℝ), DE β ξ = DE_fn β ξ := fun β hβ ξ => by
    have hc : ContinuousOn (DE_fn β) (Ici 0) ∧ ∃ C, ∀ x ≥ (0 : ℝ), |DE_fn β x| ≤ C :=
      ⟨(hDE_props β hβ).1, (hDE_props β hβ).2.1⟩
    simp only [DE]; rw [dite_eq_left_of_eq_true (eq_true hc)]; rfl
  have hDR_val : ∀ β > β_lo, ∀ ξ : Ici (0 : ℝ), DR β ξ = DR_fn β ξ := fun β hβ ξ => by
    have hc : ContinuousOn (DR_fn β) (Ici 0) ∧ ∃ C, ∀ x ≥ (0 : ℝ), |DR_fn β x| ≤ C :=
      ⟨(hDR_props β hβ).1, (hDR_props β hβ).2.1⟩
    simp only [DR]; rw [dite_eq_left_of_eq_true (eq_true hc)]; rfl
  -- (5) Apply `contDiffOn_bcf_Ici_of_compact_and_tail` to BOTH `refEBcf` and `refRBcf` on `Ioi β_lo`!
  have hPb_cont : ∀ β₀ > β_lo, ContinuousAt (refPb K K' ν) β₀ := fun β₀ hβ₀ =>
    (hB β₀ (hβB β₀ hβ₀) ν hν).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1.continuousAt
  have hE_c1 : ContDiffOn ℝ 1 (refEBcf K K' ν) (Ioi β_lo) := by
    refine (contDiffOn_bcf_Ici_of_compact_and_tail isOpen_Ioi (F := refEBcf K K' ν) (DF := DE)
      ?_ ?_ ?_).1
    · intro β hβ ξ
      obtain ⟨wd, -, -, dW, -, -, -, -, -⟩ := hPF β (hβPF β hβ) ν hν ξ.1 ξ.2
      have hd' : HasDerivAt (fun t => refE K K' ν t ξ.1) (refE K K' ν β ξ.1 * wd) β := dW.exp
      have hd : HasDerivAt (fun t => refE K K' ν t ξ.1) (DE_fn β ξ.1) β := by
        rwa [show DE_fn β ξ.1 = refE K K' ν β ξ.1 * wd from hd'.deriv]
      rw [hDE_val β hβ ξ]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (show β_lo < β from hβ)) fun t ht =>
          (hER_val t ht ξ).1)
    · intro β₀ hβ₀ X hX
      have hcd := (hER_Icc β₀ hβ₀ X hX).1
      have hc_deriv : ContinuousAt (deriv (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t))) β₀ := by
        obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (m := 1) le_rfl (by simp)
        obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hU
        have hcdB : ContDiffOn ℝ 1 (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t)) (ball β₀ r) :=
          hcdU.mono hrsub
        rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
          contDiffOn_succ_iff_derivWithin isOpen_ball.uniqueDiffOn] at hcdB
        have hcont0 : ContinuousOn (derivWithin (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t))
            (ball β₀ r)) (ball β₀ r) := by
          simpa [contDiffOn_zero] using hcdB.2.2
        have hcongr : deriv (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t)) =ᶠ[𝓝 β₀]
            derivWithin (fun t => bcfRestrictIciToIcc X (refEBcf K K' ν t)) (ball β₀ r) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with t ht
          exact (derivWithin_of_isOpen isOpen_ball ht).symm
        exact (hcont0.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).congr hcongr.symm
      refine hc_deriv.congr ?_
      filter_upwards [Ioi_mem_nhds hβ₀] with β hβ
      ext x
      rw [bcfRestrictIciToIcc_apply, hDE_val β hβ ⟨x.1, x.2.1⟩, (hDE_props β hβ).2.2 X hX x]
    · intro β₀ hβ₀ ε hε
      have hβ₀pos := hβpos β₀ hβ₀
      set C0 := 1200 * (2 * refPb K K' ν β₀) ^ 2 / (β₀ / 2)
      have hC0 : 0 ≤ C0 := by positivity
      refine ⟨max 2 (√(C0 / ε) + 1), by positivity, ?_⟩
      have hPb_pos : 0 < refPb K K' ν β₀ := by linarith [(htail_pt β₀ hβ₀).1]
      have hev_Pb : ∀ᶠ β in 𝓝 β₀, refPb K K' ν β < 2 * refPb K K' ν β₀ :=
        (hPb_cont β₀ hβ₀).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [Ioi_mem_nhds hβ₀, Ioi_mem_nhds (by linarith : β₀ / 2 < β₀), hev_Pb]
        with β hβ hβlo hPb_hi ξ hξX
      have hξ2 : 2 ≤ (ξ : ℝ) := (le_max_left _ _).trans hξX
      have hξ_big : √(C0 / ε) + 1 ≤ (ξ : ℝ) := (le_max_right _ _).trans hξX
      rw [hDE_val β hβ ξ]
      have h1 := (htail_pt β hβ).2 ξ.1 hξ2 |>.2.2.1
      have hPb_posβ : 0 ≤ refPb K K' ν β := by linarith [(htail_pt β hβ).1]
      have hC_le : 1200 * refPb K K' ν β ^ 2 / β ≤ C0 := by
        have hnum : 1200 * refPb K K' ν β ^ 2 ≤ 1200 * (2 * refPb K K' ν β₀) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPb_posβ hPb_hi.le 2) (by norm_num)
        exact div_le_div₀ (by positivity) hnum (by linarith [hβ₀pos] : 0 < β₀ / 2) (le_of_lt hβlo)
      have hsq : C0 / ε ≤ (ξ : ℝ) ^ 2 := by
        calc C0 / ε = √(C0 / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (ξ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      have h2 : C0 / (ξ : ℝ) ^ 2 ≤ ε := by
        rw [div_le_iff₀ (by positivity : 0 < (ξ : ℝ) ^ 2)]
        have := (div_le_iff₀ hε).mp hsq
        linarith
      exact h1.trans ((div_le_div_of_nonneg_right hC_le (sq_nonneg _)).trans h2)
  have hR_c1 : ContDiffOn ℝ 1 (refRBcf K K' ν) (Ioi β_lo) := by
    refine (contDiffOn_bcf_Ici_of_compact_and_tail isOpen_Ioi (F := refRBcf K K' ν) (DF := DR)
      ?_ ?_ ?_).1
    · intro β hβ ξ
      obtain ⟨-, -, rd, -, -, dR, -, -, -⟩ := hPF β (hβPF β hβ) ν hν ξ.1 ξ.2
      have hd' : HasDerivAt (fun t => refR K K' ν t ξ.1) rd β := dR
      have hd : HasDerivAt (fun t => refR K K' ν t ξ.1) (DR_fn β ξ.1) β := by
        rwa [show DR_fn β ξ.1 = rd from hd'.deriv]
      rw [hDR_val β hβ ξ]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (show β_lo < β from hβ)) fun t ht =>
          (hER_val t ht ξ).2)
    · intro β₀ hβ₀ X hX
      have hcd := (hER_Icc β₀ hβ₀ X hX).2
      have hc_deriv : ContinuousAt (deriv (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t))) β₀ := by
        obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (m := 1) le_rfl (by simp)
        obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hU
        have hcdB : ContDiffOn ℝ 1 (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t)) (ball β₀ r) :=
          hcdU.mono hrsub
        rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
          contDiffOn_succ_iff_derivWithin isOpen_ball.uniqueDiffOn] at hcdB
        have hcont0 : ContinuousOn (derivWithin (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t))
            (ball β₀ r)) (ball β₀ r) := by
          simpa [contDiffOn_zero] using hcdB.2.2
        have hcongr : deriv (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t)) =ᶠ[𝓝 β₀]
            derivWithin (fun t => bcfRestrictIciToIcc X (refRBcf K K' ν t)) (ball β₀ r) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with t ht
          exact (derivWithin_of_isOpen isOpen_ball ht).symm
        exact (hcont0.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).congr hcongr.symm
      refine hc_deriv.congr ?_
      filter_upwards [Ioi_mem_nhds hβ₀] with β hβ
      ext x
      rw [bcfRestrictIciToIcc_apply, hDR_val β hβ ⟨x.1, x.2.1⟩, (hDR_props β hβ).2.2 X hX x]
    · intro β₀ hβ₀ ε hε
      have hβ₀pos := hβpos β₀ hβ₀
      have hPb_pos : 0 < refPb K K' ν β₀ := by linarith [(htail_pt β₀ hβ₀).1]
      set C0 := 370000 * (2 * refPb K K' ν β₀) ^ 3 / (β₀ / 2 * ν)
      have hC0 : 0 ≤ C0 := by positivity
      refine ⟨max 2 ((C0 / ε) ^ 2 + 1), by positivity, ?_⟩
      have hev_Pb : ∀ᶠ β in 𝓝 β₀, refPb K K' ν β < 2 * refPb K K' ν β₀ :=
        (hPb_cont β₀ hβ₀).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [Ioi_mem_nhds hβ₀, Ioi_mem_nhds (by linarith : β₀ / 2 < β₀), hev_Pb]
        with β hβ hβlo hPb_hi ξ hξX
      have hξ2 : 2 ≤ (ξ : ℝ) := (le_max_left _ _).trans hξX
      have hξ_big : (C0 / ε) ^ 2 + 1 ≤ (ξ : ℝ) := (le_max_right _ _).trans hξX
      rw [hDR_val β hβ ξ]
      have h1 := (htail_pt β hβ).2 ξ.1 hξ2 |>.2.2.2
      have hPb_posβ : 0 ≤ refPb K K' ν β := by linarith [(htail_pt β hβ).1]
      have hC_le : 370000 * refPb K K' ν β ^ 3 / (β * ν) ≤ C0 := by
        have hnum : 370000 * refPb K K' ν β ^ 3 ≤ 370000 * (2 * refPb K K' ν β₀) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPb_posβ hPb_hi.le 3) (by norm_num)
        exact div_le_div₀ (by positivity) hnum (by positivity : 0 < β₀ / 2 * ν)
          (mul_le_mul_of_nonneg_right (le_of_lt hβlo) hν0.le)
      have hsq : C0 / ε ≤ √(ξ : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ C0 / ε)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : C0 / √(ξ : ℝ) ≤ ε := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
        have := (div_le_iff₀ hε).mp hsq
        linarith
      exact h1.trans ((div_le_div_of_nonneg_right hC_le (Real.sqrt_nonneg _)).trans h2)
  have hsub : Ici (β_lo + 1) ⊆ Ioi β_lo := fun β hβ => by
    change β_lo < β; change β_lo + 1 ≤ β at hβ; linarith
  exact ⟨hE_c1.mono hsub, hR_c1.mono hsub, fun β hβ => hER_val β (hsub hβ)⟩

/-! ### Section 4: Complete Headline Theorem `assemblev3:theorem` (`paper.txt:2828–2887`) -/

set_option maxHeartbeats 4000000 in
/-- **Complete Theorem `assemblev3:theorem`** (`paper.txt` lines 2828–2887):
Unites ALL 8 STEPS of Theorem `assemblev3:theorem` for the global cut-independent assembled
reference family `(refF, refF', refW, refW', refE, refR, refA, refMu, refPb)` on `Ici β₁`,
uniformly for `ν ∈ [1/2, 1]`:
- **Step 1**: `PhysODE` on `[0, ∞)`, `f(0) = βν`, `f'(0) = w'(0) = 0`, `f > 0`, vanishing
  localized centroid `∫_0^2 (ξ - 1) r = 0`, `C^∞` in `ξ` (`profile_smooth`), polynomial branch at
  `∞` with exact asymptotics (`htail_asymptotics`), and cut independence (`cutv3_overlap`).
- **Step 2 (`assemblev3:scales`, `assemblev3:mu`)**: `|a - 2 log β| ≤ log(log β) + 7`,
  `|P_b - β a| ≤ 4 β`, global temperature maximizer `ξ_m ≥ 0` with `|max w - w_*| ≤ 10²⁸ ε`,
  `|P/P_b - 1| ≤ 10²⁸ ε`, and `|μ - a√(2a/(πν))e^{-a/(2ν)}| ≤ (5/a)·a√(2a/(πν))e^{-a/(2ν)}`.
- **Step 3 (`assemblev3:parameter-scalars`)**: `ContDiffOn ℝ 1` on `Ici β₁` of `a, μ, P_b` with
  `19/10 ≤ β a' ≤ 21/10`, `|β μ'| ≤ 9 μ`, `|β P_b'| ≤ 21/10 P_b`.
- **Steps 4–6 (`assemblev3:parameter-functions`)**: locally uniform `ContDiffOn ℝ 1` on `Ici β₁`
  of `f, w` into `Icc 0 X →ᵇ ℝ` for every `X ≥ 0`, pointwise `ContDiffOn ℝ 1` at every `ξ ≥ 0`,
  and `|β ẇ(ξ)| ≤ 1000(1 + |η|₋)`, `|β ṙ(ξ)| ≤ 51000(1 + |η|) r(ξ)` (`η = c₀ + P(ξ - 1)`).
- **Step 7 (`assemblev3:H3a`–`assemblev3:H3d`)**: exact hot adjoint hypotheses with
  `η_h = 20, c_h = 1/400, C_f = 23, c_f = 1/50`.
- **Step 8 (`L^∞([0, ∞))` `C¹` regularity)**: `ContDiffOn ℝ 1` on `Ici β₁` of `β ↦ refEBcf β`
  and `β ↦ refRBcf β` into `Ici (0 : ℝ) →ᵇ ℝ`. -/
theorem assemblev3_theorem (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      -- Step 3 (`assemblev3:parameter-scalars`): global `C¹` scalars and velocities
      ContDiffOn ℝ 1 (refA K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refMu K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refPb K K' ν) (Ici β₁) ∧
      -- Step 8: global `C¹` of `β ↦ E = e^w` and `β ↦ r = L e^w f` into `Ici (0 : ℝ) →ᵇ ℝ`
      ContDiffOn ℝ 1 (refEBcf K K' ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (refRBcf K K' ν) (Ici β₁) ∧
      -- Locally uniform `C¹` of `f, w` on every compact `[0, X]` and pointwise at every `ξ ≥ 0`
      (∀ X ≥ (0 : ℝ), ContDiffOn ℝ 1 (refFBcfIcc K K' ν X) (Ici β₁) ∧
        ContDiffOn ℝ 1 (refWBcfIcc K K' ν X) (Ici β₁)) ∧
      (∀ ξ ≥ (0 : ℝ), ContDiffOn ℝ 1 (fun β => refF K K' ν β ξ) (Ici β₁) ∧
        ContDiffOn ℝ 1 (fun β => refW K K' ν β ξ) (Ici β₁)) ∧
      -- Full pointwise & asymptotic properties at every `β ≥ β₁`
      ∀ β ≥ β₁,
        -- Step 1: ODE, boundary data, positivity, vanishing centroid, `C^∞` in `ξ`, `htail_asymptotics`
        (∀ ξ ≥ 0, PhysODE (refA K K' ν β) (refMu K K' ν β) ν
          (refF K K' ν β) (refF' K K' ν β) (refW K K' ν β) (refW' K K' ν β) ξ) ∧
        refF K K' ν β 0 = β * ν ∧ refF' K K' ν β 0 = 0 ∧ refW' K K' ν β 0 = 0 ∧
        (∀ ξ ≥ 0, 0 < refF K K' ν β ξ) ∧
        (∫ ξ in (0 : ℝ)..2, (ξ - 1) * refR K K' ν β ξ) = 0 ∧
        (ContDiffOn ℝ (⊤ : ℕ∞) (refF K K' ν β) (Ici 0) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (refW K K' ν β) (Ici 0)) ∧
        (∃ A B : ℝ, 0 < A ∧ 0 < B ∧
          Tendsto (fun x => x ^ 2 * (refF K K' ν β x / (A * x ^ (refMu K K' ν β / refA K K' ν β)) - 1))
            atTop (𝓝 ((B - ν * (refMu K K' ν β / refA K K' ν β) *
              (refMu K K' ν β / refA K K' ν β - 1)) / (2 * refA K K' ν β))) ∧
          Tendsto (fun x => x ^ (2 - refMu K K' ν β / refA K K' ν β) *
              (refW K K' ν β x - (log B - 2 * log x))) atTop
            (𝓝 (-(1 / ν * A * B / (refA K K' ν β * (2 - refMu K K' ν β / refA K K' ν β))))) ∧
          Tendsto (fun x => refE K K' ν β x * refF K K' ν β x /
              (A * B * x ^ (refMu K K' ν β / refA K K' ν β - 2))) atTop (𝓝 1) ∧
          (∀ᶠ x in atTop, 0 < refF' K K' ν β x) ∧ Tendsto (refF K K' ν β) atTop atTop) ∧
        -- Step 3 scalar velocities
        (19 / 10 ≤ β * deriv (refA K K' ν) β ∧ β * deriv (refA K K' ν) β ≤ 21 / 10 ∧
          |β * deriv (refMu K K' ν) β| ≤ 9 * refMu K K' ν β ∧
          |β * deriv (refPb K K' ν) β| ≤ 21 / 10 * refPb K K' ν β) ∧
        -- Step 2 (`assemblev3:scales`, `assemblev3:mu`) + Steps 4–6 + Step 7 (`H3a`–`H3d`)
        |refA K K' ν β - 2 * log β| ≤ log (log β) + 7 ∧
        |refPb K K' ν β - β * refA K K' ν β| ≤ 4 * β ∧
        |refMu K K' ν β - refA K K' ν β * √(2 * refA K K' ν β / (π * ν)) *
            exp (-(refA K K' ν β / (2 * ν)))| ≤
          5 / refA K K' ν β * (refA K K' ν β * √(2 * refA K K' ν β / (π * ν)) *
            exp (-(refA K K' ν β / (2 * ν)))) ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, refW K K' ν β ξ ≤ refW K K' ν β ξm) ∧
          let P := √(2 * exp (refW K K' ν β ξm) / ν)
          let ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)
          |refW K K' ν β ξm - log (ν * refPb K K' ν β ^ 2 / 2)| ≤ 10 ^ 28 * ε ∧
          |P / refPb K K' ν β - 1| ≤ 10 ^ 28 * ε ∧
          |P / refPb K K' ν β - 1| ≤ 10 ^ 32 * refA K K' ν β ^ 3 / refPb K K' ν β ∧
          |P - β * refA K K' ν β| ≤ 5 * β ∧
          -- Steps 4–6 (`assemblev3:parameter-functions` in `η = c₀ + P(ξ - 1)`)
          (∀ ξ ≥ 0,
            |β * deriv (fun t => refW K K' ν t ξ) β| ≤
              1000 * (1 + max 0 (-(innerC0 + P * (ξ - 1)))) ∧
            |β * deriv (fun t => refR K K' ν t ξ) β| ≤
              51000 * (1 + |innerC0 + P * (ξ - 1)|) * refR K K' ν β ξ) ∧
          -- Step 7 (`assemblev3:H3a`–`assemblev3:H3d`)
          (∀ ξ, 20 ≤ innerC0 + P * (ξ - 1) → ξ ≤ 2 →
            1 / 400 ≤ refE K K' ν β ξ / (ν * P ^ 2) * (1 - refF K K' ν β ξ)) ∧
          (∀ ξ ≥ 2, P ^ 2 / (400 * (1 + ξ) ^ 2) ≤ refE K K' ν β ξ ∧
            refE K K' ν β ξ ≤ 20 * P ^ 2 / (1 + ξ) ^ 2) ∧
          (∀ ξ, 20 ≤ innerC0 + P * (ξ - 1) → ξ ≤ 2 →
            refF K K' ν β ξ ≤ 23 * exp (-((innerC0 + P * (ξ - 1) - 20) / 50))) ∧
          (∀ ξ ≥ 2, refE K K' ν β ξ * refF K K' ν β ξ ≤ exp (-(P / 50)) / (1 + ξ))) ∧
        -- Step 8 evaluation agreement
        (∀ ξ : Ici (0 : ℝ), refEBcf K K' ν β ξ = refE K K' ν β ξ ∧
          refRBcf K K' ν β ξ = refR K K' ν β ξ) := by
  obtain ⟨βG, hG⟩ := cutv3_global_C1 hF
  obtain ⟨β8, h8⟩ := assemblev3_step8_Linfty_C1 hF
  obtain ⟨βA, hA⟩ := assembled_profile_mZero hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βSm, hSm⟩ := profile_smooth hF
  obtain ⟨βSc, hSc⟩ := assembled_scales hF
  obtain ⟨βMu, hMu⟩ := assembled_mu hF
  obtain ⟨βH, hH⟩ := assembled_hot_hyp hF
  obtain ⟨βPF, hPF⟩ := param_functions_eta hF
  obtain ⟨βI, hI⟩ := input_facts hF
  set β₁ := max (max (max βG β8) (max βA βZ))
    (max (max βSm βSc) (max (max βMu βH) (max βPF βI)))
  refine ⟨β₁, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβG : βG ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hβ8 : β8 ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hβA : βA ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hβZ : βZ ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hβSm : βSm ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hβSc : βSc ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hβMu : βMu ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβH : βH ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβPF : βPF ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβI : βI ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, cA, -, cMu, cPb, hvel, cIcc, cPt, -⟩ := hG ν hν
  obtain ⟨cE, cR, hER_eval⟩ := h8 ν hν
  have hsubG : Ici β₁ ⊆ Ici βG := Ici_subset_Ici.mpr hβG
  have hsub8 : Ici β₁ ⊆ Ici β8 := Ici_subset_Ici.mpr hβ8
  refine ⟨cA.mono hsubG, cMu.mono hsubG, cPb.mono hsubG, cE.mono hsub8, cR.mono hsub8,
    fun X hX => ⟨(cIcc X hX).1.mono hsubG, (cIcc X hX).2.2.1.mono hsubG⟩,
    fun ξ hξ => ⟨(cPt ξ hξ).1.mono hsubG, (cPt ξ hξ).2.mono hsubG⟩, fun β hβ => ?_⟩
  obtain ⟨hy, hGt⟩ := hZ β (hβZ.trans hβ) ν hν
  obtain ⟨hode, hf0, hf'0, hw'0, hfpos, hcent, -⟩ := hA β (hβA.trans hβ) ν hν
  obtain ⟨hsF, -, hsW, -⟩ := hSm β (hβSm.trans hβ) ν hν _ hy hGt
  obtain ⟨ha_sc, hPb_sc, ξs, hξs0, hmaxs, hw_sc⟩ := hSc β (hβSc.trans hβ) ν hν _ hy hGt
  have hmu_sc := hMu β (hβMu.trans hβ) ν hν _ hy
  obtain ⟨ξm, hξm0, hmaxm, ⟨hPb0, -, -⟩, h3a, h3b, h3c, h3d⟩ := hH β (hβH.trans hβ) ν hν _ hy hGt
  have I := hI β (hβI.trans hβ) ν hν
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  have hμ := I.hμ _ ha _ hz
  have hreg : HotReg 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
      (mZero K K' β ν).1 (mZero K K' β ν).2.1 := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  have hHS := hotSol_spec hreg
  -- Step 1 `htail_asymptotics`
  have htail : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      Tendsto (fun x => x ^ 2 * (refF K K' ν β x / (A * x ^ (refMu K K' ν β / refA K K' ν β)) - 1))
        atTop (𝓝 ((B - ν * (refMu K K' ν β / refA K K' ν β) *
          (refMu K K' ν β / refA K K' ν β - 1)) / (2 * refA K K' ν β))) ∧
      Tendsto (fun x => x ^ (2 - refMu K K' ν β / refA K K' ν β) *
          (refW K K' ν β x - (log B - 2 * log x))) atTop
        (𝓝 (-(1 / ν * A * B / (refA K K' ν β * (2 - refMu K K' ν β / refA K K' ν β))))) ∧
      Tendsto (fun x => refE K K' ν β x * refF K K' ν β x /
          (A * B * x ^ (refMu K K' ν β / refA K K' ν β - 2))) atTop (𝓝 1) ∧
      (∀ᶠ x in atTop, 0 < refF' K K' ν β x) ∧ Tendsto (refF K K' ν β) atTop atTop := by
    set R0 : ℝ := 2
    have hRle : hotR innerC0 β (refA K K' ν β) ≤ 11 / 10 := hreg.facts.2.2.2.2.2.1
    have hℓR : aEll β (mZero K K' β ν) < aR β (mZero K K' β ν) := by
      have ha0 := I.S.a_pos ha; have hP0 := Pstar_pos ha0
      unfold aEll ellZ aR hotR
      have : 0 < (cutZ β + innerC0) / Pstar (mZero K K' β ν).2.2.2.1 +
          (cutZ β - innerC0) / Pstar (mZero K K' β ν).2.2.2.1 :=
        add_pos (div_pos (by linarith [I.S.Z_ge, innerC0_bounds.1]) hP0)
          (div_pos (by linarith [I.S.Z_ge, innerC0_bounds.2]) hP0)
      linarith
    have hEqHot : ∀ x ≥ R0,
        refF K K' ν β x = (hotSol 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
          (mZero K K' β ν).1 (mZero K K' β ν).2.1).1 x ∧
        refW K K' ν β x = (hotSol 1000 innerC0 β ν (refA K K' ν β) (refMu K K' ν β)
          (mZero K K' β ν).1 (mZero K K' β ν).2.1).2.2.1 x := fun x hx => by
      have hxgt : aR β (mZero K K' β ν) < x := by show hotR innerC0 β (refA K K' ν β) < x; linarith
      exact ⟨by unfold refF asmF; rw [glue3_right hℓR.le hxgt]; rfl,
        by unfold refW asmW; rw [glue3_right hℓR.le hxgt]; rfl⟩
    obtain ⟨hpolyF, hpolyW⟩ := hotRegionSol_poly_growth hreg hHS
    have hA_pos : 0 ≤ hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 := (innerTheta_pos _).le
    have ha0 : 0 < refA K K' ν β := by linarith [hreg.facts.2.2.1]
    have hμ0 : 0 < refMu K K' ν β := hμ.1
    have hμa : refMu K K' ν β < refA K K' ν β := by
      linarith [hreg.facts.2.2.2.2.2.2.2.2.2.1, hreg.facts.2.2.1]
    obtain ⟨A, B, hA0, hB0, t1, t2, t3, _, t4, t5⟩ :=
      htail_asymptotics (a := refA K K' ν β) (ν := ν) (μ := refMu K K' ν β) (L := 1 / ν) (R := R0)
        ha0 hν0 hμ0 hμa (by positivity) (by norm_num)
        (f := refF K K' ν β) (f' := refF' K K' ν β)
        (f'' := fun x => (refA K K' ν β * x * refF' K K' ν β x -
          (refMu K K' ν β - exp (refW K K' ν β x)) * refF K K' ν β x) / ν)
        (w := refW K K' ν β) (w' := refW' K K' ν β)
        (w'' := fun x => refA K K' ν β * x * refW' K K' ν β x -
          1 / ν * exp (refW K K' ν β x) * refF K K' ν β x + 2 * refA K K' ν β)
        (fun x hx => (hode x (by linarith)).1)
        (fun x hx => (hode x (by linarith)).2.1)
        (fun x hx => (hode x (by linarith)).2.2.1)
        (fun x hx => (hode x (by linarith)).2.2.2)
        (fun x _ => by field_simp [hν0.ne']; ring)
        (fun x _ => by ring)
        (fun x hx => hfpos x (by linarith))
        ⟨hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1, 1, fun x hx => by
          rw [(hEqHot x hx).1, pow_one]
          have h1' := hpolyF x (by linarith)
          rw [abs_of_pos (hHS.2.2.2.2.2.2.2.1 x (by linarith))] at h1'
          linarith⟩
        ⟨|hotwp ν (refA K K' ν β) β (mZero K K' β ν).1 (mZero K K' β ν).2.1| + 3, 1, fun x hx => by
          rw [(hEqHot x hx).2, pow_one]
          have h1' := hpolyW x (by linarith)
          nlinarith [abs_nonneg (hotwp ν (refA K K' ν β) β (mZero K K' β ν).1 (mZero K K' β ν).2.1)]⟩
        ⟨6 * refPb K K' ν β ^ 2, fun x hx => by
          rw [(hEqHot x hx).2]; exact (hHS.2.2.2.2.2.2.1 x (by linarith)).2⟩
    exact ⟨A, B, hA0, hB0, t1, t2, t3, t4, t5⟩
  -- Compare maximizers `ξm` and `ξs`
  have hmax_eq : refW K K' ν β ξm = refW K K' ν β ξs :=
    le_antisymm (hmaxs ξm hξm0) (hmaxm ξs hξs0)
  have hδ1 : 10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) ≤ 1 := by
    have hZ5 : (10 : ℝ) ^ 4 ≤ cutZ β ^ 5 := by
      calc (10 : ℝ) ^ 4 ≤ cutZ β := by linarith [I.S.Z_ge]
        _ = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ I.S.Z_one (by norm_num)
    have h1' := mul_le_mul_of_nonneg_left hZ5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 25) I.S.ε_pos.le)
    linarith [I.S.small]
  have hratio : |√(2 * exp (refW K K' ν β ξm) / ν) / refPb K K' ν β - 1| ≤
      10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) :=
    scale_ratio (m := refW K K' ν β ξm) hν0 hPb0 hδ1 (by rw [hmax_eq]; exact hw_sc)
  set P := √(2 * exp (refW K K' ν β ξm) / ν)
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)
  have ha' : refA K K' ν β ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) := ha
  have ha_sc' : |refA K K' ν β - 2 * log β| ≤ log (log β) + 7 := ha_sc
  have hPb_sc' : |refPb K K' ν β - β * refA K K' ν β| ≤ 4 * β := hPb_sc
  have hPb0' : 0 < refPb K K' ν β := hPb0
  have ha_ge : (999 : ℝ) ≤ refA K K' ν β := by linarith [I.S.ac_ge, ha'.1]
  have ha0' : 0 < refA K K' ν β := by linarith
  have hlogβ_ge : (1000 : ℝ) ≤ log β := by
    have : 6 * (10 : ℝ) ^ 6 ≤ 6 * log β := I.S.Z_ge
    linarith
  have hloglog : log (log β) ≤ log β - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hZ_le_a : cutZ β ≤ 12 * refA K K' ν β := by
    have h1 := (abs_le.mp ha_sc').1
    show 6 * log β ≤ 12 * refA K K' ν β
    linarith
  have hP_ratio_poly : |P / refPb K K' ν β - 1| ≤ 10 ^ 32 * refA K K' ν β ^ 3 / refPb K K' ν β := by
    have hPc0 : 0 < Pstar (mAc K K' β ν) := I.S.Pc_pos
    have hPwin : refPb K K' ν β ≤ 16 * Pstar (mAc K K' β ν) := (I.S.hPwin _ ha).2
    have hZsq : cutZ β ^ 2 ≤ 144 * refA K K' ν β ^ 2 := by
      nlinarith [I.S.Z_pos, hZ_le_a]
    have hmac_le : mAc K K' β ν ≤ 2 * refA K K' ν β := by linarith [I.S.ac_ge, ha'.1]
    have hnum : 10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2) * refPb K K' ν β ≤
        10 ^ 32 * refA K K' ν β ^ 3 * Pstar (mAc K K' β ν) := by
      have h1 : mAc K K' β ν * cutZ β ^ 2 ≤ 288 * refA K K' ν β ^ 3 := by
        calc mAc K K' β ν * cutZ β ^ 2
            ≤ (2 * refA K K' ν β) * (144 * refA K K' ν β ^ 2) :=
              mul_le_mul hmac_le hZsq (sq_nonneg _) (by positivity)
          _ = 288 * refA K K' ν β ^ 3 := by ring
      calc 10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2) * refPb K K' ν β
          ≤ 10 ^ 28 * (288 * refA K K' ν β ^ 3) * (16 * Pstar (mAc K K' β ν)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hPwin hPb0'.le (by positivity)
        _ ≤ 10 ^ 32 * refA K K' ν β ^ 3 * Pstar (mAc K K' β ν) := by
            have : 0 ≤ refA K K' ν β ^ 3 * Pstar (mAc K K' β ν) := by positivity
            linarith
    have hbound : 10 ^ 28 * ε ≤ 10 ^ 32 * refA K K' ν β ^ 3 / refPb K K' ν β := by
      dsimp only [ε]
      rw [← mul_div_assoc, div_le_div_iff₀ hPc0 hPb0']
      exact hnum
    exact hratio.trans hbound
  have hP_asymp : |P - β * refA K K' ν β| ≤ 5 * β := by
    have hβ0 : 0 < β := I.S.β_pos
    have ha_le_Z : refA K K' ν β ≤ cutZ β := by
      have h2 := (abs_le.mp ha_sc').2
      show refA K K' ν β ≤ 6 * log β
      linarith
    have h2aε : 2 * refA K K' ν β * (10 ^ 28 * ε) ≤ 1 := by
      have hZ4 : (10 : ℝ) ^ 16 ≤ cutZ β ^ 4 := by
        calc (10 : ℝ) ^ 16 = ((10 : ℝ) ^ 4) ^ 4 := by norm_num
          _ ≤ cutZ β ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [I.S.Z_ge]) 4
      have h5 : 2 * 10 ^ 28 * (ε * cutZ β) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hZ4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 25)
          (mul_nonneg I.S.ε_pos.le I.S.Z_pos.le))
        have heq : 10 ^ 25 * (ε * cutZ β) * cutZ β ^ 4 = 10 ^ 25 * ε * cutZ β ^ 5 := by ring
        rw [heq] at hmul
        linarith [I.S.small]
      have hle : 2 * refA K K' ν β * (10 ^ 28 * ε) ≤ 2 * 10 ^ 28 * (ε * cutZ β) := by
        have : 0 ≤ 2 * 10 ^ 28 * ε := by have := I.S.ε_pos; positivity
        nlinarith [ha_le_Z]
      exact hle.trans h5
    have hP_Pb : |P - refPb K K' ν β| ≤ β := by
      have heq : P - refPb K K' ν β = refPb K K' ν β * (P / refPb K K' ν β - 1) := by
        field_simp [hPb0'.ne']
      rw [heq, abs_mul, abs_of_pos hPb0']
      have hPb_up : refPb K K' ν β ≤ 2 * β * refA K K' ν β := by
        nlinarith [(abs_le.mp hPb_sc').2, ha_ge, hβ0]
      calc refPb K K' ν β * |P / refPb K K' ν β - 1|
          ≤ (2 * β * refA K K' ν β) * (10 ^ 28 * ε) :=
            mul_le_mul hPb_up hratio (abs_nonneg _) (by positivity)
        _ = β * (2 * refA K K' ν β * (10 ^ 28 * ε)) := by ring
        _ ≤ β * 1 := mul_le_mul_of_nonneg_left h2aε hβ0.le
        _ = β := mul_one β
    have htri := abs_add_le (P - refPb K K' ν β) (refPb K K' ν β - β * refA K K' ν β)
    have hsub : P - refPb K K' ν β + (refPb K K' ν β - β * refA K K' ν β) =
        P - β * refA K K' ν β := by ring
    rw [hsub] at htri
    linarith
  refine ⟨hode, hf0, hf'0, hw'0, hfpos, hcent, ⟨hsF, hsW⟩, htail, hvel β (hβG.trans hβ),
    ha_sc, hPb_sc, hmu_sc, ⟨ξm, hξm0, hmaxm, by rw [hmax_eq]; exact hw_sc, hratio,
      hP_ratio_poly, hP_asymp, fun ξ hξ => ?_, h3a, h3b, h3c, h3d⟩, hER_eval β (hβ8.trans hβ)⟩
  obtain ⟨wd, rd, dW, dR, bW, bR⟩ := hPF β (hβPF.trans hβ) ν hν ξm hξm0 hmaxm ξ hξ
  have dW' : HasDerivAt (fun t => refW K K' ν t ξ) wd β := dW
  have dR' : HasDerivAt (fun t => refR K K' ν t ξ) rd β := dR
  rw [dW'.deriv, dR'.deriv]
  exact ⟨bW, bR⟩

end ThermoBlowup.ProfileC1
