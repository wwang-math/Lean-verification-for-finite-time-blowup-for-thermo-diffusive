/-
Copyright (c) 2026. All rights reserved.

# The gauge constraint of the chart trajectory (Proposition `rc9:chart` (b), (d))

A chart trajectory solves `z' = Φ(z, h)` with the constraint `G(z, h) = 0`, where `z` collects the
chart parameters `(β, K, k, τ)` and `h` is the phase. We treat a `C¹` constraint `G` on a product
`O_z × I` (`I` an open interval) with `∂_hG > 0` there:

* `h ↦ G(z, h)` is strictly increasing on `I`, so the constraint set is the graph of a function
  `ψ` over the set `D` of those `z` for which a zero exists (`constraint_graph`);
* by the implicit function theorem (Mathlib's `ContDiffAt.implicitFunction`) `D` is open and `ψ` is
  `C¹` on `D` (`constraint_contDiff`);
* chart trajectories are exactly the trajectories of the reduced `C¹` field `Ψ(z) = Φ(z, ψ(z))`
  in `D`, with `h = ψ ∘ z` (`chart_iff_reduced`);
* hence there is a unique maximal chart trajectory, and the continuation criterion holds: if the
  trajectory stays in a compact subset of `O_z × I` on `[s₀, s₁)`, then it extends beyond `s₁`
  (`chart_maximal`).
-/
import ThermoBlowup.ODEMaximal
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Set Metric Filter Topology
open scoped NNReal

namespace ThermoBlowup

section ChartDAE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The partial derivative `∂_hG(z, h)`. -/
noncomputable def dPhase (G : E × ℝ → ℝ) (p : E × ℝ) : ℝ := fderiv ℝ G p (0, 1)

variable {Oz : Set E} {α β : ℝ} {G : E × ℝ → ℝ}

/-- `h ↦ G(z, h)` has derivative `∂_hG`. -/
lemma hasDerivAt_phase (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β)) {z : E} (hz : z ∈ Oz)
    {h : ℝ} (hh : h ∈ Ioo α β) : HasDerivAt (fun h => G (z, h)) (dPhase G (z, h)) h := by
  have hdiff : DifferentiableAt ℝ G (z, h) :=
    ((hG (z, h) ⟨hz, hh⟩).contDiffAt ((hO.prod isOpen_Ioo).mem_nhds ⟨hz, hh⟩)).differentiableAt
      (by norm_num)
  have h1 : HasDerivAt (fun h : ℝ => (z, h)) ((0 : E), (1 : ℝ)) h :=
    (hasDerivAt_const h z).prodMk (hasDerivAt_id h)
  have h2 := hdiff.hasFDerivAt.comp_hasDerivAt h h1
  exact h2

/-- **The constraint is a graph**: under `∂_hG > 0` on `O_z × I`, for each `z` the function
`h ↦ G(z, h)` is strictly increasing on `I`. -/
lemma phase_strictMonoOn (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) {z : E} (hz : z ∈ Oz) :
    StrictMonoOn (fun h => G (z, h)) (Ioo α β) := by
  have hd : ∀ h ∈ Ioo α β, HasDerivAt (fun h => G (z, h)) (dPhase G (z, h)) h :=
    fun h hh => hasDerivAt_phase hO hG hz hh
  refine strictMonoOn_of_deriv_pos (convex_Ioo α β) ?_ ?_
  · exact fun h hh => (hd h hh).continuousAt.continuousWithinAt
  · intro h hh
    rw [interior_Ioo] at hh
    rw [(hd h hh).deriv]
    exact hpos (z, h) ⟨hz, hh⟩

/-- The set of states where the constraint is solvable, and the phase there. -/
def solvSet (Oz : Set E) (α β : ℝ) (G : E × ℝ → ℝ) : Set E :=
  {z | z ∈ Oz ∧ ∃ h ∈ Ioo α β, G (z, h) = 0}

open Classical in
/-- The solution of the constraint (junk outside `solvSet`). -/
noncomputable def phaseOf (Oz : Set E) (α β : ℝ) (G : E × ℝ → ℝ) (z : E) : ℝ :=
  if hz : ∃ h ∈ Ioo α β, G (z, h) = 0 then hz.choose else 0

/-- **The constraint is the graph of `ψ`.** -/
lemma constraint_graph (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) :
    (∀ z ∈ solvSet Oz α β G, phaseOf Oz α β G z ∈ Ioo α β ∧ G (z, phaseOf Oz α β G z) = 0) ∧
      ∀ z ∈ Oz, ∀ h ∈ Ioo α β, G (z, h) = 0 → z ∈ solvSet Oz α β G ∧ h = phaseOf Oz α β G z := by
  have hspec : ∀ z ∈ solvSet Oz α β G,
      phaseOf Oz α β G z ∈ Ioo α β ∧ G (z, phaseOf Oz α β G z) = 0 := by
    intro z hz
    have e : phaseOf Oz α β G z = hz.2.choose := dif_pos hz.2
    rw [e]
    exact hz.2.choose_spec
  refine ⟨hspec, fun z hz h hh hG0 => ?_⟩
  have hzs : z ∈ solvSet Oz α β G := ⟨hz, h, hh, hG0⟩
  refine ⟨hzs, ?_⟩
  have hmono := phase_strictMonoOn hO hG hpos hz
  obtain ⟨h1, h2⟩ := hspec z hzs
  exact hmono.injOn hh h1 (hG0.trans h2.symm)

/-- **The implicit function theorem for the constraint**: `solvSet` is open and `ψ` is `C¹` on it. -/
lemma constraint_contDiff (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) :
    IsOpen (solvSet Oz α β G) ∧ ContDiffOn ℝ 1 (phaseOf Oz α β G) (solvSet Oz α β G) := by
  obtain ⟨hspec, huniq⟩ := constraint_graph hO hG hpos
  have hloc : ∀ z ∈ solvSet Oz α β G, solvSet Oz α β G ∈ 𝓝 z ∧
      ContDiffAt ℝ 1 (phaseOf Oz α β G) z := by
    intro z hz
    obtain ⟨hψI, hψ0⟩ := hspec z hz
    set u : E × ℝ := (z, phaseOf Oz α β G z) with hu
    have huO : u ∈ Oz ×ˢ Ioo α β := ⟨hz.1, hψI⟩
    have hOo : IsOpen (Oz ×ˢ Ioo α β) := hO.prod isOpen_Ioo
    have cdf : ContDiffAt ℝ 1 G u := (hG u huO).contDiffAt (hOo.mem_nhds huO)
    have hinv : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
      have hne : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ E ℝ) 1 ≠ 0 := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        exact (hpos u huO).ne'
      set L := fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ E ℝ with hL
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) hne),
        ContinuousLinearMap.ext_ring ?_⟩
      simp
    set ψt := cdf.implicitFunction (by norm_num) hinv with hψt
    have hψt0 : ψt z = phaseOf Oz α β G z := cdf.implicitFunction_apply_self (by norm_num) hinv
    have hψtc : ContDiffAt ℝ 1 ψt z := cdf.contDiffAt_implicitFunction (by norm_num) hinv
    have hiff := cdf.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
    -- for `z'` near `z`, `(z', ψt z')` is near `u`
    have hcurve : Tendsto (fun z' => (z', ψt z')) (𝓝 z) (𝓝 u) := by
      have := (continuous_id.continuousAt.prodMk hψtc.continuousAt)
      rw [hu, ← hψt0]
      exact this
    have hev1 := hcurve.eventually hiff
    have hev2 := hcurve.eventually (hOo.mem_nhds huO)
    have hmain : ∀ᶠ z' in 𝓝 z, z' ∈ solvSet Oz α β G ∧ phaseOf Oz α β G z' = ψt z' := by
      filter_upwards [hev1, hev2] with z' h1 h2
      have hG0 : G (z', ψt z') = 0 := by
        rw [h1.mpr rfl]
        exact hψ0
      obtain ⟨hs, he⟩ := huniq z' h2.1 (ψt z') h2.2 hG0
      exact ⟨hs, he.symm⟩
    refine ⟨hmain.mono fun z' h => h.1, ?_⟩
    exact hψtc.congr_of_eventuallyEq (hmain.mono fun z' h => h.2)
  refine ⟨isOpen_iff_mem_nhds.mpr fun z hz => (hloc z hz).1, fun z hz => ?_⟩
  exact (hloc z hz).2.contDiffWithinAt

/-- A **chart trajectory** on `[s₀, T]`: `z' = Φ(z, h)` with the constraint `G(z, h) = 0`, in
`O_z × I`. -/
def IsChartTraj (Φ : E × ℝ → E) (G : E × ℝ → ℝ) (Oz : Set E) (α β s₀ T : ℝ) (z : ℝ → E)
    (h : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc s₀ T, z s ∈ Oz ∧ h s ∈ Ioo α β ∧ G (z s, h s) = 0 ∧
    HasDerivWithinAt z (Φ (z s, h s)) (Icc s₀ T) s

/-- The reduced field `Ψ(z) = Φ(z, ψ(z))`. -/
noncomputable def reducedField (Φ : E × ℝ → E) (Oz : Set E) (α β : ℝ) (G : E × ℝ → ℝ) (z : E) : E :=
  Φ (z, phaseOf Oz α β G z)

/-- **Chart trajectories are the trajectories of the reduced field**, with `h = ψ ∘ z`. -/
lemma chart_iff_reduced (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) {Φ : E × ℝ → E} {s₀ T : ℝ} {z : ℝ → E}
    {h : ℝ → ℝ} :
    IsChartTraj Φ G Oz α β s₀ T z h ↔
      IsSolIcc (reducedField Φ Oz α β G) (solvSet Oz α β G) s₀ T z ∧
        ∀ s ∈ Icc s₀ T, h s = phaseOf Oz α β G (z s) := by
  obtain ⟨hspec, huniq⟩ := constraint_graph hO hG hpos
  constructor
  · intro hc
    have hph : ∀ s ∈ Icc s₀ T, z s ∈ solvSet Oz α β G ∧ h s = phaseOf Oz α β G (z s) :=
      fun s hs => huniq (z s) (hc s hs).1 (h s) (hc s hs).2.1 (hc s hs).2.2.1
    refine ⟨fun s hs => ⟨(hph s hs).1, ?_⟩, fun s hs => (hph s hs).2⟩
    have hd := (hc s hs).2.2.2
    rw [(hph s hs).2] at hd
    exact hd
  · rintro ⟨hsol, hh⟩ s hs
    obtain ⟨hzD, hd⟩ := hsol s hs
    obtain ⟨hψI, hψ0⟩ := hspec (z s) hzD
    rw [hh s hs]
    exact ⟨hzD.1, hψI, hψ0, hd⟩

/-- **Proposition `rc9:chart` (b), (d) for the constrained chart system.** For `C¹` data `G`, `Φ`
on `O_z × I` with `∂_hG > 0` and `(z₀, h₀) ∈ O_z × I`, `G(z₀, h₀) = 0`, there is a unique maximal
chart trajectory on an interval `J = [s₀, s_max)` (open on the right) containing every chart
trajectory with the same initial state; if it stays in a compact subset of `O_z × I` on `[s₀, s₁)`
with `[s₀, s₁) ⊆ J`, then `s₁ ∈ J`. -/
theorem chart_maximal [ProperSpace E] (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) {Φ : E × ℝ → E}
    (hΦ : ContDiffOn ℝ 1 Φ (Oz ×ˢ Ioo α β)) {z₀ : E} {h₀ : ℝ} (hz₀ : z₀ ∈ Oz)
    (hh₀ : h₀ ∈ Ioo α β) (hG₀ : G (z₀, h₀) = 0) (s₀ : ℝ) :
    ∃ (J : Set ℝ) (z : ℝ → E) (h : ℝ → ℝ),
      s₀ ∈ J ∧ (∀ s ∈ J, s₀ ≤ s) ∧ (∀ s ∈ J, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J) ∧
      (∀ s ∈ J, ∃ s' ∈ J, s < s') ∧ z s₀ = z₀ ∧ h s₀ = h₀ ∧
      (∀ s ∈ J, IsChartTraj Φ G Oz α β s₀ s z h) ∧
      (∀ (T : ℝ) (z' : ℝ → E) (h' : ℝ → ℝ), s₀ ≤ T → z' s₀ = z₀ →
        IsChartTraj Φ G Oz α β s₀ T z' h' → T ∈ J ∧ EqOn z' z (Icc s₀ T) ∧ EqOn h' h (Icc s₀ T)) ∧
      (∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J → ∀ K : Set (E × ℝ), IsCompact K →
        K ⊆ Oz ×ˢ Ioo α β → (∀ s ∈ Ico s₀ s₁, (z s, h s) ∈ K) → s₁ ∈ J) := by
  obtain ⟨hspec, huniq⟩ := constraint_graph hO hG hpos
  obtain ⟨hDo, hψc⟩ := constraint_contDiff hO hG hpos
  set D := solvSet Oz α β G with hD
  set ψ := phaseOf Oz α β G with hψ
  set Ψ := reducedField Φ Oz α β G with hΨ
  have hΨc : ContDiffOn ℝ 1 Ψ D := by
    have hmaps : MapsTo (fun z => (z, ψ z)) D (Oz ×ˢ Ioo α β) := fun z hz =>
      ⟨hz.1, (hspec z hz).1⟩
    exact hΦ.comp (contDiffOn_id.prodMk hψc) hmaps
  have hΨl : LocallyLipschitzOn D Ψ := locallyLipschitzOn_of_contDiffOn hDo hΨc
  obtain ⟨hz₀D, hh₀ψ⟩ := huniq z₀ hz₀ h₀ hh₀ hG₀
  obtain ⟨J, z, hJ0, hJlow, hJdown, hJopen, hz0, hsol, hmax, hcont⟩ := ode_maximal hDo hΨl hz₀D s₀
  refine ⟨J, z, fun s => ψ (z s), hJ0, hJlow, hJdown, hJopen, hz0, ?_, ?_, ?_, ?_⟩
  · show ψ (z s₀) = h₀
    rw [hz0]; exact hh₀ψ.symm
  · intro s hs
    exact (chart_iff_reduced hO hG hpos).mpr ⟨hsol s hs, fun _ _ => rfl⟩
  · intro T z' h' hT hz' hc
    obtain ⟨hsol', hh'⟩ := (chart_iff_reduced hO hG hpos).mp hc
    obtain ⟨hTJ, heq⟩ := hmax T z' hT hz' hsol'
    refine ⟨hTJ, heq, fun s hs => ?_⟩
    rw [hh' s hs, heq hs]
  · intro s₁ hs₁ hJs K hK hKO hzK
    -- the constraint set inside `K` and its projection
    have hGc : ContinuousOn G K := hG.continuousOn.mono hKO
    have hK0 : IsClosed (K ∩ G ⁻¹' {0}) :=
      hGc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    have hK0c : IsCompact (K ∩ G ⁻¹' {0}) := hK.of_isClosed_subset hK0 inter_subset_left
    set K' := Prod.fst '' (K ∩ G ⁻¹' {0}) with hK'
    have hK'c : IsCompact K' := hK0c.image continuous_fst
    have hK'D : K' ⊆ D := by
      rintro _ ⟨p, ⟨hpK, hp0⟩, rfl⟩
      exact ⟨(hKO hpK).1, p.2, (hKO hpK).2, hp0⟩
    refine hcont s₁ hs₁ hJs K' hK'c hK'D fun s hs => ?_
    have hzD : z s ∈ D := ((hsol s (hJs hs)) s ⟨hJlow s (hJs hs), le_rfl⟩ |>.1)
    · exact ⟨(z s, ψ (z s)), ⟨hzK s hs, (hspec (z s) hzD).2⟩, rfl⟩

end ChartDAE

/-! ### The parametrized constraint (Proposition `rc9:chart` (e)) -/

section ParamChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Θ : Type*} [MetricSpace Θ] {Oz : Set E} {α β : ℝ}

/-- **The solvability set is open in `Θ × E` and the phase is jointly continuous**: if `G` is jointly
continuous and, for each parameter, `C¹` with `∂_hG > 0` on `O_z × I`, then
`W = {(θ, z) : z ∈ D_θ}` is open and `(θ, z) ↦ ψ_θ(z)` is continuous on `W` (intermediate value
theorem with the strict monotonicity in `h`). -/
lemma param_constraint (hO : IsOpen Oz) {G : Θ → E × ℝ → ℝ}
    (hGc : ContinuousOn (fun q : Θ × (E × ℝ) => G q.1 q.2) (univ ×ˢ (Oz ×ˢ Ioo α β)))
    (hG1 : ∀ θ, ContDiffOn ℝ 1 (G θ) (Oz ×ˢ Ioo α β))
    (hpos : ∀ θ, ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase (G θ) p) :
    IsOpen {q : Θ × E | q.2 ∈ solvSet Oz α β (G q.1)} ∧
      ContinuousOn (fun q : Θ × E => phaseOf Oz α β (G q.1) q.2)
        {q : Θ × E | q.2 ∈ solvSet Oz α β (G q.1)} := by
  set W := {q : Θ × E | q.2 ∈ solvSet Oz α β (G q.1)} with hW
  -- the key local statement
  have key : ∀ q ∈ W, ∀ δ > 0, ∀ᶠ q' in 𝓝 q, q' ∈ W ∧
      |phaseOf Oz α β (G q'.1) q'.2 - phaseOf Oz α β (G q.1) q.2| < δ := by
    rintro ⟨θ, z⟩ hq δ hδ
    obtain ⟨hspec, -⟩ := constraint_graph hO (hG1 θ) (hpos θ)
    obtain ⟨hψI, hψ0⟩ := hspec z hq
    set h₀ := phaseOf Oz α β (G θ) z with hh₀
    -- a small closed interval around `h₀` inside `I`
    set ε := min (δ / 2) (min ((h₀ - α) / 2) ((β - h₀) / 2)) with hε
    have hε0 : 0 < ε := lt_min (half_pos hδ) (lt_min (by linarith [hψI.1]) (by linarith [hψI.2]))
    have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε1 : ε ≤ (h₀ - α) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (β - h₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ha : h₀ - ε ∈ Ioo α β := ⟨by linarith, by linarith [hψI.2]⟩
    have hb : h₀ + ε ∈ Ioo α β := ⟨by linarith [hψI.1], by linarith⟩
    have hmono := phase_strictMonoOn hO (hG1 θ) (hpos θ) hq.1
    have hneg : G θ (z, h₀ - ε) < 0 := by
      have h' : G θ (z, h₀ - ε) < G θ (z, h₀) := hmono ha hψI (by linarith)
      rw [hψ0] at h'; exact h'
    have hposv : 0 < G θ (z, h₀ + ε) := by
      have h' : G θ (z, h₀) < G θ (z, h₀ + ε) := hmono hψI hb (by linarith)
      rw [hψ0] at h'; exact h'
    -- continuity of `(θ', z') ↦ G θ' (z', c)` at `(θ, z)` for `c ∈ I`
    have hcont : ∀ c ∈ Ioo α β, ContinuousAt (fun q' : Θ × E => G q'.1 (q'.2, c)) (θ, z) := by
      intro c hc
      have hmem : ((θ, (z, c)) : Θ × (E × ℝ)) ∈ univ ×ˢ (Oz ×ˢ Ioo α β) := ⟨trivial, hq.1, hc⟩
      have hopen : IsOpen (univ ×ˢ (Oz ×ˢ Ioo α β) : Set (Θ × (E × ℝ))) :=
        isOpen_univ.prod (hO.prod isOpen_Ioo)
      have h1 := (hGc.continuousAt (hopen.mem_nhds hmem))
      have h2 : Continuous fun q' : Θ × E => ((q'.1, (q'.2, c)) : Θ × (E × ℝ)) :=
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      exact ContinuousAt.comp (g := fun q : Θ × (E × ℝ) => G q.1 q.2)
        (f := fun q' : Θ × E => ((q'.1, (q'.2, c)) : Θ × (E × ℝ))) h1 h2.continuousAt
    have ev1 := (hcont _ ha).eventually (gt_mem_nhds hneg)
    have ev2 := (hcont _ hb).eventually (lt_mem_nhds hposv)
    have ev3 : ∀ᶠ q' in 𝓝 ((θ, z) : Θ × E), q'.2 ∈ Oz :=
      continuous_snd.continuousAt.eventually (hO.mem_nhds hq.1)
    filter_upwards [ev1, ev2, ev3] with q' h1 h2 h3
    -- the intermediate value theorem gives a zero in `(h₀ - ε, h₀ + ε)`
    have hsub : Icc (h₀ - ε) (h₀ + ε) ⊆ Ioo α β := fun x hx =>
      ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hcG : ContinuousOn (fun h => G q'.1 (q'.2, h)) (Icc (h₀ - ε) (h₀ + ε)) := by
      intro x hx
      exact (hasDerivAt_phase hO (hG1 q'.1) h3 (hsub hx)).continuousAt.continuousWithinAt
    obtain ⟨hz, hzmem, hz0⟩ := intermediate_value_Ioo (by linarith) hcG ⟨h1, h2⟩
    obtain ⟨-, huniq'⟩ := constraint_graph hO (hG1 q'.1) (hpos q'.1)
    have hzI : hz ∈ Ioo α β := hsub (Ioo_subset_Icc_self hzmem)
    obtain ⟨hs, he⟩ := huniq' q'.2 h3 hz hzI hz0
    refine ⟨hs, ?_⟩
    rw [← he, abs_lt]
    constructor <;> linarith [hzmem.1, hzmem.2]
  refine ⟨isOpen_iff_mem_nhds.mpr fun q hq => (key q hq 1 one_pos).mono fun q' h => h.1, ?_⟩
  intro q hq
  have hca : ContinuousAt (fun q : Θ × E => phaseOf Oz α β (G q.1) q.2) q := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [key q hq δ hδ] with q' h
    rw [Real.dist_eq]; exact h.2
  exact hca.continuousWithinAt

/-- **Proposition `rc9:chart` (b), (d), (e) for the parametrized constrained chart system.** For
data `G`, `Φ` jointly continuous in `(θ, z, h)` and, for each parameter `θ`, `C¹` in `(z, h)` on
`O_z × I` with `∂_hG > 0`, and a continuous initial state `(z₀(θ), h₀(θ))` on the constraint, the
maximal chart trajectories `y(·; θ) = (z, h)` exist (with uniqueness, maximality and the
continuation criterion), the domain `𝒟 = {(θ, s) : s ∈ J(θ)}` is relatively open in `Θ × [s₀, ∞)`,
and `(θ, s) ↦ y(s; θ)` is continuous on `𝒟`. -/
theorem chart_param_flow [ProperSpace E] (hO : IsOpen Oz) {G : Θ → E × ℝ → ℝ}
    {Φ : Θ → E × ℝ → E}
    (hGc : ContinuousOn (fun q : Θ × (E × ℝ) => G q.1 q.2) (univ ×ˢ (Oz ×ˢ Ioo α β)))
    (hG1 : ∀ θ, ContDiffOn ℝ 1 (G θ) (Oz ×ˢ Ioo α β))
    (hpos : ∀ θ, ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase (G θ) p)
    (hΦc : ContinuousOn (fun q : Θ × (E × ℝ) => Φ q.1 q.2) (univ ×ˢ (Oz ×ˢ Ioo α β)))
    (hΦ1 : ∀ θ, ContDiffOn ℝ 1 (Φ θ) (Oz ×ˢ Ioo α β))
    {z₀ : Θ → E} (hz₀c : Continuous z₀) {h₀ : Θ → ℝ} (hz₀ : ∀ θ, z₀ θ ∈ Oz)
    (hh₀ : ∀ θ, h₀ θ ∈ Ioo α β) (hG₀ : ∀ θ, G θ (z₀ θ, h₀ θ) = 0) (s₀ : ℝ) :
    ∃ (J : Θ → Set ℝ) (z : Θ → ℝ → E) (h : Θ → ℝ → ℝ),
      (∀ θ, s₀ ∈ J θ ∧ (∀ s ∈ J θ, s₀ ≤ s) ∧ (∀ s ∈ J θ, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J θ) ∧
        (∀ s ∈ J θ, ∃ s' ∈ J θ, s < s') ∧ z θ s₀ = z₀ θ ∧ h θ s₀ = h₀ θ ∧
        (∀ s ∈ J θ, IsChartTraj (Φ θ) (G θ) Oz α β s₀ s (z θ) (h θ)) ∧
        (∀ (T : ℝ) (z' : ℝ → E) (h' : ℝ → ℝ), s₀ ≤ T → z' s₀ = z₀ θ →
          IsChartTraj (Φ θ) (G θ) Oz α β s₀ T z' h' →
            T ∈ J θ ∧ EqOn z' (z θ) (Icc s₀ T) ∧ EqOn h' (h θ) (Icc s₀ T)) ∧
        (∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J θ → ∀ K : Set (E × ℝ), IsCompact K →
          K ⊆ Oz ×ˢ Ioo α β → (∀ s ∈ Ico s₀ s₁, (z θ s, h θ s) ∈ K) → s₁ ∈ J θ)) ∧
      (∀ p : Θ × ℝ, p.2 ∈ J p.1 → ∃ N ∈ 𝓝 p, ∀ q ∈ N, s₀ ≤ q.2 → q.2 ∈ J q.1) ∧
      ContinuousOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2)) {p | p.2 ∈ J p.1} := by
  obtain ⟨hWo, hψc⟩ := param_constraint hO hGc hG1 hpos
  set W := {q : Θ × E | q.2 ∈ solvSet Oz α β (G q.1)} with hW
  set Ψ : Θ → E → E := fun θ y => reducedField (Φ θ) Oz α β (G θ) y with hΨ
  have hΨc : ContinuousOn (fun q : Θ × E => Ψ q.1 q.2) W := by
    have hmaps : MapsTo (fun q : Θ × E => ((q.1, (q.2, phaseOf Oz α β (G q.1) q.2)) : Θ × (E × ℝ)))
        W (univ ×ˢ (Oz ×ˢ Ioo α β)) := by
      intro q hq
      exact ⟨trivial, hq.1, ((constraint_graph hO (hG1 q.1) (hpos q.1)).1 q.2 hq).1⟩
    have hc : ContinuousOn (fun q : Θ × E =>
        ((q.1, (q.2, phaseOf Oz α β (G q.1) q.2)) : Θ × (E × ℝ))) W :=
      continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hψc)
    exact hΦc.comp hc hmaps
  have hΨl : ∀ θ, LocallyLipschitzOn {y | (θ, y) ∈ W} (Ψ θ) := by
    intro θ
    obtain ⟨hDo, hψ1⟩ := constraint_contDiff hO (hG1 θ) (hpos θ)
    have hmaps : MapsTo (fun y => (y, phaseOf Oz α β (G θ) y)) (solvSet Oz α β (G θ))
        (Oz ×ˢ Ioo α β) := fun y hy =>
      ⟨hy.1, ((constraint_graph hO (hG1 θ) (hpos θ)).1 y hy).1⟩
    exact locallyLipschitzOn_of_contDiffOn hDo ((hΦ1 θ).comp (contDiffOn_id.prodMk hψ1) hmaps)
  have hy₀ : ∀ θ, (θ, z₀ θ) ∈ W := fun θ =>
    ((constraint_graph hO (hG1 θ) (hpos θ)).2 (z₀ θ) (hz₀ θ) (h₀ θ) (hh₀ θ) (hG₀ θ)).1
  obtain ⟨J, sol, hper, hrel, hcontsol⟩ := ode_param_flow hWo hΨc hΨl hy₀ hz₀c s₀
  refine ⟨J, sol, fun θ s => phaseOf Oz α β (G θ) (sol θ s), fun θ => ?_, hrel, ?_⟩
  · obtain ⟨hspec, huniq⟩ := constraint_graph hO (hG1 θ) (hpos θ)
    obtain ⟨hJ0, hJlow, hJdown, hJopen, hz0, hsol, hmax, hcont⟩ := hper θ
    obtain ⟨-, hh₀ψ⟩ := huniq (z₀ θ) (hz₀ θ) (h₀ θ) (hh₀ θ) (hG₀ θ)
    refine ⟨hJ0, hJlow, hJdown, hJopen, hz0, ?_, ?_, ?_, ?_⟩
    · show phaseOf Oz α β (G θ) (sol θ s₀) = h₀ θ
      rw [hz0]; exact hh₀ψ.symm
    · intro s hs
      exact (chart_iff_reduced hO (hG1 θ) (hpos θ)).mpr ⟨hsol s hs, fun _ _ => rfl⟩
    · intro T z' h' hT hz' hc
      obtain ⟨hsol', hh'⟩ := (chart_iff_reduced hO (hG1 θ) (hpos θ)).mp hc
      obtain ⟨hTJ, heq⟩ := hmax T z' hT hz' hsol'
      refine ⟨hTJ, heq, fun s hs => ?_⟩
      show h' s = phaseOf Oz α β (G θ) (sol θ s)
      rw [hh' s hs, heq hs]
    · intro s₁ hs₁ hJs K hK hKO hzK
      have hGc' : ContinuousOn (G θ) K := (hG1 θ).continuousOn.mono hKO
      have hK0 : IsClosed (K ∩ G θ ⁻¹' {0}) :=
        hGc'.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
      have hK0c : IsCompact (K ∩ G θ ⁻¹' {0}) := hK.of_isClosed_subset hK0 inter_subset_left
      have hK'c : IsCompact (Prod.fst '' (K ∩ G θ ⁻¹' {0})) := hK0c.image continuous_fst
      have hK'D : Prod.fst '' (K ∩ G θ ⁻¹' {0}) ⊆ {y | (θ, y) ∈ W} := by
        rintro _ ⟨p, ⟨hpK, hp0⟩, rfl⟩
        exact ⟨(hKO hpK).1, p.2, (hKO hpK).2, hp0⟩
      refine hcont s₁ hs₁ hJs _ hK'c hK'D fun s hs => ?_
      have hzD : sol θ s ∈ solvSet Oz α β (G θ) :=
        ((hsol s (hJs hs)) s ⟨hJlow s (hJs hs), le_rfl⟩).1
      exact ⟨(sol θ s, phaseOf Oz α β (G θ) (sol θ s)), ⟨hzK s hs, (hspec (sol θ s) hzD).2⟩, rfl⟩
  · have hmaps : MapsTo (fun p : Θ × ℝ => (p.1, sol p.1 p.2)) {p | p.2 ∈ J p.1} W := by
      intro p hp
      exact ((hper p.1).2.2.2.2.2.1 p.2 hp p.2 ⟨(hper p.1).2.1 p.2 hp, le_rfl⟩).1
    have hc1 : ContinuousOn (fun p : Θ × ℝ => (p.1, sol p.1 p.2)) {p | p.2 ∈ J p.1} :=
      continuous_fst.continuousOn.prodMk hcontsol
    exact hcontsol.prodMk (hψc.comp hc1 hmaps)


end ParamChart

end ThermoBlowup
