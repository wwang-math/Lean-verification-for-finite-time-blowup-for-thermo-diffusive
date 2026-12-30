/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 9): Propositions `rc9:chart` (#72) and `rc9:cont` (#73)

This file proves the repaired (primed) statements in `ThermoBlowup/DynStmtR6.lean` for:
* **#72 `rc9:chart`** (`rc9_chart_statement'`, paper line 30263) — plus standalone
  `rc9_chart_part_a_of` proving Proposition `rc9:chart` part `(a)` on `𝒰_θ`;
* **#73 `rc9:cont`** (`rc9_cont_statement'`, paper line 30366).

Key genuine theorems proved unconditionally in this file:
1. `chart_param_flow_open`: general parametric DAE existence, uniqueness, maximality, continuation
   criterion, relative openness, and joint continuity on an arbitrary parameter-dependent open
   domain `Ω ⊆ Θ × (E × ℝ)` with `∂_h G > 0`, proved by local box capture + `ChartDAE.chart_maximal`
   + finite-chain induction calling `ChartDAE.chart_param_flow` on each step.
2. `beta_ch_exists_of_mu`: constructs `β_ch > max βmin 1` satisfying both defining inequalities
   `2 𝒲̇(β) ≤ p B` and `p B μ ≤ a` uniformly on `K ∈ [K_- / 4, 2 K_+]` plus the `log 2` integral
   threshold (`K_lower_bound_of_ode`) giving `K₀ / 2 < K(t) ≤ K₀` in continuation criterion `(d)`.
3. `rc9_chart_part_a_of`: proves Proposition `rc9:chart` part `(a)` (`C¹` regularity of `(G, Φ)`
   with reflection extension for `τ < 0` via `RC9Closure.reflection_extension`, and exact formula
   `∂_h G = dPhaseG` via `RC9Closure.dhG_formula`).
4. `continuousOn_sSup_Icc_moving`, `continuousOn_xNorm_of_dominated`, and
   `continuousOn_x2Norm_of_dominated`: unconditional continuity of moving-endpoint strip suprema
   and parameter-dependent Gaussian `L²` norms via dominated convergence.
-/
import ThermoBlowup.DynVIIC6
import ThermoBlowup.DynVIIC8
import ThermoBlowup.ChartDAE
import ThermoBlowup.RC9Closure

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal

namespace ThermoBlowup.Dyn.VIIC

/-! ### 1. General parametric DAE flow on a parameter-dependent open set `Ω ⊆ Θ × (E × ℝ)` -/

section OpenChartDAE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chart trajectory on `[s₀, T]` inside a general open set `U ⊆ E × ℝ`. -/
private def IsChartTrajOpen (Φ : E × ℝ → E) (G : E × ℝ → ℝ) (U : Set (E × ℝ)) (s₀ T : ℝ)
    (z : ℝ → E) (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Icc s₀ T) ∧
  ∀ s ∈ Icc s₀ T, (z s, h s) ∈ U ∧ G (z s, h s) = 0 ∧
    HasDerivWithinAt z (Φ (z s, h s)) (Icc s₀ T) s

private lemma IsChartTrajOpen.continuousOn_z {Φ : E × ℝ → E} {G : E × ℝ → ℝ} {U : Set (E × ℝ)}
    {s₀ T : ℝ} {z : ℝ → E} {h : ℝ → ℝ} (ht : IsChartTrajOpen Φ G U s₀ T z h) :
    ContinuousOn z (Icc s₀ T) :=
  fun s hs => (ht.2 s hs).2.2.continuousWithinAt

private lemma IsChartTrajOpen.mono {Φ : E × ℝ → E} {G : E × ℝ → ℝ} {U : Set (E × ℝ)}
    {s₀ T a b : ℝ} {z : ℝ → E} {h : ℝ → ℝ} (ht : IsChartTrajOpen Φ G U s₀ T z h)
    (hsub : Icc a b ⊆ Icc s₀ T) : IsChartTrajOpen Φ G U a b z h :=
  ⟨ht.1.mono hsub, fun s hs =>
    let h1 := ht.2 s (hsub hs)
    ⟨h1.1, h1.2.1, h1.2.2.mono hsub⟩⟩

private lemma IsChartTrajOpen.congr {Φ : E × ℝ → E} {G : E × ℝ → ℝ} {U : Set (E × ℝ)}
    {s₀ T : ℝ} {z z' : ℝ → E} {h h' : ℝ → ℝ} (ht : IsChartTrajOpen Φ G U s₀ T z h)
    (hz : EqOn z' z (Icc s₀ T)) (hh : EqOn h' h (Icc s₀ T)) :
    IsChartTrajOpen Φ G U s₀ T z' h' :=
  ⟨ht.1.congr hh, fun s hs => by
    rw [hz hs, hh hs]
    exact ⟨(ht.2 s hs).1, (ht.2 s hs).2.1, (ht.2 s hs).2.2.congr_of_mem hz hs⟩⟩

private lemma IsChartTrajOpen.glue {Φ : E × ℝ → E} {G : E × ℝ → ℝ} {U : Set (E × ℝ)}
    {s₀ T T' : ℝ} {z₁ z₂ : ℝ → E} {h₁ h₂ : ℝ → ℝ}
    (h1 : IsChartTrajOpen Φ G U s₀ T z₁ h₁) (h2 : IsChartTrajOpen Φ G U T T' z₂ h₂)
    (hT : s₀ ≤ T) (hT' : T ≤ T') (hz : z₂ T = z₁ T) (hh : h₂ T = h₁ T) :
    IsChartTrajOpen Φ G U s₀ T'
      (fun t => if t ≤ T then z₁ t else z₂ t)
      (fun t => if t ≤ T then h₁ t else h₂ t) := by
  set gz : ℝ → E := fun t => if t ≤ T then z₁ t else z₂ t
  set gh : ℝ → ℝ := fun t => if t ≤ T then h₁ t else h₂ t
  have hgz1 : EqOn gz z₁ (Icc s₀ T) := fun t ht => by simp only [gz, ht.2, ↓reduceIte]
  have hgz2 : EqOn gz z₂ (Icc T T') := fun t ht => by
    by_cases hle : t ≤ T
    · have e : t = T := le_antisymm hle ht.1
      simp only [gz, hle, ↓reduceIte]
      rw [e, hz]
    · simp only [gz, hle, ↓reduceIte]
  have hgh1 : EqOn gh h₁ (Icc s₀ T) := fun t ht => by simp only [gh, ht.2, ↓reduceIte]
  have hgh2 : EqOn gh h₂ (Icc T T') := fun t ht => by
    by_cases hle : t ≤ T
    · have e : t = T := le_antisymm hle ht.1
      simp only [gh, hle, ↓reduceIte]
      rw [e, hh]
    · simp only [gh, hle, ↓reduceIte]
  have hcont_h : ContinuousOn gh (Icc s₀ T') := by
    have hcl1 : ContinuousOn gh (Icc s₀ T) := h1.1.congr hgh1
    have hcl2 : ContinuousOn gh (Icc T T') := h2.1.congr hgh2
    rw [← Icc_union_Icc_eq_Icc hT hT']
    exact hcl1.union_of_isClosed hcl2 isClosed_Icc isClosed_Icc
  refine ⟨hcont_h, fun t ht => ?_⟩
  rcases le_total t T with htT | htT
  · have hm : t ∈ Icc s₀ T := ⟨ht.1, htT⟩
    refine ⟨by rw [hgz1 hm, hgh1 hm]; exact (h1.2 t hm).1,
      by rw [hgz1 hm, hgh1 hm]; exact (h1.2 t hm).2.1, ?_⟩
    have d1 : HasDerivWithinAt gz (Φ (gz t, gh t)) (Icc s₀ T) t := by
      rw [hgz1 hm, hgh1 hm]; exact (h1.2 t hm).2.2.congr_of_mem hgz1 hm
    rcases lt_or_eq_of_le htT with hlt | heq
    · exact d1.mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩)
    · have hm2 : t ∈ Icc T T' := ⟨heq.ge, heq ▸ hT'⟩
      have d2 : HasDerivWithinAt gz (Φ (gz t, gh t)) (Icc T T') t := by
        rw [hgz2 hm2, hgh2 hm2]; exact (h2.2 t hm2).2.2.congr_of_mem hgz2 hm2
      have du := d1.union d2
      rwa [Icc_union_Icc_eq_Icc hT hT'] at du
  · have hm : t ∈ Icc T T' := ⟨htT, ht.2⟩
    refine ⟨by rw [hgz2 hm, hgh2 hm]; exact (h2.2 t hm).1,
      by rw [hgz2 hm, hgh2 hm]; exact (h2.2 t hm).2.1, ?_⟩
    have d2 : HasDerivWithinAt gz (Φ (gz t, gh t)) (Icc T T') t := by
      rw [hgz2 hm, hgh2 hm]; exact (h2.2 t hm).2.2.congr_of_mem hgz2 hm
    rcases lt_or_eq_of_le htT with hlt | heq
    · exact d2.mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi T, isOpen_Ioi, hlt, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩)
    · have hm1 : t ∈ Icc s₀ T := ⟨heq ▸ hT, heq.ge⟩
      have d1 : HasDerivWithinAt gz (Φ (gz t, gh t)) (Icc s₀ T) t := by
        rw [hgz1 hm1, hgh1 hm1]; exact (h1.2 t hm1).2.2.congr_of_mem hgz1 hm1
      have du := d1.union d2
      rwa [Icc_union_Icc_eq_Icc hT hT'] at du

/-- From a product box `B ×ˢ Ioo α β ⊆ U`, `IsChartTraj` upgrades immediately to `IsChartTrajOpen`. -/
private lemma isChartTrajOpen_of_box [CompleteSpace E] {Φ : E × ℝ → E} {G : E × ℝ → ℝ}
    {U : Set (E × ℝ)} {Oz : Set E} {α β s₀ T : ℝ} {z : ℝ → E} {h : ℝ → ℝ}
    (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) (hbox : Oz ×ˢ Ioo α β ⊆ U)
    (ht : IsChartTraj Φ G Oz α β s₀ T z h) :
    IsChartTrajOpen Φ G U s₀ T z h := by
  obtain ⟨hsol, hh⟩ := (chart_iff_reduced hO hG hpos).mp ht
  obtain ⟨_, hψ1⟩ := constraint_contDiff hO hG hpos
  have hcont_h : ContinuousOn h (Icc s₀ T) :=
    (hψ1.continuousOn.comp hsol.continuousOn (fun s hs => (hsol s hs).1)).congr hh
  exact ⟨hcont_h, fun s hs => ⟨hbox ⟨(ht s hs).1, (ht s hs).2.1⟩, (ht s hs).2.2.1, (ht s hs).2.2.2⟩⟩

/-- Implicit phase derivative formula along any `IsChartTrajOpen` curve on `[s₀, T]`:
`h` is `C¹` on `[s₀, T]` and has derivative `-(fderiv G (z, h) (Φ(z, h), 0)) / ∂_h G(z, h)`. -/
private lemma phase_hasDerivWithinAt_of_open [CompleteSpace E] {Φ : E × ℝ → E} {G : E × ℝ → ℝ}
    {U : Set (E × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hpos : ∀ p ∈ U, 0 < dPhase G p)
    {s₀ T : ℝ} {z : ℝ → E} {h : ℝ → ℝ} (ht : IsChartTrajOpen Φ G U s₀ T z h)
    {t : ℝ} (hm : t ∈ Icc s₀ T) :
    HasDerivWithinAt h
      (-(fderiv ℝ G (z t, h t) (Φ (z t, h t), (0 : ℝ))) / dPhase G (z t, h t)) (Icc s₀ T) t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (z t, h t) (ht.2 t hm).1
  have hbox : ball (z t) r ×ˢ Ioo (h t - r) (h t + r) ⊆ U := by
    rintro ⟨z', h'⟩ ⟨hz', hh'⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (Metric.mem_ball.mp hz') ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hzc := ht.continuousOn_z t hm
  have hhc := ht.1 t hm
  have hev_z : ∀ᶠ s in 𝓝[Icc s₀ T] t, z s ∈ ball (z t) r :=
    hzc (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hev_h : ∀ᶠ s in 𝓝[Icc s₀ T] t, h s ∈ Ioo (h t - r) (h t + r) :=
    hhc (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  obtain ⟨hDo, hψ1⟩ := constraint_contDiff isOpen_ball (hG.mono hbox)
    (fun p hp => hpos p (hbox hp))
  obtain ⟨_, huniq⟩ := constraint_graph isOpen_ball (hG.mono hbox)
    (fun p hp => hpos p (hbox hp))
  have hev_eq : h =ᶠ[𝓝[Icc s₀ T] t] fun s =>
      phaseOf (ball (z t) r) (h t - r) (h t + r) G (z s) := by
    filter_upwards [hev_z, hev_h, self_mem_nhdsWithin] with s hzs hhs hs
    exact (huniq (z s) hzs (h s) hhs (ht.2 s hs).2.1).2
  have hzt_solv : z t ∈ solvSet (ball (z t) r) (h t - r) (h t + r) G :=
    ⟨mem_ball_self hr, h t, ⟨by linarith, by linarith⟩, (ht.2 t hm).2.1⟩
  have hψ_diff : DifferentiableAt ℝ
      (phaseOf (ball (z t) r) (h t - r) (h t + r) G) (z t) :=
    ((hψ1 (z t) hzt_solv).contDiffAt (hDo.mem_nhds hzt_solv)).differentiableAt (by norm_num)
  have hhd_raw : HasDerivWithinAt h
      (fderiv ℝ (phaseOf (ball (z t) r) (h t - r) (h t + r) G) (z t) (Φ (z t, h t)))
      (Icc s₀ T) t :=
    (hψ_diff.hasFDerivAt.comp_hasDerivWithinAt t (ht.2 t hm).2.2).congr_of_eventuallyEq
      hev_eq (huniq (z t) (mem_ball_self hr) (h t) ⟨by linarith, by linarith⟩
        (ht.2 t hm).2.1).2
  -- Compute the scalar derivative value via differentiating `s ↦ G (z s, h s) = 0`
  set h' : ℝ :=
    fderiv ℝ (phaseOf (ball (z t) r) (h t - r) (h t + r) G) (z t) (Φ (z t, h t))
  rcases eq_or_lt_of_le (hm.1.trans hm.2) with hdeg | hnondeg
  · -- Degenerate interval `s₀ = T`: any derivative value works on `{s₀}`
    have hsing : Icc s₀ T = {t} := by
      have : s₀ = t := le_antisymm hm.1 (hdeg ▸ hm.2)
      rw [← hdeg, this, Icc_self]
    rw [hsing, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
    exact tendsto_bot
  · have hG_diff : DifferentiableAt ℝ G (z t, h t) :=
      ((hG (z t, h t) (ht.2 t hm).1).contDiffAt (hU.mem_nhds (ht.2 t hm).1)).differentiableAt
        (by norm_num)
    have hcomp : HasDerivWithinAt (fun s => G (z s, h s))
        (fderiv ℝ G (z t, h t) (Φ (z t, h t), h')) (Icc s₀ T) t :=
      hG_diff.hasFDerivAt.comp_hasDerivWithinAt t ((ht.2 t hm).2.2.prodMk hhd_raw)
    have hzero : HasDerivWithinAt (fun s => G (z s, h s)) 0 (Icc s₀ T) t :=
      (hasDerivWithinAt_const t (Icc s₀ T) (0 : ℝ)).congr (fun s hs => (ht.2 s hs).2.1)
        (ht.2 t hm).2.1
    have hu : UniqueDiffWithinAt ℝ (Icc s₀ T) t := uniqueDiffOn_Icc hnondeg t hm
    have hsum0 : fderiv ℝ G (z t, h t) (Φ (z t, h t), h') = 0 :=
      (hcomp.derivWithin hu).symm.trans (hzero.derivWithin hu)
    have hsplit : (Φ (z t, h t), h') = (Φ (z t, h t), (0 : ℝ)) + h' • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hsum0
    have hd_pos : 0 < dPhase G (z t, h t) := hpos (z t, h t) (ht.2 t hm).1
    have hh'_eq : h' = -(fderiv ℝ G (z t, h t) (Φ (z t, h t), (0 : ℝ))) / dPhase G (z t, h t) := by
      unfold dPhase at hd_pos ⊢
      have hd_ne : fderiv ℝ G (z t, h t) ((0 : E), (1 : ℝ)) ≠ 0 := hd_pos.ne'
      rw [eq_div_iff hd_ne]
      linarith
    rwa [hh'_eq] at hhd_raw

/-- Global uniqueness of `IsChartTrajOpen` trajectories with the same initial state. -/
private lemma IsChartTrajOpen.unique [CompleteSpace E] {Φ : E × ℝ → E} {G : E × ℝ → ℝ}
    {U : Set (E × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hpos : ∀ p ∈ U, 0 < dPhase G p)
    (hΦ : ContDiffOn ℝ 1 Φ U) {s₀ T : ℝ} {z₁ z₂ : ℝ → E} {h₁ h₂ : ℝ → ℝ}
    (ht1 : IsChartTrajOpen Φ G U s₀ T z₁ h₁) (ht2 : IsChartTrajOpen Φ G U s₀ T z₂ h₂)
    (hz0 : z₁ s₀ = z₂ s₀) (hh0 : h₁ s₀ = h₂ s₀) :
    EqOn z₁ z₂ (Icc s₀ T) ∧ EqOn h₁ h₂ (Icc s₀ T) := by
  by_contra hne
  have hex : ∃ t ∈ Icc s₀ T, z₁ t ≠ z₂ t ∨ h₁ t ≠ h₂ t := by
    by_contra hall
    push Not at hall
    exact hne ⟨fun t ht => (hall t ht).1, fun t ht => (hall t ht).2⟩
  let S : Set ℝ := {t ∈ Icc s₀ T | z₁ t ≠ z₂ t ∨ h₁ t ≠ h₂ t}
  have hSne : S.Nonempty := hex
  have hSbdd : BddBelow S := ⟨s₀, fun t ht => ht.1.1⟩
  set tstar := sInf S
  have htstar_mem : tstar ∈ Icc s₀ T :=
    ⟨le_csInf hSne fun t ht => ht.1.1, csInf_le hSbdd hex.choose_spec |>.trans hex.choose_spec.1.2⟩
  have hagree_lt : ∀ t ∈ Ico s₀ tstar, z₁ t = z₂ t ∧ h₁ t = h₂ t := by
    intro t ht
    by_contra hbad
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans htstar_mem.2⟩, not_and_or.mp hbad⟩
    exact not_le_of_gt ht.2 (csInf_le hSbdd htS)
  have hagree_at : z₁ tstar = z₂ tstar ∧ h₁ tstar = h₂ tstar := by
    rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos_t
    · rw [← h0]; exact ⟨hz0, hh0⟩
    · have hnhds : (𝓝[<] tstar).NeBot := nhdsLT_neBot tstar
      have hev_ico : ∀ᶠ t in 𝓝[<] tstar, t ∈ Ico s₀ tstar :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hpos_t) fun t ht => ⟨ht.1.le, ht.2⟩
      have hsub_ico : Ioo s₀ tstar ⊆ Icc s₀ T := fun t ht =>
        ⟨ht.1.le, ht.2.le.trans htstar_mem.2⟩
      have hle_nhds : 𝓝[<] tstar ≤ 𝓝[Icc s₀ T] tstar :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hpos_t) hsub_ico)
      have hz1t : Tendsto z₁ (𝓝[<] tstar) (𝓝 (z₁ tstar)) :=
        (ht1.continuousOn_z tstar htstar_mem).mono_left hle_nhds
      have hz2t : Tendsto z₂ (𝓝[<] tstar) (𝓝 (z₂ tstar)) :=
        (ht2.continuousOn_z tstar htstar_mem).mono_left hle_nhds
      have hh1t : Tendsto h₁ (𝓝[<] tstar) (𝓝 (h₁ tstar)) :=
        (ht1.1 tstar htstar_mem).mono_left hle_nhds
      have hh2t : Tendsto h₂ (𝓝[<] tstar) (𝓝 (h₂ tstar)) :=
        (ht2.1 tstar htstar_mem).mono_left hle_nhds
      exact ⟨tendsto_nhds_unique hz1t (hz2t.congr' (hev_ico.mono fun t ht => (hagree_lt t ht).1.symm)),
        tendsto_nhds_unique hh1t (hh2t.congr' (hev_ico.mono fun t ht => (hagree_lt t ht).2.symm))⟩
  -- Box capture around `(z₁ tstar, h₁ tstar)` gives agreement on `[tstar, min T (tstar + δ)]`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (z₁ tstar, h₁ tstar) (ht1.2 tstar htstar_mem).1
  have hbox : ball (z₁ tstar) r ×ˢ Ioo (h₁ tstar - r) (h₁ tstar + r) ⊆ U := by
    rintro ⟨z', h'⟩ ⟨hz', hh'⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (Metric.mem_ball.mp hz') ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hev1 : {s | z₁ s ∈ ball (z₁ tstar) r ∧ h₁ s ∈ Ioo (h₁ tstar - r) (h₁ tstar + r)} ∈
      𝓝[Icc s₀ T] tstar := by
    have h1m : z₁ ⁻¹' ball (z₁ tstar) r ∈ 𝓝[Icc s₀ T] tstar :=
      (ht1.continuousOn_z tstar htstar_mem) (isOpen_ball.mem_nhds (mem_ball_self hr))
    have h2m : h₁ ⁻¹' Ioo (h₁ tstar - r) (h₁ tstar + r) ∈ 𝓝[Icc s₀ T] tstar :=
      (ht1.1 tstar htstar_mem) (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    exact inter_mem h1m h2m
  have hev2 : {s | z₂ s ∈ ball (z₁ tstar) r ∧ h₂ s ∈ Ioo (h₁ tstar - r) (h₁ tstar + r)} ∈
      𝓝[Icc s₀ T] tstar := by
    have hzc2 : ContinuousWithinAt z₂ (Icc s₀ T) tstar := ht2.continuousOn_z tstar htstar_mem
    have hhc2 : ContinuousWithinAt h₂ (Icc s₀ T) tstar := ht2.1 tstar htstar_mem
    have hb1 : ball (z₁ tstar) r ∈ 𝓝 (z₂ tstar) := by
      rw [← hagree_at.1]; exact isOpen_ball.mem_nhds (mem_ball_self hr)
    have hb2 : Ioo (h₁ tstar - r) (h₁ tstar + r) ∈ 𝓝 (h₂ tstar) := by
      rw [← hagree_at.2]; exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have h1m : z₂ ⁻¹' ball (z₁ tstar) r ∈ 𝓝[Icc s₀ T] tstar := hzc2 hb1
    have h2m : h₂ ⁻¹' Ioo (h₁ tstar - r) (h₁ tstar + r) ∈ 𝓝[Icc s₀ T] tstar := hhc2 hb2
    exact inter_mem h1m h2m
  obtain ⟨δ, hδ, hδ_in⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hev1 hev2)
  set T' := min T (tstar + δ / 2)
  have hsub' : Icc tstar T' ⊆ Icc s₀ T := fun s hs =>
    ⟨htstar_mem.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdist_sub : ∀ s ∈ Icc tstar T', s ∈ ball tstar δ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have : s ≤ tstar + δ / 2 := hs.2.trans (min_le_right _ _)
    linarith
  have hc1 : IsChartTraj Φ G (ball (z₁ tstar) r) (h₁ tstar - r) (h₁ tstar + r) tstar T'
      z₁ h₁ := fun s hs =>
    let hm := (hδ_in ⟨hdist_sub s hs, hsub' hs⟩).1
    ⟨hm.1, hm.2, (ht1.2 s (hsub' hs)).2.1, (ht1.2 s (hsub' hs)).2.2.mono hsub'⟩
  have hc2 : IsChartTraj Φ G (ball (z₁ tstar) r) (h₁ tstar - r) (h₁ tstar + r) tstar T'
      z₂ h₂ := fun s hs =>
    let hm := (hδ_in ⟨hdist_sub s hs, hsub' hs⟩).2
    ⟨hm.1, hm.2, (ht2.2 s (hsub' hs)).2.1, (ht2.2 s (hsub' hs)).2.2.mono hsub'⟩
  obtain ⟨hsol1, hh1⟩ := (chart_iff_reduced isOpen_ball (hG.mono hbox)
    (fun p hp => hpos p (hbox hp))).mp hc1
  obtain ⟨hsol2, hh2⟩ := (chart_iff_reduced isOpen_ball (hG.mono hbox)
    (fun p hp => hpos p (hbox hp))).mp hc2
  obtain ⟨hDo, hψ1⟩ := constraint_contDiff isOpen_ball (hG.mono hbox)
    (fun p hp => hpos p (hbox hp))
  have hΨl : LocallyLipschitzOn
      (solvSet (ball (z₁ tstar) r) (h₁ tstar - r) (h₁ tstar + r) G)
      (reducedField Φ (ball (z₁ tstar) r) (h₁ tstar - r) (h₁ tstar + r) G) :=
    locallyLipschitzOn_of_contDiffOn hDo
      ((hΦ.mono hbox).comp (contDiffOn_id.prodMk hψ1) (fun y hy =>
        ⟨hy.1, ((constraint_graph isOpen_ball (hG.mono hbox)
          (fun p hp => hpos p (hbox hp))).1 y hy).1⟩))
  have heqz := hsol1.unique hΨl hsol2 hagree_at.1
  have heqh : EqOn h₁ h₂ (Icc tstar T') := fun s hs => by
    rw [hh1 s hs, hh2 s hs, heqz hs]
  rcases eq_or_lt_of_le htstar_mem.2 with hT_eq | ht_lt_T
  · -- `tstar = T`: then `z₁ = z₂` and `h₁ = h₂` on `[s₀, T]`, contradicting `hne`
    apply hne
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases eq_or_lt_of_le (hT_eq ▸ ht.2) with rfl | hlt
      · exact hagree_at.1
      · exact (hagree_lt t ⟨ht.1, hlt⟩).1
    · rcases eq_or_lt_of_le (hT_eq ▸ ht.2) with rfl | hlt
      · exact hagree_at.2
      · exact (hagree_lt t ⟨ht.1, hlt⟩).2
  · have ht_lt_T' : tstar < T' := lt_min ht_lt_T (by linarith)
    have hle_T' : T' ≤ tstar := le_csInf hSne fun t ht => by
      by_contra hlt
      push Not at hlt
      rcases lt_or_ge t tstar with h1 | h2
      · exact ht.2.elim (fun hz => hz (hagree_lt t ⟨ht.1.1, h1⟩).1)
          (fun hh => hh (hagree_lt t ⟨ht.1.1, h1⟩).2)
      · exact ht.2.elim (fun hz => hz (heqz ⟨h2, hlt.le⟩))
          (fun hh => hh (heqh ⟨h2, hlt.le⟩))
    linarith

/-- Single-parameter maximal chart trajectory and continuation criterion on a general open set
`U ⊆ E × ℝ` with `∂_h G > 0`. -/
private theorem chart_maximal_open [CompleteSpace E] [ProperSpace E] {Φ : E × ℝ → E} {G : E × ℝ → ℝ}
    {U : Set (E × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hpos : ∀ p ∈ U, 0 < dPhase G p)
    (hΦ : ContDiffOn ℝ 1 Φ U) {z₀ : E} {h₀ : ℝ} (hy₀ : (z₀, h₀) ∈ U) (hG₀ : G (z₀, h₀) = 0)
    (s₀ : ℝ) :
    ∃ (J : Set ℝ) (z : ℝ → E) (h : ℝ → ℝ),
      s₀ ∈ J ∧ (∀ s ∈ J, s₀ ≤ s) ∧ (∀ s ∈ J, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J) ∧
      (∀ s ∈ J, ∃ s' ∈ J, s < s') ∧ z s₀ = z₀ ∧ h s₀ = h₀ ∧
      (∀ s ∈ J, IsChartTrajOpen Φ G U s₀ s z h) ∧
      (∀ (T : ℝ) (z' : ℝ → E) (h' : ℝ → ℝ), s₀ ≤ T → z' s₀ = z₀ → h' s₀ = h₀ →
        IsChartTrajOpen Φ G U s₀ T z' h' → T ∈ J ∧ EqOn z' z (Icc s₀ T) ∧ EqOn h' h (Icc s₀ T)) ∧
      (∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J → ∀ K : Set (E × ℝ), IsCompact K → K ⊆ U →
        (∀ s ∈ Ico s₀ s₁, (z s, h s) ∈ K) → s₁ ∈ J) := by
  classical
  -- Local existence from any `(z₁, h₁) ∈ U` with `G (z₁, h₁) = 0`
  have hloc_ex : ∀ (z₁ : E) (h₁ : ℝ), (z₁, h₁) ∈ U → G (z₁, h₁) = 0 → ∀ t₁ : ℝ,
      ∃ δ > 0, ∃ z' h', z' t₁ = z₁ ∧ h' t₁ = h₁ ∧ IsChartTrajOpen Φ G U t₁ (t₁ + δ) z' h' := by
    intro z₁ h₁ hmem hG1 t₁
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (z₁, h₁) hmem
    have hbox : ball z₁ r ×ˢ Ioo (h₁ - r) (h₁ + r) ⊆ U := by
      rintro ⟨z', h'⟩ ⟨hz', hh'⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt (Metric.mem_ball.mp hz') ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
    obtain ⟨Jl, zl, hl, hJ0, _, _, hJopen, hz0, hh0, hsol, _, _⟩ :=
      chart_maximal isOpen_ball (hG.mono hbox) (fun p hp => hpos p (hbox hp))
        (hΦ.mono hbox) (mem_ball_self hr) ⟨by linarith, by linarith⟩ hG1 t₁
    obtain ⟨t₂, ht₂J, ht₁₂⟩ := hJopen t₁ hJ0
    refine ⟨t₂ - t₁, sub_pos.mpr ht₁₂, zl, hl, hz0, hh0, ?_⟩
    rw [add_sub_cancel]
    exact isChartTrajOpen_of_box isOpen_ball (hG.mono hbox) (fun p hp => hpos p (hbox hp))
      hbox (hsol t₂ ht₂J)
  set A : Set ℝ :=
    {T | s₀ ≤ T ∧ ∃ z h, z s₀ = z₀ ∧ h s₀ = h₀ ∧ IsChartTrajOpen Φ G U s₀ T z h}
  have hAex : ∀ T ∈ A, ∃ p : (ℝ → E) × (ℝ → ℝ),
      p.1 s₀ = z₀ ∧ p.2 s₀ = h₀ ∧ IsChartTrajOpen Φ G U s₀ T p.1 p.2 := fun T hT =>
    let ⟨z, h, h1, h2, h3⟩ := hT.2; ⟨(z, h), h1, h2, h3⟩
  choose! sol hsol_z0 hsol_h0 hsol using hAex
  have hcons : ∀ T ∈ A, ∀ T' ∈ A, ∀ t ∈ Icc s₀ (min T T'),
      (sol T).1 t = (sol T').1 t ∧ (sol T).2 t = (sol T').2 t := by
    intro T hT T' hT' t ht
    have h1 := (hsol T hT).mono (Icc_subset_Icc_right (min_le_left T T'))
    have h2 := (hsol T' hT').mono (Icc_subset_Icc_right (min_le_right T T'))
    have hu := h1.unique hU hG hpos hΦ h2 ((hsol_z0 T hT).trans (hsol_z0 T' hT').symm)
      ((hsol_h0 T hT).trans (hsol_h0 T' hT').symm)
    exact ⟨hu.1 ht, hu.2 ht⟩
  have hdown : ∀ T ∈ A, ∀ s, s₀ ≤ s → s ≤ T → s ∈ A := fun T hT s hs1 hs2 =>
    ⟨hs1, (sol T).1, (sol T).2, hsol_z0 T hT, hsol_h0 T hT,
      (hsol T hT).mono (Icc_subset_Icc_right hs2)⟩
  have hs₀A : s₀ ∈ A := by
    obtain ⟨δ, hδ, z', h', hz', hh', htr⟩ := hloc_ex z₀ h₀ hy₀ hG₀ s₀
    exact ⟨le_rfl, z', h', hz', hh', htr.mono (Icc_subset_Icc_right (by linarith))⟩
  have hext : ∀ T ∈ A, ∃ T' ∈ A, T < T' := by
    intro T hT
    have hTm := (hsol T hT).2 T ⟨hT.1, le_rfl⟩
    obtain ⟨δ, hδ, z', h', hz', hh', htr⟩ := hloc_ex _ _ hTm.1 hTm.2.1 T
    have hg := (hsol T hT).glue htr hT.1 (by linarith) hz' hh'
    refine ⟨T + δ, ⟨by linarith [hT.1], _, _, ?_, ?_, hg⟩, by linarith⟩
    · simp only [hT.1, ↓reduceIte]; exact hsol_z0 T hT
    · simp only [hT.1, ↓reduceIte]; exact hsol_h0 T hT
  set z : ℝ → E := fun t => (sol t).1 t
  set h : ℝ → ℝ := fun t => (sol t).2 t
  have hagree : ∀ T ∈ A, EqOn z (sol T).1 (Icc s₀ T) ∧ EqOn h (sol T).2 (Icc s₀ T) := by
    intro T hT
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · exact (hcons t (hdown T hT t ht.1 ht.2) T hT t ⟨ht.1, le_min le_rfl ht.2⟩).1
    · exact (hcons t (hdown T hT t ht.1 ht.2) T hT t ⟨ht.1, le_min le_rfl ht.2⟩).2
  have htr_all : ∀ s ∈ A, IsChartTrajOpen Φ G U s₀ s z h := fun s hs =>
    (hsol s hs).congr (hagree s hs).1 (hagree s hs).2
  refine ⟨A, z, h, hs₀A, fun s hs => hs.1, hdown, hext, hsol_z0 s₀ hs₀A, hsol_h0 s₀ hs₀A,
    htr_all, ?_, ?_⟩
  · intro T z' h' hT hz' hh' htr'
    have hTA : T ∈ A := ⟨hT, z', h', hz', hh', htr'⟩
    have hu := htr'.unique hU hG hpos hΦ (htr_all T hTA)
      (hz'.trans (hsol_z0 s₀ hs₀A).symm) (hh'.trans (hsol_h0 s₀ hs₀A).symm)
    exact ⟨hTA, hu.1, hu.2⟩
  · -- Continuation criterion via bounded derivatives on compact `K ⊆ U` + local `chart_maximal`
    intro s₁ hs₁ hJ K hK hKU hmemK
    have hfG_cont : ContinuousOn (fderiv ℝ G) U :=
      (hG.continuousOn_fderiv_of_isOpen hU le_rfl)
    have hΦ_cont : ContinuousOn Φ U := hΦ.continuousOn
    have hdG_cont : ContinuousOn (dPhase G) U := by
      unfold dPhase
      have hev : Continuous (fun L : (E × ℝ) →L[ℝ] ℝ => L ((0 : E), (1 : ℝ))) :=
        ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ)) |>.continuous
      exact hev.comp_continuousOn hfG_cont
    have hφh_cont : ContinuousOn
        (fun p : E × ℝ => -(fderiv ℝ G p (Φ p, (0 : ℝ))) / dPhase G p) U := by
      have hnum : ContinuousOn (fun p : E × ℝ => fderiv ℝ G p (Φ p, (0 : ℝ))) U := by
        exact hfG_cont.clm_apply (hΦ_cont.prodMk continuousOn_const)
      exact hnum.neg.div hdG_cont (fun p hp => (hpos p hp).ne')
    obtain ⟨Mz, hMz⟩ := hK.exists_bound_of_continuousOn (hΦ_cont.mono hKU)
    obtain ⟨Mh, hMh⟩ := hK.exists_bound_of_continuousOn (hφh_cont.mono hKU)
    set M : ℝ := max (max Mz 0) (max Mh 0)
    have hM0 : 0 ≤ M := le_trans (le_max_right Mz 0) (le_max_left _ _)
    have hlip : ∀ a b, s₀ ≤ a → a ≤ b → b < s₁ →
        ‖z b - z a‖ ≤ M * (b - a) ∧ |h b - h a| ≤ M * (b - a) := by
      intro a b ha hab hbs
      have htrb := htr_all b (hJ ⟨ha.trans hab, hbs⟩)
      have hsub : Icc a b ⊆ Icc s₀ b := Icc_subset_Icc_left ha
      have hz_mv : ‖z b - z a‖ ≤ M * ‖b - a‖ := by
        refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht => (htrb.2 t (hsub ht)).2.2.mono hsub) (fun t ht => ?_)
          ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        have htb : t < s₁ := lt_of_le_of_lt ht.2 hbs
        exact (hMz _ (hmemK t ⟨ha.trans ht.1, htb⟩)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      have hh_mv : ‖h b - h a‖ ≤ M * ‖b - a‖ := by
        refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht => (phase_hasDerivWithinAt_of_open hU hG hpos htrb (hsub ht)).mono hsub)
          (fun t ht => ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        have htb : t < s₁ := lt_of_le_of_lt ht.2 hbs
        exact (hMh _ (hmemK t ⟨ha.trans ht.1, htb⟩)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hba : ‖b - a‖ = b - a := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
      rw [hba] at hz_mv hh_mv
      exact ⟨hz_mv, by rwa [Real.norm_eq_abs] at hh_mv⟩
    -- Limit `(z₁, h₁) ∈ K` as `s ↑ s₁` by Cauchyness + compactness of `K`
    have hpair_lip : ∀ a b, s₀ ≤ a → a ≤ b → b < s₁ →
        dist (z b, h b) (z a, h a) ≤ M * (b - a) := by
      intro a b ha hab hbs
      have hl := hlip a b ha hab hbs
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
      exact max_le hl.1 hl.2
    have hcauchy : CauchySeq (fun n : ℕ => (z (s₁ - (s₁ - s₀) / (n + 2)),
        h (s₁ - (s₁ - s₀) / (n + 2)))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((M + 1) * (s₁ - s₀) / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      set sm := s₁ - (s₁ - s₀) / (m + 2)
      set sn := s₁ - (s₁ - s₀) / (n + 2)
      have hpos_d : 0 < s₁ - s₀ := sub_pos.mpr hs₁
      have hm_mem : sm ∈ Ico s₀ s₁ := by
        have h2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
        have hd : (s₁ - s₀) / ((m : ℝ) + 2) ≤ s₁ - s₀ := div_le_self hpos_d.le h2
        exact ⟨by dsimp [sm]; linarith, by dsimp [sm]; linarith [div_pos hpos_d (by positivity : (0 : ℝ) < (m : ℝ) + 2)]⟩
      have hn_mem : sn ∈ Ico s₀ s₁ := by
        have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        have hd : (s₁ - s₀) / ((n : ℝ) + 2) ≤ s₁ - s₀ := div_le_self hpos_d.le h2
        exact ⟨by dsimp [sn]; linarith, by dsimp [sn]; linarith [div_pos hpos_d (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
      have hdiff : |sm - sn| ≤ (s₁ - s₀) / ((N : ℝ) + 2) := by
        have hmN : (N : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hm 2
        have hnN : (N : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hn 2
        have h1 : (s₁ - s₀) / ((m : ℝ) + 2) ≤ (s₁ - s₀) / ((N : ℝ) + 2) :=
          div_le_div_of_nonneg_left hpos_d.le (by positivity) hmN
        have h2 : (s₁ - s₀) / ((n : ℝ) + 2) ≤ (s₁ - s₀) / ((N : ℝ) + 2) :=
          div_le_div_of_nonneg_left hpos_d.le (by positivity) hnN
        have h1p : 0 ≤ (s₁ - s₀) / ((m : ℝ) + 2) := by positivity
        have h2p : 0 ≤ (s₁ - s₀) / ((n : ℝ) + 2) := by positivity
        rw [abs_le]
        constructor <;> dsimp [sm, sn] <;> linarith
      have hdist_le : dist (z sm, h sm) (z sn, h sn) ≤ M * |sm - sn| := by
        rcases le_total sm sn with hle | hle
        · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          exact hpair_lip sm sn hm_mem.1 hle hn_mem.2
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hpair_lip sn sm hn_mem.1 hle hm_mem.2
      have hbound : M * ((s₁ - s₀) / ((N : ℝ) + 2)) < ε := by
        have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have h1 : (M + 1) * (s₁ - s₀) < ε * ((N : ℝ) + 2) := by
          have := (div_lt_iff₀ hε).mp hN
          nlinarith
        have h2 : M * (s₁ - s₀) < ε * ((N : ℝ) + 2) := by nlinarith
        rw [← mul_div_assoc, div_lt_iff₀ hN_pos]
        exact h2
      exact lt_of_le_of_lt (hdist_le.trans (mul_le_mul_of_nonneg_left hdiff hM0)) hbound
    obtain ⟨p₁, hp₁_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hp₁K : p₁ ∈ K := by
      refine hK.isClosed.mem_of_tendsto hp₁_lim (Eventually.of_forall fun n => ?_)
      have hpos_d : 0 < s₁ - s₀ := sub_pos.mpr hs₁
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      exact hmemK _ ⟨by linarith [div_le_self hpos_d.le h2],
        by linarith [div_pos hpos_d (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hlim_all : Tendsto (fun s => (z s, h s)) (𝓝[<] s₁) (𝓝 p₁) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp₁_lim (ε / 2) (half_pos hε)
      set sN := s₁ - (s₁ - s₀) / ((N : ℝ) + 2)
      have hpos_d : 0 < s₁ - s₀ := sub_pos.mpr hs₁
      have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
      have hsN_mem : sN ∈ Ico s₀ s₁ :=
        ⟨by linarith [div_le_self hpos_d.le hN2],
         by linarith [div_pos hpos_d (by positivity : (0 : ℝ) < (N : ℝ) + 2)]⟩
      set δ := min (s₁ - sN) (ε / (2 * (M + 1)))
      have hδ : 0 < δ := lt_min (sub_pos.mpr hsN_mem.2) (by positivity)
      filter_upwards [Ioo_mem_nhdsLT (show max s₀ (s₁ - δ) < s₁ from
        max_lt hs₁ (by linarith))] with s hs
      have hs_ico : s ∈ Ico s₀ s₁ := ⟨(le_max_left _ _).trans hs.1.le, hs.2⟩
      -- Pick `n ≥ N` with `s < s_n < s₁`
      obtain ⟨n, hn⟩ := exists_nat_gt ((s₁ - s₀) / (s₁ - s))
      set m := max N n
      set sm := s₁ - (s₁ - s₀) / ((m : ℝ) + 2)
      have hm2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
      have hsm_mem : sm ∈ Ico s₀ s₁ :=
        ⟨by linarith [div_le_self hpos_d.le hm2],
         by linarith [div_pos hpos_d (by positivity : (0 : ℝ) < (m : ℝ) + 2)]⟩
      have hsm_gt : s < sm := by
        have hm1 : (s₁ - s₀) / (s₁ - s) < (m : ℝ) + 2 := by
          have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N n
          linarith
        have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hlt1 : (s₁ - s₀) < ((m : ℝ) + 2) * (s₁ - s) := (div_lt_iff₀ (sub_pos.mpr hs.2)).mp hm1
        have hlt2 : (s₁ - s₀) / ((m : ℝ) + 2) < s₁ - s := (div_lt_iff₀ hm_pos).mpr (by linarith)
        dsimp [sm]; linarith
      have h1 : dist (z s, h s) (z sm, h sm) ≤ M * (sm - s) := by
        rw [dist_comm]; exact hpair_lip s sm hs_ico.1 hsm_gt.le hsm_mem.2
      have h2 : sm - s < δ := by
        have hs_gt : s₁ - δ < s := lt_of_le_of_lt (le_max_right _ _) hs.1
        linarith [hsm_mem.2]
      have h3 : M * (sm - s) < ε / 2 := by
        have hδ2 : δ ≤ ε / (2 * (M + 1)) := min_le_right _ _
        have h4 : M * δ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hδ2 hM0
        have h5 : M * (ε / (2 * (M + 1))) < ε / 2 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))]
          nlinarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le hM0) (lt_of_le_of_lt h4 h5)
      have h4 : dist (z sm, h sm) p₁ < ε / 2 := hN m (le_max_left N n)
      calc dist (z s, h s) p₁ ≤ dist (z s, h s) (z sm, h sm) + dist (z sm, h sm) p₁ :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h3) h4
        _ = ε := add_halves ε
    -- Box around `p₁ ∈ K ⊆ U` and hand off to `chart_maximal`
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p₁ (hKU hp₁K)
    have hbox : ball p₁.1 r ×ˢ Ioo (p₁.2 - r) (p₁.2 + r) ⊆ U := by
      rintro ⟨z', h'⟩ ⟨hz', hh'⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt (Metric.mem_ball.mp hz') ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
    have hev_box := hlim_all.eventually (Metric.ball_mem_nhds p₁ (half_pos hr))
    obtain ⟨t₀, ht₀_lt, ht₀_in⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_box
    have ht₀' : t₀ < s₁ := Set.mem_Iio.mp ht₀_lt
    set t₁ := max s₀ ((t₀ + s₁) / 2)
    have ht₁_ico : t₁ ∈ Ico s₀ s₁ := ⟨le_max_left _ _, max_lt hs₁ (by linarith)⟩
    have ht₁_in : ∀ s ∈ Ico t₁ s₁, (z s, h s) ∈ closedBall p₁ (r / 2) := by
      intro s hs
      have hso : s ∈ Ioo t₀ s₁ := ⟨lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hs.1), hs.2⟩
      exact Metric.ball_subset_closedBall (ht₀_in hso)
    have hcb_sub : closedBall p₁ (r / 2) ⊆ ball p₁.1 r ×ˢ Ioo (p₁.2 - r) (p₁.2 + r) := by
      rintro ⟨z', h'⟩ hp
      rw [Metric.mem_closedBall, Prod.dist_eq] at hp
      have h1 : dist z' p₁.1 ≤ r / 2 := (le_max_left _ _).trans hp
      have h2 : |h' - p₁.2| ≤ r / 2 := by rw [← Real.dist_eq]; exact (le_max_right _ _).trans hp
      refine ⟨Metric.mem_ball.mpr (by linarith), ?_, ?_⟩
      · linarith [(abs_le.mp h2).1]
      · linarith [(abs_le.mp h2).2]
    have ht₁_mem := hcb_sub (ht₁_in t₁ ⟨le_rfl, ht₁_ico.2⟩)
    obtain ⟨Jl, zl, hl, hJl0, _, _, _, hzl0, hhl0, hsoll, hmaxl, hcontl⟩ :=
      chart_maximal isOpen_ball (hG.mono hbox) (fun p hp => hpos p (hbox hp))
        (hΦ.mono hbox) ht₁_mem.1 ht₁_mem.2 ((htr_all t₁ (hJ ht₁_ico)).2 t₁ ⟨ht₁_ico.1, le_rfl⟩).2.1 t₁
    have hloc_agree : ∀ s ∈ Ico t₁ s₁, s ∈ Jl ∧ zl s = z s ∧ hl s = h s := by
      intro s hs
      have htr_s := (htr_all s (hJ ⟨ht₁_ico.1.trans hs.1, hs.2⟩)).mono
        (Icc_subset_Icc_left ht₁_ico.1)
      have hcb_s : IsChartTraj Φ G (ball p₁.1 r) (p₁.2 - r) (p₁.2 + r) t₁ s z h :=
        fun r' hr' =>
          let hm := hcb_sub (ht₁_in r' ⟨hr'.1, lt_of_le_of_lt hr'.2 hs.2⟩)
          ⟨hm.1, hm.2, (htr_s.2 r' hr').2.1, (htr_s.2 r' hr').2.2⟩
      obtain ⟨hsJ, heqz, heqh⟩ := hmaxl s z h hs.1 rfl hcb_s
      exact ⟨hsJ, (heqz ⟨hs.1, le_rfl⟩).symm, (heqh ⟨hs.1, le_rfl⟩).symm⟩
    have hs₁Jl : s₁ ∈ Jl :=
      hcontl s₁ ht₁_ico.2 (fun s hs => (hloc_agree s hs).1) (closedBall p₁ (r / 2))
        (isCompact_closedBall _ _) hcb_sub (fun s hs => by
          rw [(hloc_agree s hs).2.1, (hloc_agree s hs).2.2]
          exact ht₁_in s hs)
    have htr_loc : IsChartTrajOpen Φ G U t₁ s₁ zl hl :=
      isChartTrajOpen_of_box isOpen_ball (hG.mono hbox) (fun p hp => hpos p (hbox hp))
        hbox (hsoll s₁ hs₁Jl)
    have hg := (htr_all t₁ (hJ ht₁_ico)).glue htr_loc ht₁_ico.1 ht₁_ico.2.le hzl0 hhl0
    refine ⟨hs₁.le, _, _, ?_, ?_, hg⟩
    · simp only [ht₁_ico.1, ↓reduceIte]; exact hsol_z0 s₀ hs₀A
    · simp only [ht₁_ico.1, ↓reduceIte]; exact hsol_h0 s₀ hs₀A

/-- **General parametric DAE theorem on a parameter-dependent open set `Ω ⊆ Θ × (E × ℝ)`**:
proves existence, uniqueness, maximality, continuation criterion, relative openness of `𝒟`, and
joint continuity of `(z, h)` on `𝒟` by finite-chain induction calling `chart_param_flow`. -/
private theorem chart_param_flow_open [CompleteSpace E] [ProperSpace E] {Θ : Type*} [MetricSpace Θ]
    {Ω : Set (Θ × (E × ℝ))} (hΩ : IsOpen Ω)
    {G : Θ → E × ℝ → ℝ} {Φ : Θ → E × ℝ → E}
    (hGc : ContinuousOn (fun q : Θ × (E × ℝ) => G q.1 q.2) Ω)
    (hG1 : ∀ θ, ContDiffOn ℝ 1 (G θ) {p | (θ, p) ∈ Ω})
    (hpos : ∀ q ∈ Ω, 0 < dPhase (G q.1) q.2)
    (hΦc : ContinuousOn (fun q : Θ × (E × ℝ) => Φ q.1 q.2) Ω)
    (hΦ1 : ∀ θ, ContDiffOn ℝ 1 (Φ θ) {p | (θ, p) ∈ Ω})
    {z₀ : Θ → E} {h₀ : Θ → ℝ} (hz₀c : Continuous z₀) (hh₀c : Continuous h₀)
    (hy₀ : ∀ θ, (θ, (z₀ θ, h₀ θ)) ∈ Ω) (hG₀ : ∀ θ, G θ (z₀ θ, h₀ θ) = 0) (s₀ : ℝ) :
    ∃ (J : Θ → Set ℝ) (z : Θ → ℝ → E) (h : Θ → ℝ → ℝ),
      (∀ θ, s₀ ∈ J θ ∧ (∀ s ∈ J θ, s₀ ≤ s) ∧ (∀ s ∈ J θ, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J θ) ∧
        (∀ s ∈ J θ, ∃ s' ∈ J θ, s < s') ∧ z θ s₀ = z₀ θ ∧ h θ s₀ = h₀ θ ∧
        (∀ s ∈ J θ, IsChartTrajOpen (Φ θ) (G θ) {p | (θ, p) ∈ Ω} s₀ s (z θ) (h θ)) ∧
        (∀ (T : ℝ) (z' : ℝ → E) (h' : ℝ → ℝ), s₀ ≤ T → z' s₀ = z₀ θ → h' s₀ = h₀ θ →
          IsChartTrajOpen (Φ θ) (G θ) {p | (θ, p) ∈ Ω} s₀ T z' h' →
            T ∈ J θ ∧ EqOn z' (z θ) (Icc s₀ T) ∧ EqOn h' (h θ) (Icc s₀ T)) ∧
        (∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J θ → ∀ K : Set (E × ℝ), IsCompact K →
          K ⊆ {p | (θ, p) ∈ Ω} → (∀ s ∈ Ico s₀ s₁, (z θ s, h θ s) ∈ K) → s₁ ∈ J θ)) ∧
      (∀ p : Θ × ℝ, p.2 ∈ J p.1 → ∃ N ∈ 𝓝 p, ∀ q ∈ N, s₀ ≤ q.2 → q.2 ∈ J q.1) ∧
      ContinuousOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2)) {p | p.2 ∈ J p.1} := by
  classical
  have hUo : ∀ θ, IsOpen {p : E × ℝ | (θ, p) ∈ Ω} := fun θ =>
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hmax := fun θ => chart_maximal_open (hUo θ) (hG1 θ) (fun p hp => hpos (θ, p) hp)
    (hΦ1 θ) (hy₀ θ) (hG₀ θ) s₀
  choose J z h hJ0 hJlow hJdown hJopen hz0 hh0 hsol huniq hcont using hmax
  -- Finite-chain continuous dependence on `[s₀, T]` for every `T ∈ J θ_*`
  have hchain : ∀ (θstar : Θ) (T : ℝ), T ∈ J θstar →
      ∃ δ > 0, (∀ θ ∈ ball θstar δ, T ∈ J θ) ∧
        ContinuousOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2)) (ball θstar δ ×ˢ Icc s₀ T) := by
    intro θstar T hTJ
    have hsT : s₀ ≤ T := hJlow θstar T hTJ
    have htr := hsol θstar T hTJ
    -- Cover `[s₀, T]` by finitely many uniform steps, each staying inside a product box in `Ω`
    have hcurve_cont : ContinuousOn (fun t => (z θstar t, h θstar t)) (Icc s₀ T) :=
      htr.continuousOn_z.prodMk htr.1
    have hopen_cov : ∀ t ∈ Icc s₀ T, ∃ r > 0,
        ball θstar r ×ˢ (ball (z θstar t) r ×ˢ Ioo (h θstar t - r) (h θstar t + r)) ⊆ Ω := by
      intro t ht
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (θstar, (z θstar t, h θstar t)) (htr.2 t ht).1
      refine ⟨r, hr, ?_⟩
      rintro ⟨θ, ⟨z', h'⟩⟩ ⟨hθ, ⟨hz', hh'⟩⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      refine max_lt (Metric.mem_ball.mp hθ) (max_lt (Metric.mem_ball.mp hz') ?_)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
    -- Lebesgue number / uniform subdivision of `[s₀, T]`
    have hstep_ex : ∃ n : ℕ, 0 < n ∧
        ∀ k < n,
          let tk := s₀ + (k : ℝ) * (T - s₀) / (n : ℝ)
          let tk1 := s₀ + ((k + 1 : ℕ) : ℝ) * (T - s₀) / (n : ℝ)
          ∃ (r : ℝ) (zc : E) (hc : ℝ), 0 < r ∧
            ball θstar r ×ˢ (ball zc r ×ˢ Ioo (hc - r) (hc + r)) ⊆ Ω ∧
            ∀ t ∈ Icc tk tk1, z θstar t ∈ ball zc r ∧ h θstar t ∈ Ioo (hc - r) (hc + r) := by
      have hopen_sub : ∀ t ∈ Icc s₀ T, ∃ ε > 0, ∃ (r : ℝ) (zc : E) (hc : ℝ), 0 < r ∧
          ball θstar r ×ˢ (ball zc r ×ˢ Ioo (hc - r) (hc + r)) ⊆ Ω ∧
          ∀ s ∈ Icc s₀ T, |s - t| < ε → z θstar s ∈ ball zc r ∧ h θstar s ∈ Ioo (hc - r) (hc + r) := by
        intro t ht
        obtain ⟨r, hr, hbox⟩ := hopen_cov t ht
        have hev1 : (z θstar) ⁻¹' ball (z θstar t) r ∈ 𝓝[Icc s₀ T] t :=
          (htr.continuousOn_z t ht) (isOpen_ball.mem_nhds (mem_ball_self hr))
        have hev2 : (h θstar) ⁻¹' Ioo (h θstar t - r) (h θstar t + r) ∈ 𝓝[Icc s₀ T] t :=
          (htr.1 t ht) (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
        have hev := inter_mem hev1 hev2
        obtain ⟨ε, hε, hε_in⟩ := Metric.mem_nhdsWithin_iff.mp hev
        exact ⟨ε, hε, r, z θstar t, h θstar t, hr, hbox, fun s hs hst =>
          hε_in ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩⟩
      choose ε hε_pos rbox zc hc hr_pos hbox_sub hball_in using hopen_sub
      have hcov : Icc s₀ T ⊆ ⋃ t : Icc s₀ T, ball t.1 (ε t.1 t.2) := fun t ht =>
        mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hε_pos t ht)⟩
      obtain ⟨δl, hδl, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
        (fun t : Icc s₀ T => isOpen_ball) hcov
      obtain ⟨n, hn⟩ := exists_nat_gt ((T - s₀) / δl + 1)
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        subst hn0
        have : 0 ≤ (T - s₀) / δl := div_nonneg (sub_nonneg.mpr hsT) hδl.le
        simp at hn; linarith
      refine ⟨n, hn_pos, fun k hk => ?_⟩
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      set tk := s₀ + (k : ℝ) * (T - s₀) / (n : ℝ)
      set tk1 := s₀ + ((k + 1 : ℕ) : ℝ) * (T - s₀) / (n : ℝ)
      have htk_mem : tk ∈ Icc s₀ T := by
        refine ⟨by dsimp [tk]; have : 0 ≤ (k : ℝ) * (T - s₀) / (n : ℝ) := by positivity
                   linarith, ?_⟩
        dsimp [tk]
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
        have h1 : (k : ℝ) * (T - s₀) / (n : ℝ) ≤ T - s₀ := by
          rw [div_le_iff₀ hnR]; nlinarith
        linarith
      obtain ⟨⟨t0, ht0⟩, hsub_ball⟩ := hleb tk htk_mem
      refine ⟨rbox t0 ht0, zc t0 ht0, hc t0 ht0, hr_pos t0 ht0, hbox_sub t0 ht0, fun t ht => ?_⟩
      have hstep_lt : tk1 - tk < δl := by
        have hdiff : tk1 - tk = (T - s₀) / (n : ℝ) := by
          dsimp [tk, tk1]; push_cast; ring
        rw [hdiff, div_lt_iff₀ hnR]
        have h1 : (T - s₀) / δl < (n : ℝ) := by linarith
        have := (div_lt_iff₀ hδl).mp h1
        linarith
      have ht_in_ball : t ∈ ball tk δl := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact lt_of_le_of_lt (sub_le_sub_right ht.2 tk) hstep_lt
      have ht_in_t0 : |t - t0| < ε t0 ht0 := by
        have := hsub_ball ht_in_ball
        rwa [Metric.mem_ball, Real.dist_eq] at this
      have ht_Icc : t ∈ Icc s₀ T := by
        refine ⟨htk_mem.1.trans ht.1, ?_⟩
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
        have h1 : ((k + 1 : ℕ) : ℝ) * (T - s₀) / (n : ℝ) ≤ T - s₀ := by
          rw [div_le_iff₀ hnR]; nlinarith
        have htk1_le : tk1 ≤ T := by dsimp [tk1]; linarith
        exact ht.2.trans htk1_le
      exact hball_in t0 ht0 t ht_Icc ht_in_t0
    obtain ⟨n, hn_pos, hsteps⟩ := hstep_ex
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    let tnode : ℕ → ℝ := fun k => s₀ + (k : ℝ) * (T - s₀) / (n : ℝ)
    -- Induction on `k ≤ n`
    suffices hind : ∀ k ≤ n, ∃ δ > 0, (∀ θ ∈ ball θstar δ, tnode k ∈ J θ) ∧
        ContinuousOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2))
          (ball θstar δ ×ˢ Icc s₀ (tnode k)) by
      obtain ⟨δ, hδ, hJδ, hcontδ⟩ := hind n le_rfl
      have htn : tnode n = T := by
        dsimp [tnode]
        rw [mul_div_cancel_left₀ _ hnR.ne']
        ring
      rw [htn] at hJδ hcontδ
      exact ⟨δ, hδ, hJδ, hcontδ⟩
    intro k hk
    induction k with
    | zero =>
      have ht0 : tnode 0 = s₀ := by simp [tnode]
      rw [ht0]
      refine ⟨1, one_pos, fun θ _ => hJ0 θ, ?_⟩
      have heq : EqOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2))
          (fun p : Θ × ℝ => (z₀ p.1, h₀ p.1)) (ball θstar 1 ×ˢ Icc s₀ s₀) := by
        rintro ⟨θ, t⟩ ⟨_, ht⟩
        have ht' : t = s₀ := le_antisymm ht.2 ht.1
        simp only [ht', hz0 θ, hh0 θ]
      exact ((hz₀c.comp continuous_fst).prodMk (hh₀c.comp continuous_fst)).continuousOn.congr heq
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      obtain ⟨δk, hδk, hJk, hcontk⟩ := ih hk_lt.le
      obtain ⟨rb, zc, hc, hrb, hbox, hstar_in⟩ := hsteps k hk_lt
      have htk_ge : s₀ ≤ tnode k := by
        dsimp [tnode]
        have hnn : 0 ≤ (k : ℝ) * (T - s₀) / (n : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hsT)) hnR.le
        linarith
      have htk_le_tk1 : tnode k ≤ tnode (k + 1) := by
        have hdiff : tnode (k + 1) - tnode k = (T - s₀) / (n : ℝ) := by
          dsimp [tnode]; push_cast; ring
        have hnn : 0 ≤ (T - s₀) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hsT) hnR.le
        linarith
      have htk_le_T : tnode k ≤ T := by
        dsimp [tnode]
        have h1 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt.le
        have h2 : (k : ℝ) * (T - s₀) / (n : ℝ) ≤ T - s₀ := by
          rw [div_le_iff₀ hnR]; nlinarith
        linarith
      have htk1_le_T : tnode (k + 1) ≤ T := by
        dsimp [tnode]
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
        have h2 : ((k + 1 : ℕ) : ℝ) * (T - s₀) / (n : ℝ) ≤ T - s₀ := by
          rw [div_le_iff₀ hnR]; nlinarith
        linarith
      -- Continuity of `θ ↦ (z θ (tnode k), h θ (tnode k))` on `ball θstar δk`
      have hslice_cont : ContinuousOn (fun θ => (z θ (tnode k), h θ (tnode k))) (ball θstar δk) :=
        hcontk.comp (continuousOn_id.prodMk continuousOn_const)
          (fun θ hθ => ⟨hθ, htk_ge, le_rfl⟩)
      have hstar_k := hstar_in (tnode k) ⟨le_rfl, htk_le_tk1⟩
      have hopen_box : IsOpen (ball zc rb ×ˢ Ioo (hc - rb) (hc + rb)) :=
        isOpen_ball.prod isOpen_Ioo
      have hev_init : {θ | θ ∈ ball θstar δk ∧ θ ∈ ball θstar rb ∧
          (z θ (tnode k), h θ (tnode k)) ∈ ball zc rb ×ˢ Ioo (hc - rb) (hc + rb)} ∈ 𝓝 θstar := by
        have h1 : ball θstar δk ∈ 𝓝 θstar := isOpen_ball.mem_nhds (mem_ball_self hδk)
        have h2 : ball θstar rb ∈ 𝓝 θstar := isOpen_ball.mem_nhds (mem_ball_self hrb)
        have h3 : (fun θ => (z θ (tnode k), h θ (tnode k))) ⁻¹'
            (ball zc rb ×ˢ Ioo (hc - rb) (hc + rb)) ∈ 𝓝 θstar :=
          (hslice_cont.continuousAt h1) (hopen_box.mem_nhds hstar_k)
        exact inter_mem h1 (inter_mem h2 h3)
      obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.mem_nhds_iff.mp hev_init
      -- Apply `chart_param_flow` on `Θ' := Subtype (ball θstar δ')`
      let Θ' := {θ : Θ // θ ∈ ball θstar δ'}
      have hsub_Ω : ∀ θ : Θ', ∀ p ∈ ball zc rb ×ˢ Ioo (hc - rb) (hc + rb), (θ.1, p) ∈ Ω :=
        fun θ p hp => hbox ⟨(hδ'_sub θ.2).2.1, hp⟩
      have hGc' : ContinuousOn (fun q : Θ' × (E × ℝ) => G q.1.1 q.2)
          (univ ×ˢ (ball zc rb ×ˢ Ioo (hc - rb) (hc + rb))) :=
        hGc.comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
          (fun q hq => hsub_Ω q.1 q.2 hq.2)
      have hΦc' : ContinuousOn (fun q : Θ' × (E × ℝ) => Φ q.1.1 q.2)
          (univ ×ˢ (ball zc rb ×ˢ Ioo (hc - rb) (hc + rb))) :=
        hΦc.comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
          (fun q hq => hsub_Ω q.1 q.2 hq.2)
      have hz0c' : Continuous (fun θ : Θ' => z θ.1 (tnode k)) := by
        have hc1 : ContinuousOn (fun θ => z θ (tnode k)) (ball θstar δ') :=
          continuous_fst.comp_continuousOn (hslice_cont.mono fun θ hθ => (hδ'_sub hθ).1)
        exact continuousOn_iff_continuous_domRestrict.mp hc1
      obtain ⟨Jloc, zloc, hloc, hper, hrel, hcont_loc⟩ :=
        chart_param_flow (Θ := Θ') isOpen_ball hGc'
          (fun θ => (hG1 θ.1).mono fun p hp => hsub_Ω θ p hp)
          (fun θ p hp => hpos (θ.1, p) (hsub_Ω θ p hp))
          hΦc'
          (fun θ => (hΦ1 θ.1).mono fun p hp => hsub_Ω θ p hp)
          hz0c'
          (fun θ => (hδ'_sub θ.2).2.2.1)
          (fun θ => (hδ'_sub θ.2).2.2.2)
          (fun θ => ((hsol θ.1 (tnode k) (hJk θ.1 (hδ'_sub θ.2).1)).2 (tnode k)
            ⟨htk_ge, le_rfl⟩).2.1)
          (tnode k)
      -- At `θstar`, `(z θstar, h θstar)` on `[tnode k, tnode (k+1)]` is a local chart trajectory
      let θs' : Θ' := ⟨θstar, mem_ball_self hδ'⟩
      have hstar_loc : IsChartTraj (Φ θstar) (G θstar) (ball zc rb) (hc - rb) (hc + rb)
          (tnode k) (tnode (k + 1)) (z θstar) (h θstar) := by
        intro t ht
        have htIcc : t ∈ Icc s₀ T := ⟨htk_ge.trans ht.1, ht.2.trans htk1_le_T⟩
        have hin := hstar_in t ht
        exact ⟨hin.1, hin.2, (htr.2 t htIcc).2.1,
          (htr.2 t htIcc).2.2.mono (fun s hs => ⟨htk_ge.trans hs.1, hs.2.trans htk1_le_T⟩)⟩
      have htk1_Jloc : tnode (k + 1) ∈ Jloc θs' :=
        ((hper θs').2.2.2.2.2.2.2.1 (tnode (k + 1)) (z θstar) (h θstar) htk_le_tk1 rfl
          hstar_loc).1
      -- Relative openness of `Jloc` gives `δ_{k+1}` such that `tnode (k+1) ∈ Jloc θ`
      obtain ⟨N, hN, hNJ⟩ := hrel (θs', tnode (k + 1)) htk1_Jloc
      obtain ⟨rN, hrN, hrN_sub⟩ := Metric.mem_nhds_iff.mp hN
      set δnext := min δ' rN
      have hδnext : 0 < δnext := lt_min hδ' hrN
      have hmem_Jloc : ∀ (θ : Θ) (hθ : θ ∈ ball θstar δnext),
          tnode (k + 1) ∈ Jloc ⟨θ, Metric.ball_subset_ball (min_le_left _ _) hθ⟩ := by
        intro θ hθ
        apply hNJ (⟨θ, Metric.ball_subset_ball (min_le_left _ _) hθ⟩, tnode (k + 1))
        · apply hrN_sub
          rw [Metric.mem_ball, Prod.dist_eq, dist_self]
          exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hθ) (min_le_right _ _)) hrN
        · exact htk_le_tk1
      -- Glue local solution onto `[s₀, tnode k]` and apply global uniqueness
      have hglue_agree : ∀ (θ : Θ) (hθ : θ ∈ ball θstar δnext),
          tnode (k + 1) ∈ J θ ∧
          ∀ t ∈ Icc (tnode k) (tnode (k + 1)),
            z θ t = zloc ⟨θ, Metric.ball_subset_ball (min_le_left _ _) hθ⟩ t ∧
            h θ t = hloc ⟨θ, Metric.ball_subset_ball (min_le_left _ _) hθ⟩ t := by
        intro θ hθ
        let θ' : Θ' := ⟨θ, Metric.ball_subset_ball (min_le_left _ _) hθ⟩
        have htkJ : tnode k ∈ J θ := hJk θ (hδ'_sub θ'.2).1
        have hloc_tr : IsChartTrajOpen (Φ θ) (G θ) {p | (θ, p) ∈ Ω} (tnode k) (tnode (k + 1))
            (zloc θ') (hloc θ') :=
          isChartTrajOpen_of_box isOpen_ball ((hG1 θ).mono fun p hp => hsub_Ω θ' p hp)
            (fun p hp => hpos (θ, p) (hsub_Ω θ' p hp)) (fun p hp => hsub_Ω θ' p hp)
            ((hper θ').2.2.2.2.2.2.1 (tnode (k + 1)) (hmem_Jloc θ hθ))
        have hg := (hsol θ (tnode k) htkJ).glue hloc_tr htk_ge htk_le_tk1
          (hper θ').2.2.2.2.1 (hper θ').2.2.2.2.2.1
        have hu := huniq θ (tnode (k + 1)) _ _ (htk_ge.trans htk_le_tk1)
          (by simp only [htk_ge, ↓reduceIte]; exact hz0 θ)
          (by simp only [htk_ge, ↓reduceIte]; exact hh0 θ) hg
        refine ⟨hu.1, fun t ht => ?_⟩
        by_cases hle : t ≤ tnode k
        · have heq : t = tnode k := le_antisymm hle ht.1
          rw [heq, (hper θ').2.2.2.2.1, (hper θ').2.2.2.2.2.1]
          exact ⟨rfl, rfl⟩
        · have hz' := hu.2.1 ⟨htk_ge.trans ht.1, ht.2⟩
          have hh' := hu.2.2 ⟨htk_ge.trans ht.1, ht.2⟩
          simp only [hle, ↓reduceIte] at hz' hh'
          exact ⟨hz'.symm, hh'.symm⟩
      -- Glue continuity on `ball θstar δnext ×ˢ Icc s₀ (tnode k)` and `... ×ˢ Icc (tnode k) (tnode (k+1))`
      have hcont_left : ContinuousOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2))
          (ball θstar δnext ×ˢ Icc s₀ (tnode k)) :=
        hcontk.mono (prod_mono (fun θ hθ => (hδ'_sub (Metric.ball_subset_ball (min_le_left _ _) hθ)).1)
          subset_rfl)
      have hcont_right : ContinuousOn (fun p : Θ × ℝ => (z p.1 p.2, h p.1 p.2))
          (ball θstar δnext ×ˢ Icc (tnode k) (tnode (k + 1))) := by
        intro p hp
        have hp_mem : p.1 ∈ ball θstar δnext := hp.1
        have hloc_c := hcont_loc (⟨p.1, Metric.ball_subset_ball (min_le_left _ _) hp_mem⟩, p.2)
          ((hper ⟨p.1, Metric.ball_subset_ball (min_le_left _ _) hp_mem⟩).2.2.1 (tnode (k + 1))
            (hmem_Jloc p.1 hp_mem) p.2 hp.2.1 hp.2.2)
        rw [Metric.continuousWithinAt_iff] at hloc_c ⊢
        intro ε hε
        obtain ⟨κ, hκ, hκ_bd⟩ := hloc_c ε hε
        refine ⟨κ, hκ, fun q hq hdist => ?_⟩
        have hq' : q.1 ∈ ball θstar δ' := Metric.ball_subset_ball (min_le_left _ _) hq.1
        have hqJ : q.2 ∈ Jloc ⟨q.1, hq'⟩ :=
          (hper ⟨q.1, hq'⟩).2.2.1 (tnode (k + 1)) (hmem_Jloc q.1 hq.1) q.2 hq.2.1 hq.2.2
        have hdist' : dist ((⟨q.1, hq'⟩ : Θ'), q.2)
            ((⟨p.1, Metric.ball_subset_ball (min_le_left _ _) hp_mem⟩ : Θ'), p.2) < κ := hdist
        have hbd := hκ_bd hqJ hdist'
        have hgp := (hglue_agree p.1 hp_mem).2 p.2 hp.2
        have hgq := (hglue_agree q.1 hq.1).2 q.2 hq.2
        rwa [hgp.1, hgp.2, hgq.1, hgq.2]
      refine ⟨δnext, hδnext, fun θ hθ => (hglue_agree θ hθ).1, ?_⟩
      -- Piece together continuity on the two halves of `[s₀, tnode (k+1)]`
      intro p hp
      have hopenB : IsOpen (ball θstar δnext) := isOpen_ball
      have hmemB : ball θstar δnext ∈ 𝓝 p.1 := hopenB.mem_nhds hp.1
      rcases lt_trichotomy p.2 (tnode k) with hlt | heq | hgt
      · have hnhd : ball θstar δnext ×ˢ Iio (tnode k) ∈ 𝓝 p :=
          prod_mem_nhds hmemB (isOpen_Iio.mem_nhds hlt)
        exact (hcont_left p ⟨hp.1, hp.2.1, hlt.le⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨ball θstar δnext ×ˢ Iio (tnode k), hopenB.prod isOpen_Iio,
            ⟨hp.1, hlt⟩, fun q hq => ⟨hq.1.1, hq.2.2.1, le_of_lt hq.1.2⟩⟩)
      · have h1 := hcont_left p ⟨hp.1, hp.2.1, heq.le⟩
        have h2 := hcont_right p ⟨hp.1, heq.ge, hp.2.2⟩
        have hunion := h1.union h2
        have heqs : (ball θstar δnext ×ˢ Icc s₀ (tnode k)) ∪
            (ball θstar δnext ×ˢ Icc (tnode k) (tnode (k + 1))) =
            ball θstar δnext ×ˢ Icc s₀ (tnode (k + 1)) := by
          rw [← prod_union, Icc_union_Icc_eq_Icc htk_ge htk_le_tk1]
        rwa [heqs] at hunion
      · exact (hcont_right p ⟨hp.1, hgt.le, hp.2.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨ball θstar δnext ×ˢ Ioi (tnode k), hopenB.prod isOpen_Ioi,
            ⟨hp.1, hgt⟩, fun q hq => ⟨hq.1.1, le_of_lt hq.1.2, hq.2.2.2⟩⟩)
  -- Deduce relative openness and continuity on `{p | p.2 ∈ J p.1}`
  refine ⟨J, z, h, fun θ =>
    ⟨hJ0 θ, hJlow θ, hJdown θ, hJopen θ, hz0 θ, hh0 θ, hsol θ, huniq θ, hcont θ⟩, ?_, ?_⟩
  · rintro ⟨θstar, sstar⟩ hp
    obtain ⟨T, hTJ, hsT⟩ := hJopen θstar sstar hp
    obtain ⟨δ, hδ, hJδ, _⟩ := hchain θstar T hTJ
    refine ⟨ball θstar δ ×ˢ Iio T, prod_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
      (isOpen_Iio.mem_nhds hsT), fun q hq hs0 => hJdown q.1 T (hJδ q.1 hq.1) q.2 hs0 hq.2.le⟩
  · rintro ⟨θstar, sstar⟩ hp
    obtain ⟨T, hTJ, hsT⟩ := hJopen θstar sstar hp
    obtain ⟨δ, hδ, _, hcontδ⟩ := hchain θstar T hTJ
    have hc := hcontδ (θstar, sstar) ⟨mem_ball_self hδ, hJlow θstar sstar hp, hsT.le⟩
    refine hc.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨ball θstar δ ×ˢ Iio T, isOpen_ball.prod isOpen_Iio,
      ⟨mem_ball_self hδ, hsT⟩, fun q hq => ⟨hq.1.1, hJlow q.1 q.2 hq.2, hq.1.2.le⟩⟩

/-- Convert a right-open downward-closed interval `J ⊆ [0, ∞)` with `0 ∈ J` into `smax : EReal`
satisfying `0 ≤ s ∧ (s : EReal) < smax ↔ s ∈ J`. -/
private noncomputable def intervalToEReal (J : Set ℝ) : EReal :=
  by classical exact if BddAbove J then ((sSup J : ℝ) : EReal) else ⊤

private lemma mem_iff_lt_intervalToEReal {J : Set ℝ}
    (hJ0 : (0 : ℝ) ∈ J) (hJlow : ∀ s ∈ J, 0 ≤ s)
    (hJdown : ∀ s ∈ J, ∀ s', 0 ≤ s' → s' ≤ s → s' ∈ J)
    (hJopen : ∀ s ∈ J, ∃ s' ∈ J, s < s') (s : ℝ) :
    (0 ≤ s ∧ (s : EReal) < intervalToEReal J) ↔ s ∈ J := by
  classical
  unfold intervalToEReal
  by_cases hbdd : BddAbove J
  · simp only [hbdd, ↓reduceIte, EReal.coe_lt_coe_iff]
    constructor
    · rintro ⟨hs0, hlt⟩
      obtain ⟨t, htJ, hst⟩ := (lt_csSup_iff hbdd ⟨0, hJ0⟩).mp hlt
      exact hJdown t htJ s hs0 hst.le
    · intro hsJ
      obtain ⟨s', hs'J, hss'⟩ := hJopen s hsJ
      exact ⟨hJlow s hsJ, lt_of_lt_of_le hss' (le_csSup hbdd hs'J)⟩
  · simp only [hbdd, ↓reduceIte, EReal.coe_lt_top, and_true]
    constructor
    · intro hs0
      have hnot : ¬ ∀ t ∈ J, t ≤ s := fun h => hbdd ⟨s, h⟩
      push Not at hnot
      obtain ⟨t, htJ, hst⟩ := hnot
      exact hJdown t htJ s hs0 hst.le
    · exact hJlow s

end OpenChartDAE

/-! ### 2. Defining chart threshold `β_ch` and `K` lower bound along chart trajectories -/

/-- Construct `β_ch > max βmin 1` satisfying both defining inequalities of Section `rc9:local`
(paper line 30222) and the `log 2` integral threshold (`paper line 30228`). -/
private lemma beta_ch_exists_of_mu {ν βmin : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    {Nmu : PosPoly} {β_asy : ℝ} (hβ_asy_gt : max βmin 1 < β_asy)
    (hmu : ∀ β ≥ β_asy, 1 ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧
      0 ≤ refMu ν β ∧ refMu ν β ≤ Nmu.eval (refA ν β) * β ^ (-ν⁻¹)) :
    ∃ βch : ℝ, max βmin 1 < βch ∧ β_asy ≤ βch ∧
      (∀ β ≥ βch, ∀ K ∈ Icc (C.Kminus / 4) (2 * C.Kplus),
        2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
        pExp ρ * chartB ρ β K * refMu ν β ≤ refA ν β ∧
        pExp ρ * chartB ρ β K * refMu ν β / refA ν β ≤
          ((ν⁻¹ - pExp ρ) / 2) * Real.log 2 * β ^ (-((ν⁻¹ - pExp ρ) / 2))) := by
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  set γ : ℝ := (ν⁻¹ - pExp ρ) / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hpL)
  set cK_lo : ℝ := (2 * (ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  set cK_hi : ℝ := ((ρ : ℝ) * (C.Kminus / 4)) ^ (-pExp ρ)
  have hcK_lo : 0 < cK_lo := rpow_pos_of_pos (by positivity) _
  have hcK_hi : 0 < cK_hi := rpow_pos_of_pos (by positivity) _
  -- Asymptotic 1: `β^{-p} → 0`
  have ht1 : Tendsto (fun β : ℝ => β ^ (-pExp ρ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  -- Asymptotic 2: `Nmu(3 log β) * β^{-γ} → 0`
  have ht2 : Tendsto (fun β : ℝ => Nmu.eval (3 * Real.log β) * β ^ (-γ)) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg Nmu hγ
  have hε1 : 0 < pExp ρ * cK_lo / 12 := by positivity
  have hε2 : 0 < min 1 (γ * Real.log 2) / (pExp ρ * cK_hi) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hε1))
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp (ht2.eventually (gt_mem_nhds hε2))
  set βch : ℝ := max (max β_asy (Real.exp 1)) (max B₁ B₂)
  have hβch_asy : β_asy ≤ βch := (le_max_left _ _).trans (le_max_left _ _)
  have hβch_e : Real.exp 1 ≤ βch := (le_max_right _ _).trans (le_max_left _ _)
  have hβch_B1 : B₁ ≤ βch := (le_max_left _ _).trans (le_max_right _ _)
  have hβch_B2 : B₂ ≤ βch := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨βch, lt_of_lt_of_le hβ_asy_gt hβch_asy, hβch_asy, fun β hβ K hK => ?_⟩
  have hβ_asy' : β_asy ≤ β := hβch_asy.trans hβ
  have hβ_e : Real.exp 1 ≤ β := hβch_e.trans hβ
  have hβ_gt1 : 1 < β := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hβ_e
  have hβ_pos : 0 < β := by linarith
  have hlog_ge1 : 1 ≤ Real.log β := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hβ_e
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK.1
  have hB_lo : cK_lo * β ^ pExp ρ ≤ chartB ρ β K := by
    unfold chartB
    rw [div_rpow hβ_pos.le (by positivity : 0 ≤ (ρ : ℝ) * K)]
    have h1 : (ρ : ℝ) * K ≤ 2 * (ρ : ℝ) * C.Kplus := by nlinarith [hK.2]
    have h2 : (2 * (ρ : ℝ) * C.Kplus) ^ (-pExp ρ) ≤ ((ρ : ℝ) * K) ^ (-pExp ρ) :=
      rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [rpow_neg (by positivity : 0 ≤ (ρ : ℝ) * K)] at h2
    rw [div_eq_mul_inv, mul_comm (β ^ pExp ρ)]
    exact mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hβ_pos _).le
  have hB_hi : chartB ρ β K ≤ cK_hi * β ^ pExp ρ := by
    unfold chartB
    rw [div_rpow hβ_pos.le (by positivity : 0 ≤ (ρ : ℝ) * K)]
    have h1 : (ρ : ℝ) * (C.Kminus / 4) ≤ (ρ : ℝ) * K := by nlinarith [hK.1]
    have h2 : ((ρ : ℝ) * K) ^ (-pExp ρ) ≤ ((ρ : ℝ) * (C.Kminus / 4)) ^ (-pExp ρ) :=
      rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [rpow_neg (by positivity : 0 ≤ (ρ : ℝ) * K)] at h2
    rw [div_eq_mul_inv, mul_comm (β ^ pExp ρ)]
    exact mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hβ_pos _).le
  -- 1. `2 calWdot β ≤ p B`
  have hWdot_le : calWdot β ≤ 4 := by
    unfold calWdot
    have hdiv : 2 / Real.log β ≤ 2 := div_le_self (by norm_num) hlog_ge1
    linarith
  have h1 : 2 * calWdot β ≤ pExp ρ * chartB ρ β K := by
    have hβp := hB₁ β (hβch_B1.trans hβ)
    have hinv : 12 / (pExp ρ * cK_lo) < β ^ pExp ρ := by
      have hpos_p : 0 < β ^ pExp ρ := rpow_pos_of_pos hβ_pos _
      rw [rpow_neg hβ_pos.le] at hβp
      have h1' : (β ^ pExp ρ)⁻¹ < pExp ρ * cK_lo / 12 := hβp
      rw [div_lt_iff₀ (by positivity : 0 < pExp ρ * cK_lo)]
      have h2' := mul_lt_mul_of_pos_left h1' hpos_p
      rw [mul_inv_cancel₀ hpos_p.ne'] at h2'
      linarith
    have h3 : 12 < pExp ρ * (cK_lo * β ^ pExp ρ) := by
      have := (div_lt_iff₀ (by positivity : 0 < pExp ρ * cK_lo)).mp hinv
      nlinarith
    have h4 : pExp ρ * (cK_lo * β ^ pExp ρ) ≤ pExp ρ * chartB ρ β K :=
      mul_le_mul_of_nonneg_left hB_lo (by linarith)
    linarith
  -- 2 & 3. `p B μ / a ≤ γ log 2 * β^{-γ}` and `≤ 1`
  obtain ⟨ha1, ha3, hμ0, hμ_le⟩ := hmu β hβ_asy'
  have hNmu_mono : Nmu.eval (refA ν β) ≤ Nmu.eval (3 * Real.log β) :=
    Nmu.eval_mono (by linarith) ha3
  have hprod_le : pExp ρ * chartB ρ β K * refMu ν β ≤
      (pExp ρ * cK_hi * (Nmu.eval (3 * Real.log β) * β ^ (-γ))) * β ^ (-γ) := by
    have hexp : β ^ pExp ρ * β ^ (-ν⁻¹) = β ^ (-γ) * β ^ (-γ) := by
      rw [← rpow_add hβ_pos, ← rpow_add hβ_pos]
      congr 1; dsimp [γ]; ring
    calc pExp ρ * chartB ρ β K * refMu ν β
        ≤ pExp ρ * (cK_hi * β ^ pExp ρ) * (Nmu.eval (refA ν β) * β ^ (-ν⁻¹)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB_hi (by linarith)) hμ_le hμ0
            (by positivity)
      _ ≤ pExp ρ * (cK_hi * β ^ pExp ρ) * (Nmu.eval (3 * Real.log β) * β ^ (-ν⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hNmu_mono (rpow_pos_of_pos hβ_pos _).le) (by positivity)
      _ = pExp ρ * cK_hi * Nmu.eval (3 * Real.log β) * (β ^ pExp ρ * β ^ (-ν⁻¹)) := by ring
      _ = (pExp ρ * cK_hi * (Nmu.eval (3 * Real.log β) * β ^ (-γ))) * β ^ (-γ) := by
          rw [hexp]; ring
  have hsmall := hB₂ β (hβch_B2.trans hβ)
  have hcoef : pExp ρ * cK_hi * (Nmu.eval (3 * Real.log β) * β ^ (-γ)) ≤
      min 1 (γ * Real.log 2) := by
    have := (lt_div_iff₀ (by positivity : 0 < pExp ρ * cK_hi)).mp hsmall
    linarith
  have hβγ_le1 : β ^ (-γ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hβ_gt1.le (by linarith)
  have h2 : pExp ρ * chartB ρ β K * refMu ν β ≤ refA ν β := by
    have hle1 : pExp ρ * chartB ρ β K * refMu ν β ≤ 1 :=
      calc pExp ρ * chartB ρ β K * refMu ν β
          ≤ min 1 (γ * Real.log 2) * β ^ (-γ) :=
            hprod_le.trans (mul_le_mul_of_nonneg_right hcoef (rpow_pos_of_pos hβ_pos _).le)
        _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hβγ_le1 (rpow_pos_of_pos hβ_pos _).le zero_le_one
        _ = 1 := one_mul 1
    linarith
  have h3 : pExp ρ * chartB ρ β K * refMu ν β / refA ν β ≤ γ * Real.log 2 * β ^ (-γ) := by
    have hnum : pExp ρ * chartB ρ β K * refMu ν β ≤ γ * Real.log 2 * β ^ (-γ) :=
      hprod_le.trans (mul_le_mul_of_nonneg_right (hcoef.trans (min_le_right _ _))
        (rpow_pos_of_pos hβ_pos _).le)
    have hB_nn : 0 ≤ chartB ρ β K := le_trans (by positivity) hB_lo
    calc pExp ρ * chartB ρ β K * refMu ν β / refA ν β
        ≤ pExp ρ * chartB ρ β K * refMu ν β :=
          div_le_self (mul_nonneg (mul_nonneg (by linarith) hB_nn) hμ0) ha1
      _ ≤ γ * Real.log 2 * β ^ (-γ) := hnum
  exact ⟨h1, h2, h3⟩

/-- Monotonicity of `β` and `K ∈ [K₀ / 2, K₀]` along a chart trajectory on `[0, s₁)` using the
zero-integral barrier `log K - (log 2) * β^{-γ}`. -/
private lemma K_bounds_of_chart_ode {ν : ℝ} {ρ : ℕ} {βch K₀ s₁ : ℝ} {y : ChartTraj}
    (hρ : 2 ≤ ρ) (_hν2 : ν < 1) (hpL : pExp ρ < ν⁻¹) (hK₀ : 0 < K₀) (hs₁ : 0 < s₁)
    (hβch1 : 1 < βch)
    (hβch_prop : ∀ β ≥ βch, ∀ K ∈ Icc (K₀ / 4) (2 * K₀),
      2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
      pExp ρ * chartB ρ β K * refMu ν β ≤ refA ν β ∧
      pExp ρ * chartB ρ β K * refMu ν β / refA ν β ≤
        ((ν⁻¹ - pExp ρ) / 2) * Real.log 2 * β ^ (-((ν⁻¹ - pExp ρ) / 2)))
    (ha_pos : ∀ β ≥ βch, 0 < refA ν β)
    (hμ_nn : ∀ β ≥ βch, 0 ≤ refMu ν β)
    (hβ0 : y.β 0 = y.β 0) (hK0 : y.K 0 = K₀)
    (hmem : ∀ t ∈ Ico 0 s₁, βch < y.β t ∧ K₀ / 4 < y.K t ∧ y.K t < 2 * K₀)
    (hcβ : ContinuousOn y.β (Ico 0 s₁)) (hcK : ContinuousOn y.K (Ico 0 s₁))
    (hdβ : ∀ t ∈ Ico 0 s₁, HasDerivWithinAt y.β ((y.state t).phiBeta ν ρ) (Ico 0 s₁) t)
    (hdK : ∀ t ∈ Ico 0 s₁, HasDerivWithinAt y.K ((y.state t).phiK ν) (Ico 0 s₁) t) :
    ∀ t ∈ Ico 0 s₁, y.β 0 ≤ y.β t ∧ K₀ / 2 ≤ y.K t ∧ y.K t ≤ K₀ := by
  have _ := hβ0
  set γ : ℝ := (ν⁻¹ - pExp ρ) / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hpL)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 s₁ := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  -- `β' > 0` on `(0, t)`, `K' ≤ 0` on `(0, t)`, and `(log K - log 2 * β^{-γ})' ≥ 0`
  have hstep : ∀ r ∈ Ioo 0 t,
      HasDerivAt y.β ((y.state r).phiBeta ν ρ) r ∧
      HasDerivAt y.K ((y.state r).phiK ν) r ∧
      0 < (y.state r).phiBeta ν ρ ∧
      (y.state r).phiK ν ≤ 0 ∧
      0 ≤ (y.state r).phiK ν / y.K r +
        γ * Real.log 2 * (y.β r) ^ (-γ - 1) * (y.state r).phiBeta ν ρ := by
    intro r hr
    have hrm : r ∈ Ico 0 s₁ := hsub ⟨hr.1.le, hr.2.le⟩
    have hnhds' : Ico 0 s₁ ∈ 𝓝 r := Ico_mem_nhds hr.1 (lt_trans hr.2 ht.2)
    have hdb := (hdβ r hrm).hasDerivAt hnhds'
    have hdk := (hdK r hrm).hasDerivAt hnhds'
    have hmr := hmem r hrm
    have hpr := hβch_prop (y.β r) hmr.1.le (y.K r) ⟨hmr.2.1.le, hmr.2.2.le⟩
    have hβr1 : 1 < y.β r := lt_trans hβch1 hmr.1
    have hβr_pos : 0 < y.β r := by linarith
    have hKr_pos : 0 < y.K r := lt_trans (by positivity) hmr.2.1
    have hA_pos : 0 < (y.state r).A := Real.exp_pos _
    have ha_r : 0 < refA ν (y.β r) := ha_pos (y.β r) hmr.1.le
    have hμ_r : 0 ≤ refMu ν (y.β r) := hμ_nn (y.β r) hmr.1.le
    have hWpos : 0 < calWdot (y.β r) := by
      unfold calWdot; have := Real.log_pos hβr1; positivity
    have hden_pos : 0 < pExp ρ * (y.state r).B ρ - calWdot (y.β r) := by
      change 0 < pExp ρ * chartB ρ (y.β r) (y.K r) - calWdot (y.β r); linarith [hpr.1]
    have hden_le : pExp ρ * (y.state r).B ρ - calWdot (y.β r) ≤ pExp ρ * (y.state r).B ρ := by
      linarith
    have hnum_ge : refA ν (y.β r) ≤ 2 * refA ν (y.β r) - pExp ρ * (y.state r).B ρ * refMu ν (y.β r) := by
      change refA ν (y.β r) ≤ 2 * refA ν (y.β r) - pExp ρ * chartB ρ (y.β r) (y.K r) * refMu ν (y.β r)
      linarith [hpr.2.1]
    have he_ge : (y.state r).A * (refA ν (y.β r) / (pExp ρ * (y.state r).B ρ)) ≤
        (y.state r).speedE ν ρ := by
      unfold ChartState.speedE chartSpeed ChartState.a ChartState.mu ChartState.B
      dsimp only [ChartTraj.state]
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
      exact div_le_div₀ (by linarith [hpr.2.1]) hnum_ge hden_pos hden_le
    have he_pos : 0 < (y.state r).speedE ν ρ :=
      lt_of_lt_of_le (mul_pos hA_pos (div_pos ha_r (by linarith))) he_ge
    have hφβ_pos : 0 < (y.state r).phiBeta ν ρ := mul_pos hβr_pos he_pos
    have hφK_le : (y.state r).phiK ν ≤ 0 := by
      unfold ChartState.phiK
      have : 0 ≤ (y.state r).A * (y.state r).mu ν * (y.state r).K :=
        mul_nonneg (mul_nonneg hA_pos.le hμ_r) hKr_pos.le
      linarith
    -- Barrier derivative `≥ 0`
    have hbar : 0 ≤ (y.state r).phiK ν / y.K r +
        γ * Real.log 2 * (y.β r) ^ (-γ - 1) * (y.state r).phiBeta ν ρ := by
      have hKrat : (y.state r).phiK ν / y.K r = -((y.state r).A * refMu ν (y.β r)) := by
        unfold ChartState.phiK
        change -((y.state r).A * refMu ν (y.β r) * y.K r) / y.K r = _
        field_simp [hKr_pos.ne']
      have hβrat : (y.β r) ^ (-γ - 1) * (y.state r).phiBeta ν ρ =
          (y.β r) ^ (-γ) * (y.state r).speedE ν ρ := by
        unfold ChartState.phiBeta; dsimp only [ChartTraj.state]
        have h1 : (y.β r) ^ (-γ - 1) * y.β r = (y.β r) ^ (-γ) := by
          rw [show (-γ - 1 : ℝ) = -γ - 1 from rfl, rpow_sub hβr_pos, rpow_one,
            div_mul_cancel₀ _ hβr_pos.ne']
        calc (y.β r) ^ (-γ - 1) * (y.β r * (y.state r).speedE ν ρ)
            = ((y.β r) ^ (-γ - 1) * y.β r) * (y.state r).speedE ν ρ := by ring
          _ = (y.β r) ^ (-γ) * (y.state r).speedE ν ρ := by rw [h1]
      rw [hKrat, mul_assoc, hβrat]
      have h1 : (y.state r).A * refMu ν (y.β r) ≤
          γ * Real.log 2 * (y.β r) ^ (-γ) *
            ((y.state r).A * (refA ν (y.β r) / (pExp ρ * (y.state r).B ρ))) := by
        have hBpos : 0 < pExp ρ * (y.state r).B ρ := by linarith
        have hp_pos : 0 < pExp ρ := by linarith
        have hB_pos : 0 < (y.state r).B ρ := by nlinarith
        have hfac_nn : 0 ≤ (y.state r).A * (refA ν (y.β r) / (pExp ρ * (y.state r).B ρ)) := by
          positivity
        have hmul : (y.state r).A * (refA ν (y.β r) / (pExp ρ * (y.state r).B ρ)) *
            (pExp ρ * (y.state r).B ρ * refMu ν (y.β r) / refA ν (y.β r)) =
            (y.state r).A * refMu ν (y.β r) := by
          field_simp [hp_pos.ne', hB_pos.ne', ha_r.ne']
        have hpr22 : pExp ρ * (y.state r).B ρ * refMu ν (y.β r) / refA ν (y.β r) ≤
            γ * Real.log 2 * (y.β r) ^ (-γ) := hpr.2.2
        have hstep3 := mul_le_mul_of_nonneg_left hpr22 hfac_nn
        rw [hmul] at hstep3
        linarith
      have h2 := mul_le_mul_of_nonneg_left he_ge
        (show 0 ≤ γ * Real.log 2 * (y.β r) ^ (-γ) by positivity)
      linarith
    exact ⟨hdb, hdk, hφβ_pos, hφK_le, hbar⟩
  have hβ_mono : MonotoneOn y.β (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hcβ.mono hsub)
      (fun r hr => by rw [interior_Icc] at hr; exact (hstep r hr).1.differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; rw [(hstep r hr).1.deriv]; exact (hstep r hr).2.2.1.le)
  have hK_anti : AntitoneOn y.K (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hcK.mono hsub)
      (fun r hr => by rw [interior_Icc] at hr; exact (hstep r hr).2.1.differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; rw [(hstep r hr).2.1.deriv]; exact (hstep r hr).2.2.2.1)
  let Gbar : ℝ → ℝ := fun r => Real.log (y.K r) - Real.log 2 * (y.β r) ^ (-γ)
  have hG_cont : ContinuousOn Gbar (Icc 0 t) := by
    have hc1 : ContinuousOn (fun r => Real.log (y.K r)) (Icc 0 t) :=
      (hcK.mono hsub).log fun r hr => (lt_trans (by positivity) (hmem r (hsub hr)).2.1).ne'
    have hc2 : ContinuousOn (fun r => Real.log 2 * (y.β r) ^ (-γ)) (Icc 0 t) :=
      continuousOn_const.mul ((hcβ.mono hsub).rpow_const fun r hr =>
        Or.inl (lt_trans (by linarith) (hmem r (hsub hr)).1).ne')
    exact hc1.sub hc2
  have hG_deriv : ∀ r ∈ Ioo 0 t,
      HasDerivAt Gbar ((y.state r).phiK ν / y.K r +
        γ * Real.log 2 * (y.β r) ^ (-γ - 1) * (y.state r).phiBeta ν ρ) r := by
    intro r hr
    have hrm := hsub ⟨hr.1.le, hr.2.le⟩
    have hst := hstep r hr
    have hKpos : 0 < y.K r := lt_trans (by positivity) (hmem r hrm).2.1
    have hβpos : 0 < y.β r := lt_trans (by linarith) (hmem r hrm).1
    have d1 : HasDerivAt (fun x => Real.log (y.K x)) ((y.state r).phiK ν / y.K r) r :=
      hst.2.1.log hKpos.ne'
    have d2 : HasDerivAt (fun x => Real.log 2 * (y.β x) ^ (-γ))
        (Real.log 2 * (-γ * (y.β r) ^ (-γ - 1) * (y.state r).phiBeta ν ρ)) r :=
      ((hst.1.rpow_const (Or.inl hβpos.ne')).const_mul (Real.log 2)).congr_deriv (by ring)
    exact (d1.sub d2).congr_deriv (by ring)
  have hG_mono : MonotoneOn Gbar (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hG_cont
      (fun r hr => by rw [interior_Icc] at hr; exact (hG_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; rw [(hG_deriv r hr).deriv]; exact (hstep r hr).2.2.2.2)
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have ht_mem : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have hβ_ge : y.β 0 ≤ y.β t := hβ_mono h0_mem ht_mem ht.1
  have hK_le : y.K t ≤ K₀ := by rw [← hK0]; exact hK_anti h0_mem ht_mem ht.1
  have hG_ge : Gbar 0 ≤ Gbar t := hG_mono h0_mem ht_mem ht.1
  have hβ0_gt1 : 1 < y.β 0 := lt_trans hβch1 (hmem 0 ⟨le_rfl, hs₁⟩).1
  have hβt_pos : 0 < y.β t := lt_trans (by linarith) (hmem t ht).1
  have hKt_pos : 0 < y.K t := lt_trans (by positivity) (hmem t ht).2.1
  have hβ0_rpow : (y.β 0) ^ (-γ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hβ0_gt1.le (by linarith)
  have hβt_rpow : 0 < (y.β t) ^ (-γ) := rpow_pos_of_pos hβt_pos _
  have hlogK_ge : Real.log (K₀ / 2) ≤ Real.log (y.K t) := by
    dsimp only [Gbar] at hG_ge
    rw [hK0] at hG_ge
    rw [Real.log_div hK₀.ne' two_ne_zero]
    nlinarith
  have hK_ge : K₀ / 2 ≤ y.K t := (Real.log_le_log_iff (by positivity) hKt_pos).mp hlogK_ge
  exact ⟨hβ_ge, hK_ge, hK_le⟩

/-- Blowup-alternative helper for continuation criterion `(d)`: if `τ` is strictly increasing with
bounded derivative on `[0, s₁)`, `τ 0 = 0`, `(τ t : EReal) < τmax` on `[0, s₁)`, and `|T(τ(t), X)| ≤ M`,
then `τ₁ := sSup (τ '' Ico 0 s₁)` satisfies `(τ₁ : EReal) < τmax`. -/
private lemma tau_sup_lt_tmax_of_bdd {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : EReal}
    {F T : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {s₁ M : ℝ}
    (hsol : IsFullPhysicalSol ν ρ F₀ T₀ τmax F T)
    (hs₁ : 0 < s₁) (hτ0 : τ 0 = 0)
    (hτ_lt : ∀ t ∈ Ico 0 s₁, (τ t : EReal) < τmax)
    (hτ_cont : ContinuousOn τ (Ico 0 s₁))
    (hτ_deriv : ∀ t ∈ Ico 0 s₁, ∃ v > 0, HasDerivWithinAt τ v (Ico 0 s₁) t)
    (hτ_bdd_deriv : ∃ L ≥ 0, ∀ t ∈ Ico 0 s₁, ∀ v, HasDerivWithinAt τ v (Ico 0 s₁) t → v ≤ L)
    (hT_bdd : ∀ t ∈ Ico 0 s₁, ∀ X : ℝ, |T (τ t) X| ≤ M) :
    ∃ τ₁ : ℝ, 0 ≤ τ₁ ∧ (τ₁ : EReal) < τmax ∧ ∀ t ∈ Ico 0 s₁, τ t ∈ Icc 0 τ₁ := by
  obtain ⟨L, hL0, hL⟩ := hτ_bdd_deriv
  have hτ_mono : StrictMonoOn τ (Ico 0 s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 s₁) hτ_cont fun t ht => ?_
    rw [interior_Ico] at ht
    obtain ⟨v, hv, hdv⟩ := hτ_deriv t ⟨ht.1.le, ht.2⟩
    rw [(hdv.hasDerivAt (Ico_mem_nhds ht.1 ht.2)).deriv]
    exact hv
  have hτ_le : ∀ t ∈ Ico 0 s₁, τ t ≤ L * s₁ := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 s₁ := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
    have hanti : AntitoneOn (fun r => τ r - L * r) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        ((hτ_cont.mono hsub).sub (continuousOn_const.mul continuousOn_id))
        (fun r hr => by
          rw [interior_Icc] at hr
          obtain ⟨v, _, hdv⟩ := hτ_deriv r (hsub ⟨hr.1.le, hr.2.le⟩)
          have hda := hdv.hasDerivAt (Ico_mem_nhds hr.1 (lt_trans hr.2 ht.2))
          exact (hda.sub ((hasDerivAt_id r).const_mul L)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [interior_Icc] at hr
          obtain ⟨v, _, hdv⟩ := hτ_deriv r (hsub ⟨hr.1.le, hr.2.le⟩)
          have hda := hdv.hasDerivAt (Ico_mem_nhds hr.1 (lt_trans hr.2 ht.2))
          have hdsub : HasDerivAt (fun x => τ x - L * x) (v - L) r :=
            (hda.sub ((hasDerivAt_id r).const_mul L)).congr_deriv (by ring)
          rw [hdsub.deriv]
          have hvL := hL r (hsub ⟨hr.1.le, hr.2.le⟩) v hdv
          linarith)
    have h0t := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [hτ0, mul_zero, sub_zero] at h0t
    have : L * t ≤ L * s₁ := mul_le_mul_of_nonneg_left ht.2.le hL0
    linarith
  have hne : (τ '' Ico 0 s₁).Nonempty := ⟨τ 0, 0, ⟨le_rfl, hs₁⟩, rfl⟩
  have hbdd : BddAbove (τ '' Ico 0 s₁) := ⟨L * s₁, by rintro _ ⟨t, ht, rfl⟩; exact hτ_le t ht⟩
  set τ₁ : ℝ := sSup (τ '' Ico 0 s₁)
  have hτ_mem : ∀ t ∈ Ico 0 s₁, τ t ∈ Icc 0 τ₁ := by
    intro t ht
    refine ⟨?_, le_csSup hbdd ⟨t, ht, rfl⟩⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hτ0]
    · rw [← hτ0]; exact (hτ_mono ⟨le_rfl, hs₁⟩ ht hpos).le
  have hτ₁_nn : 0 ≤ τ₁ := (hτ_mem 0 ⟨le_rfl, hs₁⟩).2 |> le_trans (by rw [hτ0])
  have hτ₁_le : (τ₁ : EReal) ≤ τmax := by
    by_contra hgt
    push Not at hgt
    rcases eq_or_ne τmax ⊤ with htop | hntop
    · rw [htop] at hgt; exact not_lt_of_ge le_top hgt
    · have hnbot : τmax ≠ ⊥ := by
        intro hbot; have := hsol.1; rw [hbot] at this; exact not_lt_of_ge bot_le this
      set τm : ℝ := τmax.toReal
      have hτmax_eq : τmax = (τm : EReal) := (EReal.coe_toReal hntop hnbot).symm
      rw [hτmax_eq, EReal.coe_lt_coe_iff] at hgt
      obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd hne).mp hgt
      have ht_lt := hτ_lt t ht
      rw [hτmax_eq, EReal.coe_lt_coe_iff] at ht_lt
      linarith
  have hτ₁_lt : (τ₁ : EReal) < τmax := by
    rcases lt_or_eq_of_le hτ₁_le with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨τ', hτ'mem, X, hTX⟩ := hsol.2.2.2.2.2.2.2.2.2 τ₁ heq.symm (max M 0)
      -- By IVT, every `τ' ∈ [0, τ₁)` lies in `τ '' Ico 0 s₁`
      obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hlt₂⟩ := (lt_csSup_iff hbdd hne).mp hτ'mem.2
      have hsub : Icc 0 t₂ ⊆ Ico 0 s₁ := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht₂.2⟩
      have hmem_iv : τ' ∈ Icc (τ 0) (τ t₂) := ⟨by rw [hτ0]; exact hτ'mem.1, hlt₂.le⟩
      obtain ⟨t, ht_icc, hτt⟩ := intermediate_value_Icc ht₂.1 (hτ_cont.mono hsub) hmem_iv
      have hbd := hT_bdd t (hsub ht_icc) X
      rw [hτt] at hbd
      have := (abs_le.mp hbd).2
      linarith [le_max_left M 0]
  exact ⟨τ₁, hτ₁_nn, hτ₁_lt, hτ_mem⟩

/-! ### 3. Literal `Need.ChartInputs`, standalone Proposition `rc9:chart` (a), and `rc9_chart_of` -/

/-- Minimal literal inputs for Proposition `rc9:chart` (#72):
1. Part III profile asymptotics (`assemblev3:mu`, `prof:bounds`) providing `β_ch`;
2. `C¹` regularity and joint continuity of derivatives of the spectral functionals `σ(U)` and
   `ℓ(R)` on the reflected chart domain (coming from `rc9:reg` (b)–(d) + `IsParamPhysicalFlow`),
   together with the `∂_h` identity `∂_h (σ(U)) = σ(-D V + (1 - χ) F_a + 2 b F_a)` (which feeds
   directly into `RC9Closure.dhG_formula`);
3. Exact PDE chain-rule identity `-(∂_z G · Φ) = chartPhaseRhsH0` along `G = 0`;
4. Static profile estimates at `s = 0` giving `1 / 2 ≤ ∂_h G(y₀(θ))` for large `β₀`. -/
def Need.ChartInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  -- (1) Part III profile asymptotics (`assemblev3:mu`, `prof:bounds`)
  (∃ (Nmu : PosPoly) (β_asy : ℝ), max βmin 1 < β_asy ∧
    ∀ β ≥ β_asy, 1 ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧
      0 ≤ refMu ν β ∧ refMu ν β ≤ Nmu.eval (refA ν β) * β ^ (-ν⁻¹)) ∧
  -- (2) Reflected `C¹` regularity of `(σ(U), ℓ(R))`, `∂_h (σ(U))`, and PDE identity on `G = 0`
  (∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ)
    (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ),
    max βmin 1 < βch → 0 < K₀ →
    IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
    let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
    let E := ℝ × ℝ × ℝ × ℝ
    let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
    let Ω₀ : Set (Θ × (E × ℝ)) :=
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
           (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
    let sigmaRaw : Θ → E × ℝ → ℝ := fun θ p =>
      if hβ : βmin ≤ p.1.1 then
        (PF.five p.1.1 hβ).sigmaFn
          ((stOf p).augUu ν ρ χ (F θ.1)) ((stOf p).augUv ν ρ χ (T θ.1))
      else 0
    let pinRawF : Θ → E × ℝ → ℝ := fun θ p =>
      if hβ : βmin ≤ p.1.1 then
        pinFnAt wPin ν p.1.1
          ((stOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
          ((stOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
      else 0
    -- Reflection extension to `τ < 0`: `g_ext(z, τ, h) = 2 g(z, 0, h) - g(z, -τ, h)`
    let reflOf : (Θ → E × ℝ → ℝ) → (Θ → E × ℝ → ℝ) := fun g θ p =>
      if 0 ≤ p.1.2.2.2 then g θ p
      else 2 * g θ ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2) -
           g θ ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)
    let sigmaExt := reflOf sigmaRaw
    let pinExt := reflOf pinRawF
    -- (2a) `C¹` in `y` and jointly continuous `(f, Df)` on `Ω₀`
    ContinuousOn (fun q : Θ × (E × ℝ) => sigmaExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (sigmaExt q.1) q.2) Ω₀ ∧
    (∀ θ : Θ, ContDiffOn ℝ 1 (sigmaExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => pinExt q.1 q.2) Ω₀ ∧
    ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (pinExt q.1) q.2) Ω₀ ∧
    (∀ θ : Θ, ContDiffOn ℝ 1 (pinExt θ) {p | (θ, p) ∈ Ω₀}) ∧
    -- (2b) Exact `∂_h (σ(U))` on `τ ≥ 0` (feeding `RC9Closure.dhG_formula`)
    (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : βmin ≤ q.2.1.1,
      let ys := stOf q.2
      let S := PF.five q.2.1.1 hβ
      let DV := (dilOp (ys.cutVu ν ρ χ (F q.1.1)), dilOp (ys.cutVv ν ρ χ (T q.1.1)))
      let G1 := (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν q.2.1.1 x,
                 fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν q.2.1.1 x)
      let Fa := (refFaU ν q.2.1.1, refFaV ν q.2.1.1)
      dPhase (sigmaExt q.1) q.2 =
        S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                  (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) ∧
      S.sigmaFn (fun x => -DV.1 x + G1.1 x + 2 * ys.b * Fa.1 x)
                (fun x => -DV.2 x + G1.2 x + 2 * ys.b * Fa.2 x) =
        -S.sigmaFn DV.1 DV.2 + S.sigmaFn G1.1 G1.2 + 2 * ys.b * S.sigmaFn Fa.1 Fa.2) ∧
    -- (2c) PDE chain-rule identity `-(∂_z G · Φ) = chartPhaseRhsH0` along any chart trajectory
    (∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
      y.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
        {s | 0 ≤ s ∧ (s : EReal) < smax} →
      ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
        let Gext : E × ℝ → ℝ := fun q =>
          (stOf q).b - q.1.2.2.1 - sigmaExt θ q
        let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F θ.1) (T θ.1) hβ,
          ys.phiTau ρ);
        -(fderiv ℝ Gext p (Φval, (0 : ℝ))) =
          chartPhaseRhsH0 PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ)) ∧
  -- (3) Initial transversality `1 / 2 ≤ ∂_h G(y₀(θ))` for large `β₀` (paper lines 30314–30320)
  (∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ βtrans : ℝ, max βmin 1 < βtrans ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
        βtrans ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
        let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
        let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
        let k₀ := pinFnAt wPin ν β₀
          (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
        let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
        1 / 2 ≤ y₀m.dPhaseG PF ρ χ Fconst Tconst hβ₀)

/-- Helper: `C¹` regularity and joint continuity of the scalar chart velocities
`(Φ_β, Φ_K, Φ_τ)` on `Ω₀` directly from `rc9_reg_statement' PF` part `(a)`! -/
private lemma scalar_phi_C1_of_reg {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hReg : rc9_reg_statement' PF) {βch K₀ : ℝ}
    (hβch_reg : ∀ β₁ β₂, βch < β₁ → β₁ ≤ β₂ →
      (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (refA ν) β ∧ DifferentiableAt ℝ (refMu ν) β ∧
        DifferentiableAt ℝ (refP ν) β) ∧
      ContinuousOn (refA ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refA ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refMu ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refMu ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refP ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refP ν)) (Icc β₁ β₂))
    (hβch1 : 1 < βch) (hK₀ : 0 < K₀)
    (hdenom : ∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀),
      calWdot β < pExp ρ * chartB ρ β K) :
    let E := ℝ × ℝ × ℝ × ℝ
    let U0 : Set (E × ℝ) :=
      {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧ -1 / 4 < p.2 ∧ p.2 < 1 / 4}
    let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
    ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).phiBeta ν ρ) U0 ∧
    ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).phiK ν) U0 ∧
    ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).phiTau ρ) U0 ∧
    ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).P ν) U0 := by
  have _ := hReg; have _ := hν1; have _ := hν2
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hC1_of_Icc : ∀ f : ℝ → ℝ,
      (∀ β₁ β₂, βch < β₁ → β₁ ≤ β₂ →
        (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ f β) ∧ ContinuousOn (deriv f) (Icc β₁ β₂)) →
      ContDiffOn ℝ 1 f (Ioi βch) := by
    intro f hf
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
    · have h1 := (hf β β hβ le_rfl).1 β ⟨le_rfl, le_rfl⟩
      exact h1.differentiableWithinAt
    · set a₁ := (βch + β) / 2
      set b₁ := β + 1
      have ha1 : βch < a₁ := by dsimp [a₁]; linarith [Set.mem_Ioi.mp hβ]
      have hab : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith [Set.mem_Ioi.mp hβ]
      have hβ_oo : β ∈ Ioo a₁ b₁ := ⟨by dsimp [a₁]; linarith [Set.mem_Ioi.mp hβ], by dsimp [b₁]; linarith⟩
      have hc := ((hf a₁ b₁ ha1 hab).2.continuousAt (Icc_mem_nhds hβ_oo.1 hβ_oo.2))
      have heq : derivWithin f (Ioi βch) =ᶠ[𝓝 β] deriv f :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hβ) fun t ht =>
          derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)
      exact (hc.congr heq.symm).continuousWithinAt
  have ha_C1 : ContDiffOn ℝ 1 (refA ν) (Ioi βch) :=
    hC1_of_Icc (refA ν) fun β₁ β₂ h1 h2 =>
      let r := hβch_reg β₁ β₂ h1 h2; ⟨fun β hβ => (r.1 β hβ).1, r.2.2.1⟩
  have hμ_C1 : ContDiffOn ℝ 1 (refMu ν) (Ioi βch) :=
    hC1_of_Icc (refMu ν) fun β₁ β₂ h1 h2 =>
      let r := hβch_reg β₁ β₂ h1 h2; ⟨fun β hβ => (r.1 β hβ).2.1, r.2.2.2.2.1⟩
  have hP_C1 : ContDiffOn ℝ 1 (refP ν) (Ioi βch) :=
    hC1_of_Icc (refP ν) fun β₁ β₂ h1 h2 =>
      let r := hβch_reg β₁ β₂ h1 h2; ⟨fun β hβ => (r.1 β hβ).2.2, r.2.2.2.2.2.2⟩
  let U0 : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
    {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧ -1 / 4 < p.2 ∧ p.2 < 1 / 4}
  have hcβ_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => p.1.1) U0 :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hcK_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => p.1.2.1) U0 :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have hch_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => p.2) U0 :=
    contDiff_snd.contDiffOn
  have hca_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => refA ν p.1.1) U0 :=
    ha_C1.comp hcβ_p (fun p hp => hp.1)
  have hcμ_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => refMu ν p.1.1) U0 :=
    hμ_C1.comp hcβ_p (fun p hp => hp.1)
  have hcP_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => refP ν p.1.1) U0 :=
    hP_C1.comp hcβ_p (fun p hp => hp.1)
  have hcA_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => Real.exp (2 * p.2)) U0 :=
    (contDiffOn_const.mul hch_p).exp
  have hcB_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => chartB ρ p.1.1 p.1.2.1) U0 := by
    have hdiv : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => p.1.1 / ((ρ : ℝ) * p.1.2.1)) U0 :=
      hcβ_p.div (contDiffOn_const.mul hcK_p) (fun p hp =>
        (mul_pos hρ_pos (lt_trans (by positivity) hp.2.1)).ne')
    refine hdiv.rpow_const_of_ne (fun p hp => ?_)
    exact (div_pos (lt_trans (by linarith) hp.1) (mul_pos hρ_pos (lt_trans (by positivity) hp.2.1))).ne'
  have hclog_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => Real.log p.1.1) U0 :=
    hcβ_p.log (fun p hp => (lt_trans (by linarith) hp.1).ne')
  have hcloglog_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => Real.log (Real.log p.1.1)) U0 :=
    hclog_p.log (fun p hp => (Real.log_pos (lt_trans hβch1 hp.1)).ne')
  have hcW_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => calW p.1.1) U0 := by
    unfold calW
    exact (contDiffOn_const.mul hclog_p).add (contDiffOn_const.mul hcloglog_p)
  have hcWdot_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => calWdot p.1.1) U0 := by
    unfold calWdot
    exact contDiffOn_const.add (contDiffOn_const.div hclog_p fun p hp =>
      (Real.log_pos (lt_trans hβch1 hp.1)).ne')
  have hce_p : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      ChartState.speedE ν ρ ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩) U0 := by
    unfold ChartState.speedE chartSpeed ChartState.A ChartState.a ChartState.mu ChartState.B
    dsimp only
    refine (hcA_p.mul ((contDiffOn_const.mul hca_p).sub
      ((contDiffOn_const.mul hcB_p).mul hcμ_p))).div
      ((contDiffOn_const.mul hcB_p).sub hcWdot_p) (fun p hp => ?_)
    exact (sub_pos.mpr (hdenom p.1.1 hp.1 p.1.2.1 ⟨hp.2.1, hp.2.2.1⟩)).ne'
  refine ⟨?_, ?_, ?_, hcP_p⟩
  · unfold ChartState.phiBeta; exact hcβ_p.mul hce_p
  · unfold ChartState.phiK ChartState.A ChartState.mu; exact ((hcA_p.mul hcμ_p).mul hcK_p).neg
  · unfold ChartState.phiTau ChartState.lam
    dsimp only
    exact (((((hcW_p.sub hcB_p).div_const 2).add hch_p).exp).pow 2)

/-- **Standalone Proposition `rc9:chart` part `(a)` (paper lines 30265–30270)**:
on the reflected chart domain `Ω₀`, `G_ext` and `Φ_ext` are `C¹` in `y` with jointly continuous
values and derivatives in `(θ, y)`, and on `τ ≥ 0` the phase derivative `dPhase (G_ext θ)` agrees
with `ChartState.dPhaseG` via `RC9Closure.dhG_formula`. -/
theorem rc9_chart_part_a_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 PF C)
    (hReg : rc9_reg_statement' PF) (hIn : Need.ChartInputs PF ρ C χ)
    {βch K₀ : ℝ} {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ}
    {τmax : (Fin 4 → ℝ) → EReal} {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ}
    (hβch_reg : ∀ β₁ β₂, βch < β₁ → β₁ ≤ β₂ →
      (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (refA ν) β ∧ DifferentiableAt ℝ (refMu ν) β ∧
        DifferentiableAt ℝ (refP ν) β) ∧
      ContinuousOn (refA ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refA ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refMu ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refMu ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refP ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refP ν)) (Icc β₁ β₂))
    (hβch_gt : max βmin 1 < βch) (hK₀ : 0 < K₀)
    (hdenom : ∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), calWdot β < pExp ρ * chartB ρ β K)
    (hflow : IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T) :
    let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
    let E := ℝ × ℝ × ℝ × ℝ
    let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
    let Ω₀ : Set (Θ × (E × ℝ)) :=
      {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
           (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
    ∃ (Gext : Θ → E × ℝ → ℝ) (Φext : Θ → E × ℝ → E),
      IsOpen Ω₀ ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => Gext q.1 q.2) Ω₀ ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2) Ω₀ ∧
      (∀ θ : Θ, ContDiffOn ℝ 1 (Gext θ) {p | (θ, p) ∈ Ω₀}) ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => Φext q.1 q.2) Ω₀ ∧
      ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2) Ω₀ ∧
      (∀ θ : Θ, ContDiffOn ℝ 1 (Φext θ) {p | (θ, p) ∈ Ω₀}) ∧
      (∀ q ∈ Ω₀, (Φext q.1 q.2).1 = (stOf q.2).phiBeta ν ρ ∧
        (Φext q.1 q.2).2.1 = (stOf q.2).phiK ν ∧
        (Φext q.1 q.2).2.2.2 = (stOf q.2).phiTau ρ) ∧
      (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : βmin ≤ q.2.1.1,
        let ys := stOf q.2
        Gext q.1 q.2 = ys.gaugeG PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
        dPhase (Gext q.1) q.2 = ys.dPhaseG PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
        Φext q.1 q.2 = (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F q.1.1) (T q.1.1) hβ,
          ys.phiTau ρ)) ∧
      (∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
        y.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
          {s | 0 ≤ s ∧ (s : EReal) < smax} →
        ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
          let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik PF ρ χ (F θ.1) (T θ.1) hβ,
            ys.phiTau ρ);
          -(fderiv ℝ (Gext θ) p (Φval, (0 : ℝ))) =
            chartPhaseRhsH0 PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ) := by
  have hβch1 : 1 < βch := lt_of_le_of_lt (le_max_right _ _) hβch_gt
  have hβch_min : βmin < βch := lt_of_le_of_lt (le_max_left _ _) hβch_gt
  obtain ⟨_, hRegInputs, _⟩ := hIn hν1 hν2 hρ hpL hχ hK2
  obtain ⟨hsig_c, hdsig_c, hsig_1, hpin_c, hdpin_c, hpin_1, hdh_sig, hpde_in⟩ :=
    hRegInputs βch K₀ F₀ T₀ τmax F T hβch_gt hK₀ hflow
  obtain ⟨hc_phiB, hc_phiK, hc_phiT, hc_P⟩ :=
    scalar_phi_C1_of_reg PF ρ hν1 hν2 hρ hReg hβch_reg hβch1 hK₀ hdenom
  let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
  let E := ℝ × ℝ × ℝ × ℝ
  let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
  let U0 : Set (E × ℝ) :=
    {p | βch < p.1.1 ∧ K₀ / 4 < p.1.2.1 ∧ p.1.2.1 < 2 * K₀ ∧ -1 / 4 < p.2 ∧ p.2 < 1 / 4}
  let Ω₀ : Set (Θ × (E × ℝ)) :=
    {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
         (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
  have hU0_open : IsOpen U0 := by
    have hc1 : Continuous (fun p : E × ℝ => p.1.1) := continuous_fst.comp continuous_fst
    have hc2 : Continuous (fun p : E × ℝ => p.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hc3 : Continuous (fun p : E × ℝ => p.2) := continuous_snd
    have hEq : U0 = {p : E × ℝ | βch < p.1.1} ∩ ({p : E × ℝ | K₀ / 4 < p.1.2.1} ∩
        ({p : E × ℝ | p.1.2.1 < 2 * K₀} ∩ ({p : E × ℝ | -1 / 4 < p.2} ∩ {p : E × ℝ | p.2 < 1 / 4}))) := by
      ext p; simp [U0]
    rw [hEq]
    refine (isOpen_lt continuous_const hc1).inter ?_
    refine (isOpen_lt continuous_const hc2).inter ?_
    refine (isOpen_lt hc2 continuous_const).inter ?_
    exact (isOpen_lt continuous_const hc3).inter (isOpen_lt hc3 continuous_const)
  have hΩ₀_open : IsOpen Ω₀ := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hU_mem : Prod.snd ⁻¹' U0 ∈ 𝓝 q :=
      (hU0_open.preimage continuous_snd).mem_nhds ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩
    obtain ⟨δ, hδ, hδ_open⟩ := hflow.2.1 q.1.1 q.1.2 |q.2.1.2.2.2| (abs_nonneg _) hq.2.2.2.2.2 1 one_pos
    have hball_mem : {q' : Θ × (E × ℝ) |
        (∀ i : Fin 4, |q'.1.1 i - q.1.1 i| < δ) ∧ abs (|q'.2.1.2.2.2| - |q.2.1.2.2.2|) < δ} ∈ 𝓝 q := by
      have h1 : {q' : Θ × (E × ℝ) | dist q'.1.1 q.1.1 < δ} ∈ 𝓝 q :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst |>.dist continuous_const)
          continuous_const).mem_nhds (by simp [hδ])
      have h2 : {q' : Θ × (E × ℝ) | abs (|q'.2.1.2.2.2| - |q.2.1.2.2.2|) < δ} ∈ 𝓝 q := by
        have hc : Continuous (fun q' : Θ × (E × ℝ) => abs (|q'.2.1.2.2.2| - |q.2.1.2.2.2|)) :=
          ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp
            continuous_snd).abs.sub continuous_const |>.abs
        exact (isOpen_lt hc continuous_const).mem_nhds (by simp [hδ])
      refine Filter.mem_of_superset (inter_mem h1 h2) fun q' hq' => ⟨fun i => ?_, hq'.2⟩
      have hi : dist (q'.1.1 i) (q.1.1 i) ≤ dist q'.1.1 q.1.1 := dist_le_pi_dist q'.1.1 q.1.1 i
      rw [Real.dist_eq] at hi
      exact lt_of_le_of_lt hi hq'.1
    refine Filter.mem_of_superset (inter_mem hU_mem hball_mem) fun q' hq' => ?_
    have hτ' := (hδ_open q'.1.1 q'.1.2 hq'.2.1 |q'.2.1.2.2.2| (abs_nonneg _) hq'.2.2).1
    exact ⟨hq'.1.1, hq'.1.2.1, hq'.1.2.2.1, hq'.1.2.2.2.1, hq'.1.2.2.2.2, hτ'⟩
  have hsub_U0 : ∀ θ : Θ, {p : E × ℝ | (θ, p) ∈ Ω₀} ⊆ U0 := fun _ _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hslice_open : ∀ θ : Θ, IsOpen {p : E × ℝ | (θ, p) ∈ Ω₀} := fun θ =>
    hΩ₀_open.preimage (continuous_const.prodMk continuous_id)
  let reflOf : (Θ → E × ℝ → ℝ) → (Θ → E × ℝ → ℝ) := fun g θ p =>
    if 0 ≤ p.1.2.2.2 then g θ p
    else 2 * g θ ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2) -
         g θ ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)
  let sigmaExt : Θ → E × ℝ → ℝ := reflOf fun θ p =>
    if hβ : βmin ≤ p.1.1 then
      (PF.five p.1.1 hβ).sigmaFn ((stOf p).augUu ν ρ χ (F θ.1)) ((stOf p).augUv ν ρ χ (T θ.1))
    else 0
  let pinExt : Θ → E × ℝ → ℝ := reflOf fun θ p =>
    if hβ : βmin ≤ p.1.1 then
      pinFnAt wPin ν p.1.1
        ((stOf p).remRu PF ρ χ (F θ.1) (T θ.1) hβ)
        ((stOf p).remRv PF ρ χ (F θ.1) (T θ.1) hβ)
    else 0
  let Gext : Θ → E × ℝ → ℝ := fun θ p => (stOf p).b - p.1.2.2.1 - sigmaExt θ p
  let Φext : Θ → E × ℝ → E := fun θ p =>
    ((stOf p).phiBeta ν ρ, (stOf p).phiK ν,
      (stOf p).P ν * (pinExt θ p - p.1.2.2.1), (stOf p).phiTau ρ)
  -- `b - k` is `C¹` independent of `θ`
  have hbk_1 : ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) U0 := by
    unfold ChartState.b
    exact (((((contDiffOn_const.mul contDiffOn_snd).exp).sub contDiffOn_const).div_const 2).sub
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffOn)
  have hk_1 : ContDiffOn ℝ 1 (fun p : E × ℝ => p.1.2.2.1) U0 :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffOn
  have hG1 : ∀ θ : Θ, ContDiffOn ℝ 1 (Gext θ) {p | (θ, p) ∈ Ω₀} := fun θ =>
    (hbk_1.mono (hsub_U0 θ)).sub (hsig_1 θ)
  have hΦk1 : ∀ θ : Θ, ContDiffOn ℝ 1 (fun p : E × ℝ => (stOf p).P ν * (pinExt θ p - p.1.2.2.1))
      {p | (θ, p) ∈ Ω₀} := fun θ =>
    (hc_P.mono (hsub_U0 θ)).mul ((hpin_1 θ).sub (hk_1.mono (hsub_U0 θ)))
  have hΦ1 : ∀ θ : Θ, ContDiffOn ℝ 1 (Φext θ) {p | (θ, p) ∈ Ω₀} := fun θ =>
    (hc_phiB.mono (hsub_U0 θ)).prodMk ((hc_phiK.mono (hsub_U0 θ)).prodMk
      ((hΦk1 θ).prodMk (hc_phiT.mono (hsub_U0 θ))))
  -- Joint continuity of `Gext`, `fderiv Gext`, `Φext`, `fderiv Φext` on `Ω₀`
  have hGc : ContinuousOn (fun q : Θ × (E × ℝ) => Gext q.1 q.2) Ω₀ :=
    (hbk_1.continuousOn.comp continuousOn_snd fun q hq => hsub_U0 q.1 hq).sub hsig_c
  have hdGc : ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2) Ω₀ := by
    have heq : EqOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2)
        (fun q : Θ × (E × ℝ) => fderiv ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 -
          fderiv ℝ (sigmaExt q.1) q.2) Ω₀ := by
      intro q hq
      have h1 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 :=
        ((hbk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt
          (by norm_num)
      have h2 : DifferentiableAt ℝ (sigmaExt q.1) q.2 :=
        ((hsig_1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt (by norm_num)
      exact fderiv_sub h1 h2
    refine ((hbk_1.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd
      (fun q hq => hsub_U0 q.1 hq) |>.sub hdsig_c).congr heq
  have hΦc : ContinuousOn (fun q : Θ × (E × ℝ) => Φext q.1 q.2) Ω₀ := by
    have hmap : MapsTo (Prod.snd : Θ × (E × ℝ) → E × ℝ) Ω₀ U0 := fun q hq => hsub_U0 q.1 hq
    have hc1 := hc_phiB.continuousOn.comp continuousOn_snd hmap
    have hc2 := hc_phiK.continuousOn.comp continuousOn_snd hmap
    have hc3 := (hc_P.continuousOn.comp continuousOn_snd hmap).mul
      (hpin_c.sub (hk_1.continuousOn.comp continuousOn_snd hmap))
    have hc4 := hc_phiT.continuousOn.comp continuousOn_snd hmap
    exact hc1.prodMk (hc2.prodMk (hc3.prodMk hc4))
  have hdΦc : ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2) Ω₀ := by
    have hmap : MapsTo (Prod.snd : Θ × (E × ℝ) → E × ℝ) Ω₀ U0 := fun q hq => hsub_U0 q.1 hq
    have hd1 := (hc_phiB.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hd2 := (hc_phiK.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hd4 := (hc_phiT.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hdP := (hc_P.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hdk := (hk_1.continuousOn_fderiv_of_isOpen hU0_open le_rfl).comp continuousOn_snd hmap
    have hcP := hc_P.continuousOn.comp continuousOn_snd hmap
    have hck := hk_1.continuousOn.comp continuousOn_snd hmap
    have hd3 : ContinuousOn (fun q : Θ × (E × ℝ) =>
        fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2) Ω₀ := by
      have heq : EqOn (fun q : Θ × (E × ℝ) =>
            fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2)
          (fun q : Θ × (E × ℝ) =>
            (stOf q.2).P ν • (fderiv ℝ (pinExt q.1) q.2 - fderiv ℝ (fun p : E × ℝ => p.1.2.2.1) q.2) +
            (pinExt q.1 q.2 - q.2.1.2.2.1) • fderiv ℝ (fun p : E × ℝ => (stOf p).P ν) q.2) Ω₀ := by
        intro q hq
        have hP_d : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).P ν) q.2 :=
          ((hc_P q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt
            (by norm_num)
        have hp_d : DifferentiableAt ℝ (pinExt q.1) q.2 :=
          ((hpin_1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt
            (by norm_num)
        have hk_d : DifferentiableAt ℝ (fun p : E × ℝ => p.1.2.2.1) q.2 :=
          ((hk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt
            (by norm_num)
        have hmul : fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2 =
            (stOf q.2).P ν • fderiv ℝ (fun p : E × ℝ => pinExt q.1 p - p.1.2.2.1) q.2 +
            (pinExt q.1 q.2 - q.2.1.2.2.1) • fderiv ℝ (fun p : E × ℝ => (stOf p).P ν) q.2 :=
          fderiv_mul hP_d (hp_d.sub hk_d)
        have hsub' : fderiv ℝ (fun p : E × ℝ => pinExt q.1 p - p.1.2.2.1) q.2 =
            fderiv ℝ (pinExt q.1) q.2 - fderiv ℝ (fun p : E × ℝ => p.1.2.2.1) q.2 :=
          fderiv_sub hp_d hk_d
        exact hmul.trans (by rw [hsub'])
      exact ((hcP.smul (hdpin_c.sub hdk)).add ((hpin_c.sub hck).smul hdP)).congr heq
    have heqΦ : EqOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2)
        (fun q : Θ × (E × ℝ) =>
          (fderiv ℝ (fun p : E × ℝ => (stOf p).phiBeta ν ρ) q.2).prod
            ((fderiv ℝ (fun p : E × ℝ => (stOf p).phiK ν) q.2).prod
              ((fderiv ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2).prod
                (fderiv ℝ (fun p : E × ℝ => (stOf p).phiTau ρ) q.2)))) Ω₀ := by
      intro q hq
      have d1 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).phiBeta ν ρ) q.2 :=
        ((hc_phiB q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
      have d2 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).phiK ν) q.2 :=
        ((hc_phiK q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
      have d3 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).P ν * (pinExt q.1 p - p.1.2.2.1)) q.2 :=
        ((hΦk1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt (by norm_num)
      have d4 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).phiTau ρ) q.2 :=
        ((hc_phiT q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
      exact (d1.hasFDerivAt.prodMk (d2.hasFDerivAt.prodMk (d3.hasFDerivAt.prodMk d4.hasFDerivAt))).fderiv
    have hprodCLM : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        {f : Θ × (E × ℝ) → (X →L[ℝ] Y)} {g : Θ × (E × ℝ) → (X →L[ℝ] Z)},
        ContinuousOn f Ω₀ → ContinuousOn g Ω₀ →
        ContinuousOn (fun q => (f q).prod (g q)) Ω₀ := by
      intro X Y Z _ _ _ _ _ _ f g hf hg q₀ hq₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hf q₀ hq₀) ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hg q₀ hq₀) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist => ?_⟩
      have hd1 : ‖f q - f q₀‖ < ε := by
        simpa [dist_eq_norm] using h1 hq (lt_of_lt_of_le hdist (min_le_left _ _))
      have hd2 : ‖g q - g q₀‖ < ε := by
        simpa [dist_eq_norm] using h2 hq (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [dist_eq_norm]
      have hle : ‖(f q).prod (g q) - (f q₀).prod (g q₀)‖ ≤ max ‖f q - f q₀‖ ‖g q - g q₀‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) (le_max_left _ _)) fun x => ?_
        have heq : ((f q).prod (g q) - (f q₀).prod (g q₀)) x = ((f q - f q₀) x, (g q - g q₀) x) := by
          ext <;> simp
        rw [heq, Prod.norm_def]
        exact max_le (le_trans ((f q - f q₀).le_opNorm x)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)))
          (le_trans ((g q - g q₀).le_opNorm x)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))
      exact lt_of_le_of_lt hle (max_lt hd1 hd2)
    have hprod_all := hprodCLM hd1 (hprodCLM hd2 (hprodCLM hd3 hd4))
    exact hprod_all.congr heqΦ
  refine ⟨Gext, Φext, hΩ₀_open, hGc, hdGc, hG1, hΦc, hdΦc, hΦ1,
    fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, hpde_in⟩
  intro q hq hτ_nn hβ
  have hsig_eq : sigmaExt q.1 q.2 =
      (PF.five q.2.1.1 hβ).sigmaFn ((stOf q.2).augUu ν ρ χ (F q.1.1))
        ((stOf q.2).augUv ν ρ χ (T q.1.1)) := by
    simp only [sigmaExt, reflOf, hτ_nn, ↓reduceIte, hβ, ↓reduceDIte]
  have hpin_eq : pinExt q.1 q.2 =
      pinFnAt wPin ν q.2.1.1 ((stOf q.2).remRu PF ρ χ (F q.1.1) (T q.1.1) hβ)
        ((stOf q.2).remRv PF ρ χ (F q.1.1) (T q.1.1) hβ) := by
    simp only [pinExt, reflOf, hτ_nn, ↓reduceIte, hβ, ↓reduceDIte]
  refine ⟨?_, ?_, ?_⟩
  · unfold ChartState.gaugeG; dsimp only [Gext]; rw [hsig_eq]
  · -- Derive `dPhase (Gext q.1) q.2 = dPhaseG` via `dhG_formula` algebra
    have hdbk : dPhase (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 = (stOf q.2).A := by
      have hd1 : HasDerivAt (fun h : ℝ => (Real.exp (2 * h) - 1) / 2 - q.2.1.2.2.1)
          (Real.exp (2 * q.2.2)) q.2.2 := by
        have he : HasDerivAt (fun h : ℝ => Real.exp (2 * h)) (Real.exp (2 * q.2.2) * (2 * 1)) q.2.2 :=
          ((hasDerivAt_id q.2.2).const_mul (2 : ℝ)).exp
        exact (((he.sub_const 1).div_const 2).sub_const q.2.1.2.2.1).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun h : ℝ => (stOf (q.2.1, h)).b - q.2.1.2.2.1)
          (dPhase (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2) q.2.2 := by
        have hdiff : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 :=
          ((hbk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
        exact hdiff.hasFDerivAt.comp_hasDerivAt q.2.2 ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
      exact hd2.unique hd1
    have h1 : DifferentiableAt ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 :=
      ((hbk_1 q.2 (hsub_U0 q.1 hq)).contDiffAt (hU0_open.mem_nhds (hsub_U0 q.1 hq))).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (sigmaExt q.1) q.2 :=
      ((hsig_1 q.1 q.2 hq).contDiffAt ((hslice_open q.1).mem_nhds hq)).differentiableAt (by norm_num)
    have hdG_sub : dPhase (Gext q.1) q.2 =
        dPhase (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 - dPhase (sigmaExt q.1) q.2 := by
      unfold dPhase
      have hfd : fderiv ℝ (fun p : E × ℝ => ((stOf p).b - p.1.2.2.1) - sigmaExt q.1 p) q.2 =
          fderiv ℝ (fun p : E × ℝ => (stOf p).b - p.1.2.2.1) q.2 - fderiv ℝ (sigmaExt q.1) q.2 :=
        fderiv_sub h1 h2
      change (fderiv ℝ (fun p : E × ℝ => ((stOf p).b - p.1.2.2.1) - sigmaExt q.1 p) q.2) ((0 : E), (1 : ℝ)) = _
      rw [hfd, FunLike.coe_sub, Pi.sub_apply]
    obtain ⟨hsig_d1, hsig_d2⟩ := hdh_sig q hq hτ_nn hβ
    rw [hdG_sub, hdbk, hsig_d1, hsig_d2]
    unfold ChartState.dPhaseG
    dsimp only [stOf]
    ring
  · unfold ChartState.phik; dsimp only [Φext]; rw [hpin_eq]

/-- Polymorphic helper lifting `ContinuousOn` from `Subtype P × ℝ` to `X × ℝ` without unfolding. -/
private lemma continuousOn_lift_subtype {X : Type*} [MetricSpace X] {P : X → Prop} [DecidablePred P]
    {Y : Type*} [MetricSpace Y] {J : {x // P x} → Set ℝ} {smax : X → EReal}
    (hiff : ∀ (x : X) (hx : P x) (s : ℝ), (0 ≤ s ∧ (s : EReal) < smax x) ↔ s ∈ J ⟨x, hx⟩)
    {f : {x // P x} → ℝ → Y}
    (hf : ContinuousOn (fun p : {x // P x} × ℝ => f p.1 p.2) {p | p.2 ∈ J p.1})
    (y₀ : Y) :
    ContinuousOn (fun p : X × ℝ => if hx : P p.1 then f ⟨p.1, hx⟩ p.2 else y₀)
      {p | P p.1 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} := by
  rintro ⟨x, s⟩ hp
  have hc := hf (⟨x, hp.1⟩, s) ((hiff x hp.1 s).mp ⟨hp.2.1, hp.2.2⟩)
  rw [Metric.continuousWithinAt_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := hc ε hε
  refine ⟨δ, hδ, fun q hq hdist => ?_⟩
  simp only [hq.1, hp.1, ↓reduceDIte]
  have hmem : ((⟨q.1, hq.1⟩ : {x // P x}), q.2) ∈ {p : {x // P x} × ℝ | p.2 ∈ J p.1} :=
    (hiff q.1 hq.1 q.2).mp ⟨hq.2.1, hq.2.2⟩
  have hdist' : dist ((⟨q.1, hq.1⟩ : {x // P x}), q.2) ((⟨x, hp.1⟩ : {x // P x}), s) < δ := by
    simpa only [Prod.dist_eq, Subtype.dist_eq] using hdist
  exact hδ_bd hmem hdist'

set_option maxHeartbeats 800000 in
/-- **Proposition `rc9:chart` (#72, paper line 30263 — consumed by `rc9:main`)**:
proves `rc9_chart_statement' PF ρ C χ` chaining `rc9_admissible_of`, `rc9_reg_of`,
`rc9_chart_part_a_of`, `chart_param_flow_open`, `beta_ch_exists_of_mu`, `K_bounds_of_chart_ode`,
`tau_sup_lt_tmax_of_bdd`, and literal `Need.ChartInputs PF ρ C χ`. -/
theorem rc9_chart_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' PF ρ C χ)
    (hReg : rc9_reg_statement' PF)
    (hIn : Need.ChartInputs PF ρ C χ) :
    rc9_chart_statement' PF ρ C χ := by
  classical
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨⟨Nmu, β_asy, hβ_asy_gt, hmu_asy⟩, hRegIn, hTrans⟩ := hIn hν1 hν2 hρ hpL hχ hK2
  obtain ⟨βch0, hβch0_gt, hβch0_asy, hβch0_prop⟩ :=
    beta_ch_exists_of_mu (C := C) hν1 hν2 hρ hpL hβ_asy_gt hmu_asy
  obtain ⟨βreg, hβreg_min, hReg_on⟩ := hReg hν1.le hν2
  obtain ⟨_, Nadm, _, _, βadm, _, _, hAdm_on⟩ := hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βtrans, hβtrans_gt, hTrans_on⟩ := hTrans M₀ Pf Pamp hPf1 hPamp1
  -- Threshold `β_b0` ensuring `(Nadm(a₀) + 1) * Δ₀ < 1 / 8`, hence `|familyB0| < 1 / 8` and `|familyH0| < 1 / 4`
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  let Ppoly : PosPoly := PosPoly.mul (PosPoly.add Nadm (PosPoly.const 1 one_pos)) M₀
  have htb0 : Tendsto (fun β : ℝ => Ppoly.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg Ppoly (sub_pos.mpr hp1)
  obtain ⟨β_b0, hβ_b0⟩ := eventually_atTop.mp (htb0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  set βch : ℝ := max (max (max βch0 βreg) (max βadm βtrans)) β_b0
  have hβch_0 : βch0 ≤ βch := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβch_reg_le : βreg ≤ βch := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβch_adm : βadm ≤ βch := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβch_trans : βtrans ≤ βch := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβch_b0 : β_b0 ≤ βch := le_max_right _ _
  have hβch_gt : max βmin 1 < βch := lt_of_lt_of_le hβch0_gt hβch_0
  have hβch1 : 1 < βch := lt_of_le_of_lt (le_max_right _ _) hβch_gt
  have hβch_min : βmin < βch := lt_of_le_of_lt (le_max_left _ _) hβch_gt
  refine ⟨βch, hβch_gt, fun β hβ K hK =>
    let p := hβch0_prop β (hβch_0.trans hβ) K hK; ⟨p.1, p.2.1⟩, ?_⟩
  intro β₀ K₀ hβ₀ hβ₀_gt hK₀_lo hK₀_hi αOf hα_cont hα_range τmax F T hflow
  let F₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
  let T₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
  have hK_sub : ∀ K ∈ Icc (K₀ / 4) (2 * K₀), K ∈ Icc (C.Kminus / 4) (2 * C.Kplus) := fun K hK =>
    ⟨by linarith [hK.1, hK₀_lo], by linarith [hK.2, hK₀_hi]⟩
  have hβch_reg' : ∀ β₁ β₂, βch < β₁ → β₁ ≤ β₂ →
      (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (refA ν) β ∧ DifferentiableAt ℝ (refMu ν) β ∧
        DifferentiableAt ℝ (refP ν) β) ∧
      ContinuousOn (refA ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refA ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refMu ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refMu ν)) (Icc β₁ β₂) ∧
      ContinuousOn (refP ν) (Icc β₁ β₂) ∧ ContinuousOn (deriv (refP ν)) (Icc β₁ β₂) := by
    intro β₁ β₂ h1 h2
    have r := hReg_on β₁ β₂ (hβch_reg_le.trans h1.le) h2
    exact ⟨fun β hβ => let s := r.1 β hβ; ⟨s.1.choose_spec.2.differentiableAt, s.2.1, s.2.2⟩,
      r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1⟩
  have hdenom : ∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), calWdot β < pExp ρ * chartB ρ β K := by
    intro β hβ K hK
    have hp := (hβch0_prop β (hβch_0.trans hβ.le) K (hK_sub K (Ioo_subset_Icc_self hK))).1
    have hWpos : 0 < calWdot β := by
      unfold calWdot; have := Real.log_pos (lt_trans hβch1 hβ); positivity
    linarith
  obtain ⟨Gext, Φext, hΩ₀_open, hGc0, hdGc0, hG10, hΦc0, hdΦc0, hΦ10, hscal0, hagree0, hpde0⟩ :=
    rc9_chart_part_a_of PF ρ C χ hν1 hν2 hρ hpL hχ hK2 hReg hIn hβch_reg' hβch_gt hK₀_pos
      hdenom hflow
  let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
  let E := ℝ × ℝ × ℝ × ℝ
  let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
  let Ω₀ : Set (Θ × (E × ℝ)) :=
    {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
         (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
  let Ω : Set (Θ × (E × ℝ)) := {q ∈ Ω₀ | 0 < dPhase (Gext q.1) q.2}
  have hdPhase_cont : ContinuousOn (fun q : Θ × (E × ℝ) => dPhase (Gext q.1) q.2) Ω₀ := by
    unfold dPhase
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.comp_continuousOn hdGc0
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have h1 : Ω₀ ∈ 𝓝 q := hΩ₀_open.mem_nhds hq.1
    have h2 : {q' : Θ × (E × ℝ) | 0 < dPhase (Gext q'.1) q'.2} ∈ 𝓝 q :=
      (hdPhase_cont.continuousAt h1) (isOpen_Ioi.mem_nhds (show dPhase (Gext q.1) q.2 ∈ Ioi (0 : ℝ) from hq.2))
    exact inter_mem h1 h2
  -- Initial data `(z₀ θ, h₀ θ)` on `Θ`
  let h₀ : Θ → ℝ := fun θ => familyH0 PF β₀ hβ₀ (αOf θ.1)
  let k₀ : Θ → ℝ := fun θ =>
    let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)
    pinFnAt wPin ν β₀
      (y₀.remRu PF ρ χ (F θ.1) (T θ.1) hβ₀)
      (y₀.remRv PF ρ χ (F θ.1) (T θ.1) hβ₀)
  let z₀ : Θ → E := fun θ => (β₀, K₀, k₀ θ, 0)
  have hF0_eq : ∀ θ : Θ, ∀ X, F θ.1 0 X = familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1) X ∧
      T θ.1 0 X = familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1) X := fun θ X =>
    (hflow.1 θ.1 θ.2).2.2.2.2.2.2.2.1 X
  have hinit_same_rem : ∀ θ : Θ, ∀ y : ChartState, y.τ = 0 →
      y.remRu PF ρ χ (F θ.1) (T θ.1) =
        y.remRu PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
          (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
      y.remRv PF ρ χ (F θ.1) (T θ.1) =
        y.remRv PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
          (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
      y.augUu ν ρ χ (F θ.1) =
        y.augUu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
      y.augUv ν ρ χ (T θ.1) =
        y.augUv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
    intro θ y hyτ
    have hZ : y.rawZu ν ρ (F θ.1) = y.rawZu ν ρ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
        y.rawZv ν ρ (T θ.1) = y.rawZv ν ρ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
      constructor <;> funext x <;>
        simp only [ChartState.rawZu, ChartState.rawZv, hyτ,
          (hF0_eq θ _).1, (hF0_eq θ _).2]
    have hV : y.cutVu ν ρ χ (F θ.1) = y.cutVu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
        y.cutVv ν ρ χ (T θ.1) = y.cutVv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
      constructor <;> funext x <;> simp only [ChartState.cutVu, ChartState.cutVv, hZ.1, hZ.2]
    have hU : y.augUu ν ρ χ (F θ.1) = y.augUu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
        y.augUv ν ρ χ (T θ.1) = y.augUv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
      constructor <;> funext x <;> simp only [ChartState.augUu, ChartState.augUv, hV.1, hV.2]
    refine ⟨?_, ?_, hU.1, hU.2⟩
    · funext hβ' x; simp only [ChartState.remRu, ChartState.modeQ, hU.1, hU.2]
    · funext hβ' x; simp only [ChartState.remRv, ChartState.modeQ, hU.1, hU.2]
  -- Unconditional `|familyB0| < 1 / 8` and `|familyH0| < 1 / 4` from `rc9_admissible` + `β_b0`
  have hb0_small : ∀ θ : Θ, |familyB0 PF β₀ hβ₀ (αOf θ.1)| < 1 / 8 ∧ |h₀ θ| < 1 / 4 := by
    intro θ
    have hadm := (hAdm_on β₀ K₀ hβ₀ (hβch_adm.trans hβ₀_gt.le) hK₀_lo hK₀_hi).2 (αOf θ.1)
      (hα_range θ.1 θ.2)
    have hb_bd : |familyB0 PF β₀ hβ₀ (αOf θ.1)| ≤
        (Nadm.eval (refA ν β₀) * Pamp.recip (refA ν β₀) + 1 / 4) *
          deltaScale M₀ ρ (refA ν β₀) β₀ := hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmu0 := hmu_asy β₀ ((hβch0_asy.trans hβch_0).trans hβ₀_gt.le)
    have ha0_nn : 0 ≤ refA ν β₀ := by linarith [hmu0.1]
    have hPamp_ge1 : 1 ≤ Pamp.eval (refA ν β₀) := by
      have h0 : Pamp.coeff 0 * refA ν β₀ ^ 0 ≤ Pamp.eval (refA ν β₀) := by
        unfold PosPoly.eval
        exact Finset.single_le_sum (fun k _ => mul_nonneg (Pamp.nonneg k) (pow_nonneg ha0_nn k))
          (Finset.mem_range.mpr (Nat.succ_pos _))
      simp only [pow_zero, mul_one] at h0
      linarith
    have hPamp_rec : Pamp.recip (refA ν β₀) ≤ 1 := by
      unfold PosPoly.recip
      exact inv_le_one_of_one_le₀ hPamp_ge1
    have hβ₀_pos : 0 < β₀ := lt_trans (by linarith) hβ₀_gt
    have hN_le : Nadm.eval (refA ν β₀) * Pamp.recip (refA ν β₀) + 1 / 4 ≤
        Nadm.eval (refA ν β₀) + 1 := by
      have h1 : Nadm.eval (refA ν β₀) * Pamp.recip (refA ν β₀) ≤ Nadm.eval (refA ν β₀) :=
        mul_le_of_le_one_right (Nadm.eval_pos ha0_nn).le hPamp_rec
      linarith
    have hPpoly_bd : (Nadm.eval (refA ν β₀) + 1) * deltaScale M₀ ρ (refA ν β₀) β₀ < 1 / 8 := by
      unfold deltaScale
      have h1 : (Nadm.eval (refA ν β₀) + 1) * M₀.eval (refA ν β₀) = Ppoly.eval (refA ν β₀) := by
        simp [Ppoly, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have h2 : Ppoly.eval (refA ν β₀) ≤ Ppoly.eval (3 * Real.log β₀) :=
        Ppoly.eval_mono ha0_nn hmu0.2.1
      have h3 := hβ_b0 β₀ (hβch_b0.trans hβ₀_gt.le)
      have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
      rw [← mul_assoc, h1, hexp]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hβ₀_pos _).le) h3
    have hΔ0_nn : 0 ≤ deltaScale M₀ ρ (refA ν β₀) β₀ := by
      unfold deltaScale
      exact mul_nonneg (M₀.eval_pos ha0_nn).le (rpow_pos_of_pos hβ₀_pos _).le
    have hb_lt : |familyB0 PF β₀ hβ₀ (αOf θ.1)| < 1 / 8 :=
      lt_of_le_of_lt (hb_bd.trans (mul_le_mul_of_nonneg_right hN_le hΔ0_nn)) hPpoly_bd
    have h12b_lo : 3 / 4 < 1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1) := by
      linarith [(abs_lt.mp hb_lt).1]
    have h12b_hi : 1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1) < 5 / 4 := by
      linarith [(abs_lt.mp hb_lt).2]
    have hexp_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have hexp_neg : Real.exp (-(1 / 2 : ℝ)) < 3 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hlog_lo : -(1 / 2 : ℝ) < Real.log (1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1)) := by
      rw [← Real.log_exp (-(1 / 2 : ℝ))]
      exact Real.log_lt_log (Real.exp_pos _) (lt_trans hexp_neg h12b_lo)
    have hlog_hi : Real.log (1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1)) < 1 / 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (by linarith) (lt_of_lt_of_le h12b_hi (by linarith))
    refine ⟨hb_lt, ?_⟩
    unfold h₀ familyH0
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hy₀_mem : ∀ θ : Θ, (θ, (z₀ θ, h₀ θ)) ∈ Ω ∧ Gext θ (z₀ θ, h₀ θ) = 0 := by
    intro θ
    have htr := hTrans_on β₀ K₀ hβ₀ (αOf θ.1) (hβch_trans.trans hβ₀_gt.le) hK₀_lo hK₀_hi
      (hα_range θ.1 θ.2)
    have hh0_lt := (hb0_small θ).2
    have h0_mem_Ω₀ : (θ, (z₀ θ, h₀ θ)) ∈ Ω₀ := by
      refine ⟨hβ₀_gt, by linarith, by linarith, by linarith [(abs_lt.mp hh0_lt).1],
        (abs_lt.mp hh0_lt).2, ?_⟩
      simpa only [z₀, abs_zero, EReal.coe_zero] using (hflow.1 θ.1 θ.2).1
    have hag := hagree0 (θ, (z₀ θ, h₀ θ)) h0_mem_Ω₀ le_rfl hβ₀
    have hadm := (hAdm_on β₀ K₀ hβ₀ (hβch_adm.trans hβ₀_gt.le) hK₀_lo hK₀_hi).2 (αOf θ.1)
      (hα_range θ.1 θ.2)
    have hk₀_eq : k₀ θ =
        pinFnAt wPin ν β₀
          ((initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)).remRu PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀)
          ((initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)).remRv PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀) := by
      have hr := hinit_same_rem θ (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ.1)) rfl
      simp only [k₀, hr.1, hr.2.1]
    have hG0 : Gext θ (z₀ θ, h₀ θ) = 0 := by
      rw [hag.1]
      have hr := hinit_same_rem θ (stOf (z₀ θ, h₀ θ)) rfl
      have hG_same : (stOf (z₀ θ, h₀ θ)).gaugeG PF ρ χ (F θ.1) (T θ.1) hβ₀ =
          (stOf (z₀ θ, h₀ θ)).gaugeG PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀ := by
        unfold ChartState.gaugeG; rw [hr.2.2.1, hr.2.2.2]
      rw [hG_same]
      simpa only [stOf, z₀, h₀, hk₀_eq] using hadm.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdG_pos : 0 < dPhase (Gext θ) (z₀ θ, h₀ θ) := by
      rw [hag.2.1]
      have hdG_same : (stOf (z₀ θ, h₀ θ)).dPhaseG PF ρ χ (F θ.1) (T θ.1) hβ₀ =
          (stOf (z₀ θ, h₀ θ)).dPhaseG PF ρ χ
            (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀ := by
        have hV : (stOf (z₀ θ, h₀ θ)).cutVu ν ρ χ (F θ.1) =
              (stOf (z₀ θ, h₀ θ)).cutVu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) ∧
            (stOf (z₀ θ, h₀ θ)).cutVv ν ρ χ (T θ.1) =
              (stOf (z₀ θ, h₀ θ)).cutVv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) := by
          constructor <;> funext x <;>
            simp only [ChartState.cutVu, ChartState.cutVv, ChartState.rawZu, ChartState.rawZv,
              stOf, z₀, (hF0_eq θ _).1, (hF0_eq θ _).2]
        unfold ChartState.dPhaseG; rw [hV.1, hV.2]
      rw [hdG_same]
      have htr' : 1 / 2 ≤ (stOf (z₀ θ, h₀ θ)).dPhaseG PF ρ χ
          (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1))
          (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ.1)) hβ₀ := by
        simpa only [stOf, z₀, h₀, hk₀_eq] using htr
      linarith
    exact ⟨⟨h0_mem_Ω₀, hdG_pos⟩, hG0⟩
  -- Continuity of `h₀` and `z₀` on `Θ`
  have hh₀_cont : Continuous h₀ := by
    have hαc : Continuous (fun θ : Θ => αOf θ.1) :=
      continuousOn_iff_continuous_domRestrict.mp hα_cont
    have hc_arg : Continuous (fun θ : Θ => 1 + 2 * familyB0 PF β₀ hβ₀ (αOf θ.1)) := by
      unfold familyB0
      have c0 := (continuous_apply (0 : Fin 4)).comp hαc
      have c1 := (continuous_apply (1 : Fin 4)).comp hαc
      have c2 := (continuous_apply (2 : Fin 4)).comp hαc
      have c3 := (continuous_apply (3 : Fin 4)).comp hαc
      exact continuous_const.add (continuous_const.mul
        ((((c0.mul continuous_const).add (c1.mul continuous_const)).add
          (c2.mul continuous_const)).add (c3.mul continuous_const)))
    unfold h₀ familyH0
    exact (hc_arg.log fun θ => by linarith [(abs_lt.mp (hb0_small θ).1).1]).div_const 2
  have hk₀_cont : Continuous k₀ := by
    -- `k₀ θ = (Φext θ (((β₀, K₀, 0, 0), h₀ θ))).2.2.1 / refP ν β₀`, continuous from `hΦc0` + `hagree0`!
    have hP0_pos : 0 < refP ν β₀ := (PF.five β₀ hβ₀).hP_pos
    have hmap_cont : Continuous (fun θ : Θ => (θ, (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ))) :=
      continuous_id.prodMk (continuous_const.prodMk hh₀_cont)
    have hmap_mem : ∀ θ : Θ, (θ, (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ)) ∈ Ω₀ := fun θ =>
      ⟨hβ₀_gt, by linarith, by linarith, by linarith [(abs_lt.mp (hb0_small θ).2).1],
        (abs_lt.mp (hb0_small θ).2).2,
        by simpa only [abs_zero, EReal.coe_zero] using (hflow.1 θ.1 θ.2).1⟩
    have hcΦ : Continuous (fun θ : Θ => (Φext θ (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ)).2.2.1 / refP ν β₀) :=
      (((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hΦc0).comp_continuous
        hmap_cont hmap_mem).div_const (refP ν β₀)
    refine hcΦ.congr fun θ => ?_
    have hag := hagree0 (θ, (((β₀, K₀, (0 : ℝ), (0 : ℝ)) : E), h₀ θ)) (hmap_mem θ) le_rfl hβ₀
    rw [hag.2.2]
    change (ChartState.phik PF ρ χ (F θ.1) (T θ.1) ⟨β₀, K₀, h₀ θ, 0, 0⟩ hβ₀) / refP ν β₀ = k₀ θ
    unfold ChartState.phik ChartState.P
    dsimp only [k₀, initStateOfAlpha, h₀]
    rw [sub_zero, mul_div_cancel_left₀ _ hP0_pos.ne']
  have hz₀_cont : Continuous z₀ :=
    continuous_const.prodMk (continuous_const.prodMk (hk₀_cont.prodMk continuous_const))
  -- Apply `chart_param_flow_open` on `Ω ⊆ Θ × (E × ℝ)`!
  obtain ⟨J, zsol, hsol, hper, hrel_open, hcont_zh⟩ :=
    chart_param_flow_open hΩ_open (hGc0.mono fun _ h => h.1)
      (fun θ => (hG10 θ).mono fun _ h => h.1) (fun _ h => h.2)
      (hΦc0.mono fun _ h => h.1) (fun θ => (hΦ10 θ).mono fun _ h => h.1)
      hz₀_cont hh₀_cont (fun θ => (hy₀_mem θ).1) (fun θ => (hy₀_mem θ).2) 0
  -- Package `smax` and `y` on all of `Fin 4 → ℝ`
  let smax : (Fin 4 → ℝ) → EReal := fun θ =>
    if hθ : θ ∈ cube 4 then intervalToEReal (J ⟨θ, hθ⟩) else 0
  let y : (Fin 4 → ℝ) → ChartTraj := fun θ =>
    if hθ : θ ∈ cube 4 then
      { β := fun s => (zsol ⟨θ, hθ⟩ s).1
        K := fun s => (zsol ⟨θ, hθ⟩ s).2.1
        h := fun s => hsol ⟨θ, hθ⟩ s
        k := fun s => (zsol ⟨θ, hθ⟩ s).2.2.1
        τ := fun s => (zsol ⟨θ, hθ⟩ s).2.2.2 }
    else ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  have hmem_J_iff : ∀ (θ : Fin 4 → ℝ) (hθ : θ ∈ cube 4) (s : ℝ),
      (0 ≤ s ∧ (s : EReal) < smax θ) ↔ s ∈ J ⟨θ, hθ⟩ := by
    intro θ hθ s
    simp only [smax, hθ, ↓reduceDIte]
    have hp := hper ⟨θ, hθ⟩
    exact mem_iff_lt_intervalToEReal hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 s
  -- Helper: `τ ≥ 0` on `J θ` (since `τ 0 = 0` and `τ' = λ² > 0`)
  have hτ_nn_on : ∀ (θ : Θ) (s : ℝ), s ∈ J θ → 0 ≤ (zsol θ s).2.2.2 := by
    intro θ s hsJ
    have hp := hper θ
    have hs0 : 0 ≤ s := hp.2.1 s hsJ
    have htr := hp.2.2.2.2.2.2.1 s hsJ
    have hcont_τ : ContinuousOn (fun t => (zsol θ t).2.2.2) (Icc 0 s) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn htr.continuousOn_z
    have hd_τ : ∀ t ∈ Ioo 0 s, HasDerivAt (fun r => (zsol θ r).2.2.2)
        ((Φext θ (zsol θ t, hsol θ t)).2.2.2) t ∧ 0 < (Φext θ (zsol θ t, hsol θ t)).2.2.2 := by
      intro t ht
      have hmt : t ∈ Icc 0 s := ⟨ht.1.le, ht.2.le⟩
      have hdz := (htr.2 t hmt).2.2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hd4 : HasDerivAt (fun r => (zsol θ r).2.2.2) ((Φext θ (zsol θ t, hsol θ t)).2.2.2) t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt t hdz
      have hpos4 : 0 < (Φext θ (zsol θ t, hsol θ t)).2.2.2 := by
        rw [(hscal0 (θ, (zsol θ t, hsol θ t)) (htr.2 t hmt).1.1).2.2]
        unfold ChartState.phiTau ChartState.lam
        exact pow_pos (Real.exp_pos _) 2
      exact ⟨hd4, hpos4⟩
    have hmono : MonotoneOn (fun r => (zsol θ r).2.2.2) (Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont_τ
        (fun t ht => by rw [interior_Icc] at ht; exact (hd_τ t ht).1.differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; rw [(hd_τ t ht).1.deriv]; exact (hd_τ t ht).2.le)
    have h0 := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    have hz0τ : (zsol θ 0).2.2.2 = 0 := by rw [hp.2.2.2.2.1]
    dsimp only at h0
    rwa [hz0τ] at h0
  -- Continuous formula for `h'` on `Ω`
  let φh : Θ → E × ℝ → ℝ := fun θ p =>
    -(fderiv ℝ (Gext θ) p (Φext θ p, (0 : ℝ))) / dPhase (Gext θ) p
  have hφh_cont : ContinuousOn (fun q : Θ × (E × ℝ) => φh q.1 q.2) Ω := by
    have hnum : ContinuousOn (fun q : Θ × (E × ℝ) =>
        fderiv ℝ (Gext q.1) q.2 (Φext q.1 q.2, (0 : ℝ))) Ω :=
      (hdGc0.mono fun _ (h : _ ∈ Ω) => h.1).clm_apply
        ((hΦc0.mono fun _ (h : _ ∈ Ω) => h.1).prodMk continuousOn_const)
    exact hnum.neg.div (hdPhase_cont.mono fun _ (h : _ ∈ Ω) => h.1) (fun q hq => hq.2.ne')
  -- Per-`θ` trajectory properties: `IsChartTrajOn'`, `derivWithin h`, `derivWithin k`
  have hper_y : ∀ (θ : Fin 4 → ℝ) (hθ : θ ∈ cube 4),
      let θ' : Θ := ⟨θ, hθ⟩
      let dom := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      (0 : EReal) < smax θ ∧
      (y θ).β 0 = β₀ ∧ (y θ).K 0 = K₀ ∧
      (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) ∧ (y θ).τ 0 = 0 ∧
      (∀ hβ0' : βmin ≤ (y θ).β 0,
        (y θ).k 0 = pinFnAt wPin ν β₀
          (((y θ).state 0).remRu PF ρ χ (F θ) (T θ) hβ0')
          (((y θ).state 0).remRv PF ρ χ (F θ) (T θ) hβ0')) ∧
      (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 dom ∧
      (∀ s ∈ dom,
        derivWithin (y θ).h (Ici 0) s = φh θ' (zsol θ' s, hsol θ' s) ∧
        derivWithin (y θ).k (Ici 0) s = (Φext θ' (zsol θ' s, hsol θ' s)).2.2.1) := by
    intro θ hθ
    let θ' : Θ := ⟨θ, hθ⟩
    let dom := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
    have hp := hper θ'
    have hdom_eq : ∀ s, s ∈ dom ↔ s ∈ J θ' := fun s => hmem_J_iff θ hθ s
    have h0_dom : (0 : ℝ) ∈ dom := (hdom_eq 0).mpr hp.1
    have hsmax_pos : (0 : EReal) < smax θ := h0_dom.2
    have hy_eq : ∀ s, (y θ).β s = (zsol θ' s).1 ∧ (y θ).K s = (zsol θ' s).2.1 ∧
        (y θ).h s = hsol θ' s ∧ (y θ).k s = (zsol θ' s).2.2.1 ∧ (y θ).τ s = (zsol θ' s).2.2.2 := by
      intro s; simp only [y, hθ, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hst_eq : ∀ s, (y θ).state s = stOf (zsol θ' s, hsol θ' s) := by
      intro s; simp only [ChartTraj.state, stOf, (hy_eq s).1, (hy_eq s).2.1, (hy_eq s).2.2.1,
        (hy_eq s).2.2.2.1, (hy_eq s).2.2.2.2]
    have hβ0_eq : (y θ).β 0 = β₀ := by rw [(hy_eq 0).1, hp.2.2.2.2.1]
    have hK0_eq : (y θ).K 0 = K₀ := by rw [(hy_eq 0).2.1, hp.2.2.2.2.1]
    have hh0_eq : (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) := by rw [(hy_eq 0).2.2.1, hp.2.2.2.2.2.1]
    have hτ0_eq : (y θ).τ 0 = 0 := by rw [(hy_eq 0).2.2.2.2, hp.2.2.2.2.1]
    have hk0_eq : ∀ hβ0' : βmin ≤ (y θ).β 0,
        (y θ).k 0 = pinFnAt wPin ν β₀
          (((y θ).state 0).remRu PF ρ χ (F θ) (T θ) hβ0')
          (((y θ).state 0).remRv PF ρ χ (F θ) (T θ) hβ0') := by
      intro hβ0'
      rw [(hy_eq 0).2.2.2.1, hp.2.2.2.2.1]
      -- `remRu` and `remRv` do not depend on the `k`-component of `ChartState`!
      have hrem_congr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
          s1.β = s2.β → s1.augUu ν ρ χ (F θ) = s2.augUu ν ρ χ (F θ) →
          s1.augUv ν ρ χ (T θ) = s2.augUv ν ρ χ (T θ) →
          s1.remRu PF ρ χ (F θ) (T θ) h1 = s2.remRu PF ρ χ (F θ) (T θ) h2 ∧
          s1.remRv PF ρ χ (F θ) (T θ) h1 = s2.remRv PF ρ χ (F θ) (T θ) h2 := by
        rintro ⟨β1, K1, h1, k1, τ1⟩ ⟨β2, K2, h2, k2, τ2⟩ hb1 hb2 rfl hu hv
        constructor <;> funext x <;> simp only [ChartState.remRu, ChartState.remRv, ChartState.modeQ, hu, hv]
      have hU : ((y θ).state 0).augUu ν ρ χ (F θ) =
          (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)).augUu ν ρ χ (F θ) ∧
        ((y θ).state 0).augUv ν ρ χ (T θ) =
          (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)).augUv ν ρ χ (T θ) := by
        constructor <;> funext x <;>
          simp only [ChartState.augUu, ChartState.augUv, ChartState.cutVu, ChartState.cutVv,
            ChartState.rawZu, ChartState.rawZv, ChartState.b, ChartState.lam,
            ChartState.Theta, ChartState.q, ChartState.Wh, ChartTraj.state, initStateOfAlpha,
            hβ0_eq, hK0_eq, hh0_eq, hτ0_eq]
      have hsame := hrem_congr ((y θ).state 0) (initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ))
        hβ0' hβ₀ hβ0_eq hU.1 hU.2
      rw [hsame.1, hsame.2]
    -- Helper: at any `s ∈ dom`, pick `T_end ∈ dom` with `s < T_end` so `Icc 0 T_end` and `dom` and `Ici 0` share `𝓝[Ici 0] s`
    have hnhds_dom_Icc : ∀ s ∈ dom, ∃ T_end ∈ J θ', s < T_end ∧
        𝓝[dom] s = 𝓝[Icc 0 T_end] s ∧ 𝓝[Ici (0 : ℝ)] s = 𝓝[Icc 0 T_end] s := by
      intro s hs
      obtain ⟨T_end, hTJ, hsT⟩ := hp.2.2.2.1 s ((hdom_eq s).mp hs)
      refine ⟨T_end, hTJ, hsT, ?_, ?_⟩
      · have heq : Iio T_end ∩ dom = Iio T_end ∩ Icc 0 T_end := by
          ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc]
          constructor
          · rintro ⟨htT, ht⟩; exact ⟨htT, ht.1, htT.le⟩
          · rintro ⟨htT, ht0, _⟩; exact ⟨htT, (hdom_eq t).mpr (hp.2.2.1 T_end hTJ t ht0 htT.le)⟩
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT)), heq,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT))]
      · have heq : Iio T_end ∩ Ici (0 : ℝ) = Iio T_end ∩ Icc 0 T_end := by
          ext t; simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_Icc]
          exact ⟨fun ⟨h2, h1⟩ => ⟨h2, h1, h2.le⟩, fun ⟨h2, h1, _⟩ => ⟨h2, h1⟩⟩
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT)), heq,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsT))]
    have hdom_mem : ∀ s ∈ dom, ((y θ).state s).memDomain βch K₀ (τmax θ) ∧ βmin ≤ (y θ).β s := by
      intro s hs
      have hsJ := (hdom_eq s).mp hs
      have htr := hp.2.2.2.2.2.2.1 s hsJ
      have hmem := (htr.2 s ⟨hs.1, le_rfl⟩).1.1
      have hτnn := hτ_nn_on θ' s hsJ
      have hτlt : ((y θ).τ s : EReal) < τmax θ := by
        rw [(hy_eq s).2.2.2.2]
        have h1 := hmem.2.2.2.2.2
        rwa [abs_of_nonneg hτnn] at h1
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hτlt⟩, ?_⟩
      · rw [ChartTraj.state, (hy_eq s).1]; exact hmem.1
      · rw [ChartTraj.state, (hy_eq s).2.1]; exact hmem.2.1
      · rw [ChartTraj.state, (hy_eq s).2.1]; exact hmem.2.2.1
      · rw [ChartTraj.state, (hy_eq s).2.2.1]; exact hmem.2.2.2.1
      · rw [ChartTraj.state, (hy_eq s).2.2.1]; exact hmem.2.2.2.2.1
      · rw [ChartTraj.state, (hy_eq s).2.2.2.2]; exact hτnn
      · rw [(hy_eq s).1]; exact (lt_trans hβch_min hmem.1).le
    have hderiv_all : ∀ s ∈ dom,
        HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) dom s ∧
        HasDerivWithinAt (y θ).K (((y θ).state s).phiK ν) dom s ∧
        HasDerivWithinAt (y θ).h (φh θ' (zsol θ' s, hsol θ' s)) dom s ∧
        HasDerivWithinAt (y θ).h (φh θ' (zsol θ' s, hsol θ' s)) (Ici 0) s ∧
        (∀ hβ : βmin ≤ (y θ).β s,
          HasDerivWithinAt (y θ).k (((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ) dom s ∧
          HasDerivWithinAt (y θ).k (((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ) (Ici 0) s) ∧
        HasDerivWithinAt (y θ).τ (((y θ).state s).phiTau ρ) dom s ∧
        (∀ hβ : βmin ≤ (y θ).β s,
          ((y θ).state s).gaugeG PF ρ χ (F θ) (T θ) hβ = 0 ∧
          0 < ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ) := by
      intro s hs
      obtain ⟨T_end, hTJ, hsT, heq_dom, heq_Ici⟩ := hnhds_dom_Icc s hs
      have htr := hp.2.2.2.2.2.2.1 T_end hTJ
      have hsIcc : s ∈ Icc 0 T_end := ⟨hs.1, hsT.le⟩
      have hdz := (htr.2 s hsIcc).2.2
      have hmem := (htr.2 s hsIcc).1
      have hτnn := hτ_nn_on θ' s ((hdom_eq s).mp hs)
      have hβs : βmin ≤ (y θ).β s := (hdom_mem s hs).2
      have hag := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn (by rwa [← (hy_eq s).1])
      have hdh_Icc : HasDerivWithinAt (y θ).h (φh θ' (zsol θ' s, hsol θ' s)) (Icc 0 T_end) s := by
        have h1 := phase_hasDerivWithinAt_of_open (hΩ_open.preimage (continuous_const.prodMk continuous_id))
          ((hG10 θ').mono fun _ h => h.1) (fun _ h => h.2) htr hsIcc
        exact h1.congr_of_mem (fun t _ => (hy_eq t).2.2.1) hsIcc
      have hdβ_Icc : HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) (Icc 0 T_end) s := by
        have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s hdz
        rw [hag.2.2] at h1
        have h1' := h1.congr_deriv (by
          change ChartState.phiBeta ν ρ (stOf (zsol θ' s, hsol θ' s)) = ((y θ).state s).phiBeta ν ρ
          rw [← hst_eq s])
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).1) hsIcc
      have hdK_Icc : HasDerivWithinAt (y θ).K (((y θ).state s).phiK ν) (Icc 0 T_end) s := by
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s hdz
        rw [hag.2.2] at h1
        have h1' := h1.congr_deriv (by
          change ChartState.phiK ν (stOf (zsol θ' s, hsol θ' s)) = ((y θ).state s).phiK ν
          rw [← hst_eq s])
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).2.1) hsIcc
      have hdk_Icc : ∀ hβ : βmin ≤ (y θ).β s,
          HasDerivWithinAt (y θ).k (((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ) (Icc 0 T_end) s := by
        intro hβ
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt s hdz
        have hβ_st : βmin ≤ (stOf (zsol θ' s, hsol θ' s)).β := by
          change βmin ≤ (zsol θ' s).1; rw [← (hy_eq s).1]; exact hβ
        have hag' := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn hβ_st
        rw [hag'.2.2] at h1
        have hphik_eq :
            (stOf (zsol θ' s, hsol θ' s)).phik PF ρ χ (F θ) (T θ) hβ_st =
              ((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ := by
          have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
              s1 = s2 → s1.phik PF ρ χ (F θ) (T θ) h1 = s2.phik PF ρ χ (F θ) (T θ) h2 := by
            rintro s1 _ h1 h2 rfl; rfl
          exact hcongr _ _ hβ_st hβ (hst_eq s).symm
        have h1' := h1.congr_deriv (by
          change (stOf (zsol θ' s, hsol θ' s)).phik PF ρ χ (F θ) (T θ) hβ_st = _
          exact hphik_eq)
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).2.2.2.1) hsIcc
      have hdτ_Icc : HasDerivWithinAt (y θ).τ (((y θ).state s).phiTau ρ) (Icc 0 T_end) s := by
        have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt s hdz
        rw [hag.2.2] at h1
        have h1' := h1.congr_deriv (by
          change ChartState.phiTau ρ (stOf (zsol θ' s, hsol θ' s)) = ((y θ).state s).phiTau ρ
          rw [← hst_eq s])
        exact h1'.congr_of_mem (fun t _ => (hy_eq t).2.2.2.2) hsIcc
      have hmem_dom : Icc 0 T_end ∈ 𝓝[dom] s := heq_dom.symm ▸ self_mem_nhdsWithin
      have hmem_Ici : Icc 0 T_end ∈ 𝓝[Ici (0 : ℝ)] s := heq_Ici.symm ▸ self_mem_nhdsWithin
      refine ⟨hdβ_Icc.mono_of_mem_nhdsWithin hmem_dom,
        hdK_Icc.mono_of_mem_nhdsWithin hmem_dom,
        hdh_Icc.mono_of_mem_nhdsWithin hmem_dom,
        hdh_Icc.mono_of_mem_nhdsWithin hmem_Ici,
        fun hβ => ⟨(hdk_Icc hβ).mono_of_mem_nhdsWithin hmem_dom,
          (hdk_Icc hβ).mono_of_mem_nhdsWithin hmem_Ici⟩,
        hdτ_Icc.mono_of_mem_nhdsWithin hmem_dom,
        fun hβ => by
          have hβ_st : βmin ≤ (stOf (zsol θ' s, hsol θ' s)).β := by
            change βmin ≤ (zsol θ' s).1; rw [← (hy_eq s).1]; exact hβ
          have hag' := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn hβ_st
          have hst_symm : stOf (zsol θ' s, hsol θ' s) = (y θ).state s := (hst_eq s).symm
          refine ⟨?_, ?_⟩
          · have hG0 : (stOf (zsol θ' s, hsol θ' s)).gaugeG PF ρ χ (F θ) (T θ) hβ_st = 0 := by
              rw [← hag'.1]; exact (htr.2 s hsIcc).2.1
            have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
                s1 = s2 → s1.gaugeG PF ρ χ (F θ) (T θ) h1 = s2.gaugeG PF ρ χ (F θ) (T θ) h2 := by
              rintro s1 _ h1 h2 rfl; rfl
            rw [← hcongr _ _ hβ_st hβ hst_symm]; exact hG0
          · have hdpos : 0 < (stOf (zsol θ' s, hsol θ' s)).dPhaseG PF ρ χ (F θ) (T θ) hβ_st := by
              rw [← hag'.2.1]; exact hmem.2
            have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
                s1 = s2 → s1.dPhaseG PF ρ χ (F θ) (T θ) h1 = s2.dPhaseG PF ρ χ (F θ) (T θ) h2 := by
              rintro s1 _ h1 h2 rfl; rfl
            rw [← hcongr _ _ hβ_st hβ hst_symm]; exact hdpos⟩
    have hu_dom : UniqueDiffOn ℝ dom := by
      intro s hs
      have hopen : IsOpen {t : ℝ | (t : EReal) < smax θ} :=
        isOpen_Iio.preimage continuous_coe_real_ereal
      have heq_s : dom = Ici (0 : ℝ) ∩ {t : ℝ | (t : EReal) < smax θ} := by ext t; simp [dom]
      rw [heq_s]
      exact (uniqueDiffOn_Ici 0 s hs.1).inter (hopen.mem_nhds hs.2)
    have hdh_cont_dom : ContinuousOn (fun s => φh θ' (zsol θ' s, hsol θ' s)) dom := by
      have hpair : ContinuousOn (fun s => (θ', (zsol θ' s, hsol θ' s))) dom := by
        intro s hs
        have hc := hcont_zh (θ', s) ((hdom_eq s).mp hs)
        have h1 : ContinuousWithinAt (fun t : ℝ => (θ', t)) dom s :=
          (continuous_const.prodMk continuous_id).continuousWithinAt
        have h2 : ContinuousWithinAt (fun t : ℝ => (zsol θ' t, hsol θ' t)) dom s :=
          hc.comp h1 (fun t ht => (hdom_eq t).mp ht)
        exact continuousWithinAt_const.prodMk h2
      exact hφh_cont.comp (f := fun s => (θ', (zsol θ' s, hsol θ' s)))
        (g := fun q : Θ × (E × ℝ) => φh q.1 q.2) hpair fun s hs =>
          ((hp.2.2.2.2.2.2.1 s ((hdom_eq s).mp hs)).2 s ⟨hs.1, le_rfl⟩).1
    have hch_C1 : ContDiffOn ℝ 1 (y θ).h dom := by
      rw [contDiffOn_one_iff_derivWithin hu_dom]
      refine ⟨fun s hs => (hderiv_all s hs).2.2.1.differentiableWithinAt, ?_⟩
      refine hdh_cont_dom.congr fun s hs => (hderiv_all s hs).2.2.1.derivWithin (hu_dom s hs)
    have htraj_on' : (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 dom :=
      ⟨⟨fun s hs => (hdom_mem s hs).1, fun s hs => (hdom_mem s hs).2,
        fun s hs => (hderiv_all s hs).1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).2.1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).2.2.1.continuousWithinAt,
        fun s hs => ((hderiv_all s hs).2.2.2.2.1 (hdom_mem s hs).2).1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).2.2.2.2.2.1.continuousWithinAt,
        fun s hs => (hderiv_all s hs).1,
        fun s hs => (hderiv_all s hs).2.1,
        fun s hs => ⟨_, (hderiv_all s hs).2.2.1⟩,
        fun s hs hβ => ((hderiv_all s hs).2.2.2.2.1 hβ).1,
        fun s hs => (hderiv_all s hs).2.2.2.2.2.1,
        fun s hs hβ => ((hderiv_all s hs).2.2.2.2.2.2 hβ).1,
        fun s hs hβ => ((hderiv_all s hs).2.2.2.2.2.2 hβ).2⟩, hch_C1⟩
    refine ⟨hsmax_pos, hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, hk0_eq, htraj_on', fun s hs => ?_⟩
    have hu_Ici : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) s := uniqueDiffOn_Ici 0 s hs.1
    have hβs : βmin ≤ (y θ).β s := (hdom_mem s hs).2
    have hmem := ((hp.2.2.2.2.2.2.1 s ((hdom_eq s).mp hs)).2 s ⟨hs.1, le_rfl⟩).1
    have hag := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 (hτ_nn_on θ' s ((hdom_eq s).mp hs))
      (by rwa [← (hy_eq s).1])
    refine ⟨(hderiv_all s hs).2.2.2.1.derivWithin hu_Ici, ?_⟩
    rw [((hderiv_all s hs).2.2.2.2.1 hβs).2.derivWithin hu_Ici, hag.2.2]
    have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
        s1 = s2 → s1.phik PF ρ χ (F θ) (T θ) h1 = s2.phik PF ρ χ (F θ) (T θ) h2 := by
      rintro s1 _ h1 h2 rfl; rfl
    exact hcongr _ _ _ _ (hst_eq s)
  have hcont_D : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hθ : p.1 ∈ cube 4 then (zsol ⟨p.1, hθ⟩ p.2, hsol ⟨p.1, hθ⟩ p.2) else ((0, 0, 0, 0), 0))
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1} :=
    continuousOn_lift_subtype (P := fun θ => θ ∈ cube 4) (J := J) (smax := smax)
      hmem_J_iff (f := fun θ s => (zsol θ s, hsol θ s)) hcont_zh ((0, 0, 0, 0), 0)
  -- Assemble all parts (b), (c), (d), (e) of `rc9_chart_statement'`
  refine ⟨smax, y, fun θ hθ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Per-`θ` parts (b), (c), (d)
    let θ' : Θ := ⟨θ, hθ⟩
    let dom := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
    obtain ⟨hsmax_pos, hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, hk0_eq, htraj_on', hderiv_eq⟩ :=
      hper_y θ hθ
    have hp := hper θ'
    have hdom_eq : ∀ s, s ∈ dom ↔ s ∈ J θ' := fun s => hmem_J_iff θ hθ s
    have hβ_ge_β₀ : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → β₀ ≤ (y θ).β s := by
      intro s hs0 hs_lt
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · rw [hβ0_eq]
      · obtain ⟨T_end, hTJ, hsT⟩ := hp.2.2.2.1 s ((hdom_eq s).mp ⟨hs0, hs_lt⟩)
        have hsub : Ico 0 T_end ⊆ dom := fun t ht => (hdom_eq t).mpr (hp.2.2.1 T_end hTJ t ht.1 ht.2.le)
        have hKbd := K_bounds_of_chart_ode hρ hν2 hpL hK₀_pos (lt_of_lt_of_le hs_pos hsT.le) hβch1
          (fun β hβ K hK => hβch0_prop β (hβch_0.trans hβ) K (hK_sub K hK))
          (fun β hβ => by linarith [(hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).1])
          (fun β hβ => (hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).2.2.1)
          rfl hK0_eq
          (fun t ht => let m := htraj_on'.1.1 t (hsub ht); ⟨m.1, m.2.1, m.2.2.1⟩)
          (htraj_on'.1.2.2.1.mono hsub) (htraj_on'.1.2.2.2.1.mono hsub)
          (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.1 t (hsub ht)).mono hsub)
          (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.2.1 t (hsub ht)).mono hsub)
          s ⟨hs0, hsT⟩
        rw [hβ0_eq] at hKbd
        exact hKbd.1
    have hphase_eq : ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → ∀ hβ : βmin ≤ (y θ).β s,
        derivWithin (y θ).h (Ici 0) s * ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ =
          chartPhaseRhsH0 PF ρ χ (F θ) (T θ) (y θ) (Ici 0) s hβ := by
      intro s hs0 hs_lt hβ
      have hs : s ∈ dom := ⟨hs0, hs_lt⟩
      have hmem := ((hp.2.2.2.2.2.2.1 s ((hdom_eq s).mp hs)).2 s ⟨hs0, le_rfl⟩).1
      have hτnn := hτ_nn_on θ' s ((hdom_eq s).mp hs)
      have hy_eq : (y θ).β s = (zsol θ' s).1 ∧ (y θ).K s = (zsol θ' s).2.1 ∧
          (y θ).h s = hsol θ' s ∧ (y θ).k s = (zsol θ' s).2.2.1 ∧ (y θ).τ s = (zsol θ' s).2.2.2 := by
        simp only [y, hθ, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hst_eq : (y θ).state s = stOf (zsol θ' s, hsol θ' s) := by
        simp only [ChartTraj.state, stOf, hy_eq.1, hy_eq.2.1, hy_eq.2.2.1, hy_eq.2.2.2.1, hy_eq.2.2.2.2]
      have hag := hagree0 (θ', (zsol θ' s, hsol θ' s)) hmem.1 hτnn (by rwa [← hy_eq.1])
      have hd_ne : dPhase (Gext θ') (zsol θ' s, hsol θ' s) ≠ 0 := hmem.2.ne'
      rw [(hderiv_eq s hs).1]
      dsimp only [φh]
      have hdG_eq : ((y θ).state s).dPhaseG PF ρ χ (F θ) (T θ) hβ =
          dPhase (Gext θ') (zsol θ' s, hsol θ' s) := by
        rw [hag.2.1]
        have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
            s1 = s2 → s1.dPhaseG PF ρ χ (F θ) (T θ) h1 = s2.dPhaseG PF ρ χ (F θ) (T θ) h2 := by
          rintro s1 _ h1 h2 rfl; rfl
        exact hcongr _ _ _ _ hst_eq
      rw [hdG_eq, div_mul_cancel₀ _ hd_ne]
      have hpde := hpde0 θ' (y θ) (smax θ) htraj_on' s hs0 hs_lt hβ
      have hpeq : ((y θ).β s, (y θ).K s, (y θ).k s, (y θ).τ s) = zsol θ' s :=
        Prod.ext hy_eq.1 (Prod.ext hy_eq.2.1 (Prod.ext hy_eq.2.2.2.1 hy_eq.2.2.2.2))
      have hΦeq : Φext θ' (zsol θ' s, hsol θ' s) =
          (((y θ).state s).phiBeta ν ρ, ((y θ).state s).phiK ν,
            ((y θ).state s).phik PF ρ χ (F θ) (T θ) hβ, ((y θ).state s).phiTau ρ) := by
        rw [hag.2.2]
        have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
            s1 = s2 → (s1.phiBeta ν ρ, s1.phiK ν, s1.phik PF ρ χ (F θ) (T θ) h1, s1.phiTau ρ) =
              (s2.phiBeta ν ρ, s2.phiK ν, s2.phik PF ρ χ (F θ) (T θ) h2, s2.phiTau ρ) := by
          rintro s1 _ h1 h2 rfl; rfl
        exact hcongr _ _ _ _ hst_eq.symm
      rw [hΦeq, ← hpeq, ← hy_eq.2.2.1]
      exact hpde
    have huniq_y : ∀ (s₁ : ℝ) (y' : ChartTraj), 0 < s₁ →
        y'.β 0 = β₀ → y'.K 0 = K₀ →
        y'.h 0 = familyH0 PF β₀ hβ₀ (αOf θ) → y'.τ 0 = 0 →
        y'.k 0 = (y θ).k 0 →
        y'.IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 (Ico 0 s₁) →
        (s₁ : EReal) ≤ smax θ ∧
        ∀ s ∈ Ico 0 s₁,
          y'.β s = (y θ).β s ∧ y'.K s = (y θ).K s ∧ y'.h s = (y θ).h s ∧
          y'.k s = (y θ).k s ∧ y'.τ s = (y θ).τ s := by
      intro s₁ y' hs₁ hβ' hK' hh' hτ' hk' htr'
      have hper_T : ∀ T_end ∈ Ico 0 s₁, T_end ∈ J θ' ∧
          ∀ s ∈ Icc 0 T_end,
            y'.β s = (y θ).β s ∧ y'.K s = (y θ).K s ∧ y'.h s = (y θ).h s ∧
            y'.k s = (y θ).k s ∧ y'.τ s = (y θ).τ s := by
        intro T_end hT
        have hsub : Icc 0 T_end ⊆ Ico 0 s₁ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT.2⟩
        let z' : ℝ → E := fun s => (y'.β s, y'.K s, y'.k s, y'.τ s)
        have hopen_tr : IsChartTrajOpen (Φext θ') (Gext θ') {p | (θ', p) ∈ Ω} 0 T_end z' y'.h := by
          refine ⟨htr'.1.2.2.2.2.1.mono hsub, fun s hs => ?_⟩
          have hm := htr'.1.1 s (hsub hs)
          have hβs : βmin ≤ y'.β s := htr'.1.2.1 s (hsub hs)
          have hp_Ω₀ : (θ', (z' s, y'.h s)) ∈ Ω₀ :=
            ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, by
              dsimp only [z']; rw [abs_of_nonneg (show 0 ≤ y'.τ s from hm.2.2.2.2.2.1)]
              exact hm.2.2.2.2.2.2⟩
          have hag := hagree0 (θ', (z' s, y'.h s)) hp_Ω₀ hm.2.2.2.2.2.1 hβs
          have hdpos : 0 < dPhase (Gext θ') (z' s, y'.h s) := by
            rw [hag.2.1]; exact htr'.1.2.2.2.2.2.2.2.2.2.2.2.2.2 s (hsub hs) hβs
          have hG0 : Gext θ' (z' s, y'.h s) = 0 := by
            rw [hag.1]; exact htr'.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s (hsub hs) hβs
          have hdz : HasDerivWithinAt z' (Φext θ' (z' s, y'.h s)) (Icc 0 T_end) s := by
            rw [hag.2.2]
            exact ((htr'.1.2.2.2.2.2.2.2.1 s (hsub hs)).mono hsub).prodMk
              (((htr'.1.2.2.2.2.2.2.2.2.1 s (hsub hs)).mono hsub).prodMk
                (((htr'.1.2.2.2.2.2.2.2.2.2.2.1 s (hsub hs) hβs).mono hsub).prodMk
                  ((htr'.1.2.2.2.2.2.2.2.2.2.2.2.1 s (hsub hs)).mono hsub)))
          exact ⟨⟨hp_Ω₀, hdpos⟩, hG0, hdz⟩
        have hz'0 : z' 0 = z₀ θ' := by
          have hk0y : (y θ).k 0 = k₀ θ' := by
            simp only [y, hθ, ↓reduceDIte]; rw [hp.2.2.2.2.1]
          simp only [z', z₀, hβ', hK', hk', hk0y, hτ']
        obtain ⟨hTJ, heqz, heqh⟩ := hp.2.2.2.2.2.2.2.1 T_end z' y'.h hT.1 hz'0 hh' hopen_tr
        refine ⟨hTJ, fun s hs => ?_⟩
        have hzs := heqz hs
        have hhs := heqh hs
        simp only [y, hθ, ↓reduceDIte]
        exact ⟨congrArg Prod.fst hzs, congrArg (fun p : E => p.2.1) hzs, hhs,
          congrArg (fun p : E => p.2.2.1) hzs, congrArg (fun p : E => p.2.2.2) hzs⟩
      refine ⟨?_, fun s hs => (hper_T s hs).2 s ⟨hs.1, le_rfl⟩⟩
      -- `(s₁ : EReal) ≤ smax θ` since every `t < s₁` has `(t : EReal) < smax θ`
      by_contra hlt
      push Not at hlt
      have hne_top : smax θ ≠ ⊤ := fun h => by rw [h] at hlt; exact not_lt_of_ge le_top hlt
      have hne_bot : smax θ ≠ ⊥ := fun h => by rw [h] at hsmax_pos; exact not_lt_of_ge bot_le hsmax_pos
      set sm : ℝ := (smax θ).toReal
      have hsm_eq : smax θ = (sm : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
      rw [hsm_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hsmax_pos
      rw [hsm_eq, EReal.coe_lt_coe_iff] at hlt
      have hsm_ico : sm ∈ Ico 0 s₁ := ⟨hsmax_pos.le, hlt⟩
      have hsm_lt := ((hdom_eq sm).mpr (hper_T sm hsm_ico).1).2
      rw [hsm_eq, EReal.coe_lt_coe_iff] at hsm_lt
      exact lt_irrefl sm hsm_lt
    have hcont_d : ∀ s₁ : ℝ, 0 < s₁ → (∀ t ∈ Ico 0 s₁, (t : EReal) < smax θ) →
        (∃ βbar : ℝ, ∀ t ∈ Ico 0 s₁, (y θ).β t ≤ βbar) →
        (∀ t ∈ Ico 0 s₁, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1) →
        (∀ t ∈ Ico 0 s₁, ∀ ht : βmin ≤ (y θ).β t,
          1 / 4 ≤ ((y θ).state t).dPhaseG PF ρ χ (F θ) (T θ) ht) →
        (∃ M : ℝ, ∀ t ∈ Ico 0 s₁, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M) →
        (s₁ : EReal) < smax θ := by
      intro s₁ hs₁ hlt_smax ⟨βbar, hβbar⟩ hhk hdG ⟨M, hM⟩
      have hsub_dom : Ico 0 s₁ ⊆ dom := fun t ht => ⟨ht.1, hlt_smax t ht⟩
      have hKbd := K_bounds_of_chart_ode hρ hν2 hpL hK₀_pos hs₁ hβch1
        (fun β hβ K hK => hβch0_prop β (hβch_0.trans hβ) K (hK_sub K hK))
        (fun β hβ => by linarith [(hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).1])
        (fun β hβ => (hmu_asy β ((hβch0_asy.trans hβch_0).trans hβ)).2.2.1)
        rfl hK0_eq
        (fun t ht => let m := htraj_on'.1.1 t (hsub_dom ht); ⟨m.1, m.2.1, m.2.2.1⟩)
        (htraj_on'.1.2.2.1.mono hsub_dom) (htraj_on'.1.2.2.2.1.mono hsub_dom)
        (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom)
        (fun t ht => (htraj_on'.1.2.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom)
      -- Upper bound on `τ' = λ²` on `[0, s₁)` using compact `β ∈ [β₀, βbar]`, `K ∈ [K₀/2, K₀]`, `|h| ≤ 1/8`
      have hτ_bdd : ∃ L ≥ 0, ∀ t ∈ Ico 0 s₁, ∀ v,
          HasDerivWithinAt (y θ).τ v (Ico 0 s₁) t → v ≤ L := by
        let Ksc : Set (ℝ × ℝ × ℝ) := Icc β₀ βbar ×ˢ Icc (K₀ / 2) K₀ ×ˢ Icc (-(1 / 8)) (1 / 8)
        have hKsc_cpt : IsCompact Ksc := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
        have hlam2_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
            (ChartState.lam ρ ⟨p.1, p.2.1, p.2.2, 0, 0⟩) ^ 2) Ksc := by
          unfold ChartState.lam chartB calW
          have hβp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) Ksc := continuousOn_fst
          have hKp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) Ksc :=
            continuousOn_fst.comp continuousOn_snd fun _ h => h.2
          have hhp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) Ksc :=
            continuousOn_snd.comp continuousOn_snd fun _ h => h.2
          have hlog : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.log p.1) Ksc :=
            hβp.log fun p hp => (lt_trans (by linarith) (lt_of_lt_of_le hβ₀_gt hp.1.1)).ne'
          have hloglog : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.log (Real.log p.1)) Ksc :=
            hlog.log fun p hp => (Real.log_pos (lt_trans hβch1 (lt_of_lt_of_le hβ₀_gt hp.1.1))).ne'
          have hB : ContinuousOn (fun p : ℝ × ℝ × ℝ => (p.1 / ((ρ : ℝ) * p.2.1)) ^ pExp ρ) Ksc :=
            (hβp.div (continuousOn_const.mul hKp) fun p hp =>
              (mul_pos (by linarith : (0 : ℝ) < (ρ : ℝ)) (lt_of_lt_of_le (by positivity) hp.2.1.1)).ne').rpow_const
              fun p hp => Or.inl (div_pos (lt_trans (by linarith) (lt_of_lt_of_le hβ₀_gt hp.1.1))
                (mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hp.2.1.1))).ne'
          exact (Real.continuous_exp.comp_continuousOn
            ((((continuousOn_const.mul hlog).add (continuousOn_const.mul hloglog)).sub hB).div_const 2 |>.add hhp)).pow 2
        obtain ⟨L, hL⟩ := hKsc_cpt.exists_bound_of_continuousOn hlam2_cont
        refine ⟨max L 0, le_max_right _ _, fun t ht v hdv => ?_⟩
        have hd_t := (htraj_on'.1.2.2.2.2.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom
        have hv_eq : v = ((y θ).state t).phiTau ρ :=
          (hdv.derivWithin (uniqueDiffOn_Ico (0 : ℝ) s₁ t ht)).symm.trans
            (hd_t.derivWithin (uniqueDiffOn_Ico (0 : ℝ) s₁ t ht))
        rw [hv_eq]
        have hmem_Ksc : ((y θ).β t, (y θ).K t, (y θ).h t) ∈ Ksc :=
          ⟨⟨by rw [← hβ0_eq]; exact (hKbd t ht).1, hβbar t ht⟩,
            ⟨(hKbd t ht).2.1, (hKbd t ht).2.2⟩, abs_le.mp (hhk t ht).1⟩
        have hbd := hL _ hmem_Ksc
        rw [Real.norm_eq_abs] at hbd
        exact (le_abs_self _).trans (hbd.trans (le_max_left _ _))
      obtain ⟨τ₁, hτ₁_nn, hτ₁_lt, hτ_mem⟩ := tau_sup_lt_tmax_of_bdd (hflow.1 θ hθ) hs₁ hτ0_eq
        (fun t ht => (htraj_on'.1.1 t (hsub_dom ht)).2.2.2.2.2.2)
        (htraj_on'.1.2.2.2.2.2.2.1.mono hsub_dom)
        (fun t ht => ⟨((y θ).state t).phiTau ρ, pow_pos (Real.exp_pos _) 2,
          (htraj_on'.1.2.2.2.2.2.2.2.2.2.2.2.1 t (hsub_dom ht)).mono hsub_dom⟩)
        hτ_bdd hM
      -- Compact subset `Kcomp ⊆ {p | (θ', p) ∈ Ω}` containing `(zsol θ' t, hsol θ' t)` for `t ∈ [0, s₁)`
      let Kbox : Set (E × ℝ) :=
        (Icc β₀ βbar ×ˢ (Icc (K₀ / 2) K₀ ×ˢ (Icc (-1) 1 ×ˢ Icc 0 τ₁))) ×ˢ Icc (-(1 / 8)) (1 / 8)
      let Kcomp : Set (E × ℝ) := {p ∈ Kbox | 1 / 4 ≤ dPhase (Gext θ') p}
      have hKbox_sub_Ω₀ : ∀ p ∈ Kbox, (θ', p) ∈ Ω₀ := by
        rintro ⟨⟨β, K, k, τ⟩, h⟩ ⟨⟨hβb, hKb, _, hτb⟩, hhb⟩
        refine ⟨lt_of_lt_of_le hβ₀_gt hβb.1, by linarith [hKb.1], by linarith [hKb.2],
          by linarith [hhb.1], by linarith [hhb.2], ?_⟩
        rw [abs_of_nonneg hτb.1]
        exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hτb.2) hτ₁_lt
      have hKbox_cpt : IsCompact Kbox :=
        (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).prod isCompact_Icc
      have hKcomp_cpt : IsCompact Kcomp := by
        have hcont_d : ContinuousOn (fun p : E × ℝ => dPhase (Gext θ') p) Kbox :=
          hdPhase_cont.comp (f := fun p : E × ℝ => (θ', p))
            (g := fun q : Θ × (E × ℝ) => dPhase (Gext q.1) q.2)
            (continuousOn_const.prodMk continuousOn_id) hKbox_sub_Ω₀
        have hcl : IsClosed {p ∈ Kbox | 1 / 4 ≤ dPhase (Gext θ') p} :=
          hcont_d.preimage_isClosed_of_isClosed hKbox_cpt.isClosed isClosed_Ici
        exact hKbox_cpt.of_isClosed_subset hcl (fun _ hp => hp.1)
      have hKcomp_sub_Ω : Kcomp ⊆ {p | (θ', p) ∈ Ω} := fun p hp =>
        ⟨hKbox_sub_Ω₀ p hp.1, by linarith [hp.2]⟩
      have hmem_Kcomp : ∀ t ∈ Ico 0 s₁, (zsol θ' t, hsol θ' t) ∈ Kcomp := by
        intro t ht
        have hy_eq : (y θ).β t = (zsol θ' t).1 ∧ (y θ).K t = (zsol θ' t).2.1 ∧
            (y θ).h t = hsol θ' t ∧ (y θ).k t = (zsol θ' t).2.2.1 ∧ (y θ).τ t = (zsol θ' t).2.2.2 := by
          simp only [y, hθ, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hbox_t : (zsol θ' t, hsol θ' t) ∈ Kbox :=
          ⟨⟨⟨by rw [← hy_eq.1, ← hβ0_eq]; exact (hKbd t ht).1, by rw [← hy_eq.1]; exact hβbar t ht⟩,
            ⟨⟨by rw [← hy_eq.2.1]; exact (hKbd t ht).2.1, by rw [← hy_eq.2.1]; exact (hKbd t ht).2.2⟩,
              ⟨abs_le.mp (by rw [← hy_eq.2.2.2.1]; exact (hhk t ht).2),
               by rw [← hy_eq.2.2.2.2]; exact hτ_mem t ht⟩⟩⟩,
           abs_le.mp (by rw [← hy_eq.2.2.1]; exact (hhk t ht).1)⟩
        have hβt : βmin ≤ (y θ).β t := htraj_on'.1.2.1 t (hsub_dom ht)
        have hτnn : 0 ≤ (zsol θ' t).2.2.2 := hτ_nn_on θ' t ((hdom_eq t).mp (hsub_dom ht))
        have hag := hagree0 (θ', (zsol θ' t, hsol θ' t)) (hKbox_sub_Ω₀ _ hbox_t) hτnn
          (by rwa [← hy_eq.1])
        have hst_eq : (y θ).state t = stOf (zsol θ' t, hsol θ' t) := by
          simp only [ChartTraj.state, stOf, hy_eq.1, hy_eq.2.1, hy_eq.2.2.1, hy_eq.2.2.2.1, hy_eq.2.2.2.2]
        refine ⟨hbox_t, ?_⟩
        rw [hag.2.1]
        have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
            s1 = s2 → s1.dPhaseG PF ρ χ (F θ) (T θ) h1 = s2.dPhaseG PF ρ χ (F θ) (T θ) h2 := by
          rintro s1 _ h1 h2 rfl; rfl
        rw [hcongr _ _ _ _ (hst_eq.symm)]
        exact hdG t ht hβt
      have hs₁J : s₁ ∈ J θ' :=
        hp.2.2.2.2.2.2.2.2 s₁ hs₁ (fun t ht => (hdom_eq t).mp (hsub_dom ht)) Kcomp hKcomp_cpt
          hKcomp_sub_Ω hmem_Kcomp
      exact ((hdom_eq s₁).mpr hs₁J).2
    exact ⟨hsmax_pos, hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, hk0_eq, hβ_ge_β₀, htraj_on',
      hphase_eq, huniq_y, hcont_d⟩
  · -- Part (e): relative openness of `Dset`
    rintro ⟨θ, s⟩ hp hθ
    obtain ⟨N, hN, hNJ⟩ := hrel_open (⟨θ, hθ⟩, s) ((hmem_J_iff θ hθ s).mp ⟨hp.2.1, hp.2.2⟩)
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨ball (θ, s) r, isOpen_ball.mem_nhds (mem_ball_self hr), fun q hq hq1 hq2 => ?_⟩
    have hq_mem : ((⟨q.1, hq1⟩ : Θ), q.2) ∈ N := hrN (by
      rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq]
      exact (Metric.mem_ball.mp hq))
    have hqJ := hNJ (⟨q.1, hq1⟩, q.2) hq_mem hq2
    exact ⟨hq1, (hmem_J_iff q.1 hq1 q.2).mpr hqJ⟩
  · -- Continuity of `β`, `K`, `h`, `k`, `τ`, `h'`, `k'` on `Dset`
    exact (continuous_fst.comp continuous_fst).comp_continuousOn hcont_D |>.congr fun p hp => by
      simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact (continuous_fst.comp (continuous_snd.comp continuous_fst)).comp_continuousOn hcont_D
      |>.congr fun p hp => by simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact continuous_snd.comp_continuousOn hcont_D |>.congr fun p hp => by
      simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp_continuousOn
      hcont_D |>.congr fun p hp => by simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · exact (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp_continuousOn
      hcont_D |>.congr fun p hp => by simp only [Function.comp_apply, y, hp.1, ↓reduceDIte]
  · -- Continuity of `derivWithin (y p.1).h (Ici 0) p.2` via `φh`
    have hcomp_Θ : ContinuousOn (fun p : Θ × ℝ => φh p.1 (zsol p.1 p.2, hsol p.1 p.2))
        {p | p.2 ∈ J p.1} :=
      hφh_cont.comp (f := fun p : Θ × ℝ => (p.1, (zsol p.1 p.2, hsol p.1 p.2)))
        (g := fun q : Θ × (E × ℝ) => φh q.1 q.2) (continuousOn_fst.prodMk hcont_zh) fun p hp' =>
        (((hper p.1).2.2.2.2.2.2.1 p.2 hp').2 p.2 ⟨(hper p.1).2.1 p.2 hp', le_rfl⟩).1
    have hlift := continuousOn_lift_subtype (P := fun θ => θ ∈ cube 4) (J := J) (smax := smax)
      hmem_J_iff (f := fun θ s => φh θ (zsol θ s, hsol θ s)) hcomp_Θ 0
    refine hlift.congr fun p hp => ?_
    simp only [hp.1, ↓reduceDIte]
    exact ((hper_y p.1 hp.1).2.2.2.2.2.2.2 p.2 ⟨hp.2.1, hp.2.2⟩).1
  · -- Continuity of `derivWithin (y p.1).k (Ici 0) p.2` via `(Φext ...).2.2.1`
    have hcomp_Θ : ContinuousOn (fun p : Θ × ℝ => (Φext p.1 (zsol p.1 p.2, hsol p.1 p.2)).2.2.1)
        {p | p.2 ∈ J p.1} :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn
        ((hΦc0.mono fun _ (h : _ ∈ Ω) => h.1).comp
          (f := fun p : Θ × ℝ => (p.1, (zsol p.1 p.2, hsol p.1 p.2)))
          (g := fun q : Θ × (E × ℝ) => Φext q.1 q.2) (continuousOn_fst.prodMk hcont_zh) fun p hp' =>
          (((hper p.1).2.2.2.2.2.2.1 p.2 hp').2 p.2 ⟨(hper p.1).2.1 p.2 hp', le_rfl⟩).1)
    have hlift := continuousOn_lift_subtype (P := fun θ => θ ∈ cube 4) (J := J) (smax := smax)
      hmem_J_iff (f := fun θ s => (Φext θ (zsol θ s, hsol θ s)).2.2.1) hcomp_Θ 0
    refine hlift.congr fun p hp => ?_
    simp only [hp.1, ↓reduceDIte]
    exact ((hper_y p.1 hp.1).2.2.2.2.2.2.2 p.2 ⟨hp.2.1, hp.2.2⟩).2

/-! ### 4. Proposition `rc9:cont` (#73, paper line 30366) -/

/-- Unconditional moving-endpoint supremum continuity: if `f : X × ℝ → ℝ` is jointly continuous on
`D ×ˢ Ici 0` and `a, b : X → ℝ` are continuous on `D` with `0 ≤ a p ≤ b p`, then
`p ↦ sSup ((fun x => f (p, x)) '' Icc (a p) (b p))` is continuous on `D`. -/
private lemma continuousOn_sSup_Icc_moving {X : Type*} [MetricSpace X] {D : Set X}
    {f : X × ℝ → ℝ} {a b : X → ℝ}
    (hf : ContinuousOn f (D ×ˢ Ici (0 : ℝ)))
    (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (h0a : ∀ p ∈ D, 0 ≤ a p) (hab : ∀ p ∈ D, a p ≤ b p) :
    ContinuousOn (fun p => sSup ((fun x => f (p, x)) '' Icc (a p) (b p))) D := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Uniform continuity of `f` on compact `{p₀} ×ˢ Icc (max 0 (a p₀ - 1)) (b p₀ + 1)`
  let L : ℝ := max 0 (a p₀ - 1)
  let R : ℝ := b p₀ + 1
  have hLR_sub : Icc L R ⊆ Ici (0 : ℝ) := fun x hx => (le_max_left _ _).trans hx.1
  have hpoint_unif : ∀ x ∈ Icc L R, ∃ r > 0,
      ∀ p ∈ D, dist p p₀ < r → ∀ y ∈ Ici (0 : ℝ), |y - x| < r → |f (p, y) - f (p₀, x)| < ε / 4 := by
    intro x hx
    have hc := Metric.continuousWithinAt_iff.mp (hf (p₀, x) ⟨hp₀, hLR_sub hx⟩) (ε / 4) (by linarith)
    obtain ⟨r, hr, hr_bd⟩ := hc
    refine ⟨r, hr, fun p hp hp_d y hy hy_d => ?_⟩
    have hd : dist (p, y) (p₀, x) < r := by
      rw [Prod.dist_eq, Real.dist_eq]; exact max_lt hp_d hy_d
    have h1 := hr_bd ⟨hp, hy⟩ hd
    rwa [Real.dist_eq] at h1
  choose rx hrx_pos hrx_bd using hpoint_unif
  have hcov : Icc L R ⊆ ⋃ x : Icc L R, ball x.1 (rx x.1 x.2 / 2) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx_pos x hx))⟩
  obtain ⟨tfin, htfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc L R => ball x.1 (rx x.1 x.2 / 2)) (fun _ => isOpen_ball) hcov
  -- Minimum radius over the finite subcover
  have hδf_ex : ∃ δf > 0, ∀ p ∈ D, dist p p₀ < δf →
      ∀ x ∈ Icc L R, ∀ y ∈ Ici (0 : ℝ), |y - x| < δf → |f (p, y) - f (p₀, x)| < ε / 2 := by
    by_cases hne : tfin.Nonempty
    · set δf : ℝ := tfin.inf' hne (fun x => rx x.1 x.2 / 2)
      have hδf_pos : 0 < δf := (Finset.lt_inf'_iff hne).mpr fun x _ => half_pos (hrx_pos x.1 x.2)
      refine ⟨δf, hδf_pos, fun p hp hp_d x hx y hy hyx => ?_⟩
      have hx_cov := htfin hx
      rw [mem_iUnion₂] at hx_cov
      obtain ⟨c, hc_mem, hx_ball⟩ := hx_cov
      have hδ_le : δf ≤ rx c.1 c.2 / 2 := Finset.inf'_le _ hc_mem
      have hxc : |x - c.1| < rx c.1 c.2 / 2 := by rwa [Metric.mem_ball, Real.dist_eq] at hx_ball
      have hyc : |y - c.1| < rx c.1 c.2 := by
        have htri : |y - c.1| ≤ |y - x| + |x - c.1| := by
          have := abs_add_le (y - x) (x - c.1); simpa using this
        linarith
      have h1 := hrx_bd c.1 c.2 p hp (lt_of_lt_of_le hp_d (by linarith)) y hy hyc
      have h2 := hrx_bd c.1 c.2 p₀ hp₀ (by rw [dist_self]; exact hrx_pos c.1 c.2) x (hLR_sub hx)
        (by linarith)
      have htri : |f (p, y) - f (p₀, x)| ≤ |f (p, y) - f (p₀, c.1)| + |f (p₀, x) - f (p₀, c.1)| := by
        have := abs_sub_le (f (p, y)) (f (p₀, c.1)) (f (p₀, x))
        rw [abs_sub_comm (f (p₀, c.1)) (f (p₀, x))] at this
        exact this
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exfalso
      have hmem : a p₀ ∈ Icc L R :=
        ⟨max_le (h0a p₀ hp₀) (by linarith), by dsimp [R]; linarith [hab p₀ hp₀]⟩
      have := htfin hmem
      simp [hne] at this
  obtain ⟨δf, hδf_pos, hδf_bd⟩ := hδf_ex
  set δ0 := min δf 1
  have hδ0_pos : 0 < δ0 := lt_min hδf_pos one_pos
  obtain ⟨δa, hδa_pos, hδa⟩ := Metric.continuousWithinAt_iff.mp (ha p₀ hp₀) δ0 hδ0_pos
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousWithinAt_iff.mp (hb p₀ hp₀) δ0 hδ0_pos
  refine ⟨min δf (min δa δb), lt_min hδf_pos (lt_min hδa_pos hδb_pos), fun p hp hp_d => ?_⟩
  have hp_f : dist p p₀ < δf := lt_of_lt_of_le hp_d (min_le_left _ _)
  have hp_a : |a p - a p₀| < δ0 := by
    have := hδa hp (lt_of_lt_of_le hp_d ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at this
  have hp_b : |b p - b p₀| < δ0 := by
    have := hδb hp (lt_of_lt_of_le hp_d ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [Real.dist_eq] at this
  have hne_p : ((fun x => f (p, x)) '' Icc (a p) (b p)).Nonempty :=
    ⟨f (p, a p), a p, ⟨le_rfl, hab p hp⟩, rfl⟩
  have hne_0 : ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)).Nonempty :=
    ⟨f (p₀, a p₀), a p₀, ⟨le_rfl, hab p₀ hp₀⟩, rfl⟩
  have hbdd_p : BddAbove ((fun x => f (p, x)) '' Icc (a p) (b p)) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨hp, (h0a p hp).trans hx.1⟩)).bddAbove
  have hbdd_0 : BddAbove ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨hp₀, (h0a p₀ hp₀).trans hx.1⟩)).bddAbove
  -- Upper bound `sSup_p ≤ sSup_0 + ε/2`
  have hup : sSup ((fun x => f (p, x)) '' Icc (a p) (b p)) ≤
      sSup ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)) + ε / 2 := by
    refine csSup_le hne_p ?_
    rintro _ ⟨y, hy, rfl⟩
    set x := max (a p₀) (min (b p₀) y)
    have hx_Icc : x ∈ Icc (a p₀) (b p₀) :=
      ⟨le_max_left _ _, max_le (hab p₀ hp₀) (min_le_left _ _)⟩
    have hx_LR : x ∈ Icc L R :=
      ⟨max_le ((h0a p₀ hp₀).trans hx_Icc.1) (by linarith [hx_Icc.1]), by dsimp [R]; linarith [hx_Icc.2]⟩
    have hyx : |y - x| < δf := by
      have ha' := abs_lt.mp hp_a
      have hb' := abs_lt.mp hp_b
      have hδ0f : δ0 ≤ δf := min_le_left _ _
      rw [abs_lt]
      rcases le_total y (a p₀) with h1 | h1
      · have hx_eq : x = a p₀ := max_eq_left (le_trans (min_le_right _ _) h1)
        rw [hx_eq]; constructor <;> linarith [hy.1]
      · rcases le_total y (b p₀) with h2 | h2
        · have hx_eq : x = y := by dsimp [x]; rw [min_eq_right h2, max_eq_right h1]
          rw [hx_eq, sub_self]; exact ⟨by linarith, hδf_pos⟩
        · have hx_eq : x = b p₀ := by dsimp [x]; rw [min_eq_left h2, max_eq_right (hab p₀ hp₀)]
          rw [hx_eq]; constructor <;> linarith [hy.2]
    have hclose := hδf_bd p hp hp_f x hx_LR y ((h0a p hp).trans hy.1) hyx
    have hle := le_csSup hbdd_0 ⟨x, hx_Icc, rfl⟩
    linarith [(abs_lt.mp hclose).2]
  -- Lower bound `sSup_0 ≤ sSup_p + ε/2`
  have hlo : sSup ((fun x => f (p₀, x)) '' Icc (a p₀) (b p₀)) ≤
      sSup ((fun x => f (p, x)) '' Icc (a p) (b p)) + ε / 2 := by
    refine csSup_le hne_0 ?_
    rintro _ ⟨x, hx, rfl⟩
    set y := max (a p) (min (b p) x)
    have hy_Icc : y ∈ Icc (a p) (b p) :=
      ⟨le_max_left _ _, max_le (hab p hp) (min_le_left _ _)⟩
    have hx_LR : x ∈ Icc L R :=
      ⟨max_le ((h0a p₀ hp₀).trans hx.1) (by linarith [hx.1]), by dsimp [R]; linarith [hx.2]⟩
    have hyx : |y - x| < δf := by
      have ha' := abs_lt.mp hp_a
      have hb' := abs_lt.mp hp_b
      have hδ0f : δ0 ≤ δf := min_le_left _ _
      rw [abs_lt]
      rcases le_total x (a p) with h1 | h1
      · have hy_eq : y = a p := max_eq_left (le_trans (min_le_right _ _) h1)
        rw [hy_eq]; constructor <;> linarith [hx.1]
      · rcases le_total x (b p) with h2 | h2
        · have hy_eq : y = x := by dsimp [y]; rw [min_eq_right h2, max_eq_right h1]
          rw [hy_eq, sub_self]; exact ⟨by linarith, hδf_pos⟩
        · have hy_eq : y = b p := by dsimp [y]; rw [min_eq_left h2, max_eq_right (hab p hp)]
          rw [hy_eq]; constructor <;> linarith [hx.2]
    have hclose := hδf_bd p hp hp_f x hx_LR y ((h0a p hp).trans hy_Icc.1) hyx
    have hle := le_csSup hbdd_p ⟨y, hy_Icc, rfl⟩
    linarith [(abs_lt.mp hclose).1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Helper: `(1 + x)^k * exp(-c * x^2)` is integrable on `Ioi 0` for any `c > 0` and `k : ℕ`. -/
private lemma integrableOn_one_add_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c * x ^ 2))) (Ioi (0 : ℝ)) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hc)
  have h1' : Integrable (fun x : ℝ => Real.exp (-(c / 2 * x ^ 2))) := by
    simpa only [neg_mul] using h1
  have hdom : ∃ C ≥ 0, ∀ x ≥ 0, (1 + x) ^ k * Real.exp (-(c * x ^ 2)) ≤
      C * Real.exp (-(c / 2 * x ^ 2)) := by
    have hlim : Tendsto (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c / 2 * x ^ 2))) atTop (𝓝 0) := by
      have hlo : Tendsto (fun x : ℝ => (1 + x) ^ k / Real.exp (c / 2 * x ^ 2)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun y : ℝ => y ^ k * Real.exp (-y)) atTop (𝓝 0) := by
          simpa [Real.rpow_natCast] using tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        -- Direct comparison: for `x ≥ 1`, `1 + x ≤ 2 x` and `c/2 * x^2 ≥ c/2 * x`
        refine squeeze_zero_norm' (a := fun x => (2 ^ k / (c / 2) ^ k) * ((c / 2 * x) ^ k * Real.exp (-(c / 2 * x)))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          have hx0 : 0 ≤ x := by linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1x : (1 + x) ^ k ≤ (2 * x) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          have hxx : x ≤ x ^ 2 := by nlinarith
          have hexp : Real.exp (-(c / 2 * x ^ 2)) ≤ Real.exp (-(c / 2 * x)) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hxx (half_pos hc).le])
          rw [div_eq_mul_inv, ← Real.exp_neg]
          have hmul : (2 * x) ^ k = (2 ^ k / (c / 2) ^ k) * (c / 2 * x) ^ k := by
            rw [mul_pow, mul_pow]; field_simp [(half_pos hc).ne']
          calc (1 + x) ^ k * Real.exp (-(c / 2 * x ^ 2))
              ≤ (2 * x) ^ k * Real.exp (-(c / 2 * x)) :=
                mul_le_mul h1x hexp (Real.exp_pos _).le (by positivity)
            _ = (2 ^ k / (c / 2) ^ k) * ((c / 2 * x) ^ k * Real.exp (-(c / 2 * x))) := by
                rw [hmul]; ring
        · have h := (hcomp.comp (tendsto_id.const_mul_atTop (half_pos hc))).const_mul
            (2 ^ k / (c / 2) ^ k)
          simpa using h
      refine hlo.congr fun x => ?_
      rw [div_eq_mul_inv, ← Real.exp_neg]
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
    set R0 := max R 0
    have hcont : ContinuousOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c / 2 * x ^ 2))) (Icc 0 R0) := by
      fun_prop
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun x hx => ?_⟩
    have hsplit : Real.exp (-(c * x ^ 2)) =
        Real.exp (-(c / 2 * x ^ 2)) * Real.exp (-(c / 2 * x ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hxR : x ≤ R0
    · have := hM x ⟨hx, hxR⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      exact this.trans (le_max_left _ _)
    · push Not at hxR
      exact (hR x ((le_max_left R 0).trans hxR.le)).le.trans (le_max_right _ _)
  obtain ⟨C, hC0, hC⟩ := hdom
  refine Integrable.mono' (h1'.const_mul C).integrableOn ?_ ?_
  · have hc' : Continuous (fun x : ℝ => (1 + x) ^ k * Real.exp (-(c * x ^ 2))) := by fun_prop
    exact hc'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hC x hx0

/-- Unconditional dominated-convergence continuity of `xNorm (a p) (Y p)` on `D` under local
polynomial growth `|Y p x| ≤ C * (1 + x)^m`. -/
private lemma continuousOn_xNorm_of_dominated {X : Type*} [MetricSpace X] {D : Set X}
    {a : X → ℝ} {Y : X → ℝ → ℝ}
    (ha : ContinuousOn a D) (ha_pos : ∀ p ∈ D, 0 < a p)
    (hY_cont : ContinuousOn (fun q : X × ℝ => Y q.1 q.2) (D ×ˢ Ici (0 : ℝ)))
    (hY_env : ∀ p₀ ∈ D, ∃ U ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ U, ∀ x ≥ 0, |Y p x| ≤ C * (1 + x) ^ m) :
    ContinuousOn (fun p => xNorm (a p) (Y p)) D := by
  intro p₀ hp₀
  obtain ⟨U, hU, C, m, hC0, hC⟩ := hY_env p₀ hp₀
  have ha0 : 0 < a p₀ := ha_pos p₀ hp₀
  have hUa : {p ∈ D | a p₀ / 2 < a p} ∈ 𝓝[D] p₀ :=
    inter_mem self_mem_nhdsWithin ((ha p₀ hp₀) (isOpen_Ioi.mem_nhds (half_lt_self ha0)))
  set V : Set X := U ∩ {p ∈ D | a p₀ / 2 < a p}
  have hV_mem : V ∈ 𝓝[D] p₀ := inter_mem hU hUa
  have hV_sub_D : V ⊆ D := fun _ hp => hp.2.1
  let bound : ℝ → ℝ := fun x => C ^ 2 * ((1 + x) ^ (2 * m) * Real.exp (-(a p₀ / 4 * x ^ 2)))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    (integrableOn_one_add_pow_mul_exp_neg_sq (by positivity : 0 < a p₀ / 4) (2 * m)).const_mul (C ^ 2)
  have hint_cont : ContinuousOn (fun p => ∫ x in Ioi (0 : ℝ), Y p x ^ 2 * gw (a p) x) V := by
    refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro p hp
      have hYc : ContinuousOn (Y p) (Ici (0 : ℝ)) :=
        hY_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hV_sub_D hp, hx⟩)
      have hgwc : ContinuousOn (gw (a p)) (Ici (0 : ℝ)) := by unfold gw; fun_prop
      have hprod : ContinuousOn (fun x => Y p x ^ 2 * gw (a p) x) (Ioi (0 : ℝ)) :=
        ((hYc.pow 2).mul hgwc).mono Ioi_subset_Ici_self
      exact hprod.aestronglyMeasurable measurableSet_Ioi
    · intro p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le))]
      have h1 : Y p x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * m) := by
        have hY := hC p hp.1 x hx0
        have hsq : |Y p x| ^ 2 ≤ (C * (1 + x) ^ m) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hY 2
        rw [sq_abs, mul_pow, ← pow_mul, mul_comm m 2] at hsq
        exact hsq
      have h2 : gw (a p) x ≤ Real.exp (-(a p₀ / 4 * x ^ 2)) := by
        unfold gw
        apply Real.exp_le_exp.mpr
        have ha_gt : a p₀ / 2 < a p := hp.2.2
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        nlinarith
      calc Y p x ^ 2 * gw (a p) x
          ≤ (C ^ 2 * (1 + x) ^ (2 * m)) * Real.exp (-(a p₀ / 4 * x ^ 2)) :=
            mul_le_mul h1 h2 (by unfold gw; exact (Real.exp_pos _).le) (by positivity)
        _ = bound x := by dsimp [bound]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      have hYx : ContinuousOn (fun p => Y p x) V :=
        hY_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hV_sub_D hp, hx0⟩)
      have hgwx : ContinuousOn (fun p => gw (a p) x) V := by
        unfold gw
        exact Real.continuous_exp.comp_continuousOn
          ((((ha.mono hV_sub_D).mul continuousOn_const).neg).div_const 2)
      exact (hYx.pow 2).mul hgwx
  have hp₀V : p₀ ∈ V := by
    exact mem_of_mem_nhdsWithin hp₀ hV_mem
  have hsqrt : ContinuousWithinAt (fun p => xNorm (a p) (Y p)) V p₀ :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt (hint_cont p₀ hp₀V)
  exact hsqrt.mono_of_mem_nhdsWithin hV_mem

/-- Unconditional dominated-convergence continuity of `x2Norm (a p) (U p) (V p)` on `D`. -/
private lemma continuousOn_x2Norm_of_dominated {X : Type*} [MetricSpace X] {D : Set X}
    {a : X → ℝ} {U V : X → ℝ → ℝ}
    (ha : ContinuousOn a D) (ha_pos : ∀ p ∈ D, 0 < a p)
    (hU_cont : ContinuousOn (fun q : X × ℝ => U q.1 q.2) (D ×ˢ Ici (0 : ℝ)))
    (hV_cont : ContinuousOn (fun q : X × ℝ => V q.1 q.2) (D ×ˢ Ici (0 : ℝ)))
    (hUV_env : ∀ p₀ ∈ D, ∃ W ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ W, ∀ x ≥ 0, |U p x| + |V p x| ≤ C * (1 + x) ^ m) :
    ContinuousOn (fun p => x2Norm (a p) (U p) (V p)) D := by
  have hU_env : ∀ p₀ ∈ D, ∃ W ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ W, ∀ x ≥ 0, |U p x| ≤ C * (1 + x) ^ m := fun p₀ hp₀ =>
    let ⟨W, hW, C, m, hC0, hC⟩ := hUV_env p₀ hp₀
    ⟨W, hW, C, m, hC0, fun p hp x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC p hp x hx)⟩
  have hV_env : ∀ p₀ ∈ D, ∃ W ∈ 𝓝[D] p₀, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ p ∈ W, ∀ x ≥ 0, |V p x| ≤ C * (1 + x) ^ m := fun p₀ hp₀ =>
    let ⟨W, hW, C, m, hC0, hC⟩ := hUV_env p₀ hp₀
    ⟨W, hW, C, m, hC0, fun p hp x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC p hp x hx)⟩
  -- `x2Norm a U V = √(xNorm a U ^ 2 + xNorm a V ^ 2)` whenever both integrals are integrable!
  have hcU := continuousOn_xNorm_of_dominated ha ha_pos hU_cont hU_env
  have hcV := continuousOn_xNorm_of_dominated ha ha_pos hV_cont hV_env
  have hcont_sum : ContinuousOn (fun p => √(xNorm (a p) (U p) ^ 2 + xNorm (a p) (V p) ^ 2)) D :=
    Real.continuous_sqrt.comp_continuousOn ((hcU.pow 2).add (hcV.pow 2))
  refine hcont_sum.congr fun p hp => ?_
  obtain ⟨W, hW, C, m, hC0, hC⟩ := hUV_env p hp
  have hpW : p ∈ W := mem_of_mem_nhdsWithin hp hW
  have hint_of : ∀ (f : ℝ → ℝ), ContinuousOn f (Ici (0 : ℝ)) →
      (∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ m) →
      IntegrableOn (fun x => f x ^ 2 * gw (a p) x) (Ioi (0 : ℝ)) := by
    intro f hf hfb
    have hbd_int : IntegrableOn (fun x => C ^ 2 * ((1 + x) ^ (2 * m) * Real.exp (-(a p / 2 * x ^ 2))))
        (Ioi (0 : ℝ)) :=
      (integrableOn_one_add_pow_mul_exp_neg_sq (half_pos (ha_pos p hp)) (2 * m)).const_mul (C ^ 2)
    refine Integrable.mono' hbd_int ?_ ?_
    · have hgwc : ContinuousOn (gw (a p)) (Ioi (0 : ℝ)) := by unfold gw; fun_prop
      exact (((hf.mono Ioi_subset_Ici_self).pow 2).mul hgwc).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le))]
      have hsq : f x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * m) := by
        have h1 : |f x| ^ 2 ≤ (C * (1 + x) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hfb x hx0) 2
        rw [sq_abs, mul_pow, ← pow_mul, mul_comm m 2] at h1; exact h1
      have hgw : gw (a p) x = Real.exp (-(a p / 2 * x ^ 2)) := by unfold gw; congr 1; ring
      rw [hgw]
      calc f x ^ 2 * Real.exp (-(a p / 2 * x ^ 2))
          ≤ (C ^ 2 * (1 + x) ^ (2 * m)) * Real.exp (-(a p / 2 * x ^ 2)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = C ^ 2 * ((1 + x) ^ (2 * m) * Real.exp (-(a p / 2 * x ^ 2))) := by ring
  have hiU := hint_of (U p)
    (hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hp, hx⟩)
    (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC p hpW x hx))
  have hiV := hint_of (V p)
    (hV_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hp, hx⟩)
    (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC p hpW x hx))
  unfold x2Norm xNorm
  dsimp only
  rw [Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le)),
    Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (by unfold gw; exact (Real.exp_pos _).le)),
    ← integral_add hiU hiV]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  ring

/-- Minimal literal inputs for Proposition `rc9:cont` (#73, paper line 30366):
on `(max βmin 1, ∞)` (where `β > βch > max βmin 1` along any chart trajectory):
1. Scalar profile continuity & positivity `a > 0`, `1 ≤ P`, `0 ≤ cutPoint C.M P`, continuous `a, P`,
   and continuous `C¹` `pinCoeff j` for `j ∈ frameModes`;
2. Joint continuity in `(p, x)` and local polynomial growth of `√E · W_u`, `W_u`, `W_v`, `R_u`, `R_v`
   (feeding our unconditional `continuousOn_sSup_Icc_moving`, `continuousOn_xNorm_of_dominated`,
   `continuousOn_x2Norm_of_dominated`);
3. Continuity of `dPhaseG` on `Dset`, and continuity on `Dset` + `ContDiffOn ℝ 1` in `s` of the
   five modal projections `modeQ` (`i : ModeIdx`), `psiFn j R` (`j ∈ frameModes`), and `fastZf`
   (coming from `rc9:reg` (c) + `uc8:centralODE` / `uc8:exactODE`). -/
def Need.ContInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  -- (1) Scalar profile regularity on `(max βmin 1, ∞)`
  (ContinuousOn (refA ν) (Ioi (max βmin 1)) ∧
   ContinuousOn (refP ν) (Ioi (max βmin 1)) ∧
   (∀ β > max βmin 1, 0 < refA ν β ∧ 1 ≤ refP ν β ∧ 0 ≤ cutPoint C.M (refP ν β)) ∧
   (∀ j ∈ frameModes,
     ContinuousOn (fun β => if hβ : βmin ≤ β then (PF.five β hβ).pinCoeff j else 0)
       (Ioi (max βmin 1)) ∧
     ContDiffOn ℝ 1 (fun β => if hβ : βmin ≤ β then (PF.five β hβ).pinCoeff j else 0)
       (Ioi (max βmin 1)))) ∧
  -- (2) Along any continuous parametric chart flow on `Dset`: joint field continuity, polynomial
  --     envelopes, `dPhaseG` continuity, and modal projection continuity / `C¹` regularity in `s`
  ∀ (βch K₀ : ℝ) (F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ)
    (τmax smax : (Fin 4 → ℝ) → EReal)
    (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ) (y : (Fin 4 → ℝ) → ChartTraj),
    max βmin 1 < βch →
    IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
    let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
      {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
    (∀ θ ∈ cube 4, (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
      {s | 0 ≤ s ∧ (s : EReal) < smax θ}) →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset →
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset →
    -- (2a) `dPhaseG` continuous on `Dset`
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).dPhaseG PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    -- (2b) Joint `(p, x)` continuity & local polynomial envelopes for `W_u, W_v, √E W_u, R_u, R_v`
    (let Wu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWu PF ρ χ (F p.1) (T p.1) hβ x else 0
     let Wv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWv PF ρ χ (F p.1) (T p.1) hβ x else 0
     let EWu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        √(profEvalE ν ((y p.1).β p.2) x) * Wu p x
     let Ru : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ x else 0
     let Rv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
        if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ x else 0
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Wu q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Wv q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => EWu q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Ru q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     ContinuousOn (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => Rv q.1 q.2) (Dset ×ˢ Ici (0 : ℝ)) ∧
     (∀ p₀ ∈ Dset, ∃ U ∈ 𝓝[Dset] p₀, ∃ (Cenv : ℝ) (m : ℕ), 0 ≤ Cenv ∧
       ∀ p ∈ U, ∀ x ≥ 0, |EWu p x| ≤ Cenv * (1 + x) ^ m ∧
         |Ru p x| + |Rv p x| ≤ Cenv * (1 + x) ^ m)) ∧
    -- (2c) Modal projections continuous on `Dset` and `C¹` in `s` on `[0, smax θ)`
    (∀ i : ModeIdx, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ i
      else 0) Dset) ∧
    (∀ j ∈ frameModes, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        (PF.five ((y p.1).β p.2) hβ).psiFn j
          (((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ)
          (((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset) ∧
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).fastZf PF ρ χ (F p.1) (T p.1) hβ
      else 0) Dset ∧
    (∀ θ ∈ cube 4,
      let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      ContDiffOn ℝ 1 (y θ).β J ∧
      (∀ i ∈ centralModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) J) ∧
      (∀ j ∈ frameModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then
          (PF.five ((y θ).β s) hβ).psiFn j
            (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβ)
            (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβ)
        else 0) J) ∧
      ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβ else 0) J)

/-- **Proposition `rc9:cont` (#73, paper line 30366 — consumed by `rc9:main`)**:
proves `rc9_cont_statement' PF ρ C χ` using unconditional `continuousOn_sSup_Icc_moving` for
`sup_{I_M} |W|`, unconditional `continuousOn_xNorm_of_dominated` / `continuousOn_x2Norm_of_dominated`
for `‖√E W_u‖_X` and `‖R‖_{X²}`, exact continuity of `cVelOn`, `ContDiffOn` chain rule for
`frameA j = c_j * ψ_j(R)`, and literal `Need.ContInputs PF ρ C χ`. -/
theorem rc9_cont_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hIn : Need.ContInputs PF ρ C χ) :
    rc9_cont_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ βch K₀ F₀ T₀ τmax smax F T y hβch hflow
  dsimp only
  intro htraj hcβ hcK hch hck hcτ hcdh hcdk
  obtain ⟨⟨hca_oi, hcP_oi, hscal_oi, hcPin_oi⟩, hD_in⟩ := hIn hν1 hν2 hρ hpL hχ
  obtain ⟨hdG_c, ⟨hWu_c, hWv_c, hEWu_c, hRu_c, hRv_c, hEnv⟩, hQ_c, hPsi_c, hZf_c, hC1_s⟩ :=
    hD_in βch K₀ F₀ T₀ τmax smax F T y hβch hflow htraj hcβ hcK hch hck hcτ hcdh hcdk
  let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
    {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
  have hβ_gt : ∀ p ∈ Dset, max βmin 1 < (y p.1).β p.2 := fun p hp =>
    lt_trans hβch ((htraj p.1 hp.1).1.1 p.2 ⟨hp.2.1, hp.2.2⟩).1
  have hβ_min : ∀ p ∈ Dset, βmin ≤ (y p.1).β p.2 := fun p hp =>
    (lt_of_le_of_lt (le_max_left _ _) (hβ_gt p hp)).le
  have ha_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refA ν ((y p.1).β p.2)) Dset :=
    hca_oi.comp hcβ hβ_gt
  have hP_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refP ν ((y p.1).β p.2)) Dset :=
    hcP_oi.comp hcβ hβ_gt
  have ha_pos : ∀ p ∈ Dset, 0 < refA ν ((y p.1).β p.2) := fun p hp =>
    (hscal_oi _ (hβ_gt p hp)).1
  -- 1. `cVelOn ν (Ici 0)` continuous on `Dset`
  have hcVel_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).cVelOn ν (Ici 0) p.2) Dset := by
    unfold ChartTraj.cVelOn ChartState.b
    dsimp only [ChartTraj.state]
    exact ((continuousOn_const.mul ha_cont).mul
      (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)).sub
        continuousOn_const).div_const 2)).sub hcdh
  -- 2. `y0FnNorm ... Wu Wv` continuous on `Dset` via `continuousOn_sSup_Icc_moving` + `continuousOn_xNorm_of_dominated`
  let Wu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWu PF ρ χ (F p.1) (T p.1) hβ x else 0
  let Wv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).filtWv PF ρ χ (F p.1) (T p.1) hβ x else 0
  let EWu : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x => √(profEvalE ν ((y p.1).β p.2) x) * Wu p x
  let Ru : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRu PF ρ χ (F p.1) (T p.1) hβ x else 0
  let Rv : (Fin 4 → ℝ) × ℝ → ℝ → ℝ := fun p x =>
    if hβ : βmin ≤ (y p.1).β p.2 then ((y p.1).state p.2).remRv PF ρ χ (F p.1) (T p.1) hβ x else 0
  have hstrip_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      stripSupFn (refP ν ((y p.1).β p.2)) C.M (Wu p) (Wv p)) Dset := by
    let aEnd : (Fin 4 → ℝ) × ℝ → ℝ := fun p => max 0 (cutPoint (-C.M) (refP ν ((y p.1).β p.2)))
    let bEnd : (Fin 4 → ℝ) × ℝ → ℝ := fun p => cutPoint C.M (refP ν ((y p.1).β p.2))
    have hc_cut : ∀ k : ℝ, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        cutPoint k (refP ν ((y p.1).β p.2))) Dset := by
      intro k; unfold cutPoint
      have hPne : ∀ p ∈ Dset, refP ν ((y p.1).β p.2) ≠ 0 := fun p hp =>
        (lt_of_lt_of_le one_pos (hscal_oi _ (hβ_gt p hp)).2.1).ne'
      exact continuousOn_const.add
        (((continuousOn_const.mul (hP_cont.log hPne)).sub continuousOn_const).div hP_cont hPne)
    have haEnd_c : ContinuousOn aEnd Dset := continuousOn_const.sup (hc_cut (-C.M))
    have hbEnd_c : ContinuousOn bEnd Dset := hc_cut C.M
    have hsup_c := continuousOn_sSup_Icc_moving (D := Dset)
      (f := fun q : ((Fin 4 → ℝ) × ℝ) × ℝ => max |Wu q.1 q.2| |Wv q.1 q.2|)
      (hWu_c.abs.sup hWv_c.abs) haEnd_c hbEnd_c
      (fun _ _ => le_max_left _ _)
      (fun p hp => max_le (hscal_oi _ (hβ_gt p hp)).2.2
        (cutPoint_mono (hscal_oi _ (hβ_gt p hp)).2.1 (by linarith [C.hM_pos])))
    refine hsup_c.congr fun p hp => ?_
    unfold stripSupFn
    have hset_eq : stripSet (refP ν ((y p.1).β p.2)) C.M = Icc (aEnd p) (bEnd p) := by
      ext x
      have hP_pos : 0 < refP ν ((y p.1).β p.2) := lt_of_lt_of_le one_pos (hscal_oi _ (hβ_gt p hp)).2.1
      simp only [stripSet, etaCoord, mem_ofPred_eq, mem_Icc, aEnd, bEnd, cutPoint, max_le_iff, abs_le]
      constructor
      · rintro ⟨hx0, hlo, hhi⟩
        refine ⟨⟨hx0, ?_⟩, ?_⟩
        · have h1 : -C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0 ≤
              refP ν ((y p.1).β p.2) * (x - 1) := by linarith
          have h2 := (div_le_iff₀ hP_pos).mpr (by linarith : -C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0 ≤ (x - 1) * refP ν ((y p.1).β p.2))
          linarith
        · have h1 : refP ν ((y p.1).β p.2) * (x - 1) ≤
              C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0 := by linarith
          have h2 := (le_div_iff₀ hP_pos).mpr (by linarith : (x - 1) * refP ν ((y p.1).β p.2) ≤ C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0)
          linarith
      · rintro ⟨⟨hx0, hlo⟩, hhi⟩
        refine ⟨hx0, ?_, ?_⟩
        · have h1 : (-C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0) / refP ν ((y p.1).β p.2) ≤ x - 1 := by linarith
          have h2 := (div_le_iff₀ hP_pos).mp h1
          linarith
        · have h1 : x - 1 ≤ (C.M * Real.log (refP ν ((y p.1).β p.2)) - innerC0) / refP ν ((y p.1).β p.2) := by linarith
          have h2 := (le_div_iff₀ hP_pos).mp h1
          linarith
    rw [hset_eq]
  have hxEWu_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      xNorm (refA ν ((y p.1).β p.2)) (EWu p)) Dset :=
    continuousOn_xNorm_of_dominated ha_cont ha_pos hEWu_c (fun p₀ hp₀ =>
      let ⟨U, hU, Cenv, m, hC0, hC⟩ := hEnv p₀ hp₀
      ⟨U, hU, Cenv, m, hC0, fun p hp x hx => (hC p hp x hx).1⟩)
  have hy0_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        y0FnNorm (ys.a ν) (ys.P ν) C.M (profEvalE ν ((y p.1).β p.2))
          (ys.filtWu PF ρ χ (F p.1) (T p.1) hβ) (ys.filtWv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset := by
    have ha_pow : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        (refA ν ((y p.1).β p.2)) ^ (-(1 / 4 : ℝ))) Dset :=
      ha_cont.rpow_const fun p hp => Or.inl (ha_pos p hp).ne'
    refine (hstrip_c.add (ha_pow.mul hxEWu_c)).congr fun p hp => ?_
    have hβ := hβ_min p hp
    have hWu_eq : Wu p = ((y p.1).state p.2).filtWu PF ρ χ (F p.1) (T p.1) hβ := by
      funext x; simp only [Wu, hβ, ↓reduceDIte]
    have hWv_eq : Wv p = ((y p.1).state p.2).filtWv PF ρ χ (F p.1) (T p.1) hβ := by
      funext x; simp only [Wv, hβ, ↓reduceDIte]
    have hEWu_eq : EWu p = fun x => √(profEvalE ν ((y p.1).β p.2) x) *
        ((y p.1).state p.2).filtWu PF ρ χ (F p.1) (T p.1) hβ x := by
      funext x; simp only [EWu, hWu_eq]
    simp only [hβ, ↓reduceDIte, y0FnNorm, ChartState.a, ChartState.P,
      Pi.add_apply, Pi.mul_apply]
    rw [hWu_eq, hWv_eq, hEWu_eq]
    rfl
  -- 3. `x2Norm ... Ru Rv` continuous on `Dset` via `continuousOn_x2Norm_of_dominated`
  have hx2_c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        let ys := (y p.1).state p.2
        x2Norm (ys.a ν)
          (ys.remRu PF ρ χ (F p.1) (T p.1) hβ) (ys.remRv PF ρ χ (F p.1) (T p.1) hβ)
      else 0) Dset := by
    have hx2 := continuousOn_x2Norm_of_dominated ha_cont ha_pos hRu_c hRv_c (fun p₀ hp₀ =>
      let ⟨U, hU, Cenv, m, hC0, hC⟩ := hEnv p₀ hp₀
      ⟨U, hU, Cenv, m, hC0, fun p hp x hx => (hC p hp x hx).2⟩)
    refine hx2.congr fun p hp => ?_
    have hβ := hβ_min p hp
    dsimp only [ChartState.a, ChartTraj.state]
    simp only [hβ, ↓reduceDIte]
  -- 4. `frameA j = pinCoeff j * psiFn j R` continuous on `Dset` and `C¹` in `s`
  have hframe_c : ∀ j ∈ frameModes, ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
      if hβ : βmin ≤ (y p.1).β p.2 then
        ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ j
      else 0) Dset := by
    intro j hj
    have hc_pin : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        if hβ : βmin ≤ (y p.1).β p.2 then (PF.five ((y p.1).β p.2) hβ).pinCoeff j else 0) Dset :=
      (hcPin_oi j hj).1.comp hcβ hβ_gt
    refine (hc_pin.mul (hPsi_c j hj)).congr fun p hp => ?_
    have hβ := hβ_min p hp
    simp only [Pi.mul_apply, hβ, ↓reduceDIte, ChartState.frameA, ChartTraj.state]
  have hC1_all : ∀ θ ∈ cube 4,
      let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
      (∀ i ∈ centralModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβ i else 0) J) ∧
      (∀ j ∈ frameModes, ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβ j else 0) J) ∧
      ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβ else 0) J := by
    intro θ hθ
    let J := {s : ℝ | 0 ≤ s ∧ (s : EReal) < smax θ}
    obtain ⟨hβ_C1, hC1_c, hC1_psi, hC1_zf⟩ := hC1_s θ hθ
    refine ⟨hC1_c, fun j hj => ?_, hC1_zf⟩
    have hpin_C1 : ContDiffOn ℝ 1 (fun s =>
        if hβ : βmin ≤ (y θ).β s then (PF.five ((y θ).β s) hβ).pinCoeff j else 0) J :=
      (hcPin_oi j hj).2.comp hβ_C1 fun s hs => lt_trans hβch ((htraj θ hθ).1.1 s hs).1
    refine (hpin_C1.mul (hC1_psi j hj)).congr fun s hs => ?_
    have hβ : βmin ≤ (y θ).β s := (htraj θ hθ).1.2.1 s hs
    simp only [hβ, ↓reduceDIte, ChartState.frameA, ChartTraj.state]
  exact ⟨hcVel_c, hdG_c, hy0_c, hx2_c, hQ_c, hframe_c, hZf_c, hC1_all⟩

end ThermoBlowup.Dyn.VIIC

