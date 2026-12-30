/-
# The chart trajectory of the maximal physical solution satisfies the standing context

`DynCold.ChartCtx` (the standing context of `DynColdDepth.lean`) is stated with a classical
solution on a real time interval `[0, τ_max)` and with derivatives at interior chart times.  The
chart trajectories of the dynamic statement layer (`ChartTraj.IsChartTrajOn`) live in the domain
of the maximal solution (`IsMaxSol`, existence time in `EReal`) and have derivatives within the
time set.  This file connects the two:

* `chartCtx_of_isChartTrajOn` — a chart trajectory on a compact interval `[s₀, s₁]` of an even
  maximal solution with `T ≥ 0` satisfies `ChartCtx` for some real `τ_max` below the existence
  time;
* `ChartCtx.mono` — the context restricts to subintervals.
-/
import ThermoBlowup.DynColdDepth

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- **The chart trajectory of the maximal physical solution satisfies the standing context**: if
`(F, T)` is a maximal solution (`IsMaxSol`), even in `X` with `T ≥ 0` up to its existence time,
and `y` is a chart trajectory on the compact interval `[s₀, s₁]` in the sense of
`IsChartTrajOn`, then `ChartCtx` holds on `[s₀, s₁]` with a real `τ_max` such that the solution
is classical on `[0, τ_max)`. -/
theorem chartCtx_of_isChartTrajOn {ν : ℝ} {ρ : ℕ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {χ : ℝ → ℝ} {βch K₀ : ℝ} {τs : EReal} {F₀ T₀ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ sref : ℝ} (hs : s₀ ≤ s₁)
    (hmax : IsMaxSol ν (expPow ρ) F₀ T₀ τs F T)
    (heven : ∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X, F t (-X) = F t X ∧ T t (-X) = T t X)
    (hT0 : ∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X, 0 ≤ T t X)
    (htraj : y.IsChartTrajOn PF ρ χ βch K₀ τs F T sref (Icc s₀ s₁)) :
    ∃ τmax : ℝ, ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ := by
  obtain ⟨hdom, -, cβ, cK, ch, -, cτ, dβ, dK, dh, -, dτ, -, -⟩ := htraj
  -- the largest physical time on the interval
  obtain ⟨sm, hsm, hmaxτ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) cτ
  have h0 : 0 ≤ y.τ sm := (hdom sm hsm).2.2.2.2.2.1
  have hlt : ((y.τ sm : ℝ) : EReal) < τs := (hdom sm hsm).2.2.2.2.2.2
  obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hx : y.τ sm < x := EReal.coe_lt_coe_iff.mp h1
  have hsol := hmax.sol x (by linarith) h2.le
  have hbelow : ∀ t ∈ Ico (0 : ℝ) x, ((t : ℝ) : EReal) < τs := fun t ht =>
    lt_trans (EReal.coe_lt_coe_iff.mpr ht.2) h2
  refine ⟨x, ?_⟩
  exact
    { sol := hsol
      even_F := fun t ht X => (heven t ht.1 (hbelow t ht) X).1
      even_T := fun t ht X => (heven t ht.1 (hbelow t ht) X).2
      nonneg_T := fun t ht X => hT0 t ht.1 (hbelow t ht) X
      τ_mem := fun s hsI => ⟨(hdom s hsI).2.2.2.2.2.1, lt_of_le_of_lt (hmaxτ hsI) hx⟩
      cont_β := cβ
      cont_K := cK
      cont_h := ch
      cont_τ := cτ
      dβ := fun s hsI => (dβ s (Ioo_subset_Icc_self hsI)).hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
      dK := fun s hsI => (dK s (Ioo_subset_Icc_self hsI)).hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
      dτ := fun s hsI => (dτ s (Ioo_subset_Icc_self hsI)).hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
      dh := fun s hsI => by
        obtain ⟨h', hh'⟩ := dh s (Ioo_subset_Icc_self hsI)
        exact (hh'.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)).differentiableAt }

/-- The standing context restricts to subintervals. -/
theorem ChartCtx.mono {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ t₀ t₁ : ℝ} (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (h0 : s₀ ≤ t₀) (h1 : t₁ ≤ s₁) : ChartCtx ν ρ F₀ T₀ τmax F T y t₀ t₁ where
  sol := h.sol
  even_F := h.even_F
  even_T := h.even_T
  nonneg_T := h.nonneg_T
  τ_mem := fun s hs => h.τ_mem s (Icc_subset_Icc h0 h1 hs)
  cont_β := h.cont_β.mono (Icc_subset_Icc h0 h1)
  cont_K := h.cont_K.mono (Icc_subset_Icc h0 h1)
  cont_h := h.cont_h.mono (Icc_subset_Icc h0 h1)
  cont_τ := h.cont_τ.mono (Icc_subset_Icc h0 h1)
  dβ := fun s hs => h.dβ s (Ioo_subset_Ioo h0 h1 hs)
  dK := fun s hs => h.dK s (Ioo_subset_Ioo h0 h1 hs)
  dτ := fun s hs => h.dτ s (Ioo_subset_Ioo h0 h1 hs)
  dh := fun s hs => h.dh s (Ioo_subset_Ioo h0 h1 hs)

end ThermoBlowup.DynCold
