/-
# Maximality from pointwise blowup, and gluing of classical solutions

* `isMaximal_of_tendsto_atTop`: a classical solution on `[0, τ*)` whose temperature tends to
  `+∞` at one point as `τ ↑ τ*` cannot be continued; this is how "the maximal classical solution
  has existence time `τ*`" follows from `T(τ, 0) → +∞` in Theorem A.
* `IsClassicalSolution.of_forall_lt`: being a classical solution on `[0, τinf)` is a local property
  in time, so it follows from being a classical solution on `[0, t)` for times `t` arbitrarily
  close to `τinf`. This is used to pass from the chart times `τ(s) ↑ τinf` to the whole interval.
-/
import ThermoBlowup.Defs

open Set Filter Topology

namespace ThermoBlowup

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}

/-- A classical solution on `[0, τs)` whose temperature at the origin tends to `+∞` as
`τ ↑ τs` is maximal. -/
theorem isMaximal_of_tendsto_atTop {τs : ℝ} (hsol : IsClassicalSolution ν g F₀ T₀ τs F T)
    (hblow : Tendsto (fun τ => T τ 0) (𝓝[<] τs) atTop) :
    IsMaximalClassicalSolution ν g F₀ T₀ τs F T := by
  refine ⟨hsol, ?_⟩
  intro τ' hτ' F' T' hsol' hagree
  have hτs := hsol.pos_time
  have hc : ContinuousAt (fun τ => T' τ 0) τs := by
    have h1 : ContinuousWithinAt (Function.uncurry T') (Ico 0 τ' ×ˢ univ) (τs, 0) :=
      hsol'.cont_T _ ⟨⟨hτs.le, hτ'⟩, mem_univ _⟩
    have h2 : Ico 0 τ' ×ˢ (univ : Set ℝ) ∈ 𝓝 (τs, (0 : ℝ)) :=
      prod_mem_nhds (Ico_mem_nhds hτs hτ') univ_mem
    have h3 : ContinuousAt (Function.uncurry T') (τs, 0) := h1.continuousAt h2
    have h4 : ContinuousAt (fun τ : ℝ => (τ, (0 : ℝ))) τs :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h5 : ContinuousAt (Function.uncurry T' ∘ fun τ : ℝ => (τ, (0 : ℝ))) τs :=
      h3.comp_of_eq h4 rfl
    exact h5
  have hlim : Tendsto (fun τ => T τ 0) (𝓝[<] τs) (𝓝 (T' τs 0)) := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hτs] with τ hτ
    exact (hagree τ ⟨hτ.1.le, hτ.2⟩ 0).2
  exact not_tendsto_atTop_of_tendsto_nhds hlim hblow

/-- Continuity within `Ico 0 b ×ˢ univ` at a point `(τ, X)` with `τ < b'` follows from continuity
within `Ico 0 b' ×ˢ univ`. -/
lemma continuousWithinAt_Ico_of_Ico {f : ℝ × ℝ → ℝ} {b b' : ℝ} {p : ℝ × ℝ} (hp : p.1 < b')
    (h : ContinuousWithinAt f (Ico 0 b' ×ˢ univ) p) :
    ContinuousWithinAt f (Ico 0 b ×ˢ univ) p := by
  refine h.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Iio b' ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hp, mem_univ _⟩, ?_⟩
  rintro ⟨t, x⟩ ⟨⟨ht1, _⟩, ⟨ht2, _⟩⟩
  exact ⟨⟨ht2.1, ht1⟩, mem_univ _⟩

/-- Continuity on the open strip `Ioo 0 b ×ˢ univ` at a point with `τ < b'` follows from
continuity on `Ioo 0 b' ×ˢ univ`. -/
lemma continuousWithinAt_Ioo_of_Ioo {f : ℝ × ℝ → ℝ} {b b' : ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioo 0 b' ×ˢ (univ : Set ℝ))
    (h : ContinuousWithinAt f (Ioo 0 b' ×ˢ univ) p) :
    ContinuousWithinAt f (Ioo 0 b ×ˢ univ) p := by
  have hn : Ioo 0 b' ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  exact (h.continuousAt hn).continuousWithinAt

/-- **Gluing.** If for every `t ∈ (0, τinf)` there is a classical solution on `[0, t')` for some
`t' > t` (all given by the same pair `(F, T)`), then `(F, T)` is a classical solution on
`[0, τinf)`. -/
theorem IsClassicalSolution.of_forall_lt {τinf : ℝ} (hpos : 0 < τinf)
    (h : ∀ t ∈ Ioo 0 τinf, ∃ t' > t, IsClassicalSolution ν g F₀ T₀ t' F T) :
    IsClassicalSolution ν g F₀ T₀ τinf F T := by
  -- a solution containing a given time `τ < τinf`
  have hget : ∀ τ, 0 ≤ τ → τ < τinf → ∃ t', τ < t' ∧ IsClassicalSolution ν g F₀ T₀ t' F T := by
    intro τ h0 h1
    obtain ⟨t', ht', hs⟩ := h (max τ (τinf / 2)) ⟨by positivity, max_lt h1 (by linarith)⟩
    exact ⟨t', lt_of_le_of_lt (le_max_left _ _) ht', hs⟩
  obtain ⟨t₀, -, hs₀⟩ := hget 0 le_rfl hpos
  refine
    { pos_time := hpos
      initial_F := hs₀.initial_F
      initial_T := hs₀.initial_T
      cont_F := ?_
      cont_T := ?_
      diffTime_F := ?_
      diffTime_T := ?_
      contDiffSpace_F := ?_
      contDiffSpace_T := ?_
      contDeriv_F := ?_
      contDeriv_T := ?_
      pde_F := ?_
      pde_T := ?_
      bounded := ?_ }
  · rintro ⟨τ, X⟩ ⟨hτ, -⟩
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1 hτ.2
    exact continuousWithinAt_Ico_of_Ico ht' (hs.cont_F _ ⟨⟨hτ.1, ht'⟩, mem_univ _⟩)
  · rintro ⟨τ, X⟩ ⟨hτ, -⟩
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1 hτ.2
    exact continuousWithinAt_Ico_of_Ico ht' (hs.cont_T _ ⟨⟨hτ.1, ht'⟩, mem_univ _⟩)
  · intro τ hτ X
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
    exact hs.diffTime_F τ ⟨hτ.1, ht'⟩ X
  · intro τ hτ X
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
    exact hs.diffTime_T τ ⟨hτ.1, ht'⟩ X
  · intro τ hτ
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
    exact hs.contDiffSpace_F τ ⟨hτ.1, ht'⟩
  · intro τ hτ
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
    exact hs.contDiffSpace_T τ ⟨hτ.1, ht'⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨τ, X⟩ ⟨hτ, -⟩
      obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
      have hp : (τ, X) ∈ Ioo 0 t' ×ˢ (univ : Set ℝ) := ⟨⟨hτ.1, ht'⟩, mem_univ _⟩
      exact continuousWithinAt_Ioo_of_Ioo hp (hs.contDeriv_F.1 _ hp)
    · rintro ⟨τ, X⟩ ⟨hτ, -⟩
      obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
      have hp : (τ, X) ∈ Ioo 0 t' ×ˢ (univ : Set ℝ) := ⟨⟨hτ.1, ht'⟩, mem_univ _⟩
      exact continuousWithinAt_Ioo_of_Ioo hp (hs.contDeriv_F.2.1 _ hp)
    · rintro ⟨τ, X⟩ ⟨hτ, -⟩
      obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
      have hp : (τ, X) ∈ Ioo 0 t' ×ˢ (univ : Set ℝ) := ⟨⟨hτ.1, ht'⟩, mem_univ _⟩
      exact continuousWithinAt_Ioo_of_Ioo hp (hs.contDeriv_F.2.2 _ hp)
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨τ, X⟩ ⟨hτ, -⟩
      obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
      have hp : (τ, X) ∈ Ioo 0 t' ×ˢ (univ : Set ℝ) := ⟨⟨hτ.1, ht'⟩, mem_univ _⟩
      exact continuousWithinAt_Ioo_of_Ioo hp (hs.contDeriv_T.1 _ hp)
    · rintro ⟨τ, X⟩ ⟨hτ, -⟩
      obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
      have hp : (τ, X) ∈ Ioo 0 t' ×ˢ (univ : Set ℝ) := ⟨⟨hτ.1, ht'⟩, mem_univ _⟩
      exact continuousWithinAt_Ioo_of_Ioo hp (hs.contDeriv_T.2.1 _ hp)
    · rintro ⟨τ, X⟩ ⟨hτ, -⟩
      obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
      have hp : (τ, X) ∈ Ioo 0 t' ×ˢ (univ : Set ℝ) := ⟨⟨hτ.1, ht'⟩, mem_univ _⟩
      exact continuousWithinAt_Ioo_of_Ioo hp (hs.contDeriv_T.2.2 _ hp)
  · intro τ hτ X
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
    exact hs.pde_F τ ⟨hτ.1, ht'⟩ X
  · intro τ hτ X
    obtain ⟨t', ht', hs⟩ := hget τ hτ.1.le hτ.2
    exact hs.pde_T τ ⟨hτ.1, ht'⟩ X
  · intro τ' hτ'
    obtain ⟨t', ht', hs⟩ := hget τ' hτ'.1 hτ'.2
    exact hs.bounded τ' ⟨hτ'.1, ht'⟩

end ThermoBlowup
