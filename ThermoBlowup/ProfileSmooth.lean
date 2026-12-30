/-
# Theorem `assemblev3:theorem`: the assembled profile is smooth in `ξ`

"Repeated differentiation proves smoothness in `ξ`" (Step 1). A solution of the physical system
`f'' = (aξf' - (μ - e^w)f)/ν`, `w'' = aξw' - e^wf/ν + 2a` on a set with unique derivatives is
`C^n` for every `n` by induction (`physODE_contDiffOn`): if `(f, f', w, w')` is `C^n`, the right
sides are `C^n`, so `(f, f', w, w')` is `C^{n+1}`. Applied to the assembled profile on `[0, ∞)`
(`AsmFacts.contDiffOn_profile`, `profile_smooth`).
-/
import ThermoBlowup.AssemblyFacts

open Real Set Filter Topology

namespace ThermoBlowup

/-- The derivative within a set with unique derivatives of a function with a two-sided
derivative. -/
lemma derivWithin_of_hasDerivAt {g g' : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hg : ∀ ξ ∈ s, HasDerivAt g (g' ξ) ξ) : EqOn (derivWithin g s) g' s := fun ξ hξ =>
  (hg ξ hξ).hasDerivWithinAt.derivWithin (hs ξ hξ)

/-- **The smoothness bootstrap**: a solution of the physical system on a set `s` with unique
derivatives is `C^n` on `s` for every `n`. -/
theorem physODE_contDiffOn {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hode : ∀ ξ ∈ s, PhysODE a μ ν f f' w w' ξ) (n : ℕ) :
    ContDiffOn ℝ n f s ∧ ContDiffOn ℝ n f' s ∧ ContDiffOn ℝ n w s ∧ ContDiffOn ℝ n w' s := by
  have h1 : ∀ ξ ∈ s, HasDerivAt f (f' ξ) ξ := fun ξ hξ => (hode ξ hξ).1
  have h2 : ∀ ξ ∈ s, HasDerivAt f' ((a * ξ * f' ξ - (μ - exp (w ξ)) * f ξ) / ν) ξ :=
    fun ξ hξ => (hode ξ hξ).2.1
  have h3 : ∀ ξ ∈ s, HasDerivAt w (w' ξ) ξ := fun ξ hξ => (hode ξ hξ).2.2.1
  have h4 : ∀ ξ ∈ s, HasDerivAt w' (a * ξ * w' ξ - 1 / ν * exp (w ξ) * f ξ + 2 * a) ξ :=
    fun ξ hξ => (hode ξ hξ).2.2.2
  have dOn : ∀ {g g' : ℝ → ℝ}, (∀ ξ ∈ s, HasDerivAt g (g' ξ) ξ) → DifferentiableOn ℝ g s :=
    fun hg ξ hξ => (hg ξ hξ).differentiableAt.differentiableWithinAt
  induction n with
  | zero =>
    simp only [CharP.cast_eq_zero, contDiffOn_zero]
    exact ⟨fun ξ hξ => (h1 ξ hξ).continuousAt.continuousWithinAt,
      fun ξ hξ => (h2 ξ hξ).continuousAt.continuousWithinAt,
      fun ξ hξ => (h3 ξ hξ).continuousAt.continuousWithinAt,
      fun ξ hξ => (h4 ξ hξ).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    obtain ⟨c1, c2, c3, c4⟩ := ih
    have cid : ContDiffOn ℝ n (fun ξ : ℝ => ξ) s := contDiffOn_id
    have r2 : ContDiffOn ℝ n (fun ξ => (a * ξ * f' ξ - (μ - exp (w ξ)) * f ξ) / ν) s :=
      ((((contDiffOn_const.mul cid).mul c2).sub
        ((contDiffOn_const.sub c3.exp).mul c1))).div_const ν
    have r4 : ContDiffOn ℝ n (fun ξ => a * ξ * w' ξ - 1 / ν * exp (w ξ) * f ξ + 2 * a) s :=
      (((contDiffOn_const.mul cid).mul c4).sub ((contDiffOn_const.mul c3.exp).mul c1)).add
        contDiffOn_const
    have key : ∀ {g g' : ℝ → ℝ}, (∀ ξ ∈ s, HasDerivAt g (g' ξ) ξ) → ContDiffOn ℝ n g' s →
        ContDiffOn ℝ ((n : ℕ) + 1 : ℕ) g s := by
      intro g g' hg hg'
      rw [show (((n : ℕ) + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_derivWithin hs]
      refine ⟨dOn hg, fun h => absurd h (by simp), ?_⟩
      exact hg'.congr (derivWithin_of_hasDerivAt hs hg)
    exact ⟨key h1 c2, key h2 r2, key h3 c4, key h4 r4⟩

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

/-- **The assembled profile is smooth on `[0, ∞)`**: `f`, `f'`, `w`, `w'` are `C^∞` there. -/
theorem AsmFacts.contDiffOn_profile (F : AsmFacts K K' β ν y) :
    ContDiffOn ℝ (⊤ : ℕ∞) (asmF K K' β ν y) (Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (asmF' K K' β ν y) (Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (asmW K K' β ν y) (Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (asmW' K K' β ν y) (Ici 0) := by
  have h := physODE_contDiffOn (uniqueDiffOn_Ici 0) (fun ξ (hξ : ξ ∈ Ici (0 : ℝ)) => F.ode ξ hξ)
  exact ⟨contDiffOn_infty.mpr fun n => (h n).1, contDiffOn_infty.mpr fun n => (h n).2.1,
    contDiffOn_infty.mpr fun n => (h n).2.2.1, contDiffOn_infty.mpr fun n => (h n).2.2.2⟩

/-- **Theorem `assemblev3:theorem`, smoothness in `ξ`**: for every sufficiently large `β`,
uniformly in `ν ∈ [1/2, 1]`, at the matching zero the assembled fuel and temperature and their
first derivatives are `C^∞` on `[0, ∞)`. -/
theorem profile_smooth (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ContDiffOn ℝ (⊤ : ℕ∞) (asmF K K' β ν y) (Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (asmF' K K' β ν y) (Ici 0) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (asmW K K' β ν y) (Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (asmW' K K' β ν y) (Ici 0) := by
  obtain ⟨β₀, h⟩ := asm_facts hF
  exact ⟨β₀, fun β hβ ν hν y hy hG => (h β hβ ν hν y hy hG).contDiffOn_profile⟩

end ThermoBlowup
