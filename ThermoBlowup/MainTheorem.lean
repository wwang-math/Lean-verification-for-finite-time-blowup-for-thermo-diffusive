/-
# Theorem A from the paper's intermediate results

The proof of Theorem A in the paper is the proof of Theorem `rc9:main` (selection of a solution
and finite-time blowup) together with Corollaries `evo:origin` and `evo:terminal`. Its analytic
input occupies Parts I–IV of the paper (reference profiles, spectral theory at a fixed profile,
adjoint and kernel estimates, regional comparison estimates, forward-time control of the
perturbation, admissibility of the data, local theory in the chart). Formalizing that input is far
beyond the present Mathlib library (it needs, e.g., the theory of the heat semigroup on the line,
analytic perturbation of eigenvalues, Riesz projections and weighted Sobolev spaces).

We therefore isolate the *output* of Parts I–IV, exactly in the form in which it is used in the
proof of `rc9:main`, as the structure `BlowupFramework ν ρ`, and we prove

* `theoremA_of_framework` : Brouwer's no-retraction theorem for `[-1,1]^4` and the paper's
  intermediate results (for every admissible `(ν, ρ)`) imply Theorem A.

The proof is the paper's: Steps 1–4 (selection, `ShootingData.exists_trapped`), Step 5 (the chart
lemma: `β → ∞`, finite clock, `ChartTrajectory.tendsto_tau`), the identification of the
existence time (gluing and `isMaximal_of_tendsto_atTop`), the fuel bound (maximum principle,
`IsClassicalSolution.fuel_bound`), pointwise divergence at the origin (from Corollary
`evo:origin`), and boundedness away from the origin (Corollary `evo:terminal`).
-/
import ThermoBlowup.Statement
import ThermoBlowup.MaxPrinciple
import ThermoBlowup.Maximality
import ThermoBlowup.Chart
import ThermoBlowup.Shooting

open Set Filter Topology Real

namespace ThermoBlowup

/-- **The output of Parts I–IV of the paper** for a fixed admissible pair `(ν, ρ)`, in the form
in which it enters the proof of Theorem `rc9:main`. Each field records a numbered result of the
paper. -/
structure BlowupFramework (ν : ℝ) (ρ : ℕ) where
  /-- The four-parameter family of data `D(α(θ))`, `θ ∈ 𝒬 = [-1,1]^4`
  (equation `rc9:datum`, Theorem `rc9:admissible`). -/
  F₀ : (Fin 4 → ℝ) → ℝ → ℝ
  T₀ : (Fin 4 → ℝ) → ℝ → ℝ
  datum_F : ∀ θ ∈ cube 4, IsAdmissibleDatum (F₀ θ)
  datum_T : ∀ θ ∈ cube 4, IsAdmissibleDatum (T₀ θ)
  /-- The physical solutions with these data (Lemma `rc9:physical`). -/
  F : (Fin 4 → ℝ) → ℝ → ℝ → ℝ
  T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ
  /-- The chart trajectories, the tube, and Steps 1–2 of the proof of `rc9:main`
  (Propositions `rc9:chart`, `rc9:cont`, `rc9:initialstate`, Lemma `rc9:tubeimplies`,
  Theorem `uc8:ambient`, Propositions `uc8:weak`, `uc8:outgoing`, `uc8:amp`). -/
  shoot : ShootingData 4
  /-- The chart parameters `β, K, A = e^{2h}, a, μ` and the physical clock `τ`. -/
  β : (Fin 4 → ℝ) → ℝ → ℝ
  K : (Fin 4 → ℝ) → ℝ → ℝ
  A : (Fin 4 → ℝ) → ℝ → ℝ
  a : (Fin 4 → ℝ) → ℝ → ℝ
  μ : (Fin 4 → ℝ) → ℝ → ℝ
  τ : (Fin 4 → ℝ) → ℝ → ℝ
  K₀ : ℝ
  a₀ : ℝ
  /-- Along a chart trajectory the physical solution exists (classically) up to the time `τ(s)`
  (the chart domain `𝒰_θ` requires `τ < τ_max(θ)`; Lemma `rc9:physical`). -/
  solution : ∀ θ ∈ cube 4, ∀ s > shoot.s₀, (θ, s) ∈ shoot.D →
    IsClassicalSolution ν (expPow ρ) (F₀ θ) (T₀ θ) (τ θ s) (F θ) (T θ)
  /-- The clock starts at `τ(s₀) = 0`. -/
  tau_init : ∀ θ ∈ cube 4, τ θ shoot.s₀ = 0
  /-- On a trajectory which stays in the tube, the parameters solve the chart system with the
  a priori bounds of Lemma `rc9:tubeimplies` (a) (Proposition `rc9:chart` (c),
  Lemma `fimiv7:chart`). -/
  chart : ∀ θ ∈ cube 4, (∀ s ≥ shoot.s₀, shoot.tube θ s) →
    ChartTrajectory ρ shoot.s₀ (β θ) (K θ) (A θ) (a θ) (μ θ) (τ θ) K₀ a₀
  /-- **Corollary `evo:origin`**: `T(τ,0) = (log 1/(τinf-τ))^{1/ρ} - Kinf + o(1)`. -/
  origin : ∀ θ ∈ cube 4, (∀ s ≥ shoot.s₀, shoot.tube θ s) →
    ∀ τinf : ℝ, Tendsto (τ θ) atTop (𝓝 τinf) →
      ∃ Kinf > 0, Tendsto (fun t => T θ t 0 - (log (1 / (τinf - t))) ^ (1 / (ρ : ℝ)))
        (𝓝[<] τinf) (𝓝 (-Kinf))
  /-- **Corollary `evo:terminal`**: the temperature stays bounded away from the origin. -/
  terminal : ∀ θ ∈ cube 4, (∀ s ≥ shoot.s₀, shoot.tube θ s) →
    ∀ τinf : ℝ, Tendsto (τ θ) atTop (𝓝 τinf) →
      ∀ r > 0, ∃ M, ∀ t ∈ Ico 0 τinf, ∀ X, r ≤ |X| → |T θ t X| ≤ M

/-- **The paper's intermediate results**, as a single hypothesis: there is `ε* > 0` such that the
conclusions of Parts I–IV are available for every `ν ∈ (2/3, 1)` with `ν⁻¹ < 1 + ε*` and every
integer `ρ ≥ 2` with `p = ρ/(ρ-1) < ν⁻¹` (the hypotheses of Theorem `rc9:main`). -/
def PaperResults : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧ ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar →
    2 ≤ ρ → pExp ρ < ν⁻¹ → Nonempty (BlowupFramework ν ρ)

/-- `(log (1/(τinf - t)))^{1/ρ} → +∞` as `t ↑ τinf`. -/
lemma tendsto_log_inv_rpow_atTop {τinf c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => (log (1 / (τinf - t))) ^ c) (𝓝[<] τinf) atTop := by
  have h1 : Tendsto (fun t => τinf - t) (𝓝[<] τinf) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t => τinf - t) (𝓝 τinf) (𝓝 (τinf - τinf)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (mem_Iio.mp ht)
  have h2 : Tendsto (fun t => 1 / (τinf - t)) (𝓝[<] τinf) atTop := by
    have := tendsto_inv_nhdsGT_zero.comp h1
    refine this.congr fun t => ?_
    simp [one_div]
  exact (tendsto_rpow_atTop hc).comp (tendsto_log_atTop.comp h2)

/-- **Theorem A**, derived from Brouwer's no-retraction theorem for the cube `[-1,1]^4` and the
paper's intermediate results `PaperResults`. The no-retraction theorem is proved in
`Brouwer.lean`, which gives `theoremA_of_paperResults : PaperResults → TheoremA`. -/
theorem theoremA_of_framework (hBrouwer : NoRetraction 4) (hpaper : PaperResults) :
    TheoremA := by
  obtain ⟨εstar, hε, hfw⟩ := hpaper
  refine ⟨εstar, hε, fun ν ρ h1 h2 hρ => ?_⟩
  obtain ⟨⟨hν1, hν2⟩, hε', hρ2, hpL, hν0⟩ := hypotheses_A_to_main h1 h2 hρ
  obtain ⟨fw⟩ := hfw ν ρ hν1 hν2 hε' hρ2 hpL
  -- Steps 1–4: selection of a trapped trajectory
  obtain ⟨θ, hθ, htrap⟩ := fw.shoot.exists_trapped hBrouwer
  -- Step 5: the chart lemma, `β → ∞` and a finite clock
  have hchart := fw.chart θ hθ htrap
  obtain ⟨τinf, hτlim, hτlt⟩ := hchart.tendsto_tau
  have hτinf : 0 < τinf := by
    have := hτlt fw.shoot.s₀ le_rfl
    rw [fw.tau_init θ hθ] at this
    exact this
  -- the physical solution is classical on `[0, τinf)`
  have hsol : IsClassicalSolution ν (expPow ρ) (fw.F₀ θ) (fw.T₀ θ) τinf (fw.F θ) (fw.T θ) := by
    refine IsClassicalSolution.of_forall_lt hτinf fun t ht => ?_
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds ht.2))
    set s := max s₁ (fw.shoot.s₀ + 1) with hs
    have hs0 : fw.shoot.s₀ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨fw.τ θ s, hs₁ s (le_max_left _ _),
      fw.solution θ hθ s hs0 (htrap s hs0.le).1⟩
  -- divergence at the origin (Corollary `evo:origin`)
  have hblow : Tendsto (fun t => fw.T θ t 0) (𝓝[<] τinf) atTop := by
    obtain ⟨Kinf, -, hKinf⟩ := fw.origin θ hθ htrap τinf hτlim
    have hρpos : (0 : ℝ) < 1 / (ρ : ℝ) := by
      have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
      positivity
    have := hKinf.add_atTop (tendsto_log_inv_rpow_atTop (τinf := τinf) hρpos)
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp
  -- assemble
  have hdatF := fw.datum_F θ hθ
  have hdatT := fw.datum_T θ hθ
  refine ⟨fw.F₀ θ, fw.T₀ θ, hdatF, hdatT, τinf, fw.F θ, fw.T θ,
    isMaximal_of_tendsto_atTop hsol hblow, ?_, hblow, fw.terminal θ hθ htrap τinf hτlim⟩
  exact hsol.fuel_bound hν0.le (fun y => (expPow_pos ρ y).le) hdatF.nonneg
    (hdatF.smooth.continuous) hdatF.compactSupport

end ThermoBlowup
