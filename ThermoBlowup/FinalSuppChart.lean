import ThermoBlowup.FinG3

/-!
# Proposition `rc9:chart`, part (a), for the final family

`G` and the chart field are `C¹` on `𝒰_θ`, continuous with their first derivatives in `(y, θ)`, and `(rc9:dhG)`
(supplement to `FinG3.lean`).
-/

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final.G

/-- **Proposition `rc9:chart`, part (a), for the final family**: `G` and the chart field are `C¹` on `𝒰_θ` (one-sided at
`τ = 0`, realised by an extension to `|τ| < τ_max`), they and their first derivatives in `y` are continuous in `(y, θ)`,
and `∂_hG` is given by `(rc9:dhG)`; along the trajectories the phase equation has the right side `𝔥⁰`. -/
theorem rc9_chart_part_a_family {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C) (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    ∃ βM : ℝ, max Φ.β₁ 1 ≤ βM ∧
      ∀ {βch K₀ : ℝ} {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ}
        {τmax : (Fin 4 → ℝ) → EReal} {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
        βM < βch → 0 < K₀ →
        (∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
        IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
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
          (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : Φ.β₁ ≤ q.2.1.1,
            let ys := stOf q.2
            Gext q.1 q.2 = ys.gaugeG Φ.PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
            dPhase (Gext q.1) q.2 = ys.dPhaseG Φ.PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
            Φext q.1 q.2 = (ys.phiBeta ν ρ, ys.phiK ν, ys.phik Φ.PF ρ χ (F q.1.1) (T q.1.1) hβ,
              ys.phiTau ρ)) ∧
          (∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
            y.IsChartTrajOn' Φ.PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
              {s | 0 ≤ s ∧ (s : EReal) < smax} →
            ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : Φ.β₁ ≤ y.β s,
              let ys := y.state s
              let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
              let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ,
                ys.phiTau ρ);
              -(fderiv ℝ (Gext θ) p (Φval, (0 : ℝ))) =
                chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ) :=
  rc9_chart_part_a_final_of Φ.PF ρ C χ hν1 hν2 hρ hpL hχ hK2 (chartInputs_final_proved Φ ρ C χ hAdm)

/-- The formula `(rc9:dhG)`: `∂_hG = A + σ(DV) − 2bσ(F_a) − σ((1 − χ(λ·))F_a)`. -/
theorem rc9_dhG {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ)
    (F T : ℝ → ℝ → ℝ) (ys : ChartState) (hβ : βmin ≤ ys.β) :
    ys.dPhaseG PF ρ χ F T hβ =
      ys.A + (PF.five ys.β hβ).sigmaFn (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) -
        2 * ys.b * (PF.five ys.β hβ).sigmaFn (refFaU ν ys.β) (refFaV ν ys.β) -
        (PF.five ys.β hβ).sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν ys.β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν ys.β x) := rfl

end ThermoBlowup.Dyn.Final
