/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 3): Headline Assembly of Proposition `rc9:chart` (`rc9_chart_final`)

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this module assembles:
1. **`chartInputs_final_proved`**: proves `ChartInputs_final Φ.PF ρ C χ` from:
   - Part (1): `FinG1.chart_part1_profile_asymp` (profile asymptotics),
   - Part (2a): `FinM2.chart_fields_C1_final` (reflected `C¹` regularity of `σ(U)`, `ℓ(R)` on `Ω₀`),
   - Part (2b): `FinM2.chart_sigma_dPhase_final` (exact `∂_h (σ(U))` identity),
   - Part (2c): `FinG2.chart_part2c_pde_final` (PDE chain-rule identity on `[0, smax)` including `s = 0`),
   - Part (3): `FinG1.chart_part3_transversality_final` (initial transversality `∂_h G ≥ 1/2`),
   taking ONLY `hAdm : rc9_admissible_statement' Φ.PF ρ C χ` as hypothesis!
2. **`rc9_chart_above_final`**: Proposition `rc9:chart` with an arbitrary lower floor `β_floor : ℝ`
   enforcing `β_floor < βch` (allowing Track Z to pass `β_floor := betaCont Φ` cleanly), taking ONLY
   `hAdm : rc9_admissible_statement' Φ.PF ρ C χ` (zero `rc9_reg_statement'` needed!).
3. **`rc9_chart_final`**: **literal** `rc9_chart_statement' Φ.PF ρ C χ` (paper line 30260), taking
   ONLY `hAdm : rc9_admissible_statement' Φ.PF ρ C χ`.
-/
import ThermoBlowup.FinG1
import ThermoBlowup.FinG2
import ThermoBlowup.FinG3a

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.M

/-- **Thresholded `ChartInputs_final` for `Φ.PF`**, taking ONLY
`hAdm : rc9_admissible_statement' Φ.PF ρ C χ`. -/
theorem chartInputs_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    ChartInputs_final Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2
  refine ⟨chart_part1_profile_asymp Φ C, ?_, fun M₀ Pf Pamp hPf1 hPamp1 =>
    chart_part3_transversality_final Φ C hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1⟩
  obtain ⟨β₁, hβ₁, hC1⟩ := chart_fields_C1_final Φ
  obtain ⟨β₂, hβ₂, hdh⟩ := chart_sigma_dPhase_final Φ
  obtain ⟨β₃, hβ₃, hpde⟩ := chart_part2c_pde_final Φ hν1 hν2 hρ
  refine ⟨max (max β₁ β₂) β₃, hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro βch K₀ F₀ T₀ τmax F T hβch hK₀ hflow h2W
  have hβch1 : β₁ < βch := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hβch
  have hβch2 : β₂ < βch := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hβch
  have hβch3 : β₃ < βch := lt_of_le_of_lt (le_max_right _ _) hβch
  have r1 := hC1 hρ hχ hβch1 hK₀ hflow
  have r2 := hdh hρ hχ hβch2 hK₀ hflow
  have r3 := hpde hχ hβch3 hK₀ hflow h2W
  exact ⟨r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2.1, r1.2.2.2.2.2.1, r2, r3⟩

/-- **Proposition `rc9:chart` above an arbitrary lower floor `β_floor`** (paper line 30260):
proves the complete conclusion of `rc9_chart_statement' Φ.PF ρ C χ` with the extra guarantee
`β_floor < βch` (so Track Z can pass `β_floor := betaCont Φ` to feed `rc9_cont_at_betaCont`),
taking ONLY `hAdm : rc9_admissible_statement' Φ.PF ρ C χ`. -/
theorem rc9_chart_above_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (β_floor : ℝ) :
    2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 Φ.PF C →
    ∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
      ∃ βch : ℝ, max (max Φ.β₁ 1) β_floor < βch ∧
        (∀ β ≥ βch, ∀ K ∈ Icc (C.Kminus / 4) (2 * C.Kplus),
          2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
          pExp ρ * chartB ρ β K * refMu ν β ≤ refA ν β) ∧
        ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
          βch < β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          ∀ (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
            ContinuousOn αOf (cube 4) →
            (∀ θ ∈ cube 4, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) →
            ∀ (τmax : (Fin 4 → ℝ) → EReal) (F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ),
              IsParamPhysicalFlow ν ρ
                (fun θ => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ))
                (fun θ => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ))
                τmax F T →
              ∃ (smax : (Fin 4 → ℝ) → EReal) (y : (Fin 4 → ℝ) → ChartTraj),
                let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
                  {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
                (∀ θ ∈ cube 4,
                  (0 : EReal) < smax θ ∧
                  (y θ).β 0 = β₀ ∧ (y θ).K 0 = K₀ ∧
                  (y θ).h 0 = familyH0 Φ.PF β₀ hβ₀ (αOf θ) ∧ (y θ).τ 0 = 0 ∧
                  (∀ hβ0' : Φ.β₁ ≤ (y θ).β 0,
                    (y θ).k 0 = pinFnAt wPin ν β₀
                      (((y θ).state 0).remRu Φ.PF ρ χ (F θ) (T θ) hβ0')
                      (((y θ).state 0).remRv Φ.PF ρ χ (F θ) (T θ) hβ0')) ∧
                  (∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → β₀ ≤ (y θ).β s) ∧
                  (y θ).IsChartTrajOn' Φ.PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0
                    {s | 0 ≤ s ∧ (s : EReal) < smax θ} ∧
                  (∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ → ∀ hβ : Φ.β₁ ≤ (y θ).β s,
                    derivWithin (y θ).h (Ici 0) s * ((y θ).state s).dPhaseG Φ.PF ρ χ (F θ) (T θ) hβ =
                      chartPhaseRhsH0 Φ.PF ρ χ (F θ) (T θ) (y θ) (Ici 0) s hβ) ∧
                  (∀ (s₁ : ℝ) (y' : ChartTraj), 0 < s₁ →
                    y'.β 0 = β₀ → y'.K 0 = K₀ →
                    y'.h 0 = familyH0 Φ.PF β₀ hβ₀ (αOf θ) → y'.τ 0 = 0 →
                    y'.k 0 = (y θ).k 0 →
                    y'.IsChartTrajOn' Φ.PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 (Ico 0 s₁) →
                    (s₁ : EReal) ≤ smax θ ∧
                    ∀ s ∈ Ico 0 s₁,
                      y'.β s = (y θ).β s ∧ y'.K s = (y θ).K s ∧ y'.h s = (y θ).h s ∧
                      y'.k s = (y θ).k s ∧ y'.τ s = (y θ).τ s) ∧
                  (∀ s₁ : ℝ, 0 < s₁ → (∀ t ∈ Ico 0 s₁, (t : EReal) < smax θ) →
                    (∃ βbar : ℝ, ∀ t ∈ Ico 0 s₁, (y θ).β t ≤ βbar) →
                    (∀ t ∈ Ico 0 s₁, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1) →
                    (∀ t ∈ Ico 0 s₁, ∀ ht : Φ.β₁ ≤ (y θ).β t,
                      1 / 4 ≤ ((y θ).state t).dPhaseG Φ.PF ρ χ (F θ) (T θ) ht) →
                    (∃ M : ℝ, ∀ t ∈ Ico 0 s₁, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M) →
                    (s₁ : EReal) < smax θ)) ∧
                (∀ p ∈ Dset, p.1 ∈ cube 4 →
                  ∃ U ∈ 𝓝 p, ∀ q ∈ U, q.1 ∈ cube 4 → 0 ≤ q.2 → q ∈ Dset) ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).β p.2) Dset ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).K p.2) Dset ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).h p.2) Dset ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).k p.2) Dset ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => (y p.1).τ p.2) Dset ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).h (Ici 0) p.2) Dset ∧
                ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => derivWithin (y p.1).k (Ici 0) p.2) Dset :=
  rc9_chart_above_of Φ.PF ρ C χ hAdm (chartInputs_final_proved Φ ρ C χ hAdm) β_floor

/-- **Headline Proposition `rc9:chart` (`rc9_chart_statement' Φ.PF ρ C χ`, paper line 30260)**:
verbatim statement from `DynStmtR6.lean`, taking ONLY `hAdm : rc9_admissible_statement' Φ.PF ρ C χ`
(zero `rc9_reg_statement'` and zero `Need.*` hypotheses). -/
theorem rc9_chart_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    rc9_chart_statement' Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βch, hβch, hprop, hall⟩ :=
    rc9_chart_above_final Φ ρ C χ hAdm 0 hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  exact ⟨βch, lt_of_le_of_lt (le_max_left _ _) hβch, hprop, hall⟩

end ThermoBlowup.Dyn.Final.G
