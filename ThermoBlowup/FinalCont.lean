import ThermoBlowup.ContInputs

/-!
# Proposition `rc9:cont` for the final family

* `FinalData.restrict`: the final data restricted to larger parameters;
* **`rc9_cont_final`**: Proposition `rc9:cont` for every final family restricted to `[b, ∞)`, `b` beyond a threshold, for
  all cuts and cutoffs.
-/

open Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn.PF ThermoBlowup.Modes ThermoBlowup.Exact

variable {ν : ℝ} {wPin : ℝ → ℝ}

/-- **The final data restricted to `[b, ∞)`**: the same columns, rows, signs and eigenvalues. -/
noncomputable def FinalData.restrict (Φ : FinalData ν wPin) {b : ℝ} (hb : Φ.β₁ ≤ b) : FinalData ν wPin where
  hL1 := Φ.hL1
  hL2 := Φ.hL2
  hwPin := Φ.hwPin
  β₁ := b
  hβ₁ := Φ.hβ₁.trans hb
  hpin := fun β hβ => Φ.hpin β (hb.trans hβ)
  σ := Φ.σ
  hσ := Φ.hσ
  lam := Φ.lam
  named := ⟨Φ.named.named, fun β hβ i => Φ.named.eig_eq β (hb.trans hβ) i, fun β hβ => Φ.named.rad_eq β (hb.trans hβ)⟩
  smooth :=
    { βs := max Φ.smooth.βs b
      hβs := le_max_right _ _
      g := Φ.smooth.g
      g_ne := Φ.smooth.g_ne
      lam_C1 := fun i β₀ h => Φ.smooth.lam_C1 i β₀ ((le_max_left _ _).trans_lt h)
      Φ := fun i β₀ h₀ => Φ.smooth.Φ i β₀ (hb.trans h₀)
      Ψ := fun i β₀ h₀ => Φ.smooth.Ψ i β₀ (hb.trans h₀)
      Φ_C1 := fun i β₀ h₀ h => Φ.smooth.Φ_C1 i β₀ (hb.trans h₀) ((le_max_left _ _).trans_lt h)
      Ψ_C1 := fun i β₀ h₀ h => Φ.smooth.Ψ_C1 i β₀ (hb.trans h₀) ((le_max_left _ _).trans_lt h)
      Φ_rep := fun i β₀ h₀ h => (Φ.smooth.Φ_rep i β₀ (hb.trans h₀) ((le_max_left _ _).trans_lt h)).mono
        fun _ q hβ => q (hb.trans hβ)
      Ψ_rep := fun i β₀ h₀ h => (Φ.smooth.Ψ_rep i β₀ (hb.trans h₀) ((le_max_left _ _).trans_lt h)).mono
        fun _ q hβ => q (hb.trans hβ)
      Φ_eig := fun i β₀ h₀ h => Φ.smooth.Φ_eig i β₀ (hb.trans h₀) ((le_max_left _ _).trans_lt h)
      Ψ_eig := fun i β₀ h₀ h => Φ.smooth.Ψ_eig i β₀ (hb.trans h₀) ((le_max_left _ _).trans_lt h)
      g_bdd := fun i β₀ h => Φ.smooth.g_bdd i β₀ ((le_max_left _ _).trans_lt h) }
  g_one := Φ.g_one

lemma FinalData.restrict_β₁ (Φ : FinalData ν wPin) {b : ℝ} (hb : Φ.β₁ ≤ b) : (Φ.restrict hb).β₁ = b := rfl

lemma FinalData.restrict_PF (Φ : FinalData ν wPin) {b : ℝ} (hb : Φ.β₁ ≤ b) :
    (Φ.restrict hb).PF = Φ.PF.restrict hb := rfl

/-- **Proposition `rc9:cont` for the final family**, restricted to parameters beyond a threshold. -/
theorem rc9_cont_final (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) : ∃ βc : ℝ, ∀ b (hb : Φ.β₁ ≤ b), βc ≤ b →
    ∀ (C : CutsData) (χ : ℝ → ℝ), rc9_cont_statement' (Φ.restrict hb).PF ρ C χ := by
  obtain ⟨βc, h⟩ := ChartC1.rc9_cont_restrict Φ.isNamed Φ.modes Φ.modes_g hρ
  exact ⟨βc, fun b hb hbc C χ => h b hb hbc C χ⟩

end ThermoBlowup.Dyn.Final
