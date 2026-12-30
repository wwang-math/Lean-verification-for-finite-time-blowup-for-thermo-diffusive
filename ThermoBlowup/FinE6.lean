import ThermoBlowup.FinalFamily
import ThermoBlowup.DynPF5
import ThermoBlowup.DynVIIC10
import ThermoBlowup.FinE5

/-!
# Round 12 Track E — File 6: Final Assembly of `Need.TerminalInputs` and Corollary `evo:terminal`

Discharges `Dyn.VIIC.Need.TerminalInputs Φ.PF ρ C χ` (N21) and proves Corollary `evo:terminal`
(`evo_terminal_statement' Φ.PF ρ C χ`, paper lines 30707–30776) unconditionally for the final
profile family `Φ.PF` (`Φ : FinalData ν wPin`), with zero extra hypotheses and zero cross-track
dependencies:

1. `finalData_centralPin_bound`: discharges the central-mode pinning bound
   `|(Φ.PF.five β hβ).pinCoeff i| ≤ Ncent(a) / P` (`i ∈ centralModes`) via
   `DynPF5.canonPF_centralpinv4_theorem` and sign-flip invariance of `|pinCoeff i|`.
2. `terminalInputs_final`: proves `Dyn.VIIC.Need.TerminalInputs Φ.PF ρ C χ` by applying
   `FinE5.terminalInputs_of_centralPin`.
3. `evo_terminal_final`: proves `evo_terminal_statement' Φ.PF ρ C χ` by applying
   `DynVIIC10.evo_terminal_of Φ.PF ρ C χ (terminalInputs_final Φ ρ C χ)`.
-/

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.VIIC

namespace ThermoBlowup.Dyn.Final.E

private lemma profileFamily_flip_pinCoeff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β))
    (β : ℝ) (hβ : βmin ≤ β) (i : ModeIdx) :
    ((PF.flip σ hσ).five β hβ).pinCoeff i = σ β i * (PF.five β hβ).pinCoeff i :=
  FiveModeData.flip_pinCoeff (PF.five β hβ) (hσ β) i

/-- Central-mode pinning-coefficient bound `|pinCoeff i| ≤ N(a) / P` for the signed final family
`Φ.PF` (`i ∈ centralModes`), obtained from `DynPF5.canonPF_centralpinv4_theorem` and sign-flip
invariance of `|pinCoeff i|`. -/
theorem finalData_centralPin_bound {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (Ncent : PosPoly) (β_cp : ℝ),
      ∀ β (hβ : Φ.β₁ ≤ β), β_cp ≤ β → ∀ i ∈ centralModes,
        |(Φ.PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β := by
  obtain ⟨Ncent, β_cp, _, hbd⟩ :=
    canonPF_centralpinv4_theorem Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin 1
  refine ⟨Ncent, β_cp, fun β hβ hβc i hi => ?_⟩
  have hbase : |(Φ.base.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β :=
    (hbd β hβ hβc i hi).1
  have hflip : (Φ.PF.five β hβ).pinCoeff i = Φ.σ β i * (Φ.base.five β hβ).pinCoeff i :=
    profileFamily_flip_pinCoeff Φ.base Φ.σ Φ.hσ β hβ i
  rw [hflip, abs_mul, (Φ.hσ β).abs i, one_mul]
  exact hbase

/-- **Round 12 Track E, Deliverable E1 (N21)**: literal discharge of `Dyn.VIIC.Need.TerminalInputs`
for the final profile family `Φ.PF`, with zero hypotheses beyond `Φ : FinalData ν wPin`. -/
theorem terminalInputs_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    Need.TerminalInputs Φ.PF ρ C χ := by
  obtain ⟨Ncent, β_cp, hpin⟩ := finalData_centralPin_bound Φ
  exact terminalInputs_of_centralPin Φ.PF ρ C χ Ncent β_cp hpin

/-- **Corollary `evo:terminal` (paper lines 30707–30776)** for the final profile family `Φ.PF`,
with zero hypotheses beyond `Φ : FinalData ν wPin`:
- uniform exterior boundedness on `[0, τ_∞) × {|X| ≥ r}` for every `r > 0`,
- existence of the finite pointwise terminal limit `T_*(X) = lim_{τ ↑ τ_∞} T(τ, X)` for `X ≠ 0`,
- additive asymptotic `T_*(X) - (log(1/|X|^2))^{1/ρ} → 0` as `X → 0`,
- sharp expansion `T_*(X)^ρ - (U + (2/p) log U + 2 log log U + log(2 ν (ρ K_∞ / p)^2)) → 0`
  as `X → 0`, where `U = log(1/|X|^2)`. -/
theorem evo_terminal_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    evo_terminal_statement' Φ.PF ρ C χ :=
  evo_terminal_of Φ.PF ρ C χ (terminalInputs_final Φ ρ C χ)

end ThermoBlowup.Dyn.Final.E
