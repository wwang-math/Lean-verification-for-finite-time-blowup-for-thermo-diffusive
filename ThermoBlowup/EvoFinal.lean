import ThermoBlowup.TermMain
import ThermoBlowup.DynPF6

/-!
# Corollaries `evo:origin` and `evo:terminal` for every profile family

`evo_origin_final` is Corollary `evo:origin` for every profile family: the static origin asymptotics
needed by `evo_origin_of` hold for the constructed reference profile. The companion for
`evo:terminal` is `ThermoBlowup.Terminal.evo_terminal_final` (`TermMain.lean`). Both are about every
solution with the properties of the selected solution of Theorem `rc9:main`.
-/

open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

/-- **Corollary `evo:origin`** (`evo_origin_statement'`) for every profile family:
`K(s) → K_∞ > 0` and `T(τ, 0) = (log 1/(τ_∞ - τ))^{1/ρ} - K_∞ + o(1)` as `τ ↑ τ_∞`. -/
theorem evo_origin_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : evo_origin_statement' PF ρ C χ :=
  VIIC.evo_origin_of PF ρ C χ (ThermoBlowup.Dyn.PF.canonPF_originInputs ν βmin)

end ThermoBlowup.Terminal
