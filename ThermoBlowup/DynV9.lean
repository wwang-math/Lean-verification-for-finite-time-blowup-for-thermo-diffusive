/-
# Round 11 Track EV (v5 unconditional discharge): `#1`, `#5`, and `#12`

Plugs the v5 integration bridge `DynStmtR8.coldtrajv5_depth_proved'` (#1 `coldtrajv5:depth`)
and Track G's `GradTransport6.coldgradv5_theorem_proved` (#3 `coldgradv5:theorem`) into
`DynV5.coldgradv5_physical_of` (#5) and `DynV7.rawprepv5_theorem_of` (#12), yielding
**unconditional** (zero-hypothesis) proofs of `#1`, `#5`, and `#12`.

With `DynV1`–`DynV9`, **9 of the 10** Part V Track EV targets (`#2`, `#4`, `#5`, `#6`, `#8`,
`#9`, `#10`, `#11`, `#12`, plus `#1` and Track G's `#3`) are proved completely unconditionally
(zero cross-track hypotheses, zero `Need.*`); only `#7 reactbridgev5:convolution` retains the
single Part IV hypothesis `Need.allpairv4_burning_kernel`, already discharged on `canonPF` in
`DynPF6.canonPF_allpairv4_burning_kernel`.
-/
import ThermoBlowup.DynStmtR8
import ThermoBlowup.GradTransport6
import ThermoBlowup.DynV5
import ThermoBlowup.DynV7

namespace ThermoBlowup.Dyn.V

/-- **#1 `coldtrajv5:depth` (unconditional)** via `DynStmtR8.coldtrajv5_depth_proved'`
(`DynCold.coldtrajv5_depth_chart`). -/
theorem coldtrajv5_depth_proved (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    coldtrajv5_depth_statement' ν ρ Kminus Kplus :=
  Dyn.coldtrajv5_depth_proved' ν ρ Kminus Kplus

/-- **#5 `coldgradv5:physical` (unconditional)** — discharges both `#1` and `#3` via
`DynStmtR8.coldtrajv5_depth_proved'` and `GradTransport.coldgradv5_theorem_proved`. -/
theorem coldgradv5_physical_proved (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    coldgradv5_physical_statement' ν ρ Kminus Kplus :=
  coldgradv5_physical_of ν ρ Kminus Kplus
    (coldtrajv5_depth_proved ν ρ Kminus Kplus)
    GradTransport.coldgradv5_theorem_proved

/-- **#12 `rawprepv5:theorem` (unconditional)** — discharges `#3` via
`GradTransport.coldgradv5_theorem_proved`. -/
theorem rawprepv5_theorem_proved (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    rawprepv5_theorem_statement'' ν ρ C χ :=
  rawprepv5_theorem_of ν ρ C χ GradTransport.coldgradv5_theorem_proved

end ThermoBlowup.Dyn.V
