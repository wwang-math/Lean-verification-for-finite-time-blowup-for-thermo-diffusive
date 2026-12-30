import ThermoBlowup.FinalMain

/-!
# The main theorems of the paper

The entry point to the formalization. Nothing is proved here; the theorems of the paper's introduction are collected under
short names, and `#print axioms` shows on which axioms they depend (`propext`, `Classical.choice`, `Quot.sound`).

* `ThermoBlowup.theoremA : TheoremA` is Theorem A of the paper. The statement `TheoremA` is in `Statement.lean`; it uses only
  the definitions of `Defs.lean`.
* `ThermoBlowup.main_theorem` is Theorem `rc9:main` in the form of the paper, together with Corollaries `evo:origin`,
  `evo:terminal` and Proposition `ct20:intervals` for the selected solution, and with the description of the datum and of the
  solution in the chart (subsection "Fuel and temperature in the selected datum"), and with the time that remains until the
  blowup (remark `ct23:tangent` (i)).
* `ThermoBlowup.vanishing_rate` is Corollary `evo:vanishing`.
-/

namespace ThermoBlowup

/-- **Theorem A** (finite-time blowup with bounded fuel in a thermo-diffusive system). -/
theorem theoremA : TheoremA := Dyn.Final.theoremA_unconditional

/-- **Theorem `rc9:main`** with Corollaries `evo:origin`, `evo:terminal`, Proposition `ct20:intervals` and the description of
the datum. -/
theorem main_theorem : Dyn.Final.rc9_main_full_statement := Dyn.Final.rc9_main_full

/-- **Corollary `evo:vanishing`**: blowup with a reaction rate that vanishes at zero. -/
theorem vanishing_rate : Dyn.evo_vanishing_statement' := Dyn.Final.evo_vanishing_unconditional

end ThermoBlowup

#print axioms ThermoBlowup.theoremA
#print axioms ThermoBlowup.main_theorem
#print axioms ThermoBlowup.vanishing_rate
