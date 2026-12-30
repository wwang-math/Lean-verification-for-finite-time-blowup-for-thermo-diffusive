import ThermoBlowup.FinalExists
import ThermoBlowup.FinalCols2
import ThermoBlowup.FinalReg
import ThermoBlowup.FinalQfree

/-!
# The final profile family and its column statements, with one window

* `FinalColumns PF`: the statements on the columns, rows and eigenvalues of a profile family which are used in the
  evolution part: `rc9:{Qfree, frames, fastloc, fast, amp, relfour, reg}`, `uc8:{pinned, fastcol, kappa}`, and the
  bound of the connection coefficients of the exact equations;
* **`final_columns`**: there is `ε_* > 0` such that for `1 < ν⁻¹ < 1 + ε_*` and every pin weight the final family
  exists, and every final family has these properties.
-/

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.Exact

/-- The statements on the columns, rows and eigenvalues of a profile family. -/
structure FinalColumns {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop where
  Qfree : rc9_Qfree_final_statement PF
  frames : rc9_frames_statement' PF
  fastloc : rc9_fastloc_statement' PF
  fast : rc9_fast_statement' PF
  amp : ∃ K₀ : ℝ, ∀ C : CutsData, K₀ ≤ C.K → rc9_amp_statement PF C
  relfour : rc9_relfour_statement' PF
  reg : rc9_reg_statement' PF
  pinned : uc8_pinned_statement' PF
  fastcol : uc8_fastcol_statement' PF
  kappa : uc8_kappa_statement' PF

/-- **The final family**: existence and column statements, with one window for `ν`. -/
theorem final_columns : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin) ∧
      ∀ Φ : FinalData ν wPin, FinalColumns Φ.PF := by
  obtain ⟨e1, p1, h1⟩ := exists_finalData
  obtain ⟨e2, p2, h2⟩ := rc9_amp_named
  obtain ⟨e3, p3, h3⟩ := rc9_frames_named
  obtain ⟨e4, p4, h4⟩ := rc9_fastloc_named
  obtain ⟨e5, p5, h5⟩ := rc9_fast_named
  obtain ⟨e6, p6, h6⟩ := rc9_relfour_named
  obtain ⟨e7, p7, h7⟩ := uc8_pinned_named
  obtain ⟨e8, p8, h8⟩ := uc8_kappa_named
  obtain ⟨e, he⟩ : ∃ e, e = min (min (min e1 e2) (min e3 e4)) (min (min e5 e6) (min e7 e8)) := ⟨_, rfl⟩
  have q : e ≤ e1 ∧ e ≤ e2 ∧ e ≤ e3 ∧ e ≤ e4 ∧ e ≤ e5 ∧ e ≤ e6 ∧ e ≤ e7 ∧ e ≤ e8 := by
    have := le_of_eq he
    simp only [le_min_iff] at this
    tauto
  have p : 0 < e := by rw [he]; simp only [lt_min_iff]; tauto
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q
  refine ⟨e, p, fun {ν} hL1 hL2 {wPin} hw => ⟨h1 hL1 (by linarith) hw, fun Φ => ?_⟩⟩
  exact
    { Qfree := rc9_Qfree_named Φ.isNamed
      frames := h3 hL1 (by linarith) Φ.isNamed
      fastloc := h4 hL1 (by linarith) Φ.isNamed
      fast := h5 hL1 (by linarith) Φ.isNamed
      amp := h2 hL1 (by linarith) Φ.isNamed
      relfour := h6 hL1 (by linarith) Φ.isNamed
      reg := rc9_reg_named Φ.isNamed
      pinned := h7 hL1 (by linarith) Φ.isNamed
      fastcol := uc8_fastcol_named Φ.isNamed
      kappa := h8 hL1 (by linarith) Φ.isNamed }

end ThermoBlowup.Dyn.Final
