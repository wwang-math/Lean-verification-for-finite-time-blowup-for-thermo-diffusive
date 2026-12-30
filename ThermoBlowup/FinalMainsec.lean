import ThermoBlowup.FinalFamily
import ThermoBlowup.DynPF4

/-!
# The main-section bounds for the final family

`ProfileMainsecBounds` (steps (i) and (iii) of Section `rc9:mainsec`) only contains absolute values of the columns, so it
passes from the canonical family to the final family, whose weak and fast columns carry signs.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn ThermoBlowup.Dyn.PF

namespace ThermoBlowup.Dyn.Final

/-- The observation norm does not see a common sign. -/
lemma y0FnNorm_sign {a P M s : ℝ} {E u v : ℝ → ℝ} (hs : |s| = 1) :
    y0FnNorm a P M E (fun x => s * u x) (fun x => s * v x) = y0FnNorm a P M E u v := by
  have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
  unfold y0FnNorm stripSupFn xNorm
  have h1 : (fun x => max |s * u x| |s * v x|) = fun x => max |u x| |v x| := by
    funext x; rw [abs_mul, abs_mul, hs, one_mul, one_mul]
  have h2 : (fun x => (√(E x) * (s * u x)) ^ 2 * gw a x) = fun x => (√(E x) * u x) ^ 2 * gw a x := by
    funext x
    have : (√(E x) * (s * u x)) ^ 2 = s ^ 2 * (√(E x) * u x) ^ 2 := by ring
    rw [this, hs2, one_mul]
  rw [h1, h2]

/-- The main-section bounds do not see the signs of the weak and the fast column. -/
lemma mainsec_flip {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h : ProfileMainsecBounds PF C) (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β)) :
    ProfileMainsecBounds (PF.flip σ hσ) C := by
  obtain ⟨N, βc, h0, h1⟩ := h
  refine ⟨N, βc, h0, fun β hβ hβc => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1 β hβ hβc
  have habs : ∀ i, |σ β i| = 1 := fun i => (hσ β).abs i
  have hU : ∀ i, ((PF.flip σ hσ).five β hβ).chiU i = fun x => σ β i * (PF.five β hβ).chiU i x := fun i =>
    funext fun x => FiveModeData.flip_chiU (PF.five β hβ) (hσ := hσ β) i x
  have hV : ∀ i, ((PF.flip σ hσ).five β hβ).chiV i = fun x => σ β i * (PF.five β hβ).chiV i x := fun i =>
    funext fun x => FiveModeData.flip_chiV (PF.five β hβ) (hσ := hσ β) i x
  have hc : ∀ i, ((PF.flip σ hσ).five β hβ).pinCoeff i = σ β i * (PF.five β hβ).pinCoeff i := fun i =>
    FiveModeData.flip_pinCoeff (PF.five β hβ) (hσ := hσ β) i
  refine ⟨a1, a2, a3, a4, a5, a6, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · rw [hU, hV, y0FnNorm_sign (habs i)]
    exact (a7 i hi).1
  · rw [hc, abs_mul, habs, one_mul]
    exact (a7 i hi).2
  · rw [hU, hV, y0FnNorm_sign (habs .fast)]
    exact a8

/-- **The main-section bounds for the final family.** -/
theorem final_mainsec {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    ProfileMainsecBounds Φ.PF C :=
  mainsec_flip (canonPF_profileMainsecBounds Φ.hL1 Φ.hL2 Φ.hwPin C Φ.hβ₁ Φ.hpin) Φ.σ Φ.hσ

end ThermoBlowup.Dyn.Final
