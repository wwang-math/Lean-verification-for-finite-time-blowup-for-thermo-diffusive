/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 3c): A3 Instantiation for `Φ.PF` (`fimiv7_phase_final_of_Kin`, `fimiv7_phase_final`)

Namespace: `ThermoBlowup.Dyn.Final.A`
-/
import ThermoBlowup.FinA1
import ThermoBlowup.FinK5
import ThermoBlowup.FinM3
import ThermoBlowup.FinA3b

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-- Projection of `StrictMemLpHalf Φ.PF` to `StrictAugMemLpHalf Φ.PF`. -/
lemma strict_aug_memLp_half_of_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    StrictAugMemLpHalf Φ.PF := by
  obtain ⟨β₀, hβ₀, h⟩ := strict_memLp_half_of_final Φ
  refine ⟨β₀, hβ₀, fun β hβ hβge => fun hR hχ hctx hs hβeq => ?_⟩
  obtain ⟨_, _, hUu, hUv, _, _, _, _⟩ := (h β hβ hβge).2.2.2 hR hχ hctx hs hβeq
  exact ⟨hUu, hUv⟩

/-- **Headline A3 (`#26 fimiv7:phase`, paper line 25850) for `Φ.PF` at fixed cuts `C`**
satisfying `22 + 220 * (C.H + 10) ≤ C.Kin`. Valid on full `canonEpsStar` (no `KernelWindow` needed!). -/
theorem fimiv7_phase_final_of_Kin {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin) :
    fimiv7_phase_statement' Φ.PF ρ C χ :=
  fimiv7_phase_of_final Φ.PF ρ C χ
    (K.filteredprepv6_pinned_final Φ C hKin)
    (K.filteredprepv6_columns_final Φ C)
    (K.filteredprepv6_rawreserve_final Φ ρ C χ)
    (K.filteredprepv6_compatibility_final Φ ρ C χ)
    (M.mode_classical_C1_final_proved Φ)
    (central_row_bounds_final_proved Φ)
    (strict_aug_memLp_half_of_final Φ)

/-- **Headline A3 (`#26 fimiv7:phase`, paper line 25850) for `Φ.PF` in exact paper cut order**:
for every `H ≥ 6`, produces `K₀ ≥ 20` such that `fimiv7_phase_statement' Φ.PF ρ C χ` holds
for all `ρ`, `C` with `C.H = H` and `K₀ ≤ C.Kin`, and `χ`. Valid on full `canonEpsStar`! -/
theorem fimiv7_phase_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        fimiv7_phase_statement' Φ.PF ρ C χ := by
  refine ⟨22 + 220 * (H + 10), by linarith only [hH], fun ρ C χ hCH hKin => ?_⟩
  exact fimiv7_phase_final_of_Kin Φ ρ C χ (by rw [hCH]; exact hKin)

end ThermoBlowup.Dyn.Final.A
