/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 7c): A4 Headline Instantiation for `Φ.PF` (`fimiv7_interior_final_of_kernelWindow`, `fimiv7_interior_final`)

Namespace: `ThermoBlowup.Dyn.Final.A`
-/
import ThermoBlowup.FinA1
import ThermoBlowup.FinA2b
import ThermoBlowup.FinA3c
import ThermoBlowup.FinA7b
import ThermoBlowup.FinK9
import ThermoBlowup.FinK10
import ThermoBlowup.FinK11

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-- **A4 (`#35 fimiv7:interior`, paper line 26625) for `Φ.PF` from any uniform `KernelWindow wPin ε`**:
in exact paper cut order (`6 ≤ H → ∃ K₀ ≥ 20, ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → fimiv7_interior_final_statement Φ.PF ρ C χ`),
with ZERO remaining `Need.*` hypotheses. -/
theorem fimiv7_interior_final_of_kernelWindow {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        fimiv7_interior_final_statement Φ.PF ρ C χ := by
  obtain ⟨K_hot, hK_hot20, hHot⟩ := K.centralspacev4_hot_final Φ hH
  obtain ⟨K_Fa, hFaRows⟩ := centralspacev4_Fa_rows_final Φ (by linarith only [hH])
  obtain ⟨K_34, hP34⟩ := interior_parts34_final Φ hH
  let K_pin : ℝ := 22 + 220 * (H + 10)
  let K₀ : ℝ := max (max K_pin K_hot) (max K_Fa K_34)
  have hK₀20 : 20 ≤ K₀ :=
    hK_hot20.trans ((le_max_right K_pin K_hot).trans (le_max_left _ _))
  refine ⟨K₀, hK₀20, fun ρ C χ hCH hKin => ?_⟩
  have hKin_pin : 22 + 220 * (C.H + 10) ≤ C.Kin := by
    rw [hCH]
    exact ((le_max_left K_pin K_hot).trans (le_max_left _ _)).trans hKin
  have hKin_hot : K_hot ≤ C.Kin :=
    ((le_max_right K_pin K_hot).trans (le_max_left _ _)).trans hKin
  have hKin_Fa : K_Fa ≤ C.Kin :=
    ((le_max_left K_Fa K_34).trans (le_max_right _ _)).trans hKin
  have hKin_34 : K_34 ≤ C.Kin :=
    ((le_max_right K_Fa K_34).trans (le_max_right _ _)).trans hKin
  exact fimiv7_interior_final_of Φ.PF ρ C χ
    (K.trajsourcev6_theorem_final Φ hker hν ρ C)
    (K.trajsourcev6_difference_final Φ hker hν ρ C)
    (K.fimiv7_allpairinterface_final Φ hker hν ρ C χ)
    (fimiv7_phase_final_of_Kin Φ ρ C χ hKin_pin)
    (fimiv7_pair_final Φ ρ C χ)
    (K.filteredprepv6_pinned_final Φ C hKin_pin)
    (K.filteredprepv6_columns_final Φ C)
    (K.filteredprepv6_rawreserve_final Φ ρ C χ)
    (Dyn.VI.filteredprepv6_nearby_proved ν C)
    (K.frozenallv4_eig_loc_final Φ)
    (hker.opnorm hν C)
    (hHot C hCH hKin_hot)
    (S.central_row_bounds_static_final Φ)
    (hFaRows C hCH hKin_Fa)
    (S.geomprepv4_Fa_diff_final Φ.hν1 Φ.hν2 C)
    (hP34 C hCH hKin_34)

/-- **Headline A4 (`#35 fimiv7:interior`, paper line 26625) for `Φ.PF`**:
instantiated at Track K's uniform diffusivity window `K.kernelEpsStar` in exact paper cut order,
with ZERO remaining `Need.*` hypotheses! -/
theorem fimiv7_interior_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        fimiv7_interior_final_statement Φ.PF ρ C χ :=
  fimiv7_interior_final_of_kernelWindow Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν hH

end ThermoBlowup.Dyn.Final.A
