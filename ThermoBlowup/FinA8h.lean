/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 8h): Track B Bonus Bridge — Zero-`Need.*` Instantiation of `trajsourcev6_sharpX_final` for `Φ.PF`

Namespace: `ThermoBlowup.Dyn.Final.A`

Resolves the S12 seam in `FinD10` (which took literal `Need.mode_classical_C1 Φ.PF` and
`Need.central_row_bounds Φ.PF`, both false on full `L²(ouMeasure a)` by `FinM1.s12_counterexample_not_differentiableAt`).
Delivers `trajsourcev6_sharpX_final Φ.PF ρ C χ` in clean paper cut order
`6 ≤ H → ∃ K₀ ≥ 20, ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → trajsourcev6_sharpX_final Φ.PF ρ C χ`
with ZERO remaining `Need.*` hypotheses!
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinA1
import ThermoBlowup.FinA2b
import ThermoBlowup.FinA3c
import ThermoBlowup.FinA8g
import ThermoBlowup.FinD6
import ThermoBlowup.FinK5
import ThermoBlowup.FinK9
import ThermoBlowup.FinK10
import ThermoBlowup.FinK11

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.D

/-- Combines `trajsourcev6_sharpX_part1_of_static` (zero `Need.mode_classical_C1` /
`Need.central_row_bounds`) and `FinD6.trajsourcev6_sharpX_part2_proved` for `Φ.PF`. -/
theorem trajsourcev6_sharpX_final_of_static {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hThm : trajsourcev6_theorem_final_statement Φ.PF ρ C)
    (hDiff : trajsourcev6_difference_final_statement Φ.PF ρ C)
    (hBurn : fimiv7_allpairinterface_final_statement Φ.PF ρ C χ)
    (hphase : fimiv7_phase_statement' Φ.PF ρ C χ)
    (hpinned : filteredprepv6_pinned_statement' Φ.PF C)
    (hcols : filteredprepv6_columns_statement' Φ.PF C)
    (hraw : filteredprepv6_rawreserve_statement' Φ.PF ρ C χ)
    (hP32 : fimiv7_P32_statement' Φ.PF ρ C χ)
    (hnorms : ct17_norms Φ.PF C)
    (hpair : Dyn.VIIA.fimiv7_pair_statement'' Φ.PF ρ C χ)
    (hEig : Need.frozenallv4_eig_loc Φ.PF)
    (hKer : Dyn.VIIB.Need.frozenallv4_kernel Φ.PF)
    (hOp : Need.artificialv4_opnorm_kernel Φ.PF C)
    (hcr : M.central_row_bounds_static Φ.PF)
    (hFaRows : Need.centralspacev4_Fa_rows Φ.PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 Φ.PF C) :
    trajsourcev6_sharpX_final Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨Nsharp, β₁, hβ₁_min, hpart1⟩ :=
    trajsourcev6_sharpX_part1_of_static Φ.PF ρ C χ hThm hDiff hBurn hphase hpinned hcols hraw hP32
      hnorms hpair hEig hKer hOp hcr hFaRows hFaDiff hP34
      hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨β₂, _, _, hpart2⟩ :=
    trajsourcev6_sharpX_part2_proved Φ hρ C.M C.hM_pos.le C.hR_pos hχ
  refine ⟨Nsharp, max β₁ (β₂ + 1), hβ₁_min.trans (le_max_left _ _),
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hcut hH3 hST => ?_⟩
  have h1 := hpart1 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans hβ₀)
    hH1 hH2 hcut hH3 hST
  have hβ_gt : ∀ t ∈ Icc s₀ s₁, β₂ < y.β t := fun t ht => by
    have hge := chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht
    have h2' := (le_max_right β₁ (β₂ + 1)).trans hβ₀
    linarith only [hge, h2']
  have h2 := hpart2 hctx hβ_gt hH3
  exact ⟨fun s hs hβs => ⟨(h1 s hs hβs).1, (h1 s hs hβs).2, h2.1 s hs hβs⟩, h2.2⟩

/-- **Track B Bridge (`trajsourcev6_sharpX_final`) from any uniform `KernelWindow wPin ε`**:
ZERO remaining `Need.*` hypotheses, in exact paper cut order `6 ≤ H → ∃ K₀ ≥ 20, ...`. -/
theorem trajsourcev6_sharpX_final_of_kernelWindow_all {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        trajsourcev6_sharpX_final Φ.PF ρ C χ := by
  obtain ⟨K_p32, hK_p32_20, hP32⟩ := K.fimiv7_P32_final Φ hH
  obtain ⟨K_Fa, hFaRows⟩ := centralspacev4_Fa_rows_final Φ (by linarith only [hH])
  obtain ⟨K_34, hP34⟩ := interior_parts34_final Φ hH
  let K_pin : ℝ := 22 + 220 * (H + 10)
  let K₀ : ℝ := max (max K_pin K_p32) (max K_Fa K_34)
  have hK₀20 : 20 ≤ K₀ :=
    hK_p32_20.trans ((le_max_right K_pin K_p32).trans (le_max_left _ _))
  refine ⟨K₀, hK₀20, fun ρ C χ hCH hKin => ?_⟩
  have hKin_pin : 22 + 220 * (C.H + 10) ≤ C.Kin := by
    rw [hCH]
    exact ((le_max_left K_pin K_p32).trans (le_max_left _ _)).trans hKin
  have hKin_p32 : K_p32 ≤ C.Kin :=
    ((le_max_right K_pin K_p32).trans (le_max_left _ _)).trans hKin
  have hKin_Fa : K_Fa ≤ C.Kin :=
    ((le_max_left K_Fa K_34).trans (le_max_right _ _)).trans hKin
  have hKin_34 : K_34 ≤ C.Kin :=
    ((le_max_right K_Fa K_34).trans (le_max_right _ _)).trans hKin
  exact trajsourcev6_sharpX_final_of_static Φ ρ C χ
    (K.trajsourcev6_theorem_final Φ hker hν ρ C)
    (K.trajsourcev6_difference_final Φ hker hν ρ C)
    (K.fimiv7_allpairinterface_final Φ hker hν ρ C χ)
    (fimiv7_phase_final_of_Kin Φ ρ C χ hKin_pin)
    (K.filteredprepv6_pinned_final Φ C hKin_pin)
    (K.filteredprepv6_columns_final Φ C)
    (K.filteredprepv6_rawreserve_final Φ ρ C χ)
    (hP32 ρ C χ hCH hKin_p32)
    (K.ct17_norms_final Φ C)
    (fimiv7_pair_final Φ ρ C χ)
    (K.frozenallv4_eig_loc_final Φ)
    (hker.frozenKer hν C)
    (hker.opnorm hν C)
    (S.central_row_bounds_static_final Φ)
    (hFaRows C hCH hKin_Fa)
    (S.geomprepv4_Fa_diff_final Φ.hν1 Φ.hν2 C)
    (hP34 C hCH hKin_34)

/-- **Headline Track B Bridge (`trajsourcev6_sharpX_final`) for `Φ.PF` at `K.kernelEpsStar`**:
ZERO remaining `Need.*` hypotheses! Ready for direct 1-line consumption by Track B. -/
theorem trajsourcev6_sharpX_final_proved_all {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        trajsourcev6_sharpX_final Φ.PF ρ C χ :=
  trajsourcev6_sharpX_final_of_kernelWindow_all Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν hH

end ThermoBlowup.Dyn.Final.A
