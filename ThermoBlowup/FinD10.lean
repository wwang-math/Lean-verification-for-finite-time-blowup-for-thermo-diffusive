/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 10): Final Assembly of D2 (`trajsourcev6_sharpX_final`) & Track K Instantiation

Combines:
- **D2 Part 1** (`FinD9d.trajsourcev6_sharpX_part1_of`: sharp `X²` causal bound and `pairFormDomain`
  membership on `Icc s₀ s` for all `s ∈ Ioo s₀ s₁`), and
- **D2 Part 2** (`FinD6.trajsourcev6_sharpX_part2_proved`: continuity of `y0FnNorm(Wu, Wv)`,
  `x2Norm(Wu, Wv)`, `x2Norm(Ru, Rv)`, `derivWithin y.k` on `Icc s₀ s₁`, and `ouRep` identification
  on `Ioo s₀ s₁`, ZERO external hypotheses),

to deliver:
1. **`trajsourcev6_sharpX_final_of`**: proves `trajsourcev6_sharpX_final Φ.PF ρ C χ` verbatim for
   any `Φ : FinalData ν wPin` and any cuts `C : CutsData` from literal cross-track hypotheses.
2. **`trajsourcev6_sharpX_final_of_kernelWindow`** & **`trajsourcev6_sharpX_final_exists_cut_of_kernelWindow`**:
   discharges all Track K hypotheses from any uniform `KernelWindow wPin ε` with `ν⁻¹ < 1 + ε`
   (using `FinK5`, `FinK9`, `FinK10`, `FinK11`), leaving only `hphase` (Track A) and the five
   open static/mode inputs `N1, N5, N9, N10, N11` (Tracks M & S).
3. **`trajsourcev6_sharpX_final_proved`** & **`trajsourcev6_sharpX_final_exists_cut_proved`**:
   instantiates `KernelWindow` with Track K's `K.kernelWindow_at_kernelEpsStar Φ.hwPin`.
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinD6
import ThermoBlowup.FinD9d
import ThermoBlowup.FinK5
import ThermoBlowup.FinK7
import ThermoBlowup.FinK9
import ThermoBlowup.FinK10
import ThermoBlowup.FinK11

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-! ### 1. General assembly of `trajsourcev6_sharpX_final` for `Φ.PF` -/

/-- **Delivered D2 Theorem (`trajsourcev6_sharpX_final`, SEAMS S8, `FinStmt2.lean:349`)**:
combines `FinD9d.trajsourcev6_sharpX_part1_of` (Part 1: sharp `X²` causal bound) and
`FinD6.trajsourcev6_sharpX_part2_proved` (Part 2: continuity of norms and `ouRep` identification,
zero external hypotheses) for `Φ : FinalData ν wPin`, with zero extra cut restrictions on `C`. -/
theorem trajsourcev6_sharpX_final_of {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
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
    (hC1 : Need.mode_classical_C1 Φ.PF)
    (hEig : Need.frozenallv4_eig_loc Φ.PF)
    (hKer : Dyn.VIIB.Need.frozenallv4_kernel Φ.PF)
    (hOp : Need.artificialv4_opnorm_kernel Φ.PF C)
    (hcr : Need.central_row_bounds Φ.PF)
    (hFaRows : Need.centralspacev4_Fa_rows Φ.PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 Φ.PF C) :
    trajsourcev6_sharpX_final Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨Nsharp, β₁, hβ₁_min, hpart1⟩ :=
    trajsourcev6_sharpX_part1_of Φ.PF ρ C χ hThm hDiff hBurn hphase hpinned hcols hraw hP32
      hnorms hC1 hEig hKer hOp hcr hFaRows hFaDiff hP34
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

/-! ### 2. Track K–discharged versions from `KernelWindow` and `K.kernelWindow_at_kernelEpsStar` -/

/-- **D2 Theorem (`trajsourcev6_sharpX_final`) from any uniform `KernelWindow wPin ε`**:
discharges all 10 Track K hypotheses (`hThm, hDiff, hBurn, hpinned, hcols, hraw, hnorms, hEig,
hKer, hOp`) using `hker : KernelWindow wPin ε`, `hν : ν⁻¹ < 1 + ε`, `hKin`, and `FinK5/9/10/11`,
leaving only `hphase` (Track A), `hP32`, and the 5 Tracks M/S inputs (`N1, N5, N9, N10, N11`). -/
theorem trajsourcev6_sharpX_final_of_kernelWindow {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (hphase : fimiv7_phase_statement' Φ.PF ρ C χ)
    (hP32 : fimiv7_P32_statement' Φ.PF ρ C χ)
    (hC1 : Need.mode_classical_C1 Φ.PF)
    (hcr : Need.central_row_bounds Φ.PF)
    (hFaRows : Need.centralspacev4_Fa_rows Φ.PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 Φ.PF C) :
    trajsourcev6_sharpX_final Φ.PF ρ C χ :=
  trajsourcev6_sharpX_final_of Φ ρ C χ
    (K.trajsourcev6_theorem_final Φ hker hν ρ C)
    (K.trajsourcev6_difference_final Φ hker hν ρ C)
    (K.fimiv7_allpairinterface_final Φ hker hν ρ C χ)
    hphase
    (K.filteredprepv6_pinned_final Φ C hKin)
    (K.filteredprepv6_columns_final Φ C)
    (K.filteredprepv6_rawreserve_final Φ ρ C χ)
    hP32
    (K.ct17_norms_final Φ C)
    hC1
    (K.frozenallv4_eig_loc_final Φ)
    (hker.frozenKer hν C)
    (hker.opnorm hν C)
    hcr hFaRows hFaDiff hP34

/-- **D2 Theorem (`trajsourcev6_sharpX_final`) with cut-existence discharge of `hpinned` and `hP32`**:
for any `H ≥ 6`, produces `K₀ ≥ 20` such that for every `C : CutsData` with `C.H = H` and
`K₀ ≤ C.Kin`, `trajsourcev6_sharpX_final Φ.PF ρ C χ` follows from `KernelWindow wPin ε`,
`hphase` (Track A), and ONLY the 5 open Tracks M/S inputs (`N1, N5, N9, N10, N11`). -/
theorem trajsourcev6_sharpX_final_exists_cut_of_kernelWindow {ν ε H : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (hH : 6 ≤ H)
    (hC1 : Need.mode_classical_C1 Φ.PF)
    (hcr : Need.central_row_bounds Φ.PF) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        fimiv7_phase_statement' Φ.PF ρ C χ →
        Need.centralspacev4_Fa_rows Φ.PF C →
        Need.geomprepv4_Fa_diff ν C →
        Need.interior_parts34 Φ.PF C →
        trajsourcev6_sharpX_final Φ.PF ρ C χ := by
  obtain ⟨K_p32, hK20, hP32⟩ := K.fimiv7_P32_final Φ hH
  refine ⟨max (22 + 220 * (H + 10)) K_p32, hK20.trans (le_max_right _ _),
    fun ρ C χ hCH hKin hphase hFaRows hFaDiff hP34 => ?_⟩
  have hKin_pin : 22 + 220 * (C.H + 10) ≤ C.Kin := by
    rw [hCH]; exact (le_max_left _ _).trans hKin
  have hKin_p32 : K_p32 ≤ C.Kin := (le_max_right _ _).trans hKin
  exact trajsourcev6_sharpX_final_of_kernelWindow Φ hker hν ρ C χ hKin_pin
    hphase (hP32 ρ C χ hCH hKin_p32) hC1 hcr hFaRows hFaDiff hP34

/-- **Headline D2 Theorem (`trajsourcev6_sharpX_final`) instantiated with Track K's
`K.kernelWindow_at_kernelEpsStar`** (fixed cuts `C` with `22 + 220 * (C.H + 10) ≤ C.Kin`). -/
theorem trajsourcev6_sharpX_final_proved {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (hphase : fimiv7_phase_statement' Φ.PF ρ C χ)
    (hP32 : fimiv7_P32_statement' Φ.PF ρ C χ)
    (hC1 : Need.mode_classical_C1 Φ.PF)
    (hcr : Need.central_row_bounds Φ.PF)
    (hFaRows : Need.centralspacev4_Fa_rows Φ.PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 Φ.PF C) :
    trajsourcev6_sharpX_final Φ.PF ρ C χ :=
  trajsourcev6_sharpX_final_of_kernelWindow Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν
    ρ C χ hKin hphase hP32 hC1 hcr hFaRows hFaDiff hP34

/-- **Headline D2 Theorem (`trajsourcev6_sharpX_final`) instantiated with Track K's
`K.kernelWindow_at_kernelEpsStar`** (also discharging `hpinned` and `hP32` for large `C.Kin`). -/
theorem trajsourcev6_sharpX_final_exists_cut_proved {ν H : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    (hH : 6 ≤ H)
    (hC1 : Need.mode_classical_C1 Φ.PF)
    (hcr : Need.central_row_bounds Φ.PF) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
        fimiv7_phase_statement' Φ.PF ρ C χ →
        Need.centralspacev4_Fa_rows Φ.PF C →
        Need.geomprepv4_Fa_diff ν C →
        Need.interior_parts34 Φ.PF C →
        trajsourcev6_sharpX_final Φ.PF ρ C χ :=
  trajsourcev6_sharpX_final_exists_cut_of_kernelWindow Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν
    hH hC1 hcr

end ThermoBlowup.Dyn.Final.D
