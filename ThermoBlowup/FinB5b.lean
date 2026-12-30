/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 5b): B3 Headline `uc8:ambient` (`uc8_ambient_final`, Theorem A target)

Lightweight instantiation wrapper exporting `uc8_ambient_final_of`, `uc8_ambient_final_at`,
`uc8_ambient_final`, and `uc8_ambient_final_at_kernelEpsStar` from `FinB5b2.uc8_ambient_final_core`,
`FinB4a`, `FinB5a`, and Track T (`FinT4b`).
-/
import ThermoBlowup.FinB4a
import ThermoBlowup.FinB5a
import ThermoBlowup.FinB5b2
import ThermoBlowup.FinT4b

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section AmbientFinal

/-- Full `_of` interface for `uc8:ambient` (`FinStmt2.uc8_ambient_final_statement`). -/
theorem uc8_ambient_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : ∀ C', fimiv7_identification_final_statement PF C')
    (hInt : fimiv7_interior_final_statement PF ρ C χ)
    (hUnst : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hfast : fasttransferv4_contour_boundedM_final PF 1)
    (hfast4 : S.fasttransferv4_contour_part4 PF)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows1 : S.unstableparamv4_rows_part1 PF)
    (hrows : S.unstableparamv4_rows_at PF C)
    (hpair : Need.uc8_pairings_PF PF C)
    (hnorms : ∀ C', ct17_norms PF C')
    (hmom : ∀ C', ct17_moments_final PF C')
    (htrDiff : ∀ Htarget : ℝ, 0 ≤ Htarget →
      ∃ Ktr : ℝ, 0 < Ktr ∧ ∀ C' : CutsData, C'.H ≤ Htarget → Ktr ≤ C'.Kin → ct17_transfer_diff PF C')
    (hneg : ∀ C', ct17_negligible_final PF C')
    (hmemDom : ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ (β₀ β : ℝ) (hβ₀ : βmin ≤ β₀) (hβ : βmin ≤ β), β₁ ≤ β₀ →
        let as := refA ν β
        let S₀ := PF.five β₀ hβ₀
        let Ds := PF.coupled β hβ
        let emb : (ℝ → ℝ) → (ℝ → ℝ) → H2Space as := fun u v =>
          (R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ)))
        let F0 : H2Space as := emb (refFaU ν β₀) (refFaV ν β₀)
        MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
        F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) ∧
        ∀ j ∈ unstableModes,
          MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure as) ∧
          MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure as) ∧
          emb (S₀.phiU j) (S₀.phiV j) ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha))
    (hsharpX : trajsourcev6_sharpX_final PF ρ C χ) :
    uc8_ambient_final_statement PF ρ C χ :=
  uc8_ambient_final_core PF ρ C χ
    (uc8_exactODE_final_of PF ρ C χ hUnst hfive hfast hpair hprof hrows)
    (uc8_fast_final_of PF C hfive hfast)
    (ct17_causal_final_of PF ρ C χ hspec (hident C) hInt hfast4 hpair)
    (fun hν23 hν1 hρ hpν Np ch Cf cf ηh Ht hch hCf hcf hHt =>
      T.uc8_initial_uniform_final_of PF ρ hspec hident hfive hnorms hmom htrDiff hneg hν23 hν1 hρ hpν Np ch Cf cf ηh Ht hch hCf hcf hHt)
    (fun hν23 hν1 hρ hpν M₀ Ng =>
      T.uc8_initial_negligible_C_final_of PF ρ C hspec (hident C) (hnorms C) (hneg C) hν23 hν1 hρ hpν M₀ Ng)
    hUnst hfive hprof hrows1 (hnorms C) hmemDom hsharpX

/-- Fixed-`C` instantiation of `uc8:ambient` given `hker, hν, hrows` and the explicit Track A/D2
hypotheses (`hInt`, `hUnst`, `hsharpX`). -/
theorem uc8_ambient_final_at {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hInt : fimiv7_interior_final_statement Φ.PF ρ C χ)
    (hUnst : fimiv7_unstableODE_statement' Φ.PF ρ C.R χ)
    (hsharpX : trajsourcev6_sharpX_final Φ.PF ρ C χ)
    (hrows : S.unstableparamv4_rows_at Φ.PF C) :
    uc8_ambient_final_statement Φ.PF ρ C χ :=
  uc8_ambient_final_of Φ.PF ρ C χ
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (fun C' => K.fimiv7_identification_final Φ hker hν C')
    hInt hUnst
    (K.frozenallv4_five_final Φ)
    (fasttransferv4_contour_boundedM_final_proved Φ one_pos)
    (S.fasttransferv4_contour_part4_final Φ)
    (S.profile_H1_H9_Q_final Φ)
    (fun _ _ => M.unstableparamv4_rows_part1_final Φ)
    hrows
    (S.uc8_pairings_PF_final Φ C)
    (fun C' => K.ct17_norms_final Φ C')
    (fun C' => hker.ct17Moments hν C')
    (fun Ht hHt => T.ct17_transfer_diff_final Φ Ht hHt)
    (fun C' => hker.ct17Negl hν C')
    (T.ct17_memLp_domain_final Φ)
    hsharpX

/-- **B3 Headline (Theorem A target): Theorem `uc8:ambient` (`FinStmt2.uc8_ambient_final_statement Φ.PF ρ C χ`,
paper line 28759)** in exact paper cut order (`6 ≤ H → ∃ K₀, ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → ...`),
discharged from any `hker : KernelWindow wPin ε` + `hν : ν⁻¹ < 1 + ε` and the explicit Track A/D2
hypotheses (`fimiv7_interior_final_statement`, `fimiv7_unstableODE_statement'`, `trajsourcev6_sharpX_final`). -/
theorem uc8_ambient_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      fimiv7_interior_final_statement Φ.PF ρ C χ →
      fimiv7_unstableODE_statement' Φ.PF ρ C.R χ →
      trajsourcev6_sharpX_final Φ.PF ρ C χ →
      uc8_ambient_final_statement Φ.PF ρ C χ := by
  obtain ⟨K₀, hK₀⟩ := unstableparamv4_rows_at_final Φ hH
  exact ⟨K₀, fun ρ C χ hCH hKin hInt hUnst hsharpX =>
    uc8_ambient_final_at Φ hker hν ρ C χ hInt hUnst hsharpX (hK₀ C hCH hKin)⟩

/-- `uc8_ambient_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_ambient_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      fimiv7_interior_final_statement Φ.PF ρ C χ →
      fimiv7_unstableODE_statement' Φ.PF ρ C.R χ →
      trajsourcev6_sharpX_final Φ.PF ρ C χ →
      uc8_ambient_final_statement Φ.PF ρ C χ :=
  uc8_ambient_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν hH

end AmbientFinal

end ThermoBlowup.Dyn.Final.B
