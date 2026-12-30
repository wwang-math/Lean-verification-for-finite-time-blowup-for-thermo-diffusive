/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 2): B4 Headline `uc8:familylemma` (Theorem A target), plus `uc8:fastcol` & `uc8:pinned`

Lightweight instantiation wrapper combining `FinB2a.uc8_familylemma_final_of` with:
- Track F `FinF3.rc9_negl_final` (SEAMS S7 `IsNegligible'`),
- Track K `FinK5.frozenallv4_five_final`,
- Track S `FinS1a.profile_H1_H9_Q_final`, `FinS1c.cutsK2_final`, `FinS2b.fasttransferv4_contour_part4_final`,
  `FinS6.uc8_family_base_annulus_final`,
producing `uc8_familylemma_final_statement Φ.PF ρ C χ` (in exact paper cut order `K₀(H, H0) ≤ C.Kf`),
`uc8_familylemma_statement' Φ.PF ρ C χ`, `uc8_fastcol_final`, and `uc8_pinned_final`.
-/
import ThermoBlowup.FinB2a
import ThermoBlowup.FinK5
import ThermoBlowup.FinS1a
import ThermoBlowup.FinS1c
import ThermoBlowup.FinS2b
import ThermoBlowup.FinS6
import ThermoBlowup.FinF3
import ThermoBlowup.DynVIIB3a2

open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.B

/-- `uc8:fastcol` (`uc8_fastcol_statement' Φ.PF`) directly from `FinK5.frozenallv4_five_final`. -/
theorem uc8_fastcol_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    uc8_fastcol_statement' Φ.PF :=
  Dyn.VIIB.uc8_fastcol_of Φ.PF (K.frozenallv4_five_final Φ)

/-- `uc8:pinned` (`uc8_pinned_statement' Φ.PF`) directly from `FinK5.frozenallv4_five_final`. -/
theorem uc8_pinned_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    uc8_pinned_statement' Φ.PF :=
  Dyn.VIIB.uc8_pinned_of Φ.PF (K.frozenallv4_five_final Φ)

/-- **B4 Headline (Theorem A target, given `CutsK2 Φ.PF C`)**:
repaired Lemma `uc8:familylemma` (`uc8_familylemma_final_statement Φ.PF ρ C χ`, `FinStmt2.lean`,
paper line 28980), producing `IsNegligible'` and `InitFormI0'` unconditionally in `Φ`. -/
theorem uc8_familylemma_final_of_cutsK2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (hK2 : CutsK2 Φ.PF C) :
    uc8_familylemma_final_statement Φ.PF ρ C χ :=
  uc8_familylemma_final_of Φ.PF ρ C χ hK2
    (F.rc9_negl_final Φ ρ C χ)
    (K.frozenallv4_five_final Φ)
    (S.fasttransferv4_contour_part4_final Φ)
    (S.profile_H1_H9_Q_final Φ)
    (S.uc8_family_base_annulus_final Φ ρ C χ)

/-- **B4 Headline (Theorem A target, exact paper cut order `ROUND12_OVERVIEW.md` §3)**:
for every `H, H0 : ℝ`, there exists `K₀ : ℝ` (independent of `ρ, C, χ`) such that for every
`C : CutsData` with `C.H = H`, `C.H0 = H0`, `K₀ ≤ C.Kf` and every `χ`,
`uc8_familylemma_final_statement Φ.PF ρ C χ` holds unconditionally. -/
theorem uc8_familylemma_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (H H0 : ℝ) :
    ∃ K₀ : ℝ, ∀ (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → C.H0 = H0 → K₀ ≤ C.Kf →
      uc8_familylemma_final_statement Φ.PF ρ C χ := by
  obtain ⟨K₀, hK₀⟩ := S.cutsK2_final Φ H H0
  exact ⟨K₀, fun C χ hH hH0 hKf => uc8_familylemma_final_of_cutsK2 Φ ρ C χ (hK₀ C hH hH0 hKf)⟩

/-- Legacy primed statement `uc8_familylemma_statement' Φ.PF ρ C χ` given `CutsK2 Φ.PF C`. -/
theorem uc8_familylemma_proved_of_cutsK2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (hK2 : CutsK2 Φ.PF C) :
    uc8_familylemma_statement' Φ.PF ρ C χ :=
  uc8_familylemma_final_imp (uc8_familylemma_final_of_cutsK2 Φ ρ C χ hK2)

/-- Legacy primed statement `uc8_familylemma_statement' Φ.PF ρ C χ` in exact paper cut order. -/
theorem uc8_familylemma_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (H H0 : ℝ) :
    ∃ K₀ : ℝ, ∀ (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → C.H0 = H0 → K₀ ≤ C.Kf →
      uc8_familylemma_statement' Φ.PF ρ C χ := by
  obtain ⟨K₀, hK₀⟩ := uc8_familylemma_final Φ ρ H H0
  exact ⟨K₀, fun C χ hH hH0 hKf => uc8_familylemma_final_imp (hK₀ C χ hH hH0 hKf)⟩

end ThermoBlowup.Dyn.Final.B
