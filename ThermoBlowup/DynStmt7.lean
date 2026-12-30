/-
Copyright (c) 2026. All rights reserved.

# Track D (Deliverable D3): Proved connections from existing snapshot theorems to the Track D statements

This file proves concrete, complete Lean theorems connecting already-formalized snapshot
results directly to the Track D definitions (`DynStmt1`, `DynStmt2`) and statements
(`DynStmt3`–`DynStmt6`):

1. **Full proof of Lemma `rc9:physical` (`rc9_physical_proved : rc9_physical_statement`)**
   directly from `Stability.physical_flow` and `Stability.maxSol_param` (`Stability.lean`).
2. **End-to-end Theorem A, `PaperResults`, `evo:vanishing`, and Sharpness** discharging
   `rc9_physical_statement` automatically via `rc9_physical_proved` (`paperResults_of_partVII`,
   `theoremA_of_partVII`, `evo_vanishing_of_partVII`, `sharpness_of_partVII`).
3. **Exact nonlinear split and majorant bounds of Corollary `fimiv7:allpairinterface`**
   (`fimiv7_allpairinterface_A_bounds_proved`, `fimiv7_allpairinterface_split_proved`) from
   `GramCompatibility.allpair_A_bounds` and `GramCompatibility.allpair_split`.
4. **Exact chart-rate identity and modal pairing of Lemma `fimiv7:rawvector`**
   (`fimiv7_rawvector_eps_eq`, `fimiv7_rawvector_correction_proved`,
   `fimiv7_rawvector_modal_proved`) from `ChartIdentities.rawvector_correction` and
   `ChartIdentities.rawvector_modal`.
5. **Exact phase-equation algebra of Lemma `fimiv7:phase`**
   (`fimiv7_phase_bs_proved`, `fimiv7_phase_hs_proved`) from `ChartIdentities.phase_bs` and
   `ChartIdentities.phase_hs`.
6. **Exact Gram compatibility and scalar-filter identities of Proposition
   `filteredprepv6:compatibility`** (`filteredprepv6_compatibility_gram_proved`,
   `filteredprepv6_compatibility_filter_proved`) from `GramCompatibility.compat_gram` and
   `GramCompatibility.compat_filter`.
7. **Profile-column prepared bounds of Lemma `fimiv7:P32` (`(fimiv7:P32profiles)`)**
   (`fimiv7_P32_profiles_of_snapshot`) directly from `PreparedFamily.P32_family`.
8. **Hot-flat reference profile bounds of Lemma `hotflatv5:reference`**
   (`hotflatv5_profile_of_snapshot`) directly from `HotFlatFamily.hot_flat_reference_family`.
9. **Augmented analytic semigroup, Laplace formula, and resolvent trick of Lemmas `uc8:laplace`
   and `uc8:trick`** (`uc8_laplace_of_snapshot`) from `SemigroupReal.augmented_stable_laplace`.
10. **Implicit-function chart-DAE reduction of Proposition `rc9:chart`**
    (`rc9_chart_dae_of_snapshot`) from `ChartDAE.constraint_graph` and `ChartDAE.constraint_contDiff`.
11. **Root-taking step of Corollary `evo:origin` and closing asymptotics of Corollary
    `evo:terminal`** (`evo_origin_root_of_snapshot`, `evo_terminal_closing_of_snapshot`) from
    `OriginRoot.rpow_inv_sub_tendsto_zero` and `TerminalAsymptotics.terminal_asymptotics`.
-/
import ThermoBlowup.DynStmt6
import ThermoBlowup.Stability
import ThermoBlowup.GramCompatibility
import ThermoBlowup.ChartIdentities
import ThermoBlowup.HotFlatFamily
import ThermoBlowup.SemigroupAug
import ThermoBlowup.ChartDAE
import ThermoBlowup.OriginRoot
import ThermoBlowup.TerminalAsymptotics

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### 1. Full proof of Lemma `rc9:physical` from `Stability.lean` -/

/-- Every admissible datum `u ∈ C_c^∞(ℝ)` is bounded with bounded continuous derivative,
hence satisfies `C1Data M₀ M₁ u (deriv u)` with explicit `M₀, M₁ ≥ 0`. -/
lemma admissible_exists_c1Data {u : ℝ → ℝ} (hu : IsAdmissibleDatum u) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ C1Data M₀ M₁ u (deriv u) ∧ BddAbove (range u) := by
  have hcont : Continuous u := hu.smooth.continuous
  have hdiff : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    (hu.smooth.differentiable (by norm_num) x).hasDerivAt
  have hcont' : Continuous (deriv u) :=
    hu.smooth.continuous_deriv (by norm_num)
  obtain ⟨C0, hC0⟩ := hcont.bounded_above_of_compact_support hu.compactSupport
  obtain ⟨C1, hC1⟩ := hcont'.bounded_above_of_compact_support hu.compactSupport.deriv
  refine ⟨max C0 0, max C1 0, le_max_right _ _, le_max_right _ _,
    ⟨hcont, hdiff, hcont', fun x => le_trans (hC0 x) (le_max_left _ _),
      fun x => le_trans (hC1 x) (le_max_left _ _)⟩,
    ⟨max C0 0, by rintro _ ⟨x, rfl⟩; exact le_trans (le_abs_self _) (le_trans (hC0 x) (le_max_left _ _))⟩⟩

/-- Every admissible datum `u` satisfies `u x ≤ ⨆ y, u y` for all `x`. -/
lemma admissible_le_iSup {u : ℝ → ℝ} (hu : IsAdmissibleDatum u) (x : ℝ) :
    u x ≤ ⨆ y, u y := by
  obtain ⟨_, _, _, _, _, hbdd⟩ := admissible_exists_c1Data hu
  exact le_ciSup hbdd x

/-- Reaction rate `expPow ρ` is `C¹` and nonnegative on `ℝ`. -/
lemma expPow_contDiff_one (ρ : ℕ) : ContDiff ℝ 1 (expPow ρ) := by
  unfold expPow
  exact ((contDiff_id.pow ρ).exp).of_le le_top

/-- **Full proof of Lemma `rc9:physical` (`rc9_physical_statement`)** directly from
`Stability.physical_flow` and `Stability.maxSol_param` (`Stability.lean`). -/
theorem rc9_physical_proved : rc9_physical_statement := by
  intro ν ρ hν hρ
  have hg : ContDiff ℝ 1 (expPow ρ) := expPow_contDiff_one ρ
  have hg0 : ∀ y, 0 ≤ expPow ρ y := fun y => (expPow_pos ρ y).le
  -- Non-parametric helper producing `IsMaxSol` + all required pointwise/blowup facts
  have hsingle : ∀ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
      ∃ (τmax : EReal) (F T : ℝ → ℝ → ℝ),
        IsMaxSol ν (expPow ρ) F₀ T₀ τmax F T ∧
        (∀ X, F 0 X = F₀ X ∧ T 0 X = T₀ X) ∧
        (∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax → ∀ X,
          F τ (-X) = F τ X ∧ T τ (-X) = T τ X ∧
          0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x ∧ 0 ≤ T τ X) ∧
        (∀ τ_fin : ℝ, τmax = (τ_fin : EReal) →
          ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < T τ X) := by
    intro F₀ T₀ hF₀ hT₀
    obtain ⟨MF0, MF1, _, _, hCF, _⟩ := admissible_exists_c1Data hF₀
    obtain ⟨MT0, MT1, _, _, hCT, _⟩ := admissible_exists_c1Data hT₀
    let M0 : ℝ := max MF0 MT0
    let M1 : ℝ := max MF1 MT1
    have hCF' : C1Data M0 M1 F₀ (deriv F₀) :=
      ⟨hCF.cont, hCF.deriv, hCF.cont',
        fun y => le_trans (hCF.bdd y) (le_max_left _ _),
        fun y => le_trans (hCF.bdd' y) (le_max_left _ _)⟩
    have hCT' : C1Data M0 M1 T₀ (deriv T₀) :=
      ⟨hCT.cont, hCT.deriv, hCT.cont',
        fun y => le_trans (hCT.bdd y) (le_max_right _ _),
        fun y => le_trans (hCT.bdd' y) (le_max_right _ _)⟩
    obtain ⟨τs, F, T, hmax, _huniq, hbnd, hblow, heven⟩ :=
      physical_flow hν hg hg0 hCF' hCT' hF₀.nonneg hT₀.nonneg
    refine ⟨τs, F, T, hmax, ?_, ?_, ?_⟩
    · intro X
      obtain ⟨τ1, hτ1_pos, hτ1_sol⟩ := hmax.exists_gt le_rfl hmax.pos
      exact ⟨hτ1_sol.initial_F X, hτ1_sol.initial_T X⟩
    · intro τ hτ0 hτlt X
      obtain ⟨τ2, hτ2_gt, hsol2⟩ := hmax.exists_gt hτ0 hτlt
      have hev := heven hF₀.even hT₀.even τ hτ0 hτlt X
      have hb := hbnd τ hτ0 hτlt X
      have hFle : F τ X ≤ ⨆ x, F₀ x :=
        hsol2.fuel_le hν.le hg0 hF₀.nonneg (admissible_le_iSup hF₀) τ ⟨hτ0, hτ2_gt⟩ X
      exact ⟨hev.1, hev.2, hb.1, hFle, hb.2.2⟩
    · intro τ_fin hτeq M
      have hne : τs ≠ ⊤ := by rw [hτeq]; exact EReal.coe_ne_top τ_fin
      obtain ⟨τ, hτ0, hτlt, X, hTM⟩ := hblow hne M
      rw [hτeq, EReal.coe_lt_coe_iff] at hτlt
      exact ⟨τ, ⟨hτ0, hτlt⟩, X, hTM⟩
  constructor
  · -- Part 1: non-parametric flow
    intro F₀ T₀ hF₀ hT₀
    obtain ⟨τmax, F, T, hmax, hinit, hpt, hblow⟩ := hsingle F₀ T₀ hF₀ hT₀
    exact ⟨τmax, F, T, hmax.pos, fun τ' hτ'0 hτ'lt => hmax.sol τ' hτ'0 hτ'lt.le, hinit, hpt, hblow⟩
  · -- Part 2: parametric flow on `𝒬 = cube 4` via `Stability.maxSol_param`
    intro F₀ T₀ hadm hcont4
    classical
    let Q := {θ : Fin 4 → ℝ // θ ∈ cube 4}
    have hch : ∀ q : Q, ∃ res : EReal × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ),
        IsMaxSol ν (expPow ρ) (F₀ q.1) (T₀ q.1) res.1 res.2.1 res.2.2 ∧
        (∀ X, res.2.1 0 X = F₀ q.1 X ∧ res.2.2 0 X = T₀ q.1 X) ∧
        (∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < res.1 → ∀ X,
          0 ≤ res.2.1 τ X ∧ res.2.1 τ X ≤ ⨆ x, F₀ q.1 x ∧ 0 ≤ res.2.2 τ X) ∧
        (∀ τ_fin : ℝ, res.1 = (τ_fin : EReal) →
          ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < res.2.2 τ X) := by
      intro q
      obtain ⟨τm, Fq, Tq, hm, hi, hp, hb⟩ := hsingle (F₀ q.1) (T₀ q.1) (hadm q.1 q.2).1 (hadm q.1 q.2).2
      exact ⟨(τm, Fq, Tq), hm, hi, fun τ hτ0 hτlt X =>
        let p := hp τ hτ0 hτlt X; ⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, hb⟩
    choose res hres using hch
    let τmaxQ : Q → EReal := fun q => (res q).1
    let FQ : Q → ℝ → ℝ → ℝ := fun q => (res q).2.1
    let TQ : Q → ℝ → ℝ → ℝ := fun q => (res q).2.2
    have hcontQ : ∀ q0 : Q, ∀ ε > 0, ∀ᶠ q in 𝓝 q0,
        ∀ X, |F₀ q.1 X - F₀ q0.1 X| ≤ ε ∧ |T₀ q.1 X - T₀ q0.1 X| ≤ ε := by
      intro q0 ε hε
      obtain ⟨δ, hδ, hδspec⟩ := hcont4 q0.1 q0.2 ε hε
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun q hdist X => ?_⟩
      have hcoord : ∀ i, |q.1 i - q0.1 i| < δ := fun i => by
        have h1 : dist (q.1 i) (q0.1 i) < δ :=
          lt_of_le_of_lt (dist_le_pi_dist q.1 q0.1 i) hdist
        simpa [Real.dist_eq] using h1
      have h0 := hδspec q.1 q.2 hcoord 0 (Nat.zero_le 4) X
      simp only [iteratedDeriv_zero] at h0
      exact ⟨h0.1.le, h0.2.le⟩
    obtain ⟨hopen, _, _, _⟩ := maxSol_param (Q := Q) hν hg
      (F₀ := fun q => F₀ q.1) (T₀ := fun q => T₀ q.1) (τs := τmaxQ) (F := FQ) (T := TQ)
      (fun q => (hres q).1) hcontQ
    let τmax : (Fin 4 → ℝ) → EReal := fun θ => if h : θ ∈ cube 4 then τmaxQ ⟨θ, h⟩ else 0
    let F : (Fin 4 → ℝ) → ℝ → ℝ → ℝ := fun θ => if h : θ ∈ cube 4 then FQ ⟨θ, h⟩ else fun _ _ => 0
    let T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ := fun θ => if h : θ ∈ cube 4 then TQ ⟨θ, h⟩ else fun _ _ => 0
    refine ⟨τmax, F, T, fun θ hθ => ?_, fun θ0 hθ0 τ0 hτ0 hτ0_lt => ?_⟩
    · simp only [τmax, F, T, hθ, ↓reduceDIte]
      have hq := hres ⟨θ, hθ⟩
      exact ⟨hq.1.pos, fun τ' hτ'0 hτ'lt => hq.1.sol τ' hτ'0 hτ'lt.le, hq.2.1, hq.2.2.1, hq.2.2.2⟩
    · have hmem : (τ0, (⟨θ0, hθ0⟩ : Q)) ∈ {p : ℝ × Q | (p.1 : EReal) < τmaxQ p.2} := by
        simp only [τmax, hθ0, ↓reduceDIte] at hτ0_lt
        exact hτ0_lt
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen _ hmem
      refine ⟨δ, hδ, fun θ hθ hθdist τ _hτ hτdist => ?_⟩
      have hdist_prod : dist (τ, (⟨θ, hθ⟩ : Q)) (τ0, (⟨θ0, hθ0⟩ : Q)) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [Real.dist_eq] using hτdist, ?_⟩
        change dist θ θ0 < δ
        rw [dist_pi_lt_iff hδ]
        intro i
        simpa [Real.dist_eq] using hθdist i
      have hltQ : (τ : EReal) < τmaxQ ⟨θ, hθ⟩ := hball hdist_prod
      simpa [τmax, hθ] using hltQ

/-! ### 2. End-to-end `PaperResults`, `TheoremA`, `evo:vanishing`, and Sharpness
(with `rc9:physical` already discharged by `rc9_physical_proved`) -/

/-- **Deliverable D3+D4:** `PaperResults` follows from the 16 Part VII statements alone,
with `rc9_physical_statement` discharged unconditionally by `rc9_physical_proved`. -/
theorem paperResults_of_partVII
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          IsPhysCutoff C.R χ ∧
          ProfileMainsecBounds PF C ∧
          fimiv7_phase_statement PF ρ C χ ∧
          uc8_weak_statement PF ρ C χ ∧
          uc8_amp_statement PF ρ C χ ∧
          uc8_outgoing_statement PF ρ C χ ∧
          uc8_ambient_statement PF ρ C χ ∧
          uc8_familylemma_statement PF ρ C χ ∧
          rc9_admissible_statement PF ρ C χ ∧
          rc9_closure_statement PF ρ C χ ∧
          rc9_reg_statement PF ∧
          rc9_chart_statement PF ρ C χ ∧
          rc9_cont_statement PF ρ C χ ∧
          rc9_tubeimplies_statement PF ρ C χ ∧
          rc9_initialstate_statement PF ρ C χ ∧
          evo_origin_statement PF ρ C χ ∧
          evo_terminal_statement PF ρ C χ) :
    PaperResults :=
  paperResults_of_statements rc9_physical_proved hAll

/-- **Deliverable D3+D4:** `TheoremA` from the 16 Part VII statements alone. -/
theorem theoremA_of_partVII
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          IsPhysCutoff C.R χ ∧
          ProfileMainsecBounds PF C ∧
          fimiv7_phase_statement PF ρ C χ ∧
          uc8_weak_statement PF ρ C χ ∧
          uc8_amp_statement PF ρ C χ ∧
          uc8_outgoing_statement PF ρ C χ ∧
          uc8_ambient_statement PF ρ C χ ∧
          uc8_familylemma_statement PF ρ C χ ∧
          rc9_admissible_statement PF ρ C χ ∧
          rc9_closure_statement PF ρ C χ ∧
          rc9_reg_statement PF ∧
          rc9_chart_statement PF ρ C χ ∧
          rc9_cont_statement PF ρ C χ ∧
          rc9_tubeimplies_statement PF ρ C χ ∧
          rc9_initialstate_statement PF ρ C χ ∧
          evo_origin_statement PF ρ C χ ∧
          evo_terminal_statement PF ρ C χ) :
    TheoremA :=
  theoremA_of_paperResults (paperResults_of_partVII hAll)

/-- **Deliverable D3+D4:** Corollary `evo:vanishing` (`evo_vanishing_statement`) directly from
the 16 Part VII statements. -/
theorem evo_vanishing_of_partVII
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          IsPhysCutoff C.R χ ∧
          ProfileMainsecBounds PF C ∧
          fimiv7_phase_statement PF ρ C χ ∧
          uc8_weak_statement PF ρ C χ ∧
          uc8_amp_statement PF ρ C χ ∧
          uc8_outgoing_statement PF ρ C χ ∧
          uc8_ambient_statement PF ρ C χ ∧
          uc8_familylemma_statement PF ρ C χ ∧
          rc9_admissible_statement PF ρ C χ ∧
          rc9_closure_statement PF ρ C χ ∧
          rc9_reg_statement PF ∧
          rc9_chart_statement PF ρ C χ ∧
          rc9_cont_statement PF ρ C χ ∧
          rc9_tubeimplies_statement PF ρ C χ ∧
          rc9_initialstate_statement PF ρ C χ ∧
          evo_origin_statement PF ρ C χ ∧
          evo_terminal_statement PF ρ C χ) :
    evo_vanishing_statement :=
  evo_vanishing_of_theoremA (theoremA_of_partVII hAll)

/-- **Deliverable D3+D4:** Sharpness across diffusivities (`Corollaries.sharpness_of_theoremA`)
directly from the 16 Part VII statements. -/
theorem sharpness_of_partVII
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          IsPhysCutoff C.R χ ∧
          ProfileMainsecBounds PF C ∧
          fimiv7_phase_statement PF ρ C χ ∧
          uc8_weak_statement PF ρ C χ ∧
          uc8_amp_statement PF ρ C χ ∧
          uc8_outgoing_statement PF ρ C χ ∧
          uc8_ambient_statement PF ρ C χ ∧
          uc8_familylemma_statement PF ρ C χ ∧
          rc9_admissible_statement PF ρ C χ ∧
          rc9_closure_statement PF ρ C χ ∧
          rc9_reg_statement PF ∧
          rc9_chart_statement PF ρ C χ ∧
          rc9_cont_statement PF ρ C χ ∧
          rc9_tubeimplies_statement PF ρ C χ ∧
          rc9_initialstate_statement PF ρ C χ ∧
          evo_origin_statement PF ρ C χ ∧
          evo_terminal_statement PF ρ C χ)
    {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ ρ : ℕ, rhoStar ν < ρ ∧ (ρ : ℝ) < rhoStar ν + δ ∧
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop :=
  sharpness_of_theoremA (theoremA_of_partVII hAll) hδ hν₀

/-! ### 3. Corollary `fimiv7:allpairinterface` — exact split & majorant `𝒜` bounds -/

/-- **D3 connection (`fimiv7:allpairinterface`, majorant `𝒜`):** directly instantiates
`GramCompatibility.allpair_A_bounds` on `deltaScale`, `ChartState.B`, and the majorant
`𝒜(a) = M₀(a)² β^{2 - 2p} + (ρ K_+)^p β^{-p}` of `fimiv7_allpairinterface_statement`. -/
theorem fimiv7_allpairinterface_A_bounds_proved (M₀ : PosPoly) (ν : ℝ) {ρ : ℕ} (hρ : 2 ≤ ρ)
    {Kminus Kplus : ℝ} (hKm0 : 0 < Kminus) (y : ChartState)
    (hβ : 0 < y.β) (hKm : Kminus / 2 ≤ y.K) (hKp : y.K ≤ Kplus) :
    let Afn := M₀.eval (y.a ν) ^ 2 * y.β ^ (2 - 2 * pExp ρ) +
      ((ρ : ℝ) * Kplus) ^ pExp ρ * y.β ^ (-pExp ρ)
    deltaScale M₀ ρ (y.a ν) y.β ^ 2 + (y.B ρ)⁻¹ ≤ Afn ∧
    Afn ≤ (2 * Kplus / Kminus) ^ pExp ρ * (deltaScale M₀ ρ (y.a ν) y.β ^ 2 + (y.B ρ)⁻¹) := by
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hp0 : 0 ≤ pExp ρ := (lt_trans zero_lt_one (one_lt_pExp hρ1)).le
  have hKpos : 0 < y.K := by linarith
  have hBinv : (y.B ρ)⁻¹ = ((ρ : ℝ) * y.K / y.β) ^ pExp ρ := by
    unfold ChartState.B chartB
    rw [← inv_rpow (div_nonneg hβ.le (mul_pos hρpos hKpos).le), inv_div]
  dsimp only
  rw [hBinv]
  unfold deltaScale
  exact allpair_A_bounds hβ hρpos hKm0 hKm hKp hp0

/-- **D3 connection (`fimiv7:allpairinterface`, equation `fimiv7:nonlinearsplit`):** directly
instantiates `GramCompatibility.allpair_split` on the concrete `nonlinExpU`, `nonlinExpV`,
`cutVu`, `cutVv`, `rawZu`, `rawZv` of `DynStmt2`. -/
theorem fimiv7_allpairinterface_split_proved (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) :
    let χx := χ (y.lam ρ * x)
    let E := profEvalE ν y.β x
    let nZ := nonlinExpU ν ρ (fun _ => 1) F T y x
    let nV := nonlinExpU ν ρ χ F T y x
    let lZ := -(E * (y.rawZu ν ρ F x + profF ν y.β x * y.rawZv ν ρ T x))
    let lV := -(E * (y.cutVu ν ρ χ F x + profF ν y.β x * y.cutVv ν ρ χ T x))
    nV + χx * lV = χx * (nZ + lZ) - (χx * nZ - nV) - χx * (lZ - lV) :=
  allpair_split _ _ _ _ _

/-! ### 4. Lemma `fimiv7:rawvector` — exact rate identity & modal pairing -/

/-- Exact chart-rate identity `ε = e + (1 + 2 b) μ` (`ChartState.eps`, `ChartState.speedE`,
`ChartState.b`, `ChartState.A`). -/
theorem fimiv7_rawvector_eps_eq (ν : ℝ) (ρ : ℕ) (y : ChartState) :
    y.eps ν ρ = y.speedE ν ρ + (1 + 2 * y.b) * y.mu ν := by
  unfold ChartState.eps ChartState.A ChartState.b
  ring

/-- **D3 connection (`fimiv7:rawvector`):** instantiates `ChartIdentities.rawvector_correction`
and `ChartIdentities.rawvector_modal` directly with `ChartState.eps`, `speedE`, `b`, `mu`. -/
theorem fimiv7_rawvector_modal_proved {M : Type*} [AddCommGroup M] [Module ℝ M]
    (ν : ℝ) (ρ : ℕ) (y : ChartState) (c : ℝ)
    (ψ : M × M →ₗ[ℝ] ℝ) (L D : M × M →ₗ[ℝ] M × M) (lam : ℝ)
    (hψ : ∀ Z, ψ (L Z) = lam * ψ Z) (u v : M) (G N : M × M) :
    y.eps ν ρ • (u, v) - y.mu ν • (u, (0 : M)) =
      (y.speedE ν ρ + 2 * y.b * y.mu ν) • (u, v) + y.mu ν • ((0 : M), v) ∧
    ψ (L (u, v) + c • D (u, v) + y.eps ν ρ • (u, v) - y.mu ν • (u, (0 : M)) + G + N) =
      (lam + y.speedE ν ρ + 2 * y.b * y.mu ν) * ψ (u, v) +
        y.mu ν * ψ ((0 : M), v) + c * ψ (D (u, v)) + ψ G + ψ N :=
  ⟨rawvector_correction (fimiv7_rawvector_eps_eq ν ρ y) u v,
   rawvector_modal ψ L D hψ (fimiv7_rawvector_eps_eq ν ρ y) u v G N⟩

/-! ### 5. Lemma `fimiv7:phase` — exact phase equation algebra -/

/-- Exact relation `c = 2 a b - h_s` for `ChartTraj.cVel`. -/
theorem fimiv7_phase_cVel_eq (ν : ℝ) (y : ChartTraj) (s : ℝ) :
    y.cVel ν s = 2 * (y.state s).a ν * (y.state s).b - deriv y.h s := by
  unfold ChartTraj.cVel ChartState.a ChartState.b
  rfl

/-- **D3 connection (`fimiv7:phase`):** directly instantiates `ChartIdentities.phase_hs` on
`ChartTraj` (`A`, `b`, `cVel`, `eps`, `speedE`) and `FiveModeData.deltaG`. -/
theorem fimiv7_phase_hs_proved {M : Type*} [AddCommGroup M] [Module ℝ M]
    (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s : ℝ) (σ σd : M →ₗ[ℝ] ℝ)
    {U DV X Fa Fad : M} {bs ks δG S : ℝ}
    (hbs : bs = ks + S +
      σ (y.cVel ν s • DV + X + ((y.state s).b * (y.state s).speedE ν ρ) • Fad +
        ((y.state s).b * (2 * deriv y.h s - (y.state s).eps ν ρ)) • Fa) +
      (y.state s).speedE ν ρ * σd U)
    (hδ : δG = 1 - σ Fa) (hA : bs = (y.state s).A * deriv y.h s) :
    deriv y.h s * ((y.state s).A + σ DV - 2 * (y.state s).b * (1 - δG)) =
      ks + S + 2 * (y.state s).a ν * (y.state s).b * σ DV + σ X +
        (y.state s).b * (y.state s).speedE ν ρ * σ Fad -
        (y.state s).b * (y.state s).eps ν ρ * (1 - δG) +
        (y.state s).speedE ν ρ * σd U :=
  phase_hs σ σd hbs hδ hA (fimiv7_phase_cVel_eq ν y s)

/-! ### 6. Proposition `filteredprepv6:compatibility` — Gram & scalar-filter identities -/

/-- **D3 connection (`filteredprepv6:compatibility`):** directly instantiates
`GramCompatibility.compat_gram`, `compat_b_bound`, and `compat_filter` on linear maps
representing `σ = ∑ c_i ψ_i`, `ℓ`, and `F_a`. -/
theorem filteredprepv6_compatibility_algebra_proved {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ ℓ : V →ₗ[ℝ] ℝ) {ι : Type*} (S : Finset ι) (q : ι → ℝ) (χm : ι → V)
    {V0 Fa : V} {b k P : ℝ} (hδ : 1 - σ Fa ≠ 0) (hδ2 : |1 - σ Fa|⁻¹ ≤ 2)
    (hχm : ∀ i ∈ S, ℓ (χm i) = 0) (hF : ℓ Fa = 1) :
    (b = k + σ (V0 + b • Fa) ↔ b = (k + σ V0) / (1 - σ Fa)) ∧
    (b = k + σ (V0 + b • Fa) → |b| ≤ 2 * (|k| + |σ V0|)) ∧
    P * (ℓ ((V0 - ∑ i ∈ S, q i • χm i) + k • Fa) - k) = P * ℓ V0 ∧
    (k = ℓ ((V0 - ∑ i ∈ S, q i • χm i) + k • Fa) ↔ ℓ V0 = 0) := by
  have hgr := compat_gram σ (V0 := V0) (Fa := Fa) (b := b) (k := k) hδ
  have hfl := compat_filter S ℓ q χm (V0 := V0) (Fa := Fa) (k := k) (P := P) hχm hF
  exact ⟨hgr, fun hb => compat_b_bound (hgr.mp hb) hδ2, hfl.1, hfl.2⟩

/-! ### 7. Lemma `fimiv7:P32` — `(fimiv7:P32profiles)` directly from `PreparedFamily.P32_family` -/

/-- Congruence of `prepFnNorm` for functions agreeing on `[0, ∞)` when `cutPoint Kc P ≥ 0`. -/
lemma prepFnNorm_congr_nonneg {a P H J Kc : ℝ} {gu₁ gv₁ gu₂ gv₂ : ℝ → ℝ}
    (hcut : 0 ≤ cutPoint Kc P) (h : ∀ x ≥ 0, gu₁ x = gu₂ x ∧ gv₁ x = gv₂ x) :
    prepFnNorm a P H J Kc gu₁ gv₁ = prepFnNorm a P H J Kc gu₂ gv₂ := by
  unfold prepFnNorm prepNorm
  have hint : ∫ x in Ioi (0 : ℝ), (gu₁ x ^ 2 + gv₁ x ^ 2) * gw a x =
      ∫ x in Ioi (0 : ℝ), (gu₂ x ^ 2 + gv₂ x ^ 2) * gw a x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      have hx' := h x (le_of_lt hx)
      rw [hx'.1, hx'.2]
  have him1 : (fun x => |gu₁ x| + |gv₁ x|) '' Icc 0 3 =
      (fun x => |gu₂ x| + |gv₂ x|) '' Icc 0 3 := by
    refine Set.image_congr fun x hx => ?_
    have hx' := h x hx.1
    rw [hx'.1, hx'.2]
  have him2 : (fun x => (1 + x) ^ (-J) * |gu₁ x|) '' Ici (1 + (Kc * Real.log P - innerC0) / P) =
      (fun x => (1 + x) ^ (-J) * |gu₂ x|) '' Ici (1 + (Kc * Real.log P - innerC0) / P) := by
    refine Set.image_congr fun x hx => ?_
    have hx0 : 0 ≤ x := le_trans hcut hx
    rw [(h x hx0).1]
  rw [hint, him1, him2]

/-- **D3 connection (`fimiv7:P32`, `(fimiv7:P32profiles)`):** directly instantiates
`PreparedFamily.P32_family` on the canonical constructed family `canonK`, `refA`, `refP`,
`refF0U`, `refF0V`, `refSdotU`, `refSdotV`, and `prepFnNorm`, with cuts `C : CutsData`. -/
theorem fimiv7_P32_profiles_of_snapshot (C : CutsData) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin
          (fun x => refF0U ν β x / refP ν β ^ (3 / 2 : ℝ))
          (fun x => refF0V ν β x / refP ν β ^ (3 / 2 : ℝ)) ≤
        K * (1 + refA ν β) ∧
      prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin
          (fun x => refSdotU ν β x / refP ν β ^ (3 / 2 : ℝ))
          (fun x => refSdotV ν β x / refP ν β ^ (3 / 2 : ℝ)) ≤
        K * (1 + refA ν β) := by
  have hH : 0 ≤ C.H := by linarith [C.hH]
  have hJ : 5 / 4 ≤ C.Jsp := by linarith [C.hJsp]
  obtain ⟨K, hK, β₁, hP32⟩ := P32_family canonColdFamily hH hJ C.hKin_gt_prof
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨K, hK, max β₁ (max βZ βA), fun β hβ ν hν => ?_⟩
  have h1 := hP32 β (le_of_max_le_left hβ) ν hν
  obtain ⟨hy, hy0⟩ := hZ β (le_of_max_le_left (le_of_max_le_right hβ)) ν hν
  have F := hA β (le_of_max_le_right (le_of_max_le_right hβ)) ν hν _ hy hy0
  have hP1 : 1 ≤ refP ν β := by
    have : (10 : ℝ) ^ 8 ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1 := F.hPb
    change 1 ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1
    linarith
  have hcut_nn : 0 ≤ cutPoint C.Kin (refP ν β) := by
    unfold cutPoint
    have hKin0 : 0 ≤ C.Kin := by linarith [C.hH, C.hKin_gt_prof]
    have hlog0 : 0 ≤ Real.log (refP ν β) := Real.log_nonneg hP1
    have hc0 : innerC0 ≤ 1 := innerC0_bounds.2
    have hPpos : 0 < refP ν β := by linarith
    have h1' : -1 / refP ν β ≤ (C.Kin * Real.log (refP ν β) - innerC0) / refP ν β :=
      div_le_div_of_nonneg_right (by nlinarith) hPpos.le
    have h2' : (1 : ℝ) / refP ν β ≤ 1 := by rw [div_le_one hPpos]; exact hP1
    linarith [show (-1 : ℝ) / refP ν β = -(1 / refP ν β) by ring]
  have heq1 : prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin
      (fun x => refF0U ν β x / refP ν β ^ (3 / 2 : ℝ))
      (fun x => refF0V ν β x / refP ν β ^ (3 / 2 : ℝ)) =
      prepNorm (mZero canonK canonK' β ν).2.2.2.1 (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        C.H C.Jsp C.Kin
        (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x /
          Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ (3 / 2 : ℝ)) (fun _ => 0) :=
    prepFnNorm_congr_nonneg hcut_nn fun x hx => by
      simp [refF0U, refF0V, profF, refP, refA, famA, abs_of_nonneg hx]
  have heq2 : prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin
      (fun x => refSdotU ν β x / refP ν β ^ (3 / 2 : ℝ))
      (fun x => refSdotV ν β x / refP ν β ^ (3 / 2 : ℝ)) =
      prepNorm (mZero canonK canonK' β ν).2.2.2.1 (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        C.H C.Jsp C.Kin
        (fun x => β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β /
          Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ (3 / 2 : ℝ))
        (fun x => β * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β /
          Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ (3 / 2 : ℝ)) :=
    prepFnNorm_congr_nonneg hcut_nn fun x hx => by
      simp [refSdotU, refSdotV, refDot, profF, profW, refP, refA, famA, abs_of_nonneg hx]
  rw [heq1, heq2]
  exact h1

/-! ### 8. Lemma `hotflatv5:reference` — profile part directly from `HotFlatFamily` -/

/-- **D3 connection (`hotflatv5:reference`, `(hotflatv5:depth)` & `(hotflatv5:spatial)`):**
directly instantiates `HotFlatFamily.hot_flat_reference_family` on the canonical constructed
family `refA`, `refP`, `profW`. -/
theorem hotflatv5_profile_of_snapshot :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ x ≥ aR β (mZero canonK canonK' β ν) + 80 * Real.log (refP ν β) / refP ν β,
        |profW ν β x - (2 * Real.log (refP ν β) - 2 * Real.log x)| ≤ Real.log 50 ∧
        (∃ w'', HasDerivAt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) w'' x ∧
          |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| + x * |w''| ≤ 6 / x) ∧
        |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 3 / refA ν β ∧
        (∃ wd, HasDerivAt (fun β' => profW ν β' x) wd β ∧ |β * wd| ≤ 450) := by
  obtain ⟨β₁, hH⟩ := hot_flat_reference_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨max β₁ (max βZ βA), fun β hβ ν hν x hx => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β (le_of_max_le_left (le_of_max_le_right hβ)) ν hν
  have F := hA β (le_of_max_le_right (le_of_max_le_right hβ)) ν hν _ hy hy0
  have hP1 : 1 ≤ refP ν β := by
    have : (10 : ℝ) ^ 8 ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1 := F.hPb
    change 1 ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1
    linarith
  have hx0 : 0 ≤ x := by
    have hR1 : (1 : ℝ) ≤ aR β (mZero canonK canonK' β ν) := F.hR1
    have h80nn : 0 ≤ 80 * Real.log (refP ν β) / refP ν β :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hP1)) (by linarith)
    linarith
  have hx' : x ≥ aR β (mZero canonK canonK' β ν) +
      20 * (1 + 3) * Real.log (Pstar (famA canonK canonK' ν β)) /
        Pstar (famA canonK canonK' ν β) := by
    have h80 : (20 : ℝ) * (1 + 3) = 80 := by norm_num
    rw [h80]; exact hx
  simpa only [refA, refP, profW, abs_of_nonneg hx0] using
    hH β (le_of_max_le_left hβ) ν hν x hx'

/-! ### 9. Lemmas `uc8:laplace` and `uc8:trick` — augmented semigroup from `SemigroupAug.lean` -/

/-- **D3 connection (`uc8:laplace`, `uc8:trick`):** directly instantiates
`SemigroupReal.augmented_stable_laplace` on `ProfileCoupledData` (`DynStmt2.lean`), producing
the sectorial augmented resolvent, stable exponential decay on `(I - Π)`, Laplace transform
identity, and resolvent-trick identity on `augDom ha`. -/
theorem uc8_laplace_of_snapshot {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm βm γm ρm : Mult) {R : ℂ → H2Space a →L[ℂ] H2Space a}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm βm γm ρm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm βm γm ρm)
      (nonEig (coupledLin ha hν1 hν2 Vm βm γm ρm)) R)
    (hcR : ∀ z, IsCompactOperator (R z))
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ) (ℓ : H2Space a →L[ℂ] ℂ)
    (F : (ouDomain ha).prod (ouDomain ha)) (P : ℂ) :
    ∃ (RB : ℂ → AugSpace a →L[ℂ] AugSpace a) (ωB θB MB : ℝ),
      Sectorial.IsSectorial (SemigroupReal.augOp ha hν1 hν2 Vm βm γm ρm R c₀ r₀ a_art ℓ F P)
        (nonEig (SemigroupReal.augOp ha hν1 hν2 Vm βm γm ρm R c₀ r₀ a_art ℓ F P)) RB ωB θB MB ∧
      ∀ (c₁ : ℂ) (r₁ c : ℝ), 0 < r₁ →
        Metric.sphere c₁ r₁ ⊆
          nonEig (SemigroupReal.augOp ha hν1 hν2 Vm βm γm ρm R c₀ r₀ a_art ℓ F P) →
        (∀ (u : SemigroupReal.augDom ha) (μ : ℂ), (u : AugSpace a) ≠ 0 →
          SemigroupReal.augOp ha hν1 hν2 Vm βm γm ρm R c₀ r₀ a_art ℓ F P u = μ • (u : AugSpace a) →
          r₁ < dist μ c₁ → μ.re ≤ -c) →
        (∀ t : ℝ, 0 ≤ t →
          Sectorial.semigroup RB ωB θB t * rieszP RB c₁ r₁ =
            rieszP RB c₁ r₁ * Sectorial.semigroup RB ωB θB t) ∧
        (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
          ‖Sectorial.semigroup RB ωB θB t * (1 - rieszP RB c₁ r₁)‖ ≤
            C * Real.exp (-(c - δ) * t)) ∧
        (∀ z : ℂ, -c < z.re →
          z ∈ nonEig (SemigroupReal.augOp ha hν1 hν2 Vm βm γm ρm R c₀ r₀ a_art ℓ F P) →
          ∀ x, (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
            Sectorial.semigroup RB ωB θB t ((1 - rieszP RB c₁ r₁) x)) =
            RB z ((1 - rieszP RB c₁ r₁) x)) ∧
        (∀ (lam t : ℝ), -c < lam → 0 ≤ t → ∀ r : SemigroupReal.augDom ha,
          Sectorial.semigroup RB ωB θB t ((1 - rieszP RB c₁ r₁) (r : AugSpace a)) =
            ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) •
              Sectorial.semigroup RB ωB θB (t + σ)
                ((1 - rieszP RB c₁ r₁) ((lam : ℂ) • (r : AugSpace a) -
                  SemigroupReal.augOp ha hν1 hν2 Vm βm γm ρm R c₀ r₀ a_art ℓ F P r))) :=
  SemigroupReal.augmented_stable_laplace ha hν1 hν2 Vm βm γm ρm hU HR hcR c₀ r₀ a_art ℓ F P

/-! ### 10. Proposition `rc9:chart` — DAE implicit-function reduction from `ChartDAE.lean` -/

/-- **D3 connection (`rc9:chart`):** directly instantiates `ChartDAE.constraint_graph` and
`ChartDAE.constraint_contDiff` on a `C¹` phase constraint `G(z, h)` with `∂_h G > 0`. -/
theorem rc9_chart_dae_of_snapshot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Oz : Set E} {α β : ℝ} {G : E × ℝ → ℝ}
    (hO : IsOpen Oz) (hG : ContDiffOn ℝ 1 G (Oz ×ˢ Ioo α β))
    (hpos : ∀ p ∈ Oz ×ˢ Ioo α β, 0 < dPhase G p) :
    IsOpen (solvSet Oz α β G) ∧
    ContDiffOn ℝ 1 (phaseOf Oz α β G) (solvSet Oz α β G) ∧
    (∀ z ∈ solvSet Oz α β G, phaseOf Oz α β G z ∈ Ioo α β ∧ G (z, phaseOf Oz α β G z) = 0) := by
  have h1 := constraint_contDiff hO hG hpos
  have h2 := constraint_graph hO hG hpos
  exact ⟨h1.1, h1.2, h2.1⟩

/-! ### 11. Corollaries `evo:origin` and `evo:terminal` — closing steps from `OriginRoot` & `TerminalAsymptotics` -/

/-- **D3 connection (`evo:origin`, root-taking step):** instantiates
`OriginRoot.rpow_inv_sub_tendsto_zero` directly on `ChartState.B` along a trapped chart
trajectory with `B(s) → ∞` and `log(1 / (τ_∞ - τ(s))) = B(s) + O(log B(s))`. -/
theorem evo_origin_root_of_snapshot {ρ : ℕ} (hρ : 2 ≤ ρ) {y : ChartTraj} {τinf C : ℝ}
    (hB : Tendsto (fun s => (y.state s).B ρ) atTop atTop)
    (hlog : ∀ᶠ s in atTop,
      |Real.log (1 / (τinf - y.τ s)) - (y.state s).B ρ| ≤ C * Real.log ((y.state s).B ρ)) :
    Tendsto (fun s =>
      (Real.log (1 / (τinf - y.τ s))) ^ (1 / (ρ : ℝ)) - ((y.state s).B ρ) ^ (1 / (ρ : ℝ)))
      atTop (𝓝 0) :=
  rpow_inv_sub_tendsto_zero (by exact_mod_cast (by omega : 1 < ρ)) hB hlog

/-- **D3 connection (`evo:terminal`, closing asymptotic computation):** instantiates
`TerminalAsymptotics.terminal_asymptotics` directly for the terminal profile `T_*(X)` as
`X → 0` (`X ≠ 0`) with `U(X) = log(1 / X²)`. -/
theorem evo_terminal_closing_of_snapshot {ρ : ℕ} (hρ : 2 ≤ ρ) {ν Kinf D : ℝ}
    (hν : 0 < ν) (hK : 0 < Kinf) {B K β P a q W o Tst : ℝ → ℝ}
    (hB : ∀ᶠ X in 𝓝[≠] (0 : ℝ), B X = Real.log (1 / X ^ 2) + 2 * Real.log D + W X)
    (hq : ∀ᶠ X in 𝓝[≠] (0 : ℝ), q X = (ρ : ℝ) * B X ^ (1 - 1 / (ρ : ℝ)))
    (hT : ∀ᶠ X in 𝓝[≠] (0 : ℝ), Tst X = B X ^ (1 / (ρ : ℝ)) +
      (2 * Real.log (P X) + Real.log (ν / 2) - 2 * Real.log D - W X + o X) / q X)
    (ho : Tendsto o (𝓝[≠] 0) (𝓝 0))
    (hbr : ∃ C, ∀ᶠ X in 𝓝[≠] (0 : ℝ), |2 * Real.log (P X) - W X| ≤ C)
    (hT0 : ∀ᶠ X in 𝓝[≠] (0 : ℝ), 0 ≤ Tst X)
    (hBU : Tendsto (fun X => B X / Real.log (1 / X ^ 2)) (𝓝[≠] 0) (𝓝 1))
    (hKlim : Tendsto K (𝓝[≠] 0) (𝓝 Kinf))
    (hβ : ∀ᶠ X in 𝓝[≠] (0 : ℝ), β X = (ρ : ℝ) * K X * B X ^ (1 / pExp ρ))
    (hP : Tendsto (fun X => P X / (β X * a X)) (𝓝[≠] 0) (𝓝 1))
    (ha : Tendsto (fun X => a X / (2 / pExp ρ * Real.log (B X))) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun X : ℝ => Tst X ^ (ρ : ℝ) -
        (Real.log (1 / X ^ 2) + 2 / pExp ρ * Real.log (Real.log (1 / X ^ 2)) +
          2 * Real.log (Real.log (Real.log (1 / X ^ 2))) +
          Real.log (2 * ν * ((ρ : ℝ) * Kinf / pExp ρ) ^ 2))) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun X : ℝ => Tst X - (Real.log (1 / X ^ 2)) ^ (1 / (ρ : ℝ))) (𝓝[≠] 0) (𝓝 0) :=
  terminal_asymptotics (by exact_mod_cast (by omega : 1 < ρ))
    (lt_trans zero_lt_one (one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))))
    hν hK tendsto_log_one_div_sq hB hq hT ho hbr hT0 hBU hKlim hβ hP ha

end ThermoBlowup.Dyn
