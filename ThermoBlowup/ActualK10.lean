/-
Copyright (c) 2026. All rights reserved.

# Track A, File 10: All-Pair Frozen Convolutions and Modal Coefficient Differences
(`allpairv4:theorem`, `allpairv4:unnormalized`, `modalpairv4:theorem`)

Instantiates all three results of Sections `allpairv4` and `modalpairv4` (`paper.txt` lines
20632–20935; Track A Item 9) on the constructed family `hF : ColdFamily K K'` along any slow
locally-AC profile path `a : I → [a₀, ∞)` satisfying `allpairv4:speed`, acting on the literal
named actual physical sources (`Actual.normVec*`, `Actual.srcVec*`, `Actual.diffMS`, `Actual.diffMA`)
via the actual frozen reduced (`Actual.Kord`) and full artificial (`Actual.KordFull`) kernels
(which restrict identically to `Actual.Kprep`/`Actual.KprepFull` on `𝒢_s` and to
`Actual.Kburn`/`Actual.KburnFull` on burning inputs `C_{r,s} X_s`).

Every headline theorem obeys Rule 5 of `COMMON.md`: all existential binders are strictly constants
or proofs, keeping ONLY the paper's genuinely conditional path/amplitude hypotheses (`allpairv4:speed`,
admissible `𝒜`, measurable `h` with `‖h t‖ ≤ B 𝒜 (a t)`).
-/
import ThermoBlowup.ActualK8
import ThermoBlowup.Canon6b
import ThermoBlowup.FuelCommonProfile

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal Classical

namespace ThermoBlowup.Actual

/-! ### Section 0: Named Parameter Inverse, Actual Source Vectors, and Modal Differences -/

section NamedAllPair

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical inverse `a ↦ β(a)` of the strictly increasing tail of `β ↦ famA K K' ν β`
(returning `1` outside the strictly monotone tail image). -/
noncomputable def betaOfA (ν a_val : ℝ) : ℝ := by
  classical
  exact if h : ∃ β : ℝ, 0 < β ∧ famA K K' ν β = a_val ∧ StrictMonoOn (famA K K' ν) (Ici β) then
    h.choose
  else 1

/-- Unnormalized actual geometric and modal source vectors at parameter `β_t`, viewed in the
output Gaussian space `X2Space (famA K K' ν β_s)` (`X_s²`). -/
noncomputable def srcVecDFa (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcDFa_u K K' ν βt) (srcDFa_v K K' ν βt)

noncomputable def srcVecDG (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcDG_u K K' ν βt) (srcDG_v K K' ν βt)

noncomputable def srcVecFaDot (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcFaDot_u K K' ν βt) (srcFaDot_v K K' ν βt)

noncomputable def srcVecDMS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcDMS_u K K' ν βt) (srcDMS_v K K' ν βt)

noncomputable def srcVecDMA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcDMA_u K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt)

noncomputable def srcVecDWS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcDWS_u K K' ν βt) (srcDWS_v K K' ν βt)

noncomputable def srcVecDWA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcDWA_u K K' ν N₀ βt) (srcDWA_v K K' ν N₀ βt)

noncomputable def srcVecMS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcMS_u K K' ν βt) (srcMS_v K K' ν βt)

noncomputable def srcVecMA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs) (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt)

/-- Normalized actual geometric and modal source vectors (`DF_a/P_t²`, `DG/P_t²`, `Ḟ_a/P_t²`,
`DM_i/P_t`, `Dφ̇_i/P_t`, `M_i/√P_t`) in the output space `X2Space (famA K K' ν β_s)`. -/
noncomputable def normVecDFa (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcDFa_u K K' ν βt x / famP K K' ν βt ^ 2)
    (fun x => srcDFa_v K K' ν βt x / famP K K' ν βt ^ 2)

noncomputable def normVecDG (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcDG_u K K' ν βt x / famP K K' ν βt ^ 2)
    (fun x => srcDG_v K K' ν βt x / famP K K' ν βt ^ 2)

noncomputable def normVecFaDot (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcFaDot_u K K' ν βt x / famP K K' ν βt ^ 2)
    (fun x => srcFaDot_v K K' ν βt x / famP K K' ν βt ^ 2)

noncomputable def normVecDMS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcDMS_u K K' ν βt x / famP K K' ν βt)
    (fun x => srcDMS_v K K' ν βt x / famP K K' ν βt)

noncomputable def normVecDMA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcDMA_u K K' ν N₀ βt x / famP K K' ν βt)
    (fun x => srcDMA_v K K' ν N₀ βt x / famP K K' ν βt)

noncomputable def normVecDWS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcDWS_u K K' ν βt x / famP K K' ν βt)
    (fun x => srcDWS_v K K' ν βt x / famP K K' ν βt)

noncomputable def normVecDWA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcDWA_u K K' ν N₀ βt x / famP K K' ν βt)
    (fun x => srcDWA_v K K' ν N₀ βt x / famP K K' ν βt)

noncomputable def normVecMS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcMS_u K K' ν βt x / √(famP K K' ν βt))
    (fun x => srcMS_v K K' ν βt x / √(famP K K' ν βt))

noncomputable def normVecMA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (fun x => srcMA_u K K' ν N₀ βt x / √(famP K K' ν βt))
    (fun x => srcMA_v K K' ν N₀ βt x / √(famP K K' ν βt))

/-- Pointwise physical components of the modal coefficient difference `(𝓛_t - 𝓛_s) M(t)`
(where the second spatial derivatives `ν u''`, `v''` cancel identically). -/
noncomputable def diffM_u (ν βs βt : ℝ) (mu mv dmu : ℝ → ℝ) (x : ℝ) : ℝ :=
  let as := famA K K' ν βs
  let at' := famA K K' ν βt
  let μs := famMu K K' ν βs
  let μt := famMu K K' ν βt
  let Es := profE K K' βs ν (mZero K K' βs ν) x
  let Et := profE K K' βt ν (mZero K K' βt ν) x
  let Fs := Es * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
  let Ft := Et * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
  (at' - as) * dmu x + (μt - μs) * mu x - (Et - Es) * mu x - (Ft - Fs) * mv x

noncomputable def diffM_v (ν βs βt : ℝ) (mu mv dmv : ℝ → ℝ) (x : ℝ) : ℝ :=
  let as := famA K K' ν βs
  let at' := famA K K' ν βt
  let Es := profE K K' βs ν (mZero K K' βs ν) x
  let Et := profE K K' βt ν (mZero K K' βt ν) x
  let Fs := Es * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
  let Ft := Et * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
  (at' - as) * dmv x + ν⁻¹ * ((Et - Es) * mu x + (Ft - Fs) * mv x)

/-- Actual modal coefficient difference `(𝓛_t - 𝓛_s) M_s(t)` in the output space `X_s²`. -/
noncomputable def diffMS (ν βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (diffM_u K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_u K K' ν βt))
    (diffM_v K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_v K K' ν βt))

/-- Actual modal coefficient difference `(𝓛_t - 𝓛_s) M_amp(t)` in the output space `X_s²`. -/
noncomputable def diffMA (ν N₀ βs βt : ℝ) : X2Space (famA K K' ν βs) :=
  pairToX2 (famA K K' ν βs)
    (diffM_u K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_u K K' ν N₀ βt))
    (diffM_v K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt))

/-- Explicit mixed reaction source `h_{t,s} ∈ X_s` for `M_s(t)` (coinciding with `Canon.hMixedS`
on nearby pairs). -/
noncomputable def hMixedS_at (ν βs βt : ℝ) : XSpace (famA K K' ν βs) :=
  let Es := profE K K' βs ν (mZero K K' βs ν)
  let Et := profE K K' βt ν (mZero K K' βt ν)
  let Fs := fun x => Es x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
  let Ft := fun x => Et x * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
  R10.toLpOU (famA K K' ν βs) (fun x =>
    (((Et x - Es x) / √(Es x) : ℝ) : ℂ) * (srcMS_u K K' ν βt x : ℂ) +
    (((Ft x - Fs x) / √(Es x) : ℝ) : ℂ) * (srcMS_v K K' ν βt x : ℂ))

/-- Explicit mixed reaction source `h_{t,s} ∈ X_s` for `M_amp(t)` (coinciding with `Canon.hMixedA`
on nearby pairs). -/
noncomputable def hMixedA_at (ν N₀ βs βt : ℝ) : XSpace (famA K K' ν βs) :=
  let Es := profE K K' βs ν (mZero K K' βs ν)
  let Et := profE K K' βt ν (mZero K K' βt ν)
  let Fs := fun x => Es x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
  let Ft := fun x => Et x * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
  R10.toLpOU (famA K K' ν βs) (fun x =>
    (((Et x - Es x) / √(Es x) : ℝ) : ℂ) * (srcMA_u K K' ν N₀ βt x : ℂ) +
    (((Ft x - Fs x) / √(Es x) : ℝ) : ℂ) * (srcMA_v K K' ν N₀ βt x : ℂ))

end NamedAllPair

/-! ### Section 1: Parameter Inverse `betaOfA` and Monomial Admissibility (`allpairv4:monomial`) -/

section ParameterInverse

variable {K K' : ℝ → ℝ → ℝ}

/-- Uniqueness of `betaOfA` on any strictly monotone tail `Ici β_mono` (`β_mono > 0`). -/
lemma betaOfA_famA {ν β_mono β : ℝ} (hβm0 : 0 < β_mono)
    (hmono : StrictMonoOn (famA K K' ν) (Ici β_mono)) (hβ : β_mono ≤ β) :
    betaOfA K K' ν (famA K K' ν β) = β := by
  classical
  have hβ0 : 0 < β := lt_of_lt_of_le hβm0 hβ
  have hex : ∃ β' : ℝ, 0 < β' ∧ famA K K' ν β' = famA K K' ν β ∧
      StrictMonoOn (famA K K' ν) (Ici β') :=
    ⟨β, hβ0, rfl, hmono.mono (Ici_subset_Ici.mpr hβ)⟩
  unfold betaOfA
  rw [dite_eq_left hex]
  set β' := hex.choose
  obtain ⟨_, hEq, hmono'⟩ := hex.choose_spec
  rcases lt_trichotomy β' β with hlt | heq | hgt
  · exact absurd hEq (hmono' (le_refl β') hlt.le hlt).ne
  · exact heq
  · exact absurd hEq.symm (hmono hβ (hβ.trans hgt.le) hgt).ne

/-- Global inverse properties of `betaOfA` on the constructed family `hF : ColdFamily K K'`:
bijection, continuity, `log β` and `μ` Lipschitz bounds, and `C¹` monomial admissibility. -/
lemma betaOfA_family_props (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ∃ β_inv > 0,
      StrictMonoOn (famA K K' ν) (Ici β_inv) ∧
      ContinuousOn (famA K K' ν) (Ici β_inv) ∧
      (∀ β ≥ β_inv, betaOfA K K' ν (famA K K' ν β) = β) ∧
      (∀ a_val ≥ famA K K' ν β_inv,
        β_inv ≤ betaOfA K K' ν a_val ∧ famA K K' ν (betaOfA K K' ν a_val) = a_val) ∧
      StrictMonoOn (betaOfA K K' ν) (Ici (famA K K' ν β_inv)) ∧
      ContinuousOn (betaOfA K K' ν) (Ici (famA K K' ν β_inv)) ∧
      (∀ a₁ a₂ : ℝ, famA K K' ν β_inv ≤ a₁ → famA K K' ν β_inv ≤ a₂ →
        |Real.log (betaOfA K K' ν a₂) - Real.log (betaOfA K K' ν a₁)| ≤ (5 / 9) * |a₂ - a₁|) ∧
      (∀ a₁ a₂ : ℝ, famA K K' ν β_inv ≤ a₁ → famA K K' ν β_inv ≤ a₂ → |a₂ - a₁| ≤ 1 →
        |famMu K K' ν (betaOfA K K' ν a₂) - famMu K K' ν (betaOfA K K' ν a₁)| ≤
          (25 / 9) * Real.exp (25 / 9) * famMu K K' ν (betaOfA K K' ν a₁) * |a₂ - a₁|) ∧
      (∀ a_val ≥ famA K K' ν β_inv,
        0 < famMu K K' ν (betaOfA K K' ν a_val) ∧ famMu K K' ν (betaOfA K K' ν a_val) ≤ 1) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨βG, hβG0, hFG⟩ := fixedCut_global hF
  obtain ⟨βC, hC1⟩ := fixedCut_C1 hF
  obtain ⟨βL, hLg⟩ := family_a_mu_large hF 10 (μ₀ := 1) one_pos
  set β_inv : ℝ := max (max βG βC) (max βL 1)
  have hβ0 : 0 < β_inv := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hβG : βG ≤ β_inv := (le_max_left _ _).trans (le_max_left _ _)
  have hβC : βC ≤ β_inv := (le_max_right _ _).trans (le_max_left _ _)
  have hβL : βL ≤ β_inv := (le_max_left _ _).trans (le_max_right _ _)
  have hmono : StrictMonoOn (famA K K' ν) (Ici β_inv) :=
    (hFG ν hνI).1.mono (Ici_subset_Ici.mpr hβG)
  have hcont : ContinuousOn (famA K K' ν) (Ici β_inv) := fun β hβ => by
    obtain ⟨_, _, _, _, ha_d, _⟩ := hC1 β (hβC.trans hβ) ν hνI
    exact ha_d.continuousAt.continuousWithinAt
  have hleft : ∀ β ≥ β_inv, betaOfA K K' ν (famA K K' ν β) = β := fun β hβ =>
    betaOfA_famA hβ0 hmono hβ
  have hsurj : ∀ a_val ≥ famA K K' ν β_inv, ∃ β ≥ β_inv, famA K K' ν β = a_val := by
    intro a_val ha_val
    obtain ⟨β_hi, hβ_hi⟩ := Filter.eventually_atTop.mp
      ((famA_tendsto_atTop hF hνI).eventually_ge_atTop a_val)
    let β_r : ℝ := max β_inv β_hi
    have hlo_le : β_inv ≤ β_r := le_max_left _ _
    have hhi_a : a_val ≤ famA K K' ν β_r := hβ_hi β_r (le_max_right _ _)
    have hmem : a_val ∈ Icc (famA K K' ν β_inv) (famA K K' ν β_r) := ⟨ha_val, hhi_a⟩
    obtain ⟨β, hβ_Icc, hβ_eq⟩ := intermediate_value_Icc hlo_le
      (hcont.mono (fun x hx => hx.1)) hmem
    exact ⟨β, hβ_Icc.1, hβ_eq⟩
  have hright : ∀ a_val ≥ famA K K' ν β_inv,
      β_inv ≤ betaOfA K K' ν a_val ∧ famA K K' ν (betaOfA K K' ν a_val) = a_val := fun a_val ha => by
    obtain ⟨β, hβ, hEq⟩ := hsurj a_val ha
    rw [← hEq, hleft β hβ]; exact ⟨hβ, rfl⟩
  have hmono_inv : StrictMonoOn (betaOfA K K' ν) (Ici (famA K K' ν β_inv)) := by
    intro a₁ ha₁ a₂ ha₂ hlt
    obtain ⟨hb1, he1⟩ := hright a₁ ha₁
    obtain ⟨hb2, he2⟩ := hright a₂ ha₂
    by_contra hnot
    push Not at hnot
    have hle := hmono.monotoneOn hb2 hb1 hnot
    rw [he1, he2] at hle
    linarith
  have hcont_inv : ContinuousOn (betaOfA K K' ν) (Ici (famA K K' ν β_inv)) := by
    intro a_val ha_val
    obtain ⟨hβ_ge, hβ_eq⟩ := hright a_val ha_val
    have hopen : ContinuousWithinAt (betaOfA K K' ν) (Ici (famA K K' ν β_inv)) a_val := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let β_r : ℝ := betaOfA K K' ν a_val + ε / 2
      have hlt_r : betaOfA K K' ν a_val < β_r := by dsimp only [β_r]; linarith
      have ha_lt_r : a_val < famA K K' ν β_r := by
        rw [← hβ_eq]; exact hmono hβ_ge (hβ_ge.trans hlt_r.le) hlt_r
      by_cases h_eq : a_val = famA K K' ν β_inv
      · refine ⟨famA K K' ν β_r - a_val, by linarith, fun x hx hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hx_le_r : x < famA K K' ν β_r := by linarith [(abs_lt.mp hdist).2]
        have h1 : betaOfA K K' ν a_val ≤ betaOfA K K' ν x :=
          hmono_inv.monotoneOn ha_val hx (by rw [h_eq]; exact hx)
        have h2 : betaOfA K K' ν x < β_r := by
          rw [← hleft β_r (hβ_ge.trans hlt_r.le)]
          exact hmono_inv hx (le_of_lt (lt_of_le_of_lt ha_val ha_lt_r)) hx_le_r
        rw [abs_of_nonneg (by linarith)]; dsimp only [β_r] at h2; linarith
      · have hgt : β_inv < betaOfA K K' ν a_val := lt_of_le_of_ne hβ_ge (fun h => h_eq (by rw [← hβ_eq, ← h]))
        let β_l : ℝ := max β_inv (betaOfA K K' ν a_val - ε / 2)
        have hβl_ge : β_inv ≤ β_l := le_max_left _ _
        have hlt_l : β_l < betaOfA K K' ν a_val := max_lt hgt (by linarith)
        have ha_gt_l : famA K K' ν β_l < a_val := by
          rw [← hβ_eq]; exact hmono hβl_ge hβ_ge hlt_l
        refine ⟨min (a_val - famA K K' ν β_l) (famA K K' ν β_r - a_val),
          lt_min (by linarith) (by linarith), fun x hx hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hx_gt : famA K K' ν β_l < x := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1; linarith
        have hx_lt : x < famA K K' ν β_r := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2; linarith
        have hb_gt : β_l < betaOfA K K' ν x := by
          rw [← hleft β_l hβl_ge]
          exact hmono_inv (hmono.monotoneOn (mem_Ici.mpr le_rfl) hβl_ge hβl_ge) hx hx_gt
        have hb_lt : betaOfA K K' ν x < β_r := by
          rw [← hleft β_r (hβ_ge.trans hlt_r.le)]
          exact hmono_inv hx (le_of_lt (lt_of_le_of_lt ha_val ha_lt_r)) hx_lt
        have hb_ge_sub : betaOfA K K' ν a_val - ε / 2 < betaOfA K K' ν x :=
          lt_of_le_of_lt (le_max_right _ _) hb_gt
        rw [abs_lt]; dsimp only [β_r] at hb_lt; constructor <;> linarith
    exact hopen
  have hlog_lip : ∀ a₁ a₂ : ℝ, famA K K' ν β_inv ≤ a₁ → famA K K' ν β_inv ≤ a₂ →
      |Real.log (betaOfA K K' ν a₂) - Real.log (betaOfA K K' ν a₁)| ≤ (5 / 9) * |a₂ - a₁| := by
    intro a₁ a₂ ha₁ ha₂
    obtain ⟨hb1, he1⟩ := hright a₁ ha₁
    obtain ⟨hb2, he2⟩ := hright a₂ ha₂
    have h1_pos : 0 < betaOfA K K' ν a₁ := lt_of_lt_of_le hβ0 hb1
    have h2_pos : 0 < betaOfA K K' ν a₂ := lt_of_lt_of_le hβ0 hb2
    set b₁ := Real.log (betaOfA K K' ν a₁)
    set b₂ := Real.log (betaOfA K K' ν a₂)
    have hsub : ∀ x y : ℝ, Real.log β_inv ≤ x → x ≤ y →
        (9 / 5) * (y - x) ≤ famA K K' ν (Real.exp y) - famA K K' ν (Real.exp x) := by
      intro x y hx hxy
      have hm := sub_le_sub_of_hasDerivAt_le (φ := fun s => (9 / 5) * s) (φ' := fun _ => 9 / 5)
        (ψ := fun s => famA K K' ν (Real.exp s)) (ψ' := fun s => deriv (fun u => famA K K' ν (Real.exp u)) s)
        hxy (fun s _ => by simpa using (hasDerivAt_id s).const_mul (9 / 5 : ℝ))
        (fun s hs => by
          have hs_β : β_inv ≤ Real.exp s := by
            have := Real.exp_le_exp.mpr (hx.trans hs.1); rwa [Real.exp_log hβ0] at this
          obtain ⟨a', _, _, _, ha_d, _⟩ := hC1 (Real.exp s) (hβC.trans hs_β) ν hνI
          have hd : HasDerivAt (fun u => famA K K' ν (Real.exp u)) (a' * Real.exp s) s :=
            ha_d.comp s (Real.hasDerivAt_exp s)
          rw [hd.deriv]; exact hd)
        (fun s hs => by
          have hs_β : β_inv ≤ Real.exp s := by
            have := Real.exp_le_exp.mpr (hx.trans hs.1); rwa [Real.exp_log hβ0] at this
          obtain ⟨a', _, _, _, ha_d, ha_lo, _⟩ := hC1 (Real.exp s) (hβC.trans hs_β) ν hνI
          have hd : HasDerivAt (fun u => famA K K' ν (Real.exp u)) (a' * Real.exp s) s :=
            ha_d.comp s (Real.hasDerivAt_exp s)
          rw [hd.deriv]; linarith)
      linarith
    have h95 : (9 / 5) * |b₂ - b₁| ≤ |a₂ - a₁| := by
      rcases le_total b₁ b₂ with hle | hle
      · have h := hsub b₁ b₂ (Real.log_le_log hβ0 hb1) hle
        rw [Real.exp_log h1_pos, Real.exp_log h2_pos, he1, he2] at h
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h
      · have h := hsub b₂ b₁ (Real.log_le_log hβ0 hb2) hle
        rw [Real.exp_log h1_pos, Real.exp_log h2_pos, he1, he2] at h
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    linarith
  have hmu_lip : ∀ a₁ a₂ : ℝ, famA K K' ν β_inv ≤ a₁ → famA K K' ν β_inv ≤ a₂ → |a₂ - a₁| ≤ 1 →
      |famMu K K' ν (betaOfA K K' ν a₂) - famMu K K' ν (betaOfA K K' ν a₁)| ≤
        (25 / 9) * Real.exp (25 / 9) * famMu K K' ν (betaOfA K K' ν a₁) * |a₂ - a₁| := by
    intro a₁ a₂ ha₁ ha₂ hdiff
    obtain ⟨hb1, _⟩ := hright a₁ ha₁
    obtain ⟨hb2, _⟩ := hright a₂ ha₂
    have hlog_m : |Real.log (famMu K K' ν (betaOfA K K' ν a₂)) -
        Real.log (famMu K K' ν (betaOfA K K' ν a₁))| ≤ (25 / 9) * |a₂ - a₁| := by
      have h1 := ((hFG ν hνI).2 _ _ (hβG.trans hb1) (hβG.trans hb2)).1
      change |Real.log (famMu K K' ν (betaOfA K K' ν a₂)) -
        Real.log (famMu K K' ν (betaOfA K K' ν a₁))| ≤
          5 * |Real.log (betaOfA K K' ν a₂) - Real.log (betaOfA K K' ν a₁)| at h1
      have h2 := hlog_lip a₁ a₂ ha₁ ha₂
      linarith
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hμ1_pos, _⟩ := hC1 _ (hβC.trans hb1) ν hνI
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hμ2_pos, _⟩ := hC1 _ (hβC.trans hb2) ν hνI
    change 0 < famMu K K' ν (betaOfA K K' ν a₁) at hμ1_pos
    change 0 < famMu K K' ν (betaOfA K K' ν a₂) at hμ2_pos
    set u := Real.log (famMu K K' ν (betaOfA K K' ν a₂)) - Real.log (famMu K K' ν (betaOfA K K' ν a₁))
    have hu_bd : |u| ≤ 25 / 9 := hlog_m.trans (by nlinarith)
    have hexp_u : famMu K K' ν (betaOfA K K' ν a₂) = famMu K K' ν (betaOfA K K' ν a₁) * Real.exp u := by
      rw [show u = Real.log (famMu K K' ν (betaOfA K K' ν a₂) / famMu K K' ν (betaOfA K K' ν a₁)) from
          (Real.log_div hμ2_pos.ne' hμ1_pos.ne').symm,
        Real.exp_log (div_pos hμ2_pos hμ1_pos)]
      field_simp [hμ1_pos.ne']
    have hexp_sub : |Real.exp u - 1| ≤ Real.exp |u| * |u| := by
      have h1 := Real.abs_exp_sub_one_le (x := u)
      rcases le_total 0 u with hu0 | hu0
      · have hle : Real.exp u - 1 ≤ Real.exp u * u := by
          have h := Real.add_one_le_exp (-u)
          have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
          rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0)), abs_of_nonneg hu0]
        exact hle
      · have hle : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu0)), abs_of_nonpos hu0]
        have hge1 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
        nlinarith
    rw [hexp_u, show famMu K K' ν (betaOfA K K' ν a₁) * Real.exp u - famMu K K' ν (betaOfA K K' ν a₁) =
        famMu K K' ν (betaOfA K K' ν a₁) * (Real.exp u - 1) by ring, abs_mul, abs_of_pos hμ1_pos]
    calc famMu K K' ν (betaOfA K K' ν a₁) * |Real.exp u - 1|
        ≤ famMu K K' ν (betaOfA K K' ν a₁) * (Real.exp |u| * |u|) :=
          mul_le_mul_of_nonneg_left hexp_sub hμ1_pos.le
      _ ≤ famMu K K' ν (betaOfA K K' ν a₁) * (Real.exp (25 / 9) * ((25 / 9) * |a₂ - a₁|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.exp_le_exp.mpr hu_bd) hlog_m (abs_nonneg _) (Real.exp_pos _).le) hμ1_pos.le
      _ = (25 / 9) * Real.exp (25 / 9) * famMu K K' ν (betaOfA K K' ν a₁) * |a₂ - a₁| := by ring
  have hmu_01 : ∀ a_val ≥ famA K K' ν β_inv,
      0 < famMu K K' ν (betaOfA K K' ν a_val) ∧ famMu K K' ν (betaOfA K K' ν a_val) ≤ 1 := by
    intro a_val ha_val
    obtain ⟨hb, _⟩ := hright a_val ha_val
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hμ_pos, _⟩ := hC1 _ (hβC.trans hb) ν hνI
    have hμ_le := (hLg _ (hβL.trans hb) ν hνI).2
    exact hμ_le
  exact ⟨β_inv, hβ0, hmono, hcont, hleft, hright, hmono_inv, hcont_inv, hlog_lip, hmu_lip, hmu_01⟩

/-- **Unconditional `allpairv4:monomial` admissibility as a global `C¹` positive function on `ℝ`**:
for every real triple `(r, m, n)`, the actual family monomial
`a_val ↦ P_*(a_val)^r * μ(β(a_val))^m * a_val^n` is strictly positive and differentiable on
`[a_mon, ∞)` with `|∂_a log 𝒜| ≤ (5/3)|r| + (25/9)|m| + (11/9)|n|`, and admits a global `C¹`
positive extension `𝒜_ext : ℝ → ℝ` agreeing with it on `[a_mon, ∞)` and satisfying
`|𝒜_ext' x / 𝒜_ext x| ≤ C_A` EVERYWHERE on `ℝ`. -/
lemma monomial_admissible_actual (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (r m n : ℝ) :
    let C_A : ℝ := (5 / 3) * |r| + (25 / 9) * |m| + (11 / 9) * |n|
    ∃ a_mon : ℝ, 10 ≤ a_mon ∧
      ∃ (𝒜_ext 𝒜_ext' : ℝ → ℝ),
        (∀ x ≥ a_mon, 𝒜_ext x =
          Pstar x ^ r * famMu K K' ν (betaOfA K K' ν x) ^ m * x ^ n) ∧
        (∀ x, 0 < 𝒜_ext x) ∧
        (∀ x, HasDerivAt 𝒜_ext (𝒜_ext' x) x) ∧
        (∀ x, |𝒜_ext' x / 𝒜_ext x| ≤ C_A) := by
  intro C_A
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨β_inv, hβ0, hmono, hcont, hleft, hright, hmono_inv, hcont_inv, _, _, _⟩ :=
    betaOfA_family_props hF hν1 hν2
  obtain ⟨βC, hC1⟩ := fixedCut_C1 hF
  obtain ⟨βA, hA_asm⟩ := asm_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  set β₁ : ℝ := max (max β_inv βC) (max (max βA βZ) 1)
  have hβ1_inv : β_inv ≤ β₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hβ1_C : βC ≤ β₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hβ1_A : βA ≤ β₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβ1_Z : βZ ≤ β₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβ1_0 : 0 < β₁ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  set a_mon : ℝ := famA K K' ν (β₁ + 1)
  have ha_mon_ge : 10 ≤ a_mon := by
    obtain ⟨hy, hy0⟩ := hZ (β₁ + 1) (by linarith) ν hνI
    have Fa := hA_asm (β₁ + 1) (by linarith) ν hνI _ hy hy0
    have : 50000 ≤ a_mon := Fa.ha
    linarith
  have ha_mon_gt_inv : famA K K' ν β_inv < a_mon :=
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith)
  -- Local derivative of `betaOfA` and `𝒜_raw` on `Ioi (famA β₁)`
  let 𝒜_raw : ℝ → ℝ := fun x => Pstar x ^ r * famMu K K' ν (betaOfA K K' ν x) ^ m * x ^ n
  have hraw_deriv : ∀ x ≥ a_mon,
      0 < 𝒜_raw x ∧ ∃ D : ℝ, HasDerivAt 𝒜_raw D x ∧ |D / 𝒜_raw x| ≤ C_A := by
    intro x hx
    have hx_inv : famA K K' ν β_inv ≤ x := (le_of_lt ha_mon_gt_inv).trans hx
    obtain ⟨hb_inv, hfa_eq⟩ := hright x hx_inv
    set βx := betaOfA K K' ν x
    have hβx_ge : β₁ + 1 ≤ βx := by
      rw [← hleft (β₁ + 1) (by linarith)]
      exact hmono_inv.monotoneOn (le_of_lt ha_mon_gt_inv) hx_inv hx
    have hβx_0 : 0 < βx := by linarith
    obtain ⟨a', _, μ', P', ha_d, ha_lo, ha_hi, _, _, hμ_d, hμ_bd, hμ_pos, hP_d, hP_bd, hP_pos⟩ :=
      hC1 βx (by linarith) ν hνI
    have ha'_pos : 0 < a' := by nlinarith
    -- Derivative of `betaOfA` at `x`: inverse function theorem on `Ioi (famA β₁)`
    have hβ_contAt : ContinuousAt (betaOfA K K' ν) x :=
      hcont_inv.continuousAt (Ici_mem_nhds (lt_of_lt_of_le ha_mon_gt_inv hx))
    have hfa_left_ev : ∀ᶠ y in 𝓝 x, famA K K' ν (betaOfA K K' ν y) = y := by
      filter_upwards [Ici_mem_nhds (lt_of_lt_of_le ha_mon_gt_inv hx)] with y hy
      exact (hright y hy).2
    have hβ_deriv : HasDerivAt (betaOfA K K' ν) a'⁻¹ x :=
      HasDerivAt.of_local_left_inverse hβ_contAt ha_d ha'_pos.ne' hfa_left_ev
    -- Chain rule for `μ(betaOfA x)` and `Pstar(famA(betaOfA x)) = Pstar x`
    change HasDerivAt (famMu K K' ν) μ' βx at hμ_d
    change HasDerivAt (fun β => Pstar (famA K K' ν β)) P' βx at hP_d
    have hμ_comp : HasDerivAt (fun y => famMu K K' ν (betaOfA K K' ν y)) (μ' * a'⁻¹) x := by
      convert hμ_d.comp x hβ_deriv; rfl
    have hP_comp : HasDerivAt Pstar (P' * a'⁻¹) x := by
      have h1 : HasDerivAt (fun y => Pstar (famA K K' ν (betaOfA K K' ν y))) (P' * a'⁻¹) x := by
        convert hP_d.comp x hβ_deriv; rfl
      exact h1.congr_of_eventuallyEq (hfa_left_ev.mono fun y hy => congrArg Pstar hy.symm)
    have hx_pos : 0 < x := by linarith
    have hx_ge1 : 1 ≤ x := by linarith
    have hPx_pos : 0 < Pstar x := Pstar_pos hx_pos
    change 0 < famMu K K' ν βx at hμ_pos
    have hA_pos : 0 < 𝒜_raw x :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hPx_pos r) (Real.rpow_pos_of_pos hμ_pos m))
        (Real.rpow_pos_of_pos hx_pos n)
    have hd1 := hP_comp.rpow_const (p := r) (Or.inl hPx_pos.ne')
    have hd2 := hμ_comp.rpow_const (p := m) (Or.inl hμ_pos.ne')
    have hd3 := (hasDerivAt_id' x).rpow_const (p := n) (Or.inl hx_pos.ne')
    have hprod := (hd1.fun_mul hd2).fun_mul hd3
    refine ⟨hA_pos, _, hprod, ?_⟩
    rw [show ((P' * a'⁻¹ * r * Pstar x ^ (r - 1) * famMu K K' ν (betaOfA K K' ν x) ^ m +
          Pstar x ^ r * (μ' * a'⁻¹ * m * famMu K K' ν (betaOfA K K' ν x) ^ (m - 1))) * x ^ n +
        Pstar x ^ r * famMu K K' ν (betaOfA K K' ν x) ^ m * (1 * n * x ^ (n - 1))) / 𝒜_raw x =
        r * ((βx * P' / Pstar x) / (βx * a')) + m * ((βx * μ' / famMu K K' ν βx) / (βx * a')) +
        n * (1 / x) by
      change ((P' * a'⁻¹ * r * Pstar x ^ (r - 1) * famMu K K' ν βx ^ m +
          Pstar x ^ r * (μ' * a'⁻¹ * m * famMu K K' ν βx ^ (m - 1))) * x ^ n +
        Pstar x ^ r * famMu K K' ν βx ^ m * (1 * n * x ^ (n - 1))) /
        (Pstar x ^ r * famMu K K' ν βx ^ m * x ^ n) = _
      rw [Real.rpow_sub_one hPx_pos.ne', Real.rpow_sub_one hμ_pos.ne', Real.rpow_sub_one hx_pos.ne']
      have hPr : Pstar x ^ r ≠ 0 := (Real.rpow_pos_of_pos hPx_pos r).ne'
      have hμm : famMu K K' ν βx ^ m ≠ 0 := (Real.rpow_pos_of_pos hμ_pos m).ne'
      have hxn : x ^ n ≠ 0 := (Real.rpow_pos_of_pos hx_pos n).ne'
      field_simp [hPx_pos.ne', hμ_pos.ne', hx_pos.ne', hPr, hμm, hxn, ha'_pos.ne', hβx_0.ne']]
    have hP_r : |(βx * P' / Pstar x) / (βx * a')| ≤ 5 / 3 := by
      rw [abs_div, abs_div, abs_of_pos hPx_pos, abs_of_pos (show 0 < βx * a' by linarith)]
      have h1 : |βx * P'| / Pstar x ≤ 3 := (div_le_iff₀ hPx_pos).mpr (by rw [← hfa_eq]; exact hP_bd)
      calc |βx * P'| / Pstar x / (βx * a') ≤ 3 / (9 / 5) :=
            div_le_div₀ (by norm_num) h1 (by norm_num) ha_lo
        _ = 5 / 3 := by norm_num
    have hμ_r : |(βx * μ' / famMu K K' ν βx) / (βx * a')| ≤ 25 / 9 := by
      rw [abs_div, abs_div, abs_of_pos hμ_pos, abs_of_pos (show 0 < βx * a' by linarith)]
      have h1 : |βx * μ'| / famMu K K' ν βx ≤ 5 := (div_le_iff₀ hμ_pos).mpr hμ_bd
      calc |βx * μ'| / famMu K K' ν βx / (βx * a') ≤ 5 / (9 / 5) :=
            div_le_div₀ (by norm_num) h1 (by norm_num) ha_lo
        _ = 25 / 9 := by norm_num
    have hx_r : |1 / x| ≤ 11 / 9 := by
      rw [abs_of_pos (by positivity)]; rw [div_le_iff₀ hx_pos]; linarith
    calc |r * ((βx * P' / Pstar x) / (βx * a')) + m * ((βx * μ' / famMu K K' ν βx) / (βx * a')) +
            n * (1 / x)|
        ≤ |r * ((βx * P' / Pstar x) / (βx * a')) + m * ((βx * μ' / famMu K K' ν βx) / (βx * a'))| +
            |n * (1 / x)| := abs_add_le _ _
      _ ≤ |r * ((βx * P' / Pstar x) / (βx * a'))| + |m * ((βx * μ' / famMu K K' ν βx) / (βx * a'))| +
            |n * (1 / x)| := add_le_add (abs_add_le _ _) le_rfl
      _ = |r| * |(βx * P' / Pstar x) / (βx * a')| + |m| * |(βx * μ' / famMu K K' ν βx) / (βx * a')| +
            |n| * |1 / x| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |r| * (5 / 3) + |m| * (25 / 9) + |n| * (11 / 9) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP_r (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hμ_r (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hx_r (abs_nonneg _))
      _ = C_A := by dsimp only [C_A]; ring
  -- Glue smoothly below `a_mon` using exponential matching at `a_mon`
  obtain ⟨hA0_pos, D₀, hD₀_hd, hD₀_bd⟩ := hraw_deriv a_mon le_rfl
  let d₀ : ℝ := D₀ / 𝒜_raw a_mon
  let 𝒜_ext : ℝ → ℝ := fun x =>
    if a_mon ≤ x then 𝒜_raw x else 𝒜_raw a_mon * Real.exp (d₀ * (x - a_mon))
  let 𝒜_ext' : ℝ → ℝ := fun x =>
    if a_mon ≤ x then deriv 𝒜_raw x else 𝒜_raw a_mon * Real.exp (d₀ * (x - a_mon)) * d₀
  refine ⟨a_mon, ha_mon_ge, 𝒜_ext, 𝒜_ext', fun x hx => by simp only [𝒜_ext, hx, ↓reduceIte, 𝒜_raw],
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hx : a_mon ≤ x
    · simp only [𝒜_ext, hx, ↓reduceIte]; exact (hraw_deriv x hx).1
    · simp only [𝒜_ext, hx, ↓reduceIte]; positivity
  · rcases lt_trichotomy x a_mon with hlt | rfl | hgt
    · have h1 : HasDerivAt (fun y => 𝒜_raw a_mon * Real.exp (d₀ * (y - a_mon)))
          (𝒜_raw a_mon * (Real.exp (d₀ * (x - a_mon)) * (d₀ * 1))) x :=
        ((((hasDerivAt_id x).sub_const a_mon).const_mul d₀).exp).const_mul _
      have hev : 𝒜_ext =ᶠ[𝓝 x] fun y => 𝒜_raw a_mon * Real.exp (d₀ * (y - a_mon)) := by
        filter_upwards [gt_mem_nhds hlt] with y hy; simp only [𝒜_ext, not_le.mpr hy, ↓reduceIte]
      refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [𝒜_ext', not_le.mpr hlt, ↓reduceIte]; ring
    · have hright_d : HasDerivWithinAt 𝒜_ext D₀ (Ici a_mon) a_mon :=
        hD₀_hd.hasDerivWithinAt.congr (fun y hy => by simp only [𝒜_ext, mem_Ici.mp hy, ↓reduceIte])
          (by simp only [𝒜_ext, le_rfl, ↓reduceIte])
      have hleft_d : HasDerivWithinAt 𝒜_ext D₀ (Iic a_mon) a_mon := by
        have h1 : HasDerivAt (fun y => 𝒜_raw a_mon * Real.exp (d₀ * (y - a_mon)))
            (𝒜_raw a_mon * (Real.exp (d₀ * (a_mon - a_mon)) * (d₀ * 1))) a_mon :=
          ((((hasDerivAt_id' a_mon).sub_const a_mon).const_mul d₀).exp).const_mul _
        have h1' : HasDerivAt (fun y => 𝒜_raw a_mon * Real.exp (d₀ * (y - a_mon))) D₀ a_mon := by
          refine h1.congr_deriv ?_
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one, one_mul, d₀]
          exact mul_div_cancel₀ D₀ hA0_pos.ne'
        refine h1'.hasDerivWithinAt.congr (fun y hy => ?_)
          (by simp only [𝒜_ext, le_rfl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one])
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hlt
        · simp only [𝒜_ext, le_rfl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one]
        · simp only [𝒜_ext, not_le.mpr hlt, ↓reduceIte]
      have hu := hleft_d.union hright_d
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      simpa only [𝒜_ext', le_rfl, ↓reduceIte, hD₀_hd.deriv] using hu
    · obtain ⟨_, D, hD_hd, _⟩ := hraw_deriv x hgt.le
      have hev : 𝒜_ext =ᶠ[𝓝 x] 𝒜_raw := by
        filter_upwards [lt_mem_nhds hgt] with y hy; simp only [𝒜_ext, hy.le, ↓reduceIte]
      simpa only [𝒜_ext', hgt.le, ↓reduceIte, hD_hd.deriv] using hD_hd.congr_of_eventuallyEq hev
  · by_cases hx : a_mon ≤ x
    · simp only [𝒜_ext, 𝒜_ext', hx, ↓reduceIte]
      obtain ⟨_, D, hD_hd, hD_bd⟩ := hraw_deriv x hx
      rwa [hD_hd.deriv]
    · simp only [𝒜_ext, 𝒜_ext', hx, ↓reduceIte]
      have he0 : 𝒜_raw a_mon * Real.exp (d₀ * (x - a_mon)) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ d₀ he0]; exact hD₀_bd

end ParameterInverse

/-! ### Section 2: Exact Kernel Restriction Identities & Prepared Algebra -/

section KernelRestrictions

variable {K K' : ℝ → ℝ → ℝ}

/-- Exact restriction of `Actual.Kord` (at rate `P_b`) to `GSpace`: `(Kord τ).comp embG = Kprep τ`. -/
lemma Kord_comp_embG {ν β M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hKord : IsInvFourierCont (fun η => Mord K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I))
      (Kord K K' ν β M ω (famP K K' ν β))) (τ : ℝ) :
    (Kord K K' ν β M ω (famP K K' ν β) τ).comp (embG K K' ν β H J Kg) =
      Kprep K K' ν β M H J Kg ω τ := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  let compR : (X2Space a →L[ℂ] YSpace a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] YSpace a P M) :=
    (ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (YSpace a P M)).flip
      (embG K K' ν β H J Kg)
  obtain ⟨_, h1⟩ := invFourierCont_comp_clm compR
    (M := fun η => Mord K K' ν β M ω P ((η : ℂ) * I))
    ⟨Kord K K' ν β M ω P, hKord⟩
  exact (congrFun h1 τ).symm

/-- Exact restriction of `Actual.Kord` (at rate `P_b`) to `burnOp`: `(Kord τ).comp burnOp = Kburn τ`. -/
lemma Kord_comp_burnOp {ν β M : ℝ} {ω : ℝ → ℝ}
    (hKord : IsInvFourierCont (fun η => Mord K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I))
      (Kord K K' ν β M ω (famP K K' ν β))) (τ : ℝ) :
    (Kord K K' ν β M ω (famP K K' ν β) τ).comp (burnOp K K' ν β) =
      Kburn K K' ν β M ω τ := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  let compR : (X2Space a →L[ℂ] YSpace a P M) →L[ℂ] (XSpace a →L[ℂ] YSpace a P M) :=
    (ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (YSpace a P M)).flip
      (burnOp K K' ν β)
  obtain ⟨_, h1⟩ := invFourierCont_comp_clm compR
    (M := fun η => Mord K K' ν β M ω P ((η : ℂ) * I))
    ⟨Kord K K' ν β M ω P, hKord⟩
  exact (congrFun h1 τ).symm

/-- Exact restriction of `Actual.KordFull` (at rate `ϖ`) to `GSpace`:
`(KordFull ϖ τ).comp embG = KprepFull ϖ τ`. -/
lemma KordFull_comp_embG {ν β M H J Kg ϖ : ℝ} {ω : ℝ → ℝ}
    (hKord : IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordFull K K' ν β M ω ϖ)) (τ : ℝ) :
    (KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J Kg) =
      KprepFull K K' ν β M H J Kg ω ϖ τ := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  let compR : (X2Space a →L[ℂ] YSpace a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] YSpace a P M) :=
    (ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (YSpace a P M)).flip
      (embG K K' ν β H J Kg)
  obtain ⟨_, h1⟩ := invFourierCont_comp_clm compR
    (M := fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
    ⟨KordFull K K' ν β M ω ϖ, hKord⟩
  exact (congrFun h1 τ).symm

/-- Exact restriction of `Actual.KordFull` (at rate `ϖ`) to `burnOp`:
`(KordFull ϖ τ).comp burnOp = KburnFull ϖ τ`. -/
lemma KordFull_comp_burnOp {ν β M ϖ : ℝ} {ω : ℝ → ℝ}
    (hKord : IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordFull K K' ν β M ω ϖ)) (τ : ℝ) :
    (KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β) =
      KburnFull K K' ν β M ω ϖ τ := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  let compR : (X2Space a →L[ℂ] YSpace a P M) →L[ℂ] (XSpace a →L[ℂ] YSpace a P M) :=
    (ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (YSpace a P M)).flip
      (burnOp K K' ν β)
  obtain ⟨_, h1⟩ := invFourierCont_comp_clm compR
    (M := fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
    ⟨KordFull K K' ν β M ω ϖ, hKord⟩
  exact (congrFun h1 τ).symm

/-- Rescaling `pairToX2` by a positive scalar `c`: `pairToX2 a gu gv = c • pairToX2 a (gu/c) (gv/c)`
when `gu, gv ∈ L²(ouMeasure a)`. -/
lemma pairToX2_eq_smul_div {a c : ℝ} (hc : c ≠ 0) {gu gv : ℝ → ℝ}
    (hmu : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a))
    (hmv : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a)) :
    pairToX2 a gu gv = (c : ℂ) • pairToX2 a (fun x => gu x / c) (fun x => gv x / c) := by
  have h1 : ∀ {g : ℝ → ℝ}, MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      R10.toLpOU a (fun x => (g x : ℂ)) =
        (c : ℂ) • R10.toLpOU a (fun x => ((g x / c : ℝ) : ℂ)) := fun {g} hm => by
    have hm' : MemLp (fun x => ((g x / c : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have h := hm.const_smul ((c : ℂ)⁻¹)
      refine h.ae_eq (Eventually.of_forall fun x => ?_)
      simp [div_eq_inv_mul]
    rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hm']
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_smul (c : ℂ) (hm'.toLp _), hm'.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hc]
  exact Prod.ext (h1 hmu) (h1 hmv)

/-- Projecting `(gu, gv) ↦ (gu, 0)` preserves `PreparedBound` without increasing `N`. -/
lemma preparedBound_zero_v {a P c₀ H J Kg N : ℝ} {gu gv : ℝ → ℝ}
    (hcu : ContinuousOn gu (Ici 0))
    (hpb : PreparedBound a P c₀ H J Kg N gu gv) :
    PreparedBound a P c₀ H J Kg N gu (fun _ => 0) := by
  have hzero_int : IntegrableOn (fun x => (gu x ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) := by
    refine hpb.1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => ?_))
    · have hcm : AEStronglyMeasurable gu (volume.restrict (Ioi 0)) :=
        (hcu.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
      exact ((hcm.pow 2).add aestronglyMeasurable_const).mul (continuous_gw a).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gv x)]) (gw_pos a x).le
  refine ⟨hzero_int, ?_, fun x hx => ?_, hpb.2.2.2⟩
  · have hle : ∫ x in Ioi 0, (gu x ^ 2 + (0 : ℝ) ^ 2) * gw a x ≤
        ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x :=
      setIntegral_mono_on hzero_int hpb.1 measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gv x)]) (gw_pos a x).le
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg P)).trans hpb.2.1
  · exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (gv x)])).trans (hpb.2.2.1 x hx)

end KernelRestrictions

/-! ### Section 3: Hermite-Carathéodory Strong Measurability & Countable Left-Interval Cover -/

section MeasurabilityTools

variable {K K' : ℝ → ℝ → ℝ}

/-- **Carathéodory joint Borel measurability on `E × [0, ∞)`**: if `g t` is continuous on `[0, ∞)`
for every `t ∈ E` and `t ↦ if t ∈ E then g t x else 0` is Borel measurable for every `x ≥ 0`, then
`(t, x) ↦ if t ∈ E ∧ 0 ≤ x then g t x else 0` is jointly Borel measurable on `ℝ × ℝ`. -/
lemma measurable_caratheodory_Ici {E : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hcont : ∀ t ∈ E, ContinuousOn (g t) (Ici 0))
    (hmeas : ∀ x ≥ 0, Measurable (fun t => if t ∈ E then g t x else 0)) :
    Measurable (fun p : ℝ × ℝ => if p.1 ∈ E ∧ 0 ≤ p.2 then g p.1 p.2 else 0) := by
  let approx : ℕ → ℝ × ℝ → ℝ := fun m p =>
    if 0 ≤ p.2 then
      (if p.1 ∈ E then g p.1 ((Nat.floor (((m : ℝ) + 1) * max p.2 0) : ℝ) / ((m : ℝ) + 1)) else 0)
    else 0
  have hfloor_m : Measurable (fun y : ℝ => Nat.floor y) := by
    refine measurable_to_countable' fun n => ?_
    rcases n with _ | n
    · have hpre : (fun y : ℝ => Nat.floor y) ⁻¹' {0} = Iio (1 : ℝ) := by
        ext y; simp only [mem_preimage, mem_singleton_iff, mem_Iio, Nat.floor_eq_zero]
      rw [hpre]; exact measurableSet_Iio
    · have hpre : (fun y : ℝ => Nat.floor y) ⁻¹' {n + 1} = Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, mem_Ico]
        constructor
        · intro h
          have hy0 : 0 ≤ y := by
            by_contra hlt; push Not at hlt
            rw [Nat.floor_of_nonpos hlt.le] at h; omega
          have hle := Nat.floor_le hy0
          rw [h] at hle
          exact ⟨hle, by have := Nat.lt_floor_add_one y; rw [h] at this; exact_mod_cast this⟩
        · intro ⟨hlo, hhi⟩
          exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)).mpr ⟨hlo, hhi⟩
      rw [hpre]; exact measurableSet_Ico
  have happrox_m : ∀ m : ℕ, Measurable (approx m) := fun m => by
    have hprod_m : Measurable (fun q : ℝ × ℕ =>
        if q.1 ∈ E then g q.1 ((q.2 : ℝ) / ((m : ℝ) + 1)) else 0) := by
      intro B hB
      have hpre : (fun q : ℝ × ℕ =>
          if q.1 ∈ E then g q.1 ((q.2 : ℝ) / ((m : ℝ) + 1)) else 0) ⁻¹' B =
          ⋃ n : ℕ, ((fun t => if t ∈ E then g t ((n : ℝ) / ((m : ℝ) + 1)) else 0) ⁻¹' B) ×ˢ ({n} : Set ℕ) := by
        ext ⟨t, k⟩; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun n =>
        (hmeas ((n : ℝ) / ((m : ℝ) + 1)) (div_nonneg (Nat.cast_nonneg n) (by positivity)) hB).prod
          (measurableSet_singleton n)
    have hidx_m : Measurable (fun p : ℝ × ℝ => (p.1, Nat.floor (((m : ℝ) + 1) * max p.2 0))) :=
      measurable_fst.prodMk
        (hfloor_m.comp (measurable_const.mul (measurable_snd.max measurable_const)))
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (hprod_m.comp hidx_m) measurable_const
  refine measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hp : p.1 ∈ E ∧ 0 ≤ p.2
  · simp only [hp]
    have hstep_lim : Tendsto (fun m : ℕ =>
        (Nat.floor (((m : ℝ) + 1) * max p.2 0) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 p.2) := by
      have hm_eq : max p.2 0 = p.2 := max_eq_left hp.2
      simp_rw [hm_eq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun m : ℕ => p.2 - 1 / ((m : ℝ) + 1)) (h := fun _ : ℕ => p.2) ?_ tendsto_const_nhds ?_ ?_
      · have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using tendsto_const_nhds.sub h0
      · intro m
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hlt := Nat.lt_floor_add_one (((m : ℝ) + 1) * p.2)
        rw [le_div_iff₀ hm1]
        have hsub : (p.2 - 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = ((m : ℝ) + 1) * p.2 - 1 := by
          field_simp [hm1.ne']
        linarith
      · intro m
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hm1, mul_comm p.2]
        exact Nat.floor_le (mul_nonneg hm1.le hp.2)
    have hwithin : Tendsto (fun m : ℕ =>
        (Nat.floor (((m : ℝ) + 1) * max p.2 0) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝[Ici 0] p.2) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstep_lim
        (Eventually.of_forall fun m => by show (0 : ℝ) ≤ _; positivity)
    have hlim := ((hcont p.1 hp.1 p.2 hp.2).tendsto).comp hwithin
    refine hlim.congr fun m => ?_
    simp only [approx, hp.1, hp.2, ↓reduceIte, Function.comp_apply]
  · simp only [hp, ↓reduceIte]
    refine tendsto_const_nhds.congr fun m => ?_
    simp only [approx]
    by_cases hp2 : 0 ≤ p.2
    · have hp1 : p.1 ∉ E := fun h => hp ⟨h, hp2⟩
      simp only [hp2, hp1, ↓reduceIte]
    · simp only [hp2, ↓reduceIte]

/-- **Hermite-Carathéodory strong measurability into `XSpace a = Lp ℂ 2 (ouMeasure a)`**:
any Carathéodory real family `g : ℝ → ℝ → ℝ` with `g t ∈ L²(ouMeasure a)` on `E` defines an
`AEStronglyMeasurable` curve `t ↦ R10.toLpOU a (fun x => (g t x : ℂ))` on `volume.restrict E`. -/
lemma aestronglyMeasurable_toLpOU_of_caratheodory {a : ℝ} (ha : 0 < a) {E : Set ℝ}
    (hE : MeasurableSet E) {g : ℝ → ℝ → ℝ}
    (hcont : ∀ t ∈ E, ContinuousOn (g t) (Ici 0))
    (hmem : ∀ t ∈ E, MemLp (fun x => (g t x : ℂ)) 2 (ouMeasure a))
    (hmeas : ∀ x ≥ 0, Measurable (fun t => if t ∈ E then g t x else 0)) :
    AEStronglyMeasurable (fun t => R10.toLpOU a (fun x => (g t x : ℂ))) (volume.restrict E) := by
  have : IsFiniteMeasure (ouMeasure a) := isFiniteMeasure_ouMeasure ha
  let G : ℝ × ℝ → ℝ := fun p => if p.1 ∈ E ∧ 0 ≤ p.2 then g p.1 p.2 else 0
  have hG_m : Measurable G := measurable_caratheodory_Ici hcont hmeas
  let c : ℕ → ℝ → ℂ := fun n t => ((∫ x, hermFun a n x * G (t, x) ∂(ouMeasure a) : ℝ) : ℂ)
  have hc_m : ∀ n : ℕ, Measurable (c n) := fun n => by
    have hprod_m : StronglyMeasurable (fun p : ℝ × ℝ => hermFun a n p.2 * G p) :=
      (((continuous_hermFun a n).measurable.comp measurable_snd).mul hG_m).stronglyMeasurable
    exact Complex.continuous_ofReal.measurable.comp (hprod_m.integral_prod_right').measurable
  let S : ℕ → ℝ → XSpace a := fun N t =>
    ∑ n ∈ Finset.range N, c n t • (hermiteBasis ha n : XSpace a)
  have hS_m : ∀ N : ℕ, AEStronglyMeasurable (S N) (volume.restrict E) := fun N => by
    have hsm : StronglyMeasurable (S N) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ =>
        (hc_m n).stronglyMeasurable.smul stronglyMeasurable_const
    exact hsm.aestronglyMeasurable
  have hc_eq : ∀ t ∈ E, ∀ n : ℕ,
      c n t = ((hermiteBasis ha).repr (R10.toLpOU a (fun x => (g t x : ℂ))) : ℕ → ℂ) n := by
    intro t ht n
    rw [HilbertBasis.repr_apply_apply, L2.inner_def, R10.toLpOU_eq_of_memLp (hmem t ht)]
    have hae : (fun x => inner ℂ ((hermiteBasis ha n : XSpace a) x)
        (((hmem t ht).toLp (fun x => (g t x : ℂ)) : XSpace a) x)) =ᵐ[ouMeasure a]
        fun x => ((hermFun a n x * G (t, x) : ℝ) : ℂ) := by
      filter_upwards [hermiteBasis_apply ha n, (hmem t ht).coeFn_toLp,
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hfn hlp hpos
      rw [hfn, hlp, RCLike.inner_apply', Complex.conj_ofReal]
      have hG_eq : G (t, x) = g t x := by simp only [G, ht, hpos.le, and_self, ↓reduceIte]
      rw [hG_eq]; push_cast; ring
    dsimp only [c]
    rw [integral_congr_ae hae]
    exact (integral_ofReal (f := fun x => hermFun a n x * G (t, x))).symm
  refine aestronglyMeasurable_of_tendsto_ae atTop hS_m ?_
  filter_upwards [ae_restrict_mem hE] with t ht
  have hsum := ((hermiteBasis ha).hasSum_repr (R10.toLpOU a (fun x => (g t x : ℂ)))).tendsto_sum_nat
  refine hsum.congr fun N => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hc_eq t ht n]

/-- Product-space version of Hermite-Carathéodory strong measurability into `X2Space a`. -/
lemma aestronglyMeasurable_pairToX2_of_caratheodory {a : ℝ} (ha : 0 < a) {E : Set ℝ}
    (hE : MeasurableSet E) {gu gv : ℝ → ℝ → ℝ}
    (hcu : ∀ t ∈ E, ContinuousOn (gu t) (Ici 0))
    (hcv : ∀ t ∈ E, ContinuousOn (gv t) (Ici 0))
    (hmu : ∀ t ∈ E, MemLp (fun x => (gu t x : ℂ)) 2 (ouMeasure a))
    (hmv : ∀ t ∈ E, MemLp (fun x => (gv t x : ℂ)) 2 (ouMeasure a))
    (hgu_m : ∀ x ≥ 0, Measurable (fun t => if t ∈ E then gu t x else 0))
    (hgv_m : ∀ x ≥ 0, Measurable (fun t => if t ∈ E then gv t x else 0)) :
    AEStronglyMeasurable (fun t => pairToX2 a (gu t) (gv t)) (volume.restrict E) :=
  (aestronglyMeasurable_toLpOU_of_caratheodory ha hE hcu hmu hgu_m).prodMk
    (aestronglyMeasurable_toLpOU_of_caratheodory ha hE hcv hmv hgv_m)

/-- **Left-open-interval cover measurability**: if for every `b ≥ β₁` there is `δ b > 0` such that
`f` is Borel measurable on the left open interval `Ioo (b - δ b) b`, then `f` is Borel measurable
on `Ici β₁` (because the uncovered remainder `Ici β₁ \ ⋃_{b ≥ β₁} Ioo (b - δ b) b` is countable!). -/
lemma measurable_Ici_of_left_open_cover {β₁ : ℝ} {f : ℝ → ℝ} {δ : ℝ → ℝ}
    (hδ : ∀ b ≥ β₁, 0 < δ b)
    (hm : ∀ b ≥ β₁, Measurable (fun t => if t ∈ Ioo (b - δ b) b then f t else 0)) :
    Measurable (fun t => if β₁ ≤ t then f t else 0) := by
  let U : Set ℝ := ⋃ b : Ici β₁, Ioo (b.1 - δ b.1) b.1
  obtain ⟨S, hS_cnt, hU_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun b : Ici β₁ => Ioo (b.1 - δ b.1) b.1) (fun _ => isOpen_Ioo)
  let C : Set ℝ := Ici β₁ \ U
  -- The uncovered set `C` is countable (every `x ∈ C` owns a pairwise-disjoint nonempty open interval `Ioo (x - δ x) x`)
  have hC_cnt : C.Countable := by
    have hdisj : ∀ x ∈ C, ∀ y ∈ C, x < y → Disjoint (Ioo (x - δ x) x) (Ioo (y - δ y) y) := by
      intro x hx y hy hxy
      have hx_le : x ≤ y - δ y := by
        by_contra hgt
        push Not at hgt
        have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨⟨y, hy.1⟩, ⟨hgt, hxy⟩⟩
        exact hx.2 hxU
      exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.2, hz2.1]
    have hq_ex : ∀ x : C, ∃ q : ℚ, (q : ℝ) ∈ Ioo (x.1 - δ x.1) x.1 := fun x => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.1 - δ x.1 < x.1 by linarith [hδ x.1 x.2.1])
      exact ⟨q, hq1, hq2⟩
    let qfun : C → ℚ := fun x => (hq_ex x).choose
    have hq_inj : Function.Injective qfun := by
      intro x y hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hqx : (qfun x : ℝ) ∈ Ioo (x.1 - δ x.1) x.1 := (hq_ex x).choose_spec
      have hqy : (qfun x : ℝ) ∈ Ioo (y.1 - δ y.1) y.1 := by rw [hxy]; exact (hq_ex y).choose_spec
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Set.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 hlt) hqx hqy
      · exact Set.disjoint_left.mp (hdisj y.1 y.2 x.1 x.2 hgt) hqy hqx
    exact (Set.countable_coe_iff.mp (Function.Injective.countable hq_inj))
  -- Any function supported on a countable set `C` is Borel measurable
  have hC_m : Measurable (fun t => if t ∈ C then f t else 0) := by
    intro B hB
    have hsplit : (fun t => if t ∈ C then f t else 0) ⁻¹' B =
        (if (0 : ℝ) ∈ B then Cᶜ else ∅) ∪ (C ∩ f ⁻¹' B) := by
      ext t
      by_cases ht : t ∈ C <;> simp [ht]
    rw [hsplit]
    refine MeasurableSet.union ?_ (hC_cnt.mono Set.inter_subset_left).measurableSet
    by_cases h0 : (0 : ℝ) ∈ B
    · simp only [h0, ↓reduceIte]; exact hC_cnt.measurableSet.compl
    · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty
  -- Measurability on `Ici β₁ ∩ U` via countable disjointification of `S`
  have hU_m : Measurable (fun t => if t ∈ Ici β₁ ∩ U then f t else 0) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨b, hb_rg⟩ := hS_cnt.exists_eq_range hSne
      have hU_nat : U = ⋃ n : ℕ, Ioo ((b n).1 - δ (b n).1) (b n).1 := by
        dsimp only [U]; rw [← hU_eq, hb_rg, Set.biUnion_range]
      let A : ℕ → Set ℝ := fun n =>
        Ici β₁ ∩ (Ioo ((b n).1 - δ (b n).1) (b n).1 \ ⋃ k < n, Ioo ((b k).1 - δ (b k).1) (b k).1)
      have hA_m : ∀ n, MeasurableSet (A n) := fun n =>
        measurableSet_Ici.inter (measurableSet_Ioo.diff
          (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_Ioo))
      let gN : ℕ → ℝ → ℝ := fun N t =>
        ∑ n ∈ Finset.range N, if t ∈ A n then f t else 0
      have hgN_m : ∀ N, Measurable (gN N) := fun N =>
        Finset.measurable_sum (Finset.range N) fun n _ => by
          have heq : (fun t => if t ∈ A n then f t else 0) =
              fun t => if t ∈ A n then (if t ∈ Ioo ((b n).1 - δ (b n).1) (b n).1 then f t else 0) else 0 := by
            ext t; by_cases ht : t ∈ A n
            · simp only [ht, ↓reduceIte, ht.2.1]
            · simp only [ht, ↓reduceIte]
          rw [heq]
          exact Measurable.ite (hA_m n) (hm (b n).1 (b n).2) measurable_const
      refine measurable_of_tendsto_metrizable hgN_m (tendsto_pi_nhds.mpr fun t => ?_)
      by_cases ht : t ∈ Ici β₁ ∩ U
      · rw [hU_nat] at ht
        have hex : ∃ n : ℕ, t ∈ Ioo ((b n).1 - δ (b n).1) (b n).1 := Set.mem_iUnion.mp ht.2
        classical
        let n₀ := Nat.find hex
        have hn₀ : t ∈ A n₀ := ⟨ht.1, Nat.find_spec hex, by
          intro hmem
          obtain ⟨k, hk_lt, hk_mem⟩ := Set.mem_iUnion₂.mp hmem
          exact Nat.find_min hex hk_lt hk_mem⟩
        have huniq : ∀ n, t ∈ A n ↔ n = n₀ := fun n => by
          constructor
          · intro hn
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Nat.find_min hex hlt hn.2.1
            · exact hn.2.2 (Set.mem_iUnion₂.mpr ⟨n₀, hgt, hn₀.2.1⟩)
          · rintro rfl; exact hn₀
        have hev : ∀ᶠ N in atTop, gN N t = f t := by
          filter_upwards [eventually_ge_atTop (n₀ + 1)] with N hN
          dsimp only [gN]
          rw [Finset.sum_eq_single n₀]
          · simp only [hn₀, ↓reduceIte]
          · intro k _ hkne; simp only [(huniq k).not.mpr hkne, ↓reduceIte]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hval : (if t ∈ Ici β₁ ∩ U then f t else 0) = f t := by
          rw [hU_nat]; exact ite_eq_left ht
        rw [hval]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hnotA : ∀ n, t ∉ A n := fun n hn => by
          apply ht
          refine ⟨hn.1, ?_⟩
          rw [hU_nat]; exact Set.mem_iUnion.mpr ⟨n, hn.2.1⟩
        have hval : (if t ∈ Ici β₁ ∩ U then f t else 0) = 0 := ite_eq_right ht
        rw [hval]
        refine tendsto_const_nhds.congr fun N => ?_
        dsimp only [gN]
        symm
        exact Finset.sum_eq_zero fun n _ => ite_eq_right (hnotA n)
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      have hU0 : U = ∅ := by dsimp only [U]; rw [← hU_eq, hSne]; simp
      have heq : (fun t => if t ∈ Ici β₁ ∩ U then f t else 0) = fun _ => 0 := by
        ext t; simp [hU0]
      rw [heq]; exact measurable_const
  -- Combine `Ici β₁ ∩ U` and `C = Ici β₁ \ U`
  have hsum : (fun t => if β₁ ≤ t then f t else 0) =
      fun t => (if t ∈ Ici β₁ ∩ U then f t else 0) + (if t ∈ C then f t else 0) := by
    ext t
    by_cases h1 : β₁ ≤ t
    · by_cases h2 : t ∈ U
      · have hC0 : t ∉ C := fun h => h.2 h2
        simp [h1, h2, hC0]
      · have hC1 : t ∈ C := ⟨h1, h2⟩
        simp [h1, h2, hC1]
    · have h1' : t ∉ Ici β₁ := h1
      have hC0 : t ∉ C := fun h => h1' h.1
      simp [h1, hC0]
  rw [hsum]
  exact hU_m.add hC_m

end MeasurabilityTools

/-! ### Section 4: Monotone Domain Embedding `ouEmbed` (`a_t ≤ a₀`) and Evaluation CLMs -/

section DomainEmbedding

variable {K K' : ℝ → ℝ → ℝ}

/-- Measure monotonicity `ouMeasure a₀ ≤ ouMeasure a_t` whenever `a_t ≤ a₀`. -/
lemma ouMeasure_le_of_le {a_t a₀ : ℝ} (hle : a_t ≤ a₀) : ouMeasure a₀ ≤ ouMeasure a_t := by
  unfold ouMeasure
  refine withDensity_mono (Eventually.of_forall fun x => ?_)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- Contraction embedding `ouEmbed : L²(ouMeasure a_t) →L[ℂ] L²(ouMeasure a₀)` for `a_t ≤ a₀`. -/
noncomputable def ouEmbed {a_t a₀ : ℝ} (hle : a_t ≤ a₀) :
    Lp ℂ 2 (ouMeasure a_t) →L[ℂ] Lp ℂ 2 (ouMeasure a₀) :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).toLp (u : ℝ → ℂ)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (u + v)).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp,
          (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le (Lp.coeFn_add u v),
          Lp.coeFn_add (((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).toLp (u : ℝ → ℂ))
            (((Lp.memLp v).mono_measure (ouMeasure_le_of_le hle)).toLp (v : ℝ → ℂ)),
          ((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp,
          ((Lp.memLp v).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • u)).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp,
          (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le (Lp.coeFn_smul c u),
          Lp.coeFn_smul c (((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).toLp (u : ℝ → ℂ)),
          ((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4] }
    1 (fun u => by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).toLp (u : ℝ → ℂ)‖ =
          (eLpNorm (u : ℝ → ℂ) 2 (ouMeasure a₀)).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp]
      rw [h1, Lp.norm_def]
      exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp u).eLpNorm_lt_top)
        (eLpNorm_mono_measure (u : ℝ → ℂ) (ouMeasure_le_of_le hle)))

lemma ouEmbed_ae {a_t a₀ : ℝ} (hle : a_t ≤ a₀) (u : Lp ℂ 2 (ouMeasure a_t)) :
    ((ouEmbed hle u : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] (u : ℝ → ℂ) :=
  ((Lp.memLp u).mono_measure (ouMeasure_le_of_le hle)).coeFn_toLp

/-- `ouEmbed` commutes with every `Mult.op`. -/
lemma ouEmbed_mult {a_t a₀ : ℝ} (hle : a_t ≤ a₀) (M : Mult) (u : Lp ℂ 2 (ouMeasure a_t)) :
    ouEmbed hle (M.op u) = M.op (ouEmbed hle u) := by
  apply Lp.ext
  filter_upwards [ouEmbed_ae hle (M.op u),
    (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le (M.op_ae u),
    M.op_ae (ouEmbed hle u), ouEmbed_ae hle u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- `ouEmbed` maps every Hermite basis vector `hermiteBasis ha_t n` into `ouDomain ha₀`, with exact
generator identity `ouGen ha₀ (ouEmbed h_n) = ouEmbed (ouGen ha_t h_n) - (a₀ - a_t) • ouEmbed (dilOp ha_t h_n)`. -/
private lemma ouEmbed_hermite {a_t a₀ : ℝ} (ha_t : 0 < a_t) (ha₀ : 0 < a₀) (hle : a_t ≤ a₀) (n : ℕ) :
    ∃ hmem : ouEmbed hle (hermiteBasis ha_t n) ∈ ouDomain ha₀,
      ouGen ha₀ ⟨ouEmbed hle (hermiteBasis ha_t n), hmem⟩ =
        ouEmbed hle (ouGen ha_t ⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩) -
          ((a₀ - a_t : ℝ) : ℂ) • ouEmbed hle (dilOp ha_t ⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩) := by
  let h := hermClassical ha_t n
  have hto_t : h.toH ha_t = hermiteBasis ha_t n := hermClassical_toH ha_t n
  have heq_0 : ouEmbed hle (hermiteBasis ha_t n) = h.toH ha₀ := by
    apply Lp.ext
    filter_upwards [ouEmbed_ae hle (hermiteBasis ha_t n),
      (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le (hermiteBasis_apply ha_t n),
      (memLp_complex (h.memLp0 ha₀)).coeFn_toLp] with x h1 h2 h3
    change ((ouEmbed hle (hermiteBasis ha_t n) : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
      (((memLp_complex (h.memLp0 ha₀)).toLp _ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
    rw [h1, h2, h3]
  have hmem : ouEmbed hle (hermiteBasis ha_t n) ∈ ouDomain ha₀ := heq_0 ▸ h.mem_ouDomain ha₀
  refine ⟨hmem, ?_⟩
  have hgen0 : ouGen ha₀ ⟨ouEmbed hle (hermiteBasis ha_t n), hmem⟩ = h.ouH ha₀ := by
    have hsub : (⟨ouEmbed hle (hermiteBasis ha_t n), hmem⟩ : ouDomain ha₀) =
        ⟨h.toH ha₀, h.mem_ouDomain ha₀⟩ := Subtype.ext heq_0
    rw [hsub, h.ouGen_eq ha₀]
  have hgent : ouGen ha_t ⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩ = h.ouH ha_t := by
    have hsub : (⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩ : ouDomain ha_t) =
        ⟨h.toH ha_t, h.mem_ouDomain ha_t⟩ := Subtype.ext hto_t.symm
    rw [hsub, h.ouGen_eq ha_t]
  have hdilt : dilOp ha_t ⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩ = h.dilH ha_t := by
    have hsub : (⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩ : ouDomain ha_t) =
        ⟨h.toH ha_t, h.mem_ouDomain ha_t⟩ := Subtype.ext hto_t.symm
    rw [hsub, Wave2.dilOp_toH_eq_dilH ha_t h]
  rw [hgen0, hgent, hdilt]
  apply Lp.ext
  have hac := Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)
  filter_upwards [(memLp_complex (h.memLpOU ha₀)).coeFn_toLp,
    Lp.coeFn_sub (ouEmbed hle (h.ouH ha_t)) (((a₀ - a_t : ℝ) : ℂ) • ouEmbed hle (h.dilH ha_t)),
    Lp.coeFn_smul (((a₀ - a_t : ℝ) : ℂ)) (ouEmbed hle (h.dilH ha_t)),
    ouEmbed_ae hle (h.ouH ha_t), ouEmbed_ae hle (h.dilH ha_t),
    hac.ae_le (memLp_complex (h.memLpOU ha_t)).coeFn_toLp,
    hac.ae_le (memLp_complex (h.memLpX1 ha_t)).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
  rw [h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5]
  dsimp only [ClassicalNeumann.ouH, ClassicalNeumann.dilH]
  rw [h1, h6, h7, smul_eq_mul]
  push_cast; ring

set_option maxHeartbeats 1800000 in
/-- **Monotone domain embedding (`ouDomain ha_t ⊆ ouDomain ha₀` for `a_t ≤ a₀`)**:
every `u ∈ ouDomain ha_t` embeds via `ouEmbed hle` into `ouDomain ha₀`, with exact `ouRep`, `ouRepD`,
`dilOp`, and `ouGen` identities. -/
lemma ouEmbed_ouDomain {a_t a₀ : ℝ} (ha_t : 0 < a_t) (ha₀ : 0 < a₀) (hle : a_t ≤ a₀)
    (u : ouDomain ha_t) :
    ∃ hmem : ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t)) ∈ ouDomain ha₀,
      ouGen ha₀ ⟨ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t)), hmem⟩ =
        ouEmbed hle (ouGen ha_t u) - ((a₀ - a_t : ℝ) : ℂ) • ouEmbed hle (dilOp ha_t u) ∧
      (∀ x ≥ 0, ouRep ha₀ (ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t))) x =
        ouRep ha_t (u : Lp ℂ 2 (ouMeasure a_t)) x) ∧
      (∀ x > 0, ouRepD ha₀ (ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t))) x =
        ouRepD ha_t (u : Lp ℂ 2 (ouMeasure a_t)) x) ∧
      dilOp ha₀ ⟨ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t)), hmem⟩ = ouEmbed hle (dilOp ha_t u) := by
  have hdil_zero : dilOp ha_t 0 = 0 := by
    have h := dilOp_smul ha_t (0 : ℂ) 0; simpa using h
  have hdil_sub : ∀ v w : ouDomain ha_t, dilOp ha_t (v - w) = dilOp ha_t v - dilOp ha_t w := by
    intro v w
    rw [sub_eq_add_neg, ← neg_one_smul ℂ w, dilOp_add ha_t, dilOp_smul ha_t, neg_one_smul, ← sub_eq_add_neg]
  let c : ℕ → ℂ := fun n => ((hermiteBasis ha_t).repr (u : Lp ℂ 2 (ouMeasure a_t)) : ℕ → ℂ) n
  let S : ℕ → ouDomain ha_t := fun N =>
    ∑ n ∈ Finset.range N, c n • (⟨hermiteBasis ha_t n, hermiteBasis_mem_ouDomain ha_t n⟩ : ouDomain ha_t)
  -- `ouEmbed (S N) ∈ ouDomain ha₀` with exact generator formula by finite induction
  have hS_emb : ∀ N : ℕ, ∃ hmN : ouEmbed hle (S N : Lp ℂ 2 (ouMeasure a_t)) ∈ ouDomain ha₀,
      ouGen ha₀ ⟨ouEmbed hle (S N : Lp ℂ 2 (ouMeasure a_t)), hmN⟩ =
        ouEmbed hle (ouGen ha_t (S N)) - ((a₀ - a_t : ℝ) : ℂ) • ouEmbed hle (dilOp ha_t (S N)) := by
    intro N
    induction N with
    | zero =>
      have hS0 : S 0 = 0 := by simp [S]
      have hcoe0 : ouEmbed hle (S 0 : Lp ℂ 2 (ouMeasure a_t)) = 0 := by
        rw [hS0]; exact map_zero (ouEmbed hle)
      have hm0 : ouEmbed hle (S 0 : Lp ℂ 2 (ouMeasure a_t)) ∈ ouDomain ha₀ := by
        rw [hcoe0]; exact Submodule.zero_mem _
      refine ⟨hm0, ?_⟩
      have h0 : (⟨ouEmbed hle (S 0 : Lp ℂ 2 (ouMeasure a_t)), hm0⟩ : ouDomain ha₀) = 0 :=
        Subtype.ext hcoe0
      rw [h0, hS0]
      change ouGen ha₀ 0 = ouEmbed hle (ouGen ha_t 0) - ((a₀ - a_t : ℝ) : ℂ) • ouEmbed hle (dilOp ha_t 0)
      have hz0 : ouGen ha₀ 0 = 0 := (ouOperator ha₀).map_zero
      have hzt : ouGen ha_t 0 = 0 := (ouOperator ha_t).map_zero
      rw [hz0, hzt, hdil_zero, map_zero, smul_zero, sub_zero]
    | succ N ih =>
      obtain ⟨hmN, hgenN⟩ := ih
      obtain ⟨hmn, hgenn⟩ := ouEmbed_hermite ha_t ha₀ hle N
      have hsucc : S (N + 1) = S N + c N • ⟨hermiteBasis ha_t N, hermiteBasis_mem_ouDomain ha_t N⟩ := by
        simp [S, Finset.sum_range_succ]
      have hcoe : ouEmbed hle (S (N + 1) : Lp ℂ 2 (ouMeasure a_t)) =
          ouEmbed hle (S N : Lp ℂ 2 (ouMeasure a_t)) + c N • ouEmbed hle (hermiteBasis ha_t N) := by
        rw [hsucc, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
      have hm1 : ouEmbed hle (S (N + 1) : Lp ℂ 2 (ouMeasure a_t)) ∈ ouDomain ha₀ := by
        rw [hcoe]; exact (ouDomain ha₀).add_mem hmN ((ouDomain ha₀).smul_mem (c N) hmn)
      refine ⟨hm1, ?_⟩
      have hsub : (⟨ouEmbed hle (S (N + 1) : Lp ℂ 2 (ouMeasure a_t)), hm1⟩ : ouDomain ha₀) =
          ⟨ouEmbed hle (S N : Lp ℂ 2 (ouMeasure a_t)), hmN⟩ +
            c N • ⟨ouEmbed hle (hermiteBasis ha_t N), hmn⟩ := Subtype.ext hcoe
      rw [hsub, ouGen_add, ouGen_smul, hgenN, hgenn, hsucc, ouGen_add, ouGen_smul,
        dilOp_add ha_t, dilOp_smul ha_t, map_add, map_smul, map_add, map_smul]
      rw [smul_sub, smul_add, smul_comm ((a₀ - a_t : ℝ) : ℂ) (c N)]
      abel
  -- Convergence `S N → u`, `ouGen (S N) → ouGen u`, `dilOp (S N) → dilOp u` in `L²(m_{a_t})`
  have hS_lim : Tendsto (fun N => (S N : Lp ℂ 2 (ouMeasure a_t))) atTop (𝓝 (u : Lp ℂ 2 (ouMeasure a_t))) := by
    have h1 := ((hermiteBasis ha_t).hasSum_repr (u : Lp ℂ 2 (ouMeasure a_t))).tendsto_sum_nat
    refine h1.congr fun N => ?_
    change _ = (ouDomain ha_t).subtype (S N)
    simp only [S, map_sum, map_smul]; rfl
  have hgenS_eq : ∀ N, ouGen ha_t (S N) =
      ∑ n ∈ Finset.range N, ((hermiteBasis ha_t).repr (ouGen ha_t u) : ℕ → ℂ) n • (hermiteBasis ha_t n : Lp ℂ 2 (ouMeasure a_t)) := by
    intro N
    induction N with
    | zero =>
      have hS0 : S 0 = 0 := by simp [S]
      rw [hS0, Finset.range_zero, Finset.sum_empty]
      exact (ouOperator ha_t).map_zero
    | succ N ih =>
      have hsucc : S (N + 1) = S N + c N • ⟨hermiteBasis ha_t N, hermiteBasis_mem_ouDomain ha_t N⟩ := by
        simp [S, Finset.sum_range_succ]
      rw [hsucc, ouGen_add, ouGen_smul, ih, Finset.sum_range_succ, ouGen_hermite ha_t N,
        repr_ouGen ha_t u N, smul_smul]
      congr 2; dsimp only [c]; ring
  have hgenS_lim : Tendsto (fun N => ouGen ha_t (S N)) atTop (𝓝 (ouGen ha_t u)) := by
    simp_rw [hgenS_eq]
    exact ((hermiteBasis ha_t).hasSum_repr (ouGen ha_t u)).tendsto_sum_nat
  have hdilS_lim : Tendsto (fun N => dilOp ha_t (S N)) atTop (𝓝 (dilOp ha_t u)) := by
    rw [Metric.tendsto_atTop] at hgenS_lim ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hgenS_lim (ε * a_t / 4) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, ← hdil_sub (S N) u]
    have hbd := norm_dilOp_le ha_t (S N - u)
    have hsub_gen : ouGen ha_t (S N - u) = ouGen ha_t (S N) - ouGen ha_t u :=
      (ouOperator ha_t).map_sub (S N) u
    rw [hsub_gen] at hbd
    have hlt := hN₀ N hN
    rw [dist_eq_norm] at hlt
    calc ‖dilOp ha_t (S N - u)‖ ≤ 2 / a_t * ‖ouGen ha_t (S N) - ouGen ha_t u‖ := hbd
      _ < 2 / a_t * (ε * a_t / 4) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := by field_simp [ha_t.ne']; ring
      _ < ε := by linarith only [hε]
  -- Pass to the limit via `ouGen_closed ha₀`
  let v_seq : ℕ → ouDomain ha₀ := fun N => ⟨ouEmbed hle (S N : Lp ℂ 2 (ouMeasure a_t)), (hS_emb N).choose⟩
  have hv_lim : Tendsto (fun N => (v_seq N : Lp ℂ 2 (ouMeasure a₀))) atTop
      (𝓝 (ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t)))) :=
    ((ouEmbed hle).continuous.tendsto _).comp hS_lim
  have hv_gen_lim : Tendsto (fun N => ouGen ha₀ (v_seq N)) atTop
      (𝓝 (ouEmbed hle (ouGen ha_t u) - ((a₀ - a_t : ℝ) : ℂ) • ouEmbed hle (dilOp ha_t u))) := by
    have h1 := (((ouEmbed hle).continuous.tendsto _).comp hgenS_lim).sub
      ((tendsto_const_nhds (x := ((a₀ - a_t : ℝ) : ℂ))).smul (((ouEmbed hle).continuous.tendsto _).comp hdilS_lim))
    refine h1.congr fun N => ((hS_emb N).choose_spec).symm
  obtain ⟨hmem, hgen_eq⟩ := ouGen_closed ha₀ hv_lim hv_gen_lim
  let u₀ : ouDomain ha₀ := ⟨ouEmbed hle (u : Lp ℂ 2 (ouMeasure a_t)), hmem⟩
  have hrep : ∀ x ≥ 0, ouRep ha₀ u₀.1 x = ouRep ha_t u.1 x := by
    refine eqOn_Ici_of_ae_ouMeasure (b := a₀)
      (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ u₀)).1
      (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t u)).1 ?_
    have hac := Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)
    exact (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ u₀)).2.1.symm.trans
      ((ouEmbed_ae hle u.1).trans (hac.ae_le (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t u)).2.1))
  have hrepD : ∀ x > 0, ouRepD ha₀ u₀.1 x = ouRepD ha_t u.1 x := fun x hx => by
    have hd0 := (ouRep_domain ha₀ u₀).2.2.1 x hx
    have hdt := (ouRep_domain ha_t u).2.2.1 x hx
    have hev : ouRep ha₀ u₀.1 =ᶠ[𝓝 x] ouRep ha_t u.1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact hrep y hy.le
    exact (hd0.congr_of_eventuallyEq hev.symm).unique hdt
  have hdil_eq : dilOp ha₀ u₀ = ouEmbed hle (dilOp ha_t u) := by
    apply Lp.ext
    have hac := Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)
    filter_upwards [dilOp_ae ha₀ u₀, ouEmbed_ae hle (dilOp ha_t u),
      hac.ae_le (dilOp_ae ha_t u), ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 h3 hpos
    rw [h1, h2, h3, hrepD x hpos]
  exact ⟨hmem, hgen_eq, hrep, hrepD, hdil_eq⟩

/-- Pair embedding `ouEmbed2 : (ouDomain ha_t)² → dom0Submodule ha₀` for `a_t ≤ a₀`. -/
noncomputable def ouEmbed2 {a_t a₀ : ℝ} (ha_t : 0 < a_t) (ha₀ : 0 < a₀) (hle : a_t ≤ a₀)
    (U : (ouDomain ha_t).prod (ouDomain ha_t)) : dom0Submodule ha₀ :=
  let u1 : ouDomain ha_t := ⟨(U : Canon.H2 a_t).1, (Submodule.mem_prod.mp U.2).1⟩
  let u2 : ouDomain ha_t := ⟨(U : Canon.H2 a_t).2, (Submodule.mem_prod.mp U.2).2⟩
  dom0OfDom ha₀ ⟨(ouEmbed hle u1.1, ouEmbed hle u2.1),
    Submodule.mem_prod.mpr ⟨(ouEmbed_ouDomain ha_t ha₀ hle u1).choose,
      (ouEmbed_ouDomain ha_t ha₀ hle u2).choose⟩⟩

lemma ouEmbed2_incl {a_t a₀ : ℝ} (ha_t : 0 < a_t) (ha₀ : 0 < a₀) (hle : a_t ≤ a₀)
    (U : (ouDomain ha_t).prod (ouDomain ha_t)) :
    dom0Incl ha₀ (ouEmbed2 ha_t ha₀ hle U) = (ouEmbed hle (U : Canon.H2 a_t).1, ouEmbed hle (U : Canon.H2 a_t).2) := rfl

/-- Intertwining `fixedCoupledOp ha₀ ... a_t Pr_t (ouEmbed2 U) = (ouEmbed (L_t U).1, ouEmbed (L_t U).2)`. -/
lemma fixedCoupledOp_ouEmbed2 {a_t a₀ ν : ℝ} (ha_t : 0 < a_t) (ha₀ : 0 < a₀) (hle : a_t ≤ a₀)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Pr : CoupledProfile)
    (U : (ouDomain ha_t).prod (ouDomain ha_t)) :
    let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    let Lt := coupledLin ha_t hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U
    fixedCoupledOp ha₀ hν1 hν2 a_t Pr (dom0ToDom ha₀ (ouEmbed2 ha_t ha₀ hle U)) =
      (ouEmbed hle Lt.1, ouEmbed hle Lt.2) := by
  intro hν0 Lt
  let u1 : ouDomain ha_t := ⟨(U : Canon.H2 a_t).1, (Submodule.mem_prod.mp U.2).1⟩
  let u2 : ouDomain ha_t := ⟨(U : Canon.H2 a_t).2, (Submodule.mem_prod.mp U.2).2⟩
  have h1 := (ouEmbed_ouDomain ha_t ha₀ hle u1).choose_spec
  have h2 := (ouEmbed_ouDomain ha_t ha₀ hle u2).choose_spec
  refine Prod.ext ?_ ?_
  · change (ν : ℂ) • ouGen ha₀ ⟨ouEmbed hle u1.1, _⟩ -
        (((a_t - ν * a₀ : ℝ)) : ℂ) • dilOp ha₀ ⟨ouEmbed hle u1.1, _⟩ +
        Pr.Vm.op (ouEmbed hle u1.1) + Pr.Bm.op (ouEmbed hle u2.1) =
      ouEmbed hle (commonOp ha_t hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1 + Pr.Bm.op u2.1)
    rw [h1.1, h1.2.2.2, ← ouEmbed_mult hle Pr.Vm u1.1, ← ouEmbed_mult hle Pr.Bm u2.1,
      commonOp_eq_dil ha_t hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1,
      map_add, map_add, map_sub, map_smul, map_smul, smul_sub, smul_smul]
    have hcoef : -((ν : ℂ) * ((a₀ - a_t : ℝ) : ℂ)) - (((a_t - ν * a₀ : ℝ)) : ℂ) =
        -((((1 - ν) * a_t : ℝ)) : ℂ) := by push_cast; ring
    have heq : ∀ x y z w : Lp ℂ 2 (ouMeasure a₀),
        ((ν : ℂ) • x - ((ν : ℂ) * ((a₀ - a_t : ℝ) : ℂ)) • y) - (((a_t - ν * a₀ : ℝ)) : ℂ) • y + z + w =
          (ν : ℂ) • x - ((((1 - ν) * a_t : ℝ)) : ℂ) • y + z + w := fun x y z w => by
      have hsub : -(((ν : ℂ) * ((a₀ - a_t : ℝ) : ℂ)) • y) - (((a_t - ν * a₀ : ℝ)) : ℂ) • y =
          -(((((1 - ν) * a_t : ℝ)) : ℂ) • y) := by
        rw [← neg_smul, ← sub_smul, hcoef, neg_smul]
      calc ((ν : ℂ) • x - ((ν : ℂ) * ((a₀ - a_t : ℝ) : ℂ)) • y) - (((a_t - ν * a₀ : ℝ)) : ℂ) • y + z + w
          = (ν : ℂ) • x + (-(((ν : ℂ) * ((a₀ - a_t : ℝ) : ℂ)) • y) - (((a_t - ν * a₀ : ℝ)) : ℂ) • y) + z + w := by abel
        _ = (ν : ℂ) • x + -(((((1 - ν) * a_t : ℝ)) : ℂ) • y) + z + w := by rw [hsub]
        _ = (ν : ℂ) • x - ((((1 - ν) * a_t : ℝ)) : ℂ) • y + z + w := by abel
    exact heq _ _ _ _
  · change ouGen ha₀ ⟨ouEmbed hle u2.1, _⟩ - (((a_t - a₀ : ℝ)) : ℂ) • dilOp ha₀ ⟨ouEmbed hle u2.1, _⟩ +
        (Pr.Cm hν0).op (ouEmbed hle u1.1) + (Pr.Rm hν0).op (ouEmbed hle u2.1) =
      ouEmbed hle (ouGen ha_t u2 + ((Pr.Cm hν0).op u1.1 + (Pr.Rm hν0).op u2.1))
    rw [h2.1, h2.2.2.2, ← ouEmbed_mult hle (Pr.Cm hν0) u1.1, ← ouEmbed_mult hle (Pr.Rm hν0) u2.1,
      map_add, map_add]
    have hcoef : -(((a₀ - a_t : ℝ)) : ℂ) - (((a_t - a₀ : ℝ)) : ℂ) = 0 := by push_cast; ring
    have hzero : -((((a₀ - a_t : ℝ)) : ℂ) • ouEmbed hle (dilOp ha_t u2)) -
        (((a_t - a₀ : ℝ)) : ℂ) • ouEmbed hle (dilOp ha_t u2) = 0 := by
      rw [← neg_smul, ← sub_smul, hcoef, zero_smul]
    calc ouEmbed hle (ouGen ha_t u2) - (((a₀ - a_t : ℝ)) : ℂ) • ouEmbed hle (dilOp ha_t u2) -
          (((a_t - a₀ : ℝ)) : ℂ) • ouEmbed hle (dilOp ha_t u2) +
          ouEmbed hle ((Pr.Cm hν0).op u1.1) + ouEmbed hle ((Pr.Rm hν0).op u2.1)
        = ouEmbed hle (ouGen ha_t u2) +
          (-((((a₀ - a_t : ℝ)) : ℂ) • ouEmbed hle (dilOp ha_t u2)) -
            (((a_t - a₀ : ℝ)) : ℂ) • ouEmbed hle (dilOp ha_t u2)) +
          (ouEmbed hle ((Pr.Cm hν0).op u1.1) + ouEmbed hle ((Pr.Rm hν0).op u2.1)) := by abel
      _ = ouEmbed hle (ouGen ha_t u2) +
          (ouEmbed hle ((Pr.Cm hν0).op u1.1) + ouEmbed hle ((Pr.Rm hν0).op u2.1)) := by rw [hzero, add_zero]

/-- Pointwise evaluation CLM `w ↦ ouRep ha₀ (dom0Incl ha₀ w).1 x : dom0Submodule ha₀ →L[ℂ] ℂ`
for every `x ≥ 0`. -/
noncomputable def dom0Eval1 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) :
    dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRep ha₀ (dom0Incl ha₀ w).1 x
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.fst_add]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₁).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).1⟩
        have h2 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₂).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).1⟩
        exact ouRep_add_of_mem ha₀ h1 h2 (add_mem_formDomain ha₀ h1 h2) hx
      map_smul' := fun c w => by
        rw [map_smul, Prod.smul_fst, RingHom.id_apply]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
        exact ouRep_smul_of_mem ha₀ c h1 (smul_mem_formDomain ha₀ c h1) hx }
    (Real.exp (a₀ * x ^ 2 / 4) * (2 * (a₀ + 1) + 4))
    (fun w => by
      let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
      have hu_n : ‖u.1‖ ≤ ‖w‖ := (norm_fst_le _).trans (norm_dom0Incl_le ha₀ w)
      have hg_n : ‖ouGen ha₀ u‖ ≤ ‖w‖ := by
        have h1 : ouGen ha₀ u = (dom0Gen ha₀ w).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ w)).symm
        rw [h1]; exact (norm_fst_le _).trans (norm_dom0Gen_le ha₀ w)
      have hD : formNormSq ha₀ u.1 ≤ 2 * ‖w‖ ^ 2 := by
        have h1 := formNormSq_le_graph_sq ha₀ u
        have h2 : ‖u.1‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_n 2
        have h3 : ‖ouGen ha₀ u‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_n 2
        linarith
      have hbd := norm_ouRep_le_of_norm_form ha₀ (mem_formDomain_of_ouDomain ha₀ u) hx hu_n hD
      refine hbd.trans ?_
      have hsq : Real.sqrt (2 * ‖w‖ ^ 2) ≤ 2 * ‖w‖ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg w)]
        have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right this (norm_nonneg w)
      have hlin : 2 * ‖w‖ * (a₀ + 1) + 2 * Real.sqrt (2 * ‖w‖ ^ 2) ≤ (2 * (a₀ + 1) + 4) * ‖w‖ := by
        linarith
      calc Real.exp (a₀ * x ^ 2 / 4) * (2 * ‖w‖ * (a₀ + 1) + 2 * Real.sqrt (2 * ‖w‖ ^ 2))
          ≤ Real.exp (a₀ * x ^ 2 / 4) * ((2 * (a₀ + 1) + 4) * ‖w‖) :=
            mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
        _ = Real.exp (a₀ * x ^ 2 / 4) * (2 * (a₀ + 1) + 4) * ‖w‖ := by ring)

/-- Pointwise evaluation CLM `w ↦ ouRep ha₀ (dom0Incl ha₀ w).2 x : dom0Submodule ha₀ →L[ℂ] ℂ`
for every `x ≥ 0`. -/
noncomputable def dom0Eval2 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) :
    dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRep ha₀ (dom0Incl ha₀ w).2 x
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.snd_add]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₁).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).2⟩
        have h2 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₂).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).2⟩
        exact ouRep_add_of_mem ha₀ h1 h2 (add_mem_formDomain ha₀ h1 h2) hx
      map_smul' := fun c w => by
        rw [map_smul, Prod.smul_snd, RingHom.id_apply]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
        exact ouRep_smul_of_mem ha₀ c h1 (smul_mem_formDomain ha₀ c h1) hx }
    (Real.exp (a₀ * x ^ 2 / 4) * (2 * (a₀ + 1) + 4))
    (fun w => by
      let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
      have hu_n : ‖u.1‖ ≤ ‖w‖ := (norm_snd_le _).trans (norm_dom0Incl_le ha₀ w)
      have hg_n : ‖ouGen ha₀ u‖ ≤ ‖w‖ := by
        have h1 : ouGen ha₀ u = (dom0Gen ha₀ w).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ w)).symm
        rw [h1]; exact (norm_snd_le _).trans (norm_dom0Gen_le ha₀ w)
      have hD : formNormSq ha₀ u.1 ≤ 2 * ‖w‖ ^ 2 := by
        have h1 := formNormSq_le_graph_sq ha₀ u
        have h2 : ‖u.1‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_n 2
        have h3 : ‖ouGen ha₀ u‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_n 2
        linarith
      have hbd := norm_ouRep_le_of_norm_form ha₀ (mem_formDomain_of_ouDomain ha₀ u) hx hu_n hD
      refine hbd.trans ?_
      have hsq : Real.sqrt (2 * ‖w‖ ^ 2) ≤ 2 * ‖w‖ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg w)]
        have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right this (norm_nonneg w)
      have hlin : 2 * ‖w‖ * (a₀ + 1) + 2 * Real.sqrt (2 * ‖w‖ ^ 2) ≤ (2 * (a₀ + 1) + 4) * ‖w‖ := by
        linarith
      calc Real.exp (a₀ * x ^ 2 / 4) * (2 * ‖w‖ * (a₀ + 1) + 2 * Real.sqrt (2 * ‖w‖ ^ 2))
          ≤ Real.exp (a₀ * x ^ 2 / 4) * ((2 * (a₀ + 1) + 4) * ‖w‖) :=
            mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
        _ = Real.exp (a₀ * x ^ 2 / 4) * (2 * (a₀ + 1) + 4) * ‖w‖ := by ring)

end DomainEmbedding


/-! ### Section 5: Pointwise `β`-Measurability and Strong Measurability in `X2Space` -/

section SourceMeasurability

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: right-hand difference quotient limit of a differentiable real function. -/
private lemma tendsto_right_diff_quot {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt f d x) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (f (x + 1 / ((n : ℝ) + 1)) - f x)) atTop (𝓝 d) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.add h0
    · exact Eventually.of_forall fun n => by
        show x + 1 / ((n : ℝ) + 1) ≠ x
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  have h2 := hslope.comp h1
  refine h2.congr fun n => ?_
  dsimp only [Function.comp_apply, slope]
  rw [vsub_eq_sub, add_sub_cancel_left, smul_eq_mul, one_div, inv_inv]

/-- Helper: if `f` is continuous on `Ici β₁`, then `t ↦ if β₁ ≤ t then f t else 0` is Borel measurable. -/
private lemma measurable_ite_Ici_of_cont {β₁ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ici β₁)) :
    Measurable (fun t : ℝ => if β₁ ≤ t then f t else 0) := by
  have hc : Continuous (fun t : ℝ => f (max t β₁)) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t β₁
  have heq : (fun t : ℝ => if β₁ ≤ t then f t else 0) =
      fun t => if t ∈ Ici β₁ then f (max t β₁) else 0 := by
    ext t; by_cases ht : β₁ ≤ t
    · simp [ht, mem_Ici]
    · simp [ht, mem_Ici]
  rw [heq]; exact Measurable.ite measurableSet_Ici hc.measurable measurable_const

/-- Pointwise `β`-measurability on `Ici β_g` for all geometric sources (`srcDFa`, `srcDG`,
`srcFaDot`) and profile coefficients (`profE`, `profF`, `famA`, `famMu`). -/
lemma geom_beta_measurable (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β_g > 0, ∀ x ≥ 0,
      Measurable (fun β => if β_g ≤ β then profE K K' β ν (mZero K K' β ν) x else 0) ∧
      Measurable (fun β => if β_g ≤ β then
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) else 0) ∧
      Measurable (fun β => if β_g ≤ β then srcDFa_u K K' ν β x else 0) ∧
      Measurable (fun β => if β_g ≤ β then srcDFa_v K K' ν β x else 0) ∧
      Measurable (fun β => if β_g ≤ β then srcDG_u K K' ν β x else 0) ∧
      Measurable (fun β => if β_g ≤ β then srcDG_v K K' ν β x else 0) ∧
      Measurable (fun β => if β_g ≤ β then srcFaDot_u K K' ν β x else 0) ∧
      Measurable (fun β => if β_g ≤ β then srcFaDot_v K K' ν β x else 0) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _, _, _, _, hFW_pt, _⟩ := hasm_all ν hνI
  obtain ⟨βfl, -, hFlux⟩ := flux_param_deriv_tail hF
  obtain ⟨βx, -, hfx⟩ := fuel_dot_xderiv hF
  obtain ⟨βt, -, htx⟩ := thermal_dot_xderiv hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  let β_g : ℝ := max (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1) + 1
  have hβg0 : 0 < β_g := by
    have : (1 : ℝ) ≤ max (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hsub_asm : Ici β_g ⊆ Ici β_asm := Ici_subset_Ici.mpr (by
    have h1 : β_asm ≤ max β_asm βfl := le_max_left _ _
    have h2 : max β_asm βfl ≤ max (max β_asm βfl) (max βx βt) := le_max_left _ _
    have h3 : max (max β_asm βfl) (max βx βt) ≤ max (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1) := le_max_left _ _
    dsimp only [β_g]; linarith)
  have hsub_asm_open : Ici β_g ⊆ Ioi β_asm := fun β hβ => by
    have h1 : β_asm ≤ max β_asm βfl := le_max_left _ _
    have h2 : max β_asm βfl ≤ max (max β_asm βfl) (max βx βt) := le_max_left _ _
    have h3 : max (max β_asm βfl) (max βx βt) ≤ max (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1) := le_max_left _ _
    have h4 : β_g ≤ β := mem_Ici.mp hβ
    show β_asm < β
    dsimp only [β_g] at h4; linarith
  have hβfl : βfl ≤ β_g := by
    dsimp only [β_g]
    linarith [le_max_right β_asm βfl, le_max_left (max β_asm βfl) (max βx βt),
      le_max_left (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1)]
  have hβx : βx ≤ β_g := by
    dsimp only [β_g]
    linarith [le_max_left βx βt, le_max_right (max β_asm βfl) (max βx βt),
      le_max_left (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1)]
  have hβt : βt ≤ β_g := by
    dsimp only [β_g]
    linarith [le_max_right βx βt, le_max_right (max β_asm βfl) (max βx βt),
      le_max_left (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1)]
  have hβZ : βZ ≤ β_g := by
    dsimp only [β_g]
    linarith [le_max_left βZ βA, le_max_left (max βZ βA) (1 : ℝ),
      le_max_right (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1)]
  have hβA : βA ≤ β_g := by
    dsimp only [β_g]
    linarith [le_max_right βZ βA, le_max_left (max βZ βA) (1 : ℝ),
      le_max_right (max (max β_asm βfl) (max βx βt)) (max (max βZ βA) 1)]
  -- Continuity/measurability of `famA`, `deriv famA`, `famMu` on `Ici β_g`
  have hA_m : Measurable (fun β => if β_g ≤ β then famA K K' ν β else 0) :=
    measurable_ite_Ici_of_cont (hA_cd.continuousOn.mono hsub_asm)
  have hMu_m : Measurable (fun β => if β_g ≤ β then famMu K K' ν β else 0) :=
    measurable_ite_Ici_of_cont (hMu_cd.continuousOn.mono hsub_asm)
  have hAd_m : Measurable (fun β => if β_g ≤ β then deriv (famA K K' ν) β else 0) :=
    measurable_ite_Ici_of_cont
      (((hA_cd.mono Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub_asm_open)
  have hF_m : ∀ x ≥ 0, Measurable (fun β => if β_g ≤ β then asmF K K' β ν (mZero K K' β ν) x else 0) :=
    fun x hx => measurable_ite_Ici_of_cont ((hFW_pt x hx).1.continuousOn.mono hsub_asm)
  have hW_m : ∀ x ≥ 0, Measurable (fun β => if β_g ≤ β then asmW K K' β ν (mZero K K' β ν) x else 0) :=
    fun x hx => measurable_ite_Ici_of_cont ((hFW_pt x hx).2.continuousOn.mono hsub_asm)
  have hF'_m : ∀ x ≥ 0, Measurable (fun β => if β_g ≤ β then asmF' K K' β ν (mZero K K' β ν) x else 0) := by
    intro x hx
    let q : ℕ → ℝ → ℝ := fun n β =>
      ((n : ℝ) + 1) * ((if β_g ≤ β then asmF K K' β ν (mZero K K' β ν) (x + 1 / ((n : ℝ) + 1)) else 0) -
        (if β_g ≤ β then asmF K K' β ν (mZero K K' β ν) x else 0))
    have hq_m : ∀ n, Measurable (q n) := fun n =>
      measurable_const.mul ((hF_m (x + 1 / ((n : ℝ) + 1)) (by positivity)).sub (hF_m x hx))
    refine measurable_of_tendsto_metrizable hq_m (tendsto_pi_nhds.mpr fun β => ?_)
    by_cases hβ : β_g ≤ β
    · simp only [hβ, ↓reduceIte]
      obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
      have F := hA β (hβA.trans hβ) ν hνI _ hy hy0
      refine (tendsto_right_diff_quot (F.ode x hx).1).congr fun n => ?_
      simp only [q, hβ, ↓reduceIte]
    · simp only [hβ, ↓reduceIte]
      refine tendsto_const_nhds.congr fun n => ?_
      simp [q, hβ]
  have hW'_m : ∀ x ≥ 0, Measurable (fun β => if β_g ≤ β then asmW' K K' β ν (mZero K K' β ν) x else 0) := by
    intro x hx
    let q : ℕ → ℝ → ℝ := fun n β =>
      ((n : ℝ) + 1) * ((if β_g ≤ β then asmW K K' β ν (mZero K K' β ν) (x + 1 / ((n : ℝ) + 1)) else 0) -
        (if β_g ≤ β then asmW K K' β ν (mZero K K' β ν) x else 0))
    have hq_m : ∀ n, Measurable (q n) := fun n =>
      measurable_const.mul ((hW_m (x + 1 / ((n : ℝ) + 1)) (by positivity)).sub (hW_m x hx))
    refine measurable_of_tendsto_metrizable hq_m (tendsto_pi_nhds.mpr fun β => ?_)
    by_cases hβ : β_g ≤ β
    · simp only [hβ, ↓reduceIte]
      obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
      have F := hA β (hβA.trans hβ) ν hνI _ hy hy0
      refine (tendsto_right_diff_quot (F.ode x hx).2.2.1).congr fun n => ?_
      simp only [q, hβ, ↓reduceIte]
    · simp only [hβ, ↓reduceIte]
      refine tendsto_const_nhds.congr fun n => ?_
      simp [q, hβ]
  refine ⟨β_g, hβg0, fun x hx => ?_⟩
  have hE_m : Measurable (fun β => if β_g ≤ β then profE K K' β ν (mZero K K' β ν) x else 0) := by
    have heq : (fun β => if β_g ≤ β then profE K K' β ν (mZero K K' β ν) x else 0) =
        fun β => if β_g ≤ β then Real.exp (if β_g ≤ β then asmW K K' β ν (mZero K K' β ν) x else 0) else 0 := by
      ext β; by_cases hβ : β_g ≤ β <;> simp [hβ, profE, max_eq_left hx]
    rw [heq]; exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (Real.continuous_exp.measurable.comp (hW_m x hx)) measurable_const
  have hEF_m : Measurable (fun β => if β_g ≤ β then
      profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) else 0) := by
    have heq : (fun β => if β_g ≤ β then
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) else 0) =
        fun β => (if β_g ≤ β then profE K K' β ν (mZero K K' β ν) x else 0) *
          (if β_g ≤ β then asmF K K' β ν (mZero K K' β ν) x else 0) := by
      ext β; by_cases hβ : β_g ≤ β <;> simp [hβ, max_eq_left hx]
    rw [heq]; exact hE_m.mul (hF_m x hx)
  have hDFu_m : Measurable (fun β => if β_g ≤ β then srcDFa_u K K' ν β x else 0) := by
    have heq : (fun β => if β_g ≤ β then srcDFa_u K K' ν β x else 0) =
        fun β => x * ((if β_g ≤ β then asmF' K K' β ν (mZero K K' β ν) x else 0) +
          x * (((if β_g ≤ β then famA K K' ν β else 0) * x *
              (if β_g ≤ β then asmF' K K' β ν (mZero K K' β ν) x else 0) -
            ((if β_g ≤ β then famMu K K' ν β else 0) -
              (if β_g ≤ β then profE K K' β ν (mZero K K' β ν) x else 0)) *
              (if β_g ≤ β then asmF K K' β ν (mZero K K' β ν) x else 0)) / ν)) := by
      ext β; by_cases hβ : β_g ≤ β
      · simp only [hβ, ↓reduceIte, srcDFa_u, hx, profE, max_eq_left hx]
        obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
        have F := hA β (hβA.trans hβ) ν hνI _ hy hy0
        rw [((hasDerivAt_id' x).fun_mul (F.ode x hx).2.1).deriv]; dsimp only [famA, famMu]; ring
      · simp [hβ]
    rw [heq]
    exact measurable_const.mul ((hF'_m x hx).add (measurable_const.mul
      ((((hA_m.mul measurable_const).mul (hF'_m x hx)).sub
        ((hMu_m.sub hE_m).mul (hF_m x hx))).div_const ν)))
  have hDFv_m : Measurable (fun β => if β_g ≤ β then srcDFa_v K K' ν β x else 0) := by
    have heq : (fun β => if β_g ≤ β then srcDFa_v K K' ν β x else 0) =
        fun β => x * ((if β_g ≤ β then asmW' K K' β ν (mZero K K' β ν) x else 0) +
          x * ((if β_g ≤ β then famA K K' ν β else 0) * x *
              (if β_g ≤ β then asmW' K K' β ν (mZero K K' β ν) x else 0) -
            1 / ν * (if β_g ≤ β then profE K K' β ν (mZero K K' β ν) x else 0) *
              (if β_g ≤ β then asmF K K' β ν (mZero K K' β ν) x else 0) +
            2 * (if β_g ≤ β then famA K K' ν β else 0))) := by
      ext β; by_cases hβ : β_g ≤ β
      · simp only [hβ, ↓reduceIte, srcDFa_v, hx, profE, max_eq_left hx]
        obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
        have F := hA β (hβA.trans hβ) ν hνI _ hy hy0
        rw [(((hasDerivAt_id' x).fun_mul (F.ode x hx).2.2.2).add_const 2).deriv]; dsimp only [famA]; ring
      · simp [hβ]
    rw [heq]
    exact measurable_const.mul ((hW'_m x hx).add (measurable_const.mul
      ((((hA_m.mul measurable_const).mul (hW'_m x hx)).sub
        ((measurable_const.mul hE_m).mul (hF_m x hx))).add (measurable_const.mul hA_m))))
  have hFdu_m : Measurable (fun β => if β_g ≤ β then srcFaDot_u K K' ν β x else 0) := by
    let q : ℕ → ℝ → ℝ := fun n β =>
      if β_g ≤ β then
        -(x * (β * (((n : ℝ) + 1) *
          ((if β_g ≤ β + 1 / ((n : ℝ) + 1) then asmF' K K' (β + 1 / ((n : ℝ) + 1)) ν (mZero K K' (β + 1 / ((n : ℝ) + 1)) ν) x else 0) -
           (if β_g ≤ β then asmF' K K' β ν (mZero K K' β ν) x else 0)))))
      else 0
    have hq_m : ∀ n, Measurable (q n) := fun n =>
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        ((measurable_const.mul (measurable_id.mul (measurable_const.mul
          (((hF'_m x hx).comp (measurable_id.add measurable_const)).sub (hF'_m x hx))))).neg)
        measurable_const
    refine measurable_of_tendsto_metrizable hq_m (tendsto_pi_nhds.mpr fun β => ?_)
    by_cases hβ : β_g ≤ β
    · simp only [hβ, ↓reduceIte, srcFaDot_u, hx]
      obtain ⟨_, _, hform⟩ := hFlux β (hβfl.trans hβ) ν hνI
      have hd := (hform x hx).2
      have h1 := ((tendsto_right_diff_quot hd).const_mul β).const_mul x |>.neg
      rw [← hd.deriv] at h1
      refine h1.congr fun n => ?_
      have hβn : β_g ≤ β + 1 / ((n : ℝ) + 1) := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      simp only [q, hβ, hβn, ↓reduceIte]
    · simp only [hβ, ↓reduceIte]
      exact tendsto_const_nhds.congr fun n => by simp [q, hβ]
  have hFdv_m : Measurable (fun β => if β_g ≤ β then srcFaDot_v K K' ν β x else 0) := by
    let q : ℕ → ℝ → ℝ := fun n β =>
      if β_g ≤ β then
        -(x * (β * (((n : ℝ) + 1) *
          ((if β_g ≤ β + 1 / ((n : ℝ) + 1) then asmW' K K' (β + 1 / ((n : ℝ) + 1)) ν (mZero K K' (β + 1 / ((n : ℝ) + 1)) ν) x else 0) -
           (if β_g ≤ β then asmW' K K' β ν (mZero K K' β ν) x else 0)))))
      else 0
    have hq_m : ∀ n, Measurable (q n) := fun n =>
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        ((measurable_const.mul (measurable_id.mul (measurable_const.mul
          (((hW'_m x hx).comp (measurable_id.add measurable_const)).sub (hW'_m x hx))))).neg)
        measurable_const
    refine measurable_of_tendsto_metrizable hq_m (tendsto_pi_nhds.mpr fun β => ?_)
    by_cases hβ : β_g ≤ β
    · simp only [hβ, ↓reduceIte, srcFaDot_v, hx]
      obtain ⟨_, _, hform⟩ := hFlux β (hβfl.trans hβ) ν hνI
      have hd := (hform x hx).1
      have h1 := ((tendsto_right_diff_quot hd).const_mul β).const_mul x |>.neg
      rw [← hd.deriv] at h1
      refine h1.congr fun n => ?_
      have hβn : β_g ≤ β + 1 / ((n : ℝ) + 1) := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      simp only [q, hβ, hβn, ↓reduceIte]
    · simp only [hβ, ↓reduceIte]
      exact tendsto_const_nhds.congr fun n => by simp [q, hβ]
  have hc_m : Measurable (fun β => if β_g ≤ β then
      β * deriv (famA K K' ν) β / (2 * famA K K' ν β) else 0) := by
    have heq : (fun β => if β_g ≤ β then β * deriv (famA K K' ν) β / (2 * famA K K' ν β) else 0) =
        fun β => if β_g ≤ β then
          β * (if β_g ≤ β then deriv (famA K K' ν) β else 0) / (2 * (if β_g ≤ β then famA K K' ν β else 0))
        else 0 := by ext β; by_cases hβ : β_g ≤ β <;> simp [hβ]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_id.mul hAd_m).div (measurable_const.mul hA_m)) measurable_const
  have hDGu_m : Measurable (fun β => if β_g ≤ β then srcDG_u K K' ν β x else 0) := by
    have heq : (fun β => if β_g ≤ β then srcDG_u K K' ν β x else 0) =
        fun β => (if β_g ≤ β then srcFaDot_u K K' ν β x else 0) +
          (if β_g ≤ β then β * deriv (famA K K' ν) β / (2 * famA K K' ν β) else 0) *
          (if β_g ≤ β then srcDFa_u K K' ν β x else 0) := by
      ext β; by_cases hβ : β_g ≤ β
      · simp only [hβ, ↓reduceIte]
        rcases hx.lt_or_eq with hx0 | rfl
        · obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
          have F := hA β (hβA.trans hβ) ν hνI _ hy hy0
          have hxf : HasDerivAt (fun τ => τ * asmF' K K' β ν (mZero K K' β ν) τ)
              (deriv (fun τ => τ * asmF' K K' β ν (mZero K K' β ν) τ) x) x :=
            ((hasDerivAt_id' x).mul (F.ode x hx).2.1).differentiableAt.hasDerivAt
          have e1 : HasDerivAt
              (fun y₁ => β * deriv (fun β' => asmF K K' β' ν (mZero K K' β' ν) y₁) β +
                (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) *
                  -(y₁ * asmF' K K' β ν (mZero K K' β ν) y₁))
              (β * deriv (fun β' => asmF' K K' β' ν (mZero K K' β' ν) x) β +
                (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) *
                  -(deriv (fun τ => τ * asmF' K K' β ν (mZero K K' β ν) τ) x)) x :=
            ((hfx β (hβx.trans hβ) ν hνI x hx0).const_mul β).fun_add ((hxf.fun_neg).const_mul _)
          simp only [srcDG_u, srcFaDot_u, srcDFa_u, hx0.le, ↓reduceIte]
          change -x * deriv (fun y₁ => β * deriv (fun β' => asmF K K' β' ν (mZero K K' β' ν) y₁) β +
            (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) *
              -(y₁ * asmF' K K' β ν (mZero K K' β ν) y₁)) x = _
          rw [e1.deriv]; ring
        · simp [srcDG_u, srcFaDot_u, srcDFa_u]
      · simp [hβ]
    rw [heq]; exact hFdu_m.add (hc_m.mul hDFu_m)
  have hDGv_m : Measurable (fun β => if β_g ≤ β then srcDG_v K K' ν β x else 0) := by
    have heq : (fun β => if β_g ≤ β then srcDG_v K K' ν β x else 0) =
        fun β => (if β_g ≤ β then srcFaDot_v K K' ν β x else 0) +
          (if β_g ≤ β then β * deriv (famA K K' ν) β / (2 * famA K K' ν β) else 0) *
          (if β_g ≤ β then srcDFa_v K K' ν β x else 0) := by
      ext β; by_cases hβ : β_g ≤ β
      · simp only [hβ, ↓reduceIte]
        rcases hx.lt_or_eq with hx0 | rfl
        · obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hνI
          have F := hA β (hβA.trans hβ) ν hνI _ hy hy0
          have hxw : HasDerivAt (fun τ => τ * asmW' K K' β ν (mZero K K' β ν) τ)
              (deriv (fun τ => τ * asmW' K K' β ν (mZero K K' β ν) τ + 2) x) x := by
            rw [deriv_add_const]; exact ((hasDerivAt_id' x).mul (F.ode x hx).2.2.2).differentiableAt.hasDerivAt
          have e2 : HasDerivAt
              (fun y₁ => β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) y₁) β +
                (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) *
                  (-(y₁ * asmW' K K' β ν (mZero K K' β ν) y₁) - 2))
              (β * deriv (fun β' => asmW' K K' β' ν (mZero K K' β' ν) x) β +
                (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) *
                  -(deriv (fun τ => τ * asmW' K K' β ν (mZero K K' β ν) τ + 2) x)) x :=
            ((htx β (hβt.trans hβ) ν hνI x hx0).const_mul β).fun_add (((hxw.fun_neg).sub_const 2).const_mul _)
          simp only [srcDG_v, srcFaDot_v, srcDFa_v, hx0.le, ↓reduceIte]
          change -x * deriv (fun y₁ => β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) y₁) β +
            (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) *
              (-(y₁ * asmW' K K' β ν (mZero K K' β ν) y₁) - 2)) x = _
          rw [e2.deriv]; ring
        · simp [srcDG_v, srcFaDot_v, srcDFa_v]
      · simp [hβ]
    rw [heq]; exact hFdv_m.add (hc_m.mul hDFv_m)
  exact ⟨hE_m, hEF_m, hDFu_m, hDFv_m, hDGu_m, hDGv_m, hFdu_m, hFdv_m⟩

set_option maxHeartbeats 1200000 in
/-- Pointwise sign & dual-functional identification on a single left open interval `Ioo (c - δc) c`. -/
private lemma modal_left_interval_sign_at {ν N₀ β_base c δc : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha_c : 0 < Canon.a K K' ν c)
    (hc_base : β_base ≤ c) (hsub_c : Ioo (c - δc) c ⊆ Ici β_base)
    (hmono_a : StrictMonoOn (Canon.a K K' ν) (Ici β_base))
    (hE_ref : ∀ s ≥ β_base, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν s ξ = ProfileC1.refE K K' ν s ξ)
    (hR_ref : ∀ s ≥ β_base, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν s ξ = ProfileC1.refR K K' ν s ξ)
    {C_red C_rhs C_proj C_wg C_col : ℝ} {k_red k_rhs k_proj k_wg k_col : ℕ}
    (W_c : Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
      k_red k_rhs k_proj k_wg k_col c hν1 hν2 ha_c δc)
    (hStat_all : ∀ s ≥ β_base, ∀ ha_s : 0 < Canon.a K K' ν s,
      800 ≤ Canon.a K K' ν s ∧
      Canon.IsCanonProf K K' ν s (Canon.prof K K' ν s) ∧
      Canon.lamS K K' ν s < 0 ∧ |Canon.lamS K K' ν s| ≤ 1 ∧
      0 < Canon.lamA K K' ν s ∧ |Canon.lamA K K' ν s| ≤ 1 ∧
      sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν s) ⊆ nonEig (Canon.L K K' ν s hν1 hν2.le ha_s) ∧
      Canon.L K K' ν s hν1 hν2.le ha_s (Canon.phiS K K' ν s hν1 hν2.le ha_s) =
        (Canon.lamS K K' ν s : ℂ) • (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      Canon.hilbNormSq (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) = 1 ∧
      star (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) =
        (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) ∧
      Canon.HasCanonSign ha_s (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      Canon.L K K' ν s hν1 hν2.le ha_s (Canon.phiA K K' ν s hν1 hν2.le ha_s) =
        (Canon.lamA K K' ν s : ℂ) • (Canon.phiA K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      (∀ g : Canon.H2 (Canon.a K K' ν s), Canon.rieszC K K' ν s hν1 hν2.le ha_s g =
        Canon.psiS K K' ν s hν1 hν2.le ha_s g • (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) +
        Canon.psiA K K' ν s hν1 hν2.le ha_s g • (Canon.phiA K K' ν s hν1 hν2.le ha_s : Canon.H2 _)))
    {t : ℝ} (ht : t ∈ Ioo (c - δc) c) (ha_t : 0 < Canon.a K K' ν t) :
    let hle : Canon.a K K' ν t ≤ Canon.a K K' ν c := (hmono_a (hsub_c ht) hc_base ht.2).le
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ouEmbed2 ha_t ha_c hle (Canon.phiS K K' ν t hν1 hν2.le ha_t) =
        (s : ℂ) • Canon.phiSdom K K' ν c hν1 hν2.le ha_c t ∧
      ouEmbed2 ha_t ha_c hle (Canon.phiA K K' ν t hν1 hν2.le ha_t) =
        Canon.phiAdom K K' ν N₀ c hν1 hν2.le ha_c t ∧
      (∀ g : Canon.H2 (Canon.a K K' ν t),
        Canon.psiS K K' ν t hν1 hν2.le ha_t g =
          (s : ℂ) * Canon.psiSdom K K' ν c hν1 hν2.le ha_c t (ouEmbed hle g.1, ouEmbed hle g.2) ∧
        Canon.psiA K K' ν t hν1 hν2.le ha_t g =
          Canon.ellAdom K K' ν N₀ c hν1 hν2.le ha_c t (ouEmbed hle g.1, ouEmbed hle g.2)) := by
  have ht_base : β_base ≤ t := hsub_c ht
  have ht_ball : t ∈ ball c δc := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith only [ht.1, ht.2]
  have hle : Canon.a K K' ν t ≤ Canon.a K K' ν c := (hmono_a ht_base hc_base ht.2).le
  have hst_c := hStat_all c hc_base ha_c
  have hst_t := hStat_all t ht_base ha_t
  let P_c := W_c.hproj.hdom
  -- Intertwining `Ldom c t (ouEmbed2 U) = (ouEmbed (L_t U).1, ouEmbed (L_t U).2)`
  have hinter : ∀ U : (ouDomain ha_t).prod (ouDomain ha_t),
      Canon.Ldom K K' ν c hν1 hν2.le ha_c t (ouEmbed2 ha_t ha_c hle U) =
        (ouEmbed hle (Canon.L K K' ν t hν1 hν2.le ha_t U).1,
         ouEmbed hle (Canon.L K K' ν t hν1 hν2.le ha_t U).2) := fun U => by
    rw [Canon.Ldom_eq_fixedCoupledOp hν1 hν2 ha_c (hE_ref c hc_base) (hR_ref c hc_base)
      (hE_ref t ht_base) (hR_ref t ht_base) hst_c.2.1 hst_t.2.1]
    exact fixedCoupledOp_ouEmbed2 ha_t ha_c hle hν1 hν2.le (Canon.prof K K' ν t) U
  -- `ouEmbed2 (phiS t)` is an eigenvector of `Ldom c t` for `lamS t`, hence fixed by `PiS c t`
  set eS := ouEmbed2 ha_t ha_c hle (Canon.phiS K K' ν t hν1 hν2.le ha_t)
  set eA := ouEmbed2 ha_t ha_c hle (Canon.phiA K K' ν t hν1 hν2.le ha_t)
  have heS_eig : Canon.Ldom K K' ν c hν1 hν2.le ha_c t eS = (Canon.lamS K K' ν t : ℂ) • dom0Incl ha_c eS := by
    rw [hinter, hst_t.2.2.2.2.2.2.2.1, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul]; rfl
  have heS_fix := (P_c.hball_spec t ht_ball).2.2.2.2.2.2.1 eS heS_eig
  have heS_span : dom0Incl ha_c eS =
      Canon.psiSdom K K' ν c hν1 hν2.le ha_c t (dom0Incl ha_c eS) •
        dom0Incl ha_c (Canon.phiSdom K K' ν c hν1 hν2.le ha_c t) := by
    have h1 := (W_c.hball t ht_ball).2.2.2.2.2.2.2 (dom0Incl ha_c eS)
    rwa [heS_fix] at h1
  have heS_eq_sc : eS = Canon.psiSdom K K' ν c hν1 hν2.le ha_c t (dom0Incl ha_c eS) •
      Canon.phiSdom K K' ν c hν1 hν2.le ha_c t :=
    dom0Incl_injective ha_c (by rw [map_smul]; exact heS_span)
  -- `eS` is real (`dom0StarL`) and has `movingNormSq ... t eS = hilbNormSq (phiS t) = 1`
  have heS_star : dom0StarL ha_c eS = eS := by
    apply dom0Incl_injective ha_c
    rw [dom0Incl_dom0StarL, ouEmbed2_incl]
    have hst1 := congrArg Prod.fst hst_t.2.2.2.2.2.2.2.2.2.1
    have hst2 := congrArg Prod.snd hst_t.2.2.2.2.2.2.2.2.2.1
    rw [Prod.fst_star] at hst1
    rw [Prod.snd_star] at hst2
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [Lp.coeFn_star (ouEmbed hle (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).1),
        ouEmbed_ae hle (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).1,
        (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le
          (Lp.coeFn_star (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).1),
        (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le (Lp.ext_iff.mp hst1)] with x h1 h2 h3 h4
      rw [Prod.fst_star, h1, Pi.star_apply, h2, ← Pi.star_apply, ← h3, h4]
    · filter_upwards [Lp.coeFn_star (ouEmbed hle (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).2),
        ouEmbed_ae hle (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).2,
        (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le
          (Lp.coeFn_star (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).2),
        (Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)).ae_le (Lp.ext_iff.mp hst2)] with x h1 h2 h3 h4
      rw [Prod.snd_star, h1, Pi.star_apply, h2, ← Pi.star_apply, ← h3, h4]
  have heS_mnorm : Canon.movingNormSq K K' ν c ha_c t eS = 1 := by
    let u1 : ouDomain ha_t := ⟨(Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).1,
      (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).1⟩
    let u2 : ouDomain ha_t := ⟨(Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).2,
      (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).2⟩
    have hr1 := (ouEmbed_ouDomain ha_t ha_c hle u1).choose_spec.2.1
    have hr2 := (ouEmbed_ouDomain ha_t ha_c hle u2).choose_spec.2.1
    have h1 : Canon.movingNormSq K K' ν c ha_c t eS =
        Canon.movingNormSq K K' ν t ha_t t (dom0OfDom ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t)) := by
      unfold Canon.movingNormSq
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [ouEmbed2_incl, dom0Incl_dom0OfDom, hr1 x hx.le, hr2 x hx.le]
    rw [h1, Canon.movingNormSq_self ha_t, dom0Incl_dom0OfDom, hst_t.2.2.2.2.2.2.2.2.1]
  -- Deduce `psiSdom c t (dom0Incl eS) = (s : ℂ)` with `s ∈ {1, -1}`
  let z_s : ℂ := Canon.psiSdom K K' ν c hν1 hν2.le ha_c t (dom0Incl ha_c eS)
  have hmn_phi : Canon.movingNormSq K K' ν c ha_c t (Canon.phiSdom K K' ν c hν1 hν2.le ha_c t) = 1 :=
    (W_c.hball t ht_ball).2.2.2.1
  have hphi_ne : Canon.phiSdom K K' ν c hν1 hν2.le ha_c t ≠ 0 := by
    intro h0
    have : Canon.movingNormSq K K' ν c ha_c t 0 = 0 := by
      unfold Canon.movingNormSq
      have hzero : ∀ x > 0, (‖ouRep ha_c (dom0Incl ha_c 0).1 x‖ ^ 2 +
          ‖ouRep ha_c (dom0Incl ha_c 0).2 x‖ ^ 2) * gw (Canon.a K K' ν t) x = 0 := fun x hx => by
        rw [map_zero, Prod.fst_zero, Prod.snd_zero, CentralSp.ouRep_zero ha_c hx.le]; simp
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hzero x (mem_Ioi.mp hx)), integral_zero]
    rw [h0, this] at hmn_phi; norm_num at hmn_phi
  have hzs_norm : ‖z_s‖ ^ 2 = 1 := by
    have h1 := heS_mnorm
    rw [heS_eq_sc, Canon.movingNormSq_smul ha_c, hmn_phi, mul_one] at h1
    exact h1
  have hzs_conj : star z_s = z_s := by
    set φ := Canon.phiSdom K K' ν c hν1 hν2.le ha_c t
    have h1 := congrArg (dom0StarL ha_c) heS_eq_sc
    rw [heS_star] at h1
    have h2 : dom0StarL ha_c (z_s • φ) = (star z_s) • φ :=
      dom0Incl_injective ha_c (by
        rw [dom0Incl_dom0StarL, map_smul, map_smul, Prod_Lp_star_smul, ← dom0Incl_dom0StarL,
          (W_c.hball t ht_ball).1]; rfl)
    rw [h2] at h1
    have hsub : (star z_s - z_s) • dom0Incl ha_c φ = 0 := by
      rw [sub_smul, ← map_smul, ← map_smul, ← h1, ← heS_eq_sc, sub_self]
    have hφ_incl_ne : dom0Incl ha_c φ ≠ 0 := fun h0 =>
      hphi_ne (dom0Incl_injective ha_c (h0.trans (map_zero _).symm))
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ_incl_ne)
  have hzs_im : z_s.im = 0 := by
    have h := congrArg Complex.im hzs_conj
    simp only [RCLike.star_def, Complex.conj_im] at h
    linarith only [h]
  let s : ℝ := z_s.re
  have hzs_eq : z_s = (s : ℂ) := Complex.ext rfl (by simp [hzs_im])
  have hs_pm : s = 1 ∨ s = -1 := by
    rw [hzs_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hzs_norm
    exact sq_eq_one_iff.mp hzs_norm
  have hs_sq : (s : ℂ) * (s : ℂ) = 1 := by rcases hs_pm with h | h <;> rw [h] <;> norm_num
  -- `eA = phiAdom c t` (both agree pointwise on `[0, ∞)` by `P_c.hphiA_ball`)
  have heA_eq : eA = Canon.phiAdom K K' ν N₀ c hν1 hν2.le ha_c t := by
    apply dom0Incl_injective ha_c
    let u1 : ouDomain ha_t := ⟨(Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).1,
      (Submodule.mem_prod.mp (Canon.phiA K K' ν t hν1 hν2.le ha_t).2).1⟩
    let u2 : ouDomain ha_t := ⟨(Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 (Canon.a K K' ν t)).2,
      (Submodule.mem_prod.mp (Canon.phiA K K' ν t hν1 hν2.le ha_t).2).2⟩
    have hr1 := (ouEmbed_ouDomain ha_t ha_c hle u1).choose_spec.2.1
    have hr2 := (ouEmbed_ouDomain ha_t ha_c hle u2).choose_spec.2.1
    have hrepA := (P_c.hphiA_ball t ht_ball).2.2.2.2 ha_t
    let φA_ct := Canon.phiAdom K K' ν N₀ c hν1 hν2.le ha_c t
    have hfmA1 : (dom0Incl ha_c φA_ct).1 ∈ formDomain ha_c :=
      mem_formDomain_of_ouDomain ha_c ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha_c φA_ct).2).1⟩
    have hfmA2 : (dom0Incl ha_c φA_ct).2 ∈ formDomain ha_c :=
      mem_formDomain_of_ouDomain ha_c ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha_c φA_ct).2).2⟩
    have hfme1 : (dom0Incl ha_c eA).1 ∈ formDomain ha_c :=
      mem_formDomain_of_ouDomain ha_c ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha_c eA).2).1⟩
    have hfme2 : (dom0Incl ha_c eA).2 ∈ formDomain ha_c :=
      mem_formDomain_of_ouDomain ha_c ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha_c eA).2).2⟩
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(ouRep_spec ha_c hfme1).2.1, (ouRep_spec ha_c hfmA1).2.1,
        ae_ouMeasure_of_pos (b := Canon.a K K' ν c) fun x hx => hx] with x h1 h2 hpos
      rw [h1, h2, hrepA.1 x hpos.le]; exact hr1 x hpos.le
    · filter_upwards [(ouRep_spec ha_c hfme2).2.1, (ouRep_spec ha_c hfmA2).2.1,
        ae_ouMeasure_of_pos (b := Canon.a K K' ν c) fun x hx => hx] with x h1 h2 hpos
      rw [h1, h2, hrepA.2 x hpos.le]; exact hr2 x hpos.le
  -- Dual functionals `psiS t` and `psiA t` via `left_eig_rieszP_eq` on `H2 (a_t)`
  let emb2 : Canon.H2 (Canon.a K K' ν t) →L[ℂ] Canon.H2 (Canon.a K K' ν c) :=
    ((ouEmbed hle).comp (ContinuousLinearMap.fst ℂ _ _)).prod
      ((ouEmbed hle).comp (ContinuousLinearMap.snd ℂ _ _))
  let φS_pull : Canon.H2 (Canon.a K K' ν t) →L[ℂ] ℂ :=
    (Canon.psiSdom K K' ν c hν1 hν2.le ha_c t).comp emb2
  let φA_pull : Canon.H2 (Canon.a K K' ν t) →L[ℂ] ℂ :=
    (Canon.ellAdom K K' ν N₀ c hν1 hν2.le ha_c t).comp emb2
  have hψS_eig : ∀ U : (ouDomain ha_t).prod (ouDomain ha_t),
      φS_pull (Canon.L K K' ν t hν1 hν2.le ha_t U) = (Canon.lamS K K' ν t : ℂ) * φS_pull (U : Canon.H2 _) := by
    intro U
    show Canon.psiSdom K K' ν c hν1 hν2.le ha_c t
      ((ouEmbed hle) (Canon.L K K' ν t hν1 hν2.le ha_t U).1,
       (ouEmbed hle) (Canon.L K K' ν t hν1 hν2.le ha_t U).2) =
      (Canon.lamS K K' ν t : ℂ) * Canon.psiSdom K K' ν c hν1 hν2.le ha_c t
        ((ouEmbed hle) U.1.1, (ouEmbed hle) U.1.2)
    rw [← hinter U]
    have h1 := (W_c.hball t ht_ball).2.2.2.2.2.1 (Canon.Ldom K K' ν c hν1 hν2.le ha_c t (ouEmbed2 ha_t ha_c hle U))
    rw [(P_c.hball_spec t ht_ball).2.2.2.2.2.1 (ouEmbed2 ha_t ha_c hle U), map_smul, map_smul, smul_eq_mul,
      (W_c.hball t ht_ball).2.2.2.2.2.1] at h1
    exact h1.symm
  have hψA_eig : ∀ U : (ouDomain ha_t).prod (ouDomain ha_t),
      φA_pull (Canon.L K K' ν t hν1 hν2.le ha_t U) = (Canon.lamA K K' ν t : ℂ) * φA_pull (U : Canon.H2 _) := by
    intro U
    show Canon.ellAdom K K' ν N₀ c hν1 hν2.le ha_c t
      ((ouEmbed hle) (Canon.L K K' ν t hν1 hν2.le ha_t U).1,
       (ouEmbed hle) (Canon.L K K' ν t hν1 hν2.le ha_t U).2) =
      (Canon.lamA K K' ν t : ℂ) * Canon.ellAdom K K' ν N₀ c hν1 hν2.le ha_c t
        ((ouEmbed hle) U.1.1, (ouEmbed hle) U.1.2)
    rw [← hinter U]
    show dom0EvalU0 ha_c (Canon.PiA K K' ν N₀ c hν1 hν2.le ha_c t
      (Canon.Ldom K K' ν c hν1 hν2.le ha_c t (ouEmbed2 ha_t ha_c hle U))) =
      (Canon.lamA K K' ν t : ℂ) * dom0EvalU0 ha_c (Canon.PiA K K' ν N₀ c hν1 hν2.le ha_c t
        (dom0Incl ha_c (ouEmbed2 ha_t ha_c hle U)))
    rw [(P_c.hball_spec t ht_ball).2.2.2.2.2.2.2.2.2.2.1 (ouEmbed2 ha_t ha_c hle U), map_smul, smul_eq_mul]
  have hφS_on_S : φS_pull (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) = (s : ℂ) := by
    change Canon.psiSdom K K' ν c hν1 hν2.le ha_c t (dom0Incl ha_c eS) = (s : ℂ); exact hzs_eq
  have hφS_on_A : φS_pull (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _) = 0 := by
    have h1 := hψS_eig (Canon.phiA K K' ν t hν1 hν2.le ha_t)
    rw [hst_t.2.2.2.2.2.2.2.2.2.2.2.1, map_smul, smul_eq_mul] at h1
    have hsub : ((Canon.lamA K K' ν t : ℂ) - (Canon.lamS K K' ν t : ℂ)) *
        φS_pull (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hst_t.2.2.1, hst_t.2.2.2.2.1])))
  have hφA_on_A : φA_pull (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _) = 1 := by
    change Canon.ellAdom K K' ν N₀ c hν1 hν2.le ha_c t (dom0Incl ha_c eA) = 1
    rw [heA_eq]; exact (P_c.hphiA_ball t ht_ball).2.2.2.1
  have hφA_on_S : φA_pull (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) = 0 := by
    have h1 := hψA_eig (Canon.phiS K K' ν t hν1 hν2.le ha_t)
    rw [hst_t.2.2.2.2.2.2.2.1, map_smul, smul_eq_mul] at h1
    have hsub : ((Canon.lamS K K' ν t : ℂ) - (Canon.lamA K K' ν t : ℂ)) *
        φA_pull (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hst_t.2.2.1, hst_t.2.2.2.2.1])))
  have HR_t := Canon.res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha_t
  have hRct : ContinuousOn (Canon.res K K' ν t hν1 hν2.le ha_t) (sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν t)) :=
    (Canon.res_differentiableOn hν1 hν2.le ha_t).continuousOn.mono hst_t.2.2.2.2.2.2.1
  have hr_t : 0 < (1 / 32 : ℝ) * Canon.a K K' ν t := by positivity
  have hdS_t : dist (Canon.lamS K K' ν t : ℂ) 0 < (1 / 32 : ℝ) * Canon.a K K' ν t := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hst_t.1, hst_t.2.2.2.1]
  have hdA_t : dist (Canon.lamA K K' ν t : ℂ) 0 < (1 / 32 : ℝ) * Canon.a K K' ν t := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hst_t.1, hst_t.2.2.2.2.2.1]
  refine ⟨s, hs_pm, hzs_eq ▸ heS_eq_sc, heA_eq, fun g => ⟨?_, ?_⟩⟩
  · have h1 := left_eig_rieszP_eq HR_t hr_t hst_t.2.2.2.2.2.2.1 hRct hdS_t hψS_eig g
    change φS_pull (Canon.rieszC K K' ν t hν1 hν2.le ha_t g) = φS_pull g at h1
    rw [hst_t.2.2.2.2.2.2.2.2.2.2.2.2 g, map_add, map_smul, map_smul, hφS_on_S, hφS_on_A,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h1
    have h2 : (s : ℂ) * (Canon.psiS K K' ν t hν1 hν2.le ha_t g * (s : ℂ)) = (s : ℂ) * φS_pull g :=
      congrArg ((s : ℂ) * ·) h1
    calc Canon.psiS K K' ν t hν1 hν2.le ha_t g
        = ((s : ℂ) * (s : ℂ)) * Canon.psiS K K' ν t hν1 hν2.le ha_t g := by rw [hs_sq, one_mul]
      _ = (s : ℂ) * (Canon.psiS K K' ν t hν1 hν2.le ha_t g * (s : ℂ)) := by ring
      _ = (s : ℂ) * φS_pull g := h2
  · have h1 := left_eig_rieszP_eq HR_t hr_t hst_t.2.2.2.2.2.2.1 hRct hdA_t hψA_eig g
    change φA_pull (Canon.rieszC K K' ν t hν1 hν2.le ha_t g) = φA_pull g at h1
    rw [hst_t.2.2.2.2.2.2.2.2.2.2.2.2 g, map_add, map_smul, map_smul, hφA_on_S, hφA_on_A,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one] at h1
    exact h1

set_option maxHeartbeats 2800000 in
/-- Single left-interval (`Ioo (b - δ) b`) identification and Borel measurability for all modal
sources (`srcMS`, `srcMA`, `srcWS`, `srcWA`) using `ouEmbed2` (since `a_t < a_b` on `t < b`)! -/
private lemma modal_left_interval_measurable {ν N₀ β_base b δ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν b) (_hδ0 : 0 < δ)
    (hsub_base : Ioo (b - δ) b ⊆ Ici β_base) (hb_base : β_base ≤ b)
    (hmono_a : StrictMonoOn (Canon.a K K' ν) (Ici β_base))
    (hcont_a : ContinuousOn (Canon.a K K' ν) (Ici β_base))
    (hE_ref : ∀ s ≥ β_base, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν s ξ = ProfileC1.refE K K' ν s ξ)
    (hR_ref : ∀ s ≥ β_base, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν s ξ = ProfileC1.refR K K' ν s ξ)
    {C_red C_rhs C_proj C_wg C_col : ℝ} {k_red k_rhs k_proj k_wg k_col : ℕ}
    (hWG_all : ∀ s ≥ β_base, ∃ (ha_s : 0 < Canon.a K K' ν s) (δ_s : ℝ),
      Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
        k_red k_rhs k_proj k_wg k_col s hν1 hν2 ha_s δ_s)
    (W_b : Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
      k_red k_rhs k_proj k_wg k_col b hν1 hν2 ha₀ δ)
    (hStat_all : ∀ s ≥ β_base, ∀ ha_s : 0 < Canon.a K K' ν s,
      800 ≤ Canon.a K K' ν s ∧
      Canon.IsCanonProf K K' ν s (Canon.prof K K' ν s) ∧
      Canon.lamS K K' ν s < 0 ∧ |Canon.lamS K K' ν s| ≤ 1 ∧
      0 < Canon.lamA K K' ν s ∧ |Canon.lamA K K' ν s| ≤ 1 ∧
      sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν s) ⊆ nonEig (Canon.L K K' ν s hν1 hν2.le ha_s) ∧
      Canon.L K K' ν s hν1 hν2.le ha_s (Canon.phiS K K' ν s hν1 hν2.le ha_s) =
        (Canon.lamS K K' ν s : ℂ) • (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      Canon.hilbNormSq (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) = 1 ∧
      star (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) =
        (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) ∧
      Canon.HasCanonSign ha_s (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      Canon.L K K' ν s hν1 hν2.le ha_s (Canon.phiA K K' ν s hν1 hν2.le ha_s) =
        (Canon.lamA K K' ν s : ℂ) • (Canon.phiA K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      (∀ g : Canon.H2 (Canon.a K K' ν s), Canon.rieszC K K' ν s hν1 hν2.le ha_s g =
        Canon.psiS K K' ν s hν1 hν2.le ha_s g • (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) +
        Canon.psiA K K' ν s hν1 hν2.le ha_s g • (Canon.phiA K K' ν s hν1 hν2.le ha_s : Canon.H2 _))) :
    ∀ x ≥ 0,
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcMS_u K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcMS_v K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcMA_u K K' ν N₀ t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcMA_v K K' ν N₀ t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcWS_u K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcWS_v K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcWA_u K K' ν N₀ t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ) b then srcWA_v K K' ν N₀ t x else 0) := by
  let P_b := W_b.hproj.hdom
  let I_b : Set ℝ := Ioo (b - δ) b
  have hI_ball : I_b ⊆ ball b δ := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith only [ht.1, ht.2]
  have hst_b := hStat_all b hb_base ha₀
  let φS_b := Canon.phiSdom K K' ν b hν1 hν2.le ha₀
  let φA_b := Canon.phiAdom K K' ν N₀ b hν1 hν2.le ha₀
  let ψS_b := Canon.psiSdom K K' ν b hν1 hν2.le ha₀
  let ℓA_b := Canon.ellAdom K K' ν N₀ b hν1 hν2.le ha₀
  -- Helper: on any left interval `Ioo (c - δc) c` (`c ≥ β_base`), `Canon.phiS t` embeds as `s(t) • φS_c(t)` (`s(t) ∈ {±1}`)
  have hsign_at : ∀ (c δc : ℝ) (ha_c : 0 < Canon.a K K' ν c)
      (hc_base : β_base ≤ c) (hsub_c : Ioo (c - δc) c ⊆ Ici β_base),
      Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
        k_red k_rhs k_proj k_wg k_col c hν1 hν2 ha_c δc →
      ∀ t (ht : t ∈ Ioo (c - δc) c) (ha_t : 0 < Canon.a K K' ν t),
        let hle : Canon.a K K' ν t ≤ Canon.a K K' ν c := (hmono_a (hsub_c ht) hc_base ht.2).le
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ouEmbed2 ha_t ha_c hle (Canon.phiS K K' ν t hν1 hν2.le ha_t) =
            (s : ℂ) • Canon.phiSdom K K' ν c hν1 hν2.le ha_c t ∧
          ouEmbed2 ha_t ha_c hle (Canon.phiA K K' ν t hν1 hν2.le ha_t) =
            Canon.phiAdom K K' ν N₀ c hν1 hν2.le ha_c t ∧
          (∀ g : Canon.H2 (Canon.a K K' ν t),
            Canon.psiS K K' ν t hν1 hν2.le ha_t g =
              (s : ℂ) * Canon.psiSdom K K' ν c hν1 hν2.le ha_c t (ouEmbed hle g.1, ouEmbed hle g.2) ∧
            Canon.psiA K K' ν t hν1 hν2.le ha_t g =
              Canon.ellAdom K K' ν N₀ c hν1 hν2.le ha_c t (ouEmbed hle g.1, ouEmbed hle g.2)) :=
    fun _ _ ha_c hc_base hsub_c W_c _ ht ha_t =>
      modal_left_interval_sign_at hν1 hν2 ha_c hc_base hsub_c hmono_a hE_ref hR_ref W_c hStat_all ht ha_t
  -- Define explicit Hermite integrals `I_n^i(t)` on `I_b` to prove Borel measurability of the sign `s_b(t)`
  let signFn : ℝ → ℝ := fun t =>
    if h : t ∈ I_b then
      (hsign_at b δ ha₀ hb_base hsub_base W_b t h (hWG_all t (hsub_base h)).choose).choose
    else 0
  have hsign_pm : ∀ t ∈ I_b, signFn t = 1 ∨ signFn t = -1 := fun t ht => by
    simp only [signFn, dite_eq_left ht]
    exact (hsign_at b δ ha₀ hb_base hsub_base W_b t ht (hWG_all t (hsub_base ht)).choose).choose_spec.1
  have hsign_meas : Measurable signFn := by
    -- Helper: `ContinuousOn f S` on any measurable set `S` gives `Measurable (if · ∈ S then f · else 0)`
    have hmeas_ite_cont : ∀ {S : Set ℝ} {f : ℝ → ℝ}, MeasurableSet S → ContinuousOn f S →
        Measurable (fun t : ℝ => if t ∈ S then f t else 0) := fun {S} {f} hS hf => by
      have hm : Measurable (fun x : S => f x.1) := hf.domRestrict.measurable
      intro B hB
      have hsplit : (fun t => if t ∈ S then f t else 0) ⁻¹' B =
          (if (0 : ℝ) ∈ B then Sᶜ else ∅) ∪ (Subtype.val '' ((fun x : S => f x.1) ⁻¹' B)) := by
        ext t; by_cases ht : t ∈ S <;> simp [ht]
      rw [hsplit]
      refine MeasurableSet.union (by by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0, hS.compl])
        ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hm hB))
    -- Carathéodory integrals `J1 n t`, `J2 n t` on `I_b`
    let J1 : ℕ → ℝ → ℝ := fun n t =>
      ∫ x in Ioi (0 : ℝ), hermFun (Canon.a K K' ν t) n x *
        (ouRep ha₀ (dom0Incl ha₀ (φS_b t)).1 x).re * gw (Canon.a K K' ν t) x
    let J2 : ℕ → ℝ → ℝ := fun n t =>
      ∫ x in Ioi (0 : ℝ), hermFun (Canon.a K K' ν t) n x *
        (ouRep ha₀ (dom0Incl ha₀ (φS_b t)).2 x).re * gw (Canon.a K K' ν t) x
    have hcont_φS : ContinuousOn φS_b I_b := W_b.hphiS_cd.continuousOn.mono hI_ball
    have hcont_a_I : ContinuousOn (Canon.a K K' ν) I_b := hcont_a.mono hsub_base
    have hmeas_int : ∀ (n : ℕ) (eval : ∀ {x : ℝ}, 0 ≤ x → dom0Submodule ha₀ →L[ℂ] ℂ)
        (rep : dom0Submodule ha₀ → ℝ → ℝ)
        (hrep_eq : ∀ w x (hx : 0 ≤ x), rep w x = (eval hx w).re)
        (hrep_cont : ∀ w, ContinuousOn (rep w) (Ici 0)),
        Measurable (fun t => if t ∈ I_b then
          ∫ x in Ioi (0 : ℝ), hermFun (Canon.a K K' ν t) n x * rep (φS_b t) x * gw (Canon.a K K' ν t) x else 0) := by
      intro n eval rep hrep_eq hrep_cont
      let g : ℝ → ℝ → ℝ := fun t x =>
        hermFun (Canon.a K K' ν t) n x * rep (φS_b t) x * gw (Canon.a K K' ν t) x
      have hg_cont : ∀ t ∈ I_b, ContinuousOn (g t) (Ici 0) := fun t _ =>
        (((continuous_hermFun (Canon.a K K' ν t) n).continuousOn).mul (hrep_cont (φS_b t))).mul
          (continuous_gw (Canon.a K K' ν t)).continuousOn
      have hg_meas : ∀ x ≥ 0, Measurable (fun t => if t ∈ I_b then g t x else 0) := fun x hx => by
        convert hmeas_ite_cont isOpen_Ioo.measurableSet ?_
        have hc_h : ContinuousOn (fun t => hermFun (Canon.a K K' ν t) n x) I_b := by
          unfold hermFun hermC
          refine ContinuousOn.div
            ((Polynomial.continuous_aeval _).comp_continuousOn ((Real.continuous_sqrt.comp_continuousOn hcont_a_I).mul continuousOn_const))
            (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div
              (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hcont_a_I))
              (fun t ht => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hWG_all t (hsub_base ht)).choose).ne')))
            (fun t ht => (hermC_pos (hWG_all t (hsub_base ht)).choose n).ne')
        have hc_r : ContinuousOn (fun t => rep (φS_b t) x) I_b :=
          ((Complex.continuous_re.comp (eval hx).continuous).comp_continuousOn hcont_φS).congr
            fun t _ => hrep_eq (φS_b t) x hx
        have hc_g : ContinuousOn (fun t => gw (Canon.a K K' ν t) x) I_b :=
          Real.continuous_exp.comp_continuousOn
            ((hcont_a_I.mul continuousOn_const).neg.div_const 2)
        exact (hc_h.mul hc_r).mul hc_g
      let G : ℝ × ℝ → ℝ := fun p => if p.1 ∈ I_b ∧ 0 ≤ p.2 then g p.1 p.2 else 0
      have hG_m : Measurable G := by
        convert measurable_caratheodory_Ici hg_cont (by convert hg_meas)
      have hint_m : Measurable (fun t => ∫ x in Ioi (0 : ℝ), G (t, x)) :=
        (hG_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
      have hfun_eq : (fun t => ∫ x in Ioi (0 : ℝ), G (t, x)) =
          fun t => if t ∈ I_b then ∫ x in Ioi (0 : ℝ), hermFun (Canon.a K K' ν t) n x * rep (φS_b t) x * gw (Canon.a K K' ν t) x else 0 := by
        ext t
        by_cases ht : t ∈ I_b
        · simp only [ht, ↓reduceIte]
          exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [G, g, ht, (mem_Ioi.mp hx).le]
        · simp only [ht, ↓reduceIte]
          have h0 : ∀ x, G (t, x) = 0 := fun x => by simp [G, ht]
          simp_rw [h0, integral_zero]
      exact hfun_eq ▸ hint_m
    have hJ1_m : ∀ n, Measurable (fun t => if t ∈ I_b then J1 n t else 0) := fun n =>
      hmeas_int n (fun hx => dom0Eval1 ha₀ hx) (fun w x => (ouRep ha₀ (dom0Incl ha₀ w).1 x).re)
        (fun _ _ _ => rfl) (fun w => Complex.continuous_re.comp_continuousOn
          (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩)).1)
    have hJ2_m : ∀ n, Measurable (fun t => if t ∈ I_b then J2 n t else 0) := fun n =>
      hmeas_int n (fun hx => dom0Eval2 ha₀ hx) (fun w x => (ouRep ha₀ (dom0Incl ha₀ w).2 x).re)
        (fun _ _ _ => rfl) (fun w => Complex.continuous_re.comp_continuousOn
          (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩)).1)
    -- Identify Hermite inner products of `Canon.phiS t` with `signFn t * J_i n t`
    have hinner_eq : ∀ t (ht : t ∈ I_b) (n : ℕ),
        let ha_t := (hWG_all t (hsub_base ht)).choose
        inner ℂ (hermiteBasis ha_t n : XSpace (Canon.a K K' ν t))
          (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 = ((signFn t * J1 n t : ℝ) : ℂ) ∧
        inner ℂ (hermiteBasis ha_t n : XSpace (Canon.a K K' ν t))
          (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 = ((signFn t * J2 n t : ℝ) : ℂ) := by
      intro t ht n
      let ha_t := (hWG_all t (hsub_base ht)).choose
      have hle : Canon.a K K' ν t ≤ Canon.a K K' ν b := (hmono_a (hsub_base ht) hb_base ht.2).le
      have hsp := (hsign_at b δ ha₀ hb_base hsub_base W_b t ht ha_t).choose_spec
      have hs_eq : (hsign_at b δ ha₀ hb_base hsub_base W_b t ht ha_t).choose = signFn t := by
        simp only [signFn, dite_eq_left ht]
      have hS_emb : ouEmbed2 ha_t ha₀ hle (Canon.phiS K K' ν t hν1 hν2.le ha_t) = (signFn t : ℂ) • φS_b t := by
        rw [← hs_eq]; exact hsp.2.1
      have hst_t := hStat_all t (hsub_base ht) ha_t
      have hcomp : ∀ (u_t : ouDomain ha_t) (u_0 : ouDomain ha₀)
          (hst_u : star u_t.1 = u_t.1) (hemb : ouEmbed hle u_t.1 = (signFn t : ℂ) • u_0.1),
          inner ℂ (hermiteBasis ha_t n : XSpace (Canon.a K K' ν t)) u_t.1 =
            ((signFn t * ∫ x in Ioi (0 : ℝ), hermFun (Canon.a K K' ν t) n x *
              (ouRep ha₀ u_0.1 x).re * gw (Canon.a K K' ν t) x : ℝ) : ℂ) := by
        intro u_t u_0 hst_u hemb
        have hrep_e := (ouEmbed_ouDomain ha_t ha₀ hle u_t).choose_spec.2.1
        have hfm0 : u_0.1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ u_0
        have hfmt : u_t.1 ∈ formDomain ha_t := mem_formDomain_of_ouDomain ha_t u_t
        have hrep_pt : ∀ x ≥ 0, ouRep ha_t u_t.1 x = (signFn t : ℂ) * ouRep ha₀ u_0.1 x := fun x hx => by
          rw [← hrep_e x hx, hemb, ouRep_smul_of_mem ha₀ (signFn t : ℂ) hfm0 (smul_mem_formDomain ha₀ _ hfm0) hx]
        have hre_t := (ouRep_re_of_star ha_t u_t hst_u).1
        have hpm_ne : signFn t ≠ 0 := by rcases hsign_pm t ht with h1 | h1 <;> rw [h1] <;> norm_num
        have hre_0 : ∀ x ≥ 0, ouRep ha₀ u_0.1 x = ((ouRep ha₀ u_0.1 x).re : ℂ) := fun x hx => by
          have h1 := hrep_pt x hx
          have him : (ouRep ha_t u_t.1 x).im = 0 := by rw [(hre_t x hx).1, Complex.ofReal_im]
          rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
          have him0 : (ouRep ha₀ u_0.1 x).im = 0 := (mul_eq_zero.mp him).resolve_left hpm_ne
          exact Complex.ext rfl (by simp [him0])
        rw [L2.inner_def, integral_ouMeasure]
        have hae : (fun x => ouW (Canon.a K K' ν t) x •
            inner ℂ ((hermiteBasis ha_t n : XSpace (Canon.a K K' ν t)) x) (u_t.1 x)) =ᵐ[volume.restrict (Ioi 0)]
            fun x => ((signFn t * (hermFun (Canon.a K K' ν t) n x * (ouRep ha₀ u_0.1 x).re *
              gw (Canon.a K K' ν t) x) : ℝ) : ℂ) := by
          filter_upwards [(ouMeasure_ac _).ae_le (hermiteBasis_apply ha_t n),
            (ouMeasure_ac _).ae_le (ouRep_spec ha_t hfmt).2.1,
            ae_restrict_mem measurableSet_Ioi] with x hfn hlp hpos
          rw [hfn, hlp, hrep_pt x hpos.le, hre_0 x hpos.le, Complex.ofReal_re, Complex.real_smul, ouW_eq_gw,
            RCLike.inner_apply', Complex.conj_ofReal]
          push_cast; ring
        have hof : ∫ x in Ioi (0 : ℝ),
            ((signFn t * (hermFun (Canon.a K K' ν t) n x * (ouRep ha₀ u_0.1 x).re *
              gw (Canon.a K K' ν t) x) : ℝ) : ℂ) =
            ((∫ x in Ioi (0 : ℝ), signFn t * (hermFun (Canon.a K K' ν t) n x * (ouRep ha₀ u_0.1 x).re *
              gw (Canon.a K K' ν t) x) : ℝ) : ℂ) := integral_ofReal
        rw [integral_congr_ae hae, hof, integral_const_mul]
      refine ⟨hcomp ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).1⟩
          ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (φS_b t)).2).1⟩
          (congrArg Prod.fst hst_t.2.2.2.2.2.2.2.2.2.1)
          (by have h1 := congrArg (fun w => (dom0Incl ha₀ w).1) hS_emb; rw [ouEmbed2_incl, map_smul] at h1; exact h1),
        hcomp ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).2⟩
          ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (φS_b t)).2).2⟩
          (congrArg Prod.snd hst_t.2.2.2.2.2.2.2.2.2.1)
          (by have h1 := congrArg (fun w => (dom0Incl ha₀ w).2) hS_emb; rw [ouEmbed2_incl, map_smul] at h1; exact h1)⟩
    -- Express `{t ∈ I_b | signFn t = 1}` as a countable Boolean combination of Borel sets
    let J1' : ℕ → ℝ → ℝ := fun n t => if t ∈ I_b then J1 n t else 0
    let J2' : ℕ → ℝ → ℝ := fun n t => if t ∈ I_b then J2 n t else 0
    let P_pos : Set ℝ := I_b ∩ ⋃ n : ℕ,
      (⋂ k < n, (J1' k ⁻¹' {0}) ∩ (J2' k ⁻¹' {0})) ∩
      ((J1' n ⁻¹' Ioi 0) ∪ ((J1' n ⁻¹' {0}) ∩ (J2' n ⁻¹' Ioi 0)))
    have hP_meas : MeasurableSet P_pos :=
      isOpen_Ioo.measurableSet.inter (MeasurableSet.iUnion fun n =>
        (MeasurableSet.biInter (Set.to_countable _) fun k _ =>
          (hJ1_m k (measurableSet_singleton 0)).inter (hJ2_m k (measurableSet_singleton 0))).inter
        ((hJ1_m n measurableSet_Ioi).union
          ((hJ1_m n (measurableSet_singleton 0)).inter (hJ2_m n measurableSet_Ioi))))
    have hsign_eq : signFn = fun t => if t ∈ P_pos then 1 else if t ∈ I_b then -1 else 0 := by
      ext t
      by_cases ht : t ∈ I_b
      · let ha_t := (hWG_all t (hsub_base ht)).choose
        have hst_t := hStat_all t (hsub_base ht) ha_t
        have hcs : Canon.HasCanonSign ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) :=
          hst_t.2.2.2.2.2.2.2.2.2.2.1
        rcases hsign_pm t ht with hs1 | hsm1
        · have htP : t ∈ P_pos := by
            obtain ⟨n, hn_lt, hn_pos⟩ := hcs
            refine ⟨ht, Set.mem_iUnion.mpr ⟨n, Set.mem_iInter₂.mpr fun k hk => ?_, ?_⟩⟩
            · obtain ⟨h1, h2⟩ := hinner_eq t ht k
              rw [hs1, one_mul] at h1 h2
              have h0 := hn_lt k hk
              rw [h1, Complex.ofReal_eq_zero] at h0
              rw [h2, Complex.ofReal_eq_zero] at h0
              exact ⟨by simp [J1', ht, h0.1], by simp [J2', ht, h0.2]⟩
            · obtain ⟨h1, h2⟩ := hinner_eq t ht n
              rw [hs1, one_mul] at h1 h2
              rcases hn_pos with hp1 | ⟨hz1, hp2⟩
              · rw [h1, Complex.ofReal_re] at hp1; exact Or.inl (by simp [J1', ht, hp1])
              · rw [h1, Complex.ofReal_eq_zero] at hz1
                rw [h2, Complex.ofReal_re] at hp2
                exact Or.inr ⟨by simp [J1', ht, hz1], by simp [J2', ht, hp2]⟩
          simp [hs1, htP]
        · have htP : t ∉ P_pos := by
            rintro ⟨_, hmem⟩
            obtain ⟨n, hn_lt, hn_pos⟩ := Set.mem_iUnion.mp hmem
            have hneg_cs : Canon.HasCanonSign ha_t (-(Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _)) := by
              refine ⟨n, fun k hk => ?_, ?_⟩
              · have hk0 := Set.mem_iInter₂.mp hn_lt k hk
                obtain ⟨h1, h2⟩ := hinner_eq t ht k
                simp only [J1', J2', mem_inter_iff, mem_preimage, mem_singleton_iff, ht, ↓reduceIte] at hk0
                rw [hsm1, hk0.1, mul_zero, Complex.ofReal_zero] at h1
                rw [hsm1, hk0.2, mul_zero, Complex.ofReal_zero] at h2
                simp [h1, h2]
              · obtain ⟨h1, h2⟩ := hinner_eq t ht n
                rw [hsm1, neg_one_mul] at h1 h2
                rcases hn_pos with hp1 | ⟨hz1, hp2⟩
                · simp only [J1', ht, ↓reduceIte, mem_preimage, mem_Ioi] at hp1
                  left; simp only [Prod.fst_neg, inner_neg_right, h1, Complex.ofReal_neg, neg_neg, Complex.ofReal_re]
                  exact hp1
                · simp only [J1', J2', ht, ↓reduceIte, mem_preimage, mem_singleton_iff, mem_Ioi] at hz1 hp2
                  right; refine ⟨?_, ?_⟩
                  · simp [h1, hz1]
                  · simp only [Prod.snd_neg, inner_neg_right, h2, Complex.ofReal_neg, neg_neg, Complex.ofReal_re]
                    exact hp2
            exact Canon.hasCanonSign_not_neg hcs hneg_cs
          simp [hsm1, htP, ht]
      · have htP : t ∉ P_pos := fun h => ht h.1
        simp [signFn, ht, htP]
    rw [hsign_eq]
    exact Measurable.ite hP_meas measurable_const
      (Measurable.ite isOpen_Ioo.measurableSet measurable_const measurable_const)
  -- Express `WS t`, `WA t`, `psiS t (WS/WA t)`, `psiA t (WS/WA t)` on `I_b` via `φS_b, φA_b, deriv φS_b, deriv φA_b, ψS_b, ℓA_b`
  have hW_id : ∀ t (ht : t ∈ I_b),
      let ha_t := (hWG_all t (hsub_base ht)).choose
      let hle : Canon.a K K' ν t ≤ Canon.a K K' ν b := (hmono_a (hsub_base ht) hb_base ht.2).le
      (∀ x ≥ 0,
        ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (φS_b t)).1 x ∧
        ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (φS_b t)).2 x ∧
        ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          ouRep ha₀ (dom0Incl ha₀ (φA_b t)).1 x ∧
        ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          ouRep ha₀ (dom0Incl ha₀ (φA_b t)).2 x ∧
        ouRep ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (t • deriv φS_b t)).1 x ∧
        ouRep ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (t • deriv φS_b t)).2 x ∧
        ouRep ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          ouRep ha₀ (dom0Incl ha₀ (t • deriv φA_b t)).1 x ∧
        ouRep ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          ouRep ha₀ (dom0Incl ha₀ (t • deriv φA_b t)).2 x) ∧
      Canon.psiS K K' ν t hν1 hν2.le ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) =
        ψS_b t (dom0Incl ha₀ (t • deriv φS_b t)) ∧
      Canon.psiA K K' ν t hν1 hν2.le ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) =
        (signFn t : ℂ) * ℓA_b t (dom0Incl ha₀ (t • deriv φS_b t)) ∧
      Canon.psiS K K' ν t hν1 hν2.le ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _) =
        (signFn t : ℂ) * ψS_b t (dom0Incl ha₀ (t • deriv φA_b t)) ∧
      Canon.psiA K K' ν t hν1 hν2.le ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _) =
        ℓA_b t (dom0Incl ha₀ (t • deriv φA_b t)) := by
    intro t ht
    let ha_t := (hWG_all t (hsub_base ht)).choose
    obtain ⟨δ_t, W_t⟩ := (hWG_all t (hsub_base ht)).choose_spec
    have hδt0 : 0 < δ_t := W_t.hproj.hdom.hδ
    have hle : Canon.a K K' ν t ≤ Canon.a K K' ν b := (hmono_a (hsub_base ht) hb_base ht.2).le
    have hsp := (hsign_at b δ ha₀ hb_base hsub_base W_b t ht ha_t).choose_spec
    have hs_eq : (hsign_at b δ ha₀ hb_base hsub_base W_b t ht ha_t).choose = signFn t := by
      simp only [signFn, dite_eq_left ht]
    have hS_emb : ouEmbed2 ha_t ha₀ hle (Canon.phiS K K' ν t hν1 hν2.le ha_t) = (signFn t : ℂ) • φS_b t := by
      rw [← hs_eq]; exact hsp.2.1
    have hA_emb : ouEmbed2 ha_t ha₀ hle (Canon.phiA K K' ν t hν1 hν2.le ha_t) = φA_b t := hsp.2.2.1
    have hdual_t : ∀ g : Canon.H2 (Canon.a K K' ν t),
        Canon.psiS K K' ν t hν1 hν2.le ha_t g = (signFn t : ℂ) * ψS_b t (ouEmbed hle g.1, ouEmbed hle g.2) ∧
        Canon.psiA K K' ν t hν1 hν2.le ha_t g = ℓA_b t (ouEmbed hle g.1, ouEmbed hle g.2) := by
      rw [← hs_eq]; exact hsp.2.2.2
    -- Pointwise `phiS` and `phiA` equalities on `[0, ∞)`
    have hrep_S : ∀ x ≥ 0,
        ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (φS_b t)).1 x ∧
        ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (φS_b t)).2 x := fun x hx => by
      have h1 := congrArg (dom0Eval1 ha₀ hx) hS_emb
      have h2 := congrArg (dom0Eval2 ha₀ hx) hS_emb
      rw [map_smul, smul_eq_mul] at h1 h2
      have he1 := (ouEmbed_ouDomain ha_t ha₀ hle
        ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).1⟩).choose_spec.2.1 x hx
      have he2 := (ouEmbed_ouDomain ha_t ha₀ hle
        ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).2⟩).choose_spec.2.1 x hx
      exact ⟨he1.symm.trans h1, he2.symm.trans h2⟩
    have hrep_A : ∀ x ≥ 0,
        ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          ouRep ha₀ (dom0Incl ha₀ (φA_b t)).1 x ∧
        ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          ouRep ha₀ (dom0Incl ha₀ (φA_b t)).2 x := fun x hx => by
      have h1 := congrArg (dom0Eval1 ha₀ hx) hA_emb
      have h2 := congrArg (dom0Eval2 ha₀ hx) hA_emb
      have he1 := (ouEmbed_ouDomain ha_t ha₀ hle
        ⟨_, (Submodule.mem_prod.mp (Canon.phiA K K' ν t hν1 hν2.le ha_t).2).1⟩).choose_spec.2.1 x hx
      have he2 := (ouEmbed_ouDomain ha_t ha₀ hle
        ⟨_, (Submodule.mem_prod.mp (Canon.phiA K K' ν t hν1 hν2.le ha_t).2).2⟩).choose_spec.2.1 x hx
      exact ⟨he1.symm.trans h1, he2.symm.trans h2⟩
    -- Shrink left interval `Ioo (t - η) t ⊆ I_b ∩ Ioo (t - δ_t) t` for left-derivative comparison at `t`
    let η : ℝ := min (t - (b - δ)) δ_t
    have hη0 : 0 < η := lt_min (by linarith only [ht.1]) hδt0
    have hη_sub_b : Ioo (t - η) t ⊆ I_b := fun u hu => ⟨by linarith only [hu.1, min_le_left (t - (b - δ)) δ_t], lt_trans hu.2 ht.2⟩
    have hη_sub_t : Ioo (t - η) t ⊆ Ioo (t - δ_t) t := fun u hu => ⟨by linarith only [hu.1, min_le_right (t - (b - δ)) δ_t], hu.2⟩
    have hsub_t_base : Ioo (t - η) t ⊆ Ici β_base := hη_sub_b.trans hsub_base
    have hW_t_η := W_t
    -- Wait: `hsign_at` needs `Ioo (t - δ') t ⊆ Ici β_base` and `W_t` on `ball t δ'` — use `η` via `CanonWeakGaugeAt`?
    -- Actually, we only need `u ∈ Ioo (t - η) t ⊆ ball t δ_t`, so just apply `hsign_at` with `W_t` shrunk or directly notice:
    -- `hsign_at` only used `W_c` on `ball c δc` and `Ioo (c - δc) c ⊆ Ici β_base`! Let's shrink `W_t`? Even easier:
    -- `W_t.hball` holds on `ball t δ_t ⊇ ball t η`, `W_t.hproj.mono hη0 (min_le_right _ _)`!
    have hW_t_shrunk : Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
        k_red k_rhs k_proj k_wg k_col t hν1 hν2 ha_t η :=
      ⟨W_t.hproj.mono hη0 (min_le_right _ _),
        W_t.hphiS_cd.mono (Metric.ball_subset_ball (min_le_right _ _)),
        W_t.hpsiS_cd.mono (Metric.ball_subset_ball (min_le_right _ _)),
        W_t.hphiS_0, W_t.hpsiS_0,
        fun u hu => W_t.hball u (Metric.ball_subset_ball (min_le_right _ _) hu),
        W_t.hcancel_S, W_t.hwg_bd, W_t.hcol_A_bd⟩
    -- Left-derivative comparison for `WA` (sign = 1)
    let φA_t := Canon.phiAdom K K' ν N₀ t hν1 hν2.le ha_t
    let φS_t := Canon.phiSdom K K' ν t hν1 hν2.le ha_t
    have hd_φA_t : HasDerivAt φA_t (deriv φA_t t) t :=
      ((W_t.hproj.hdom.hphiA_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδt0))).differentiableAt one_ne_zero).hasDerivAt
    have hd_φA_b : HasDerivAt φA_b (deriv φA_b t) t :=
      ((P_b.hphiA_cd.contDiffAt (isOpen_ball.mem_nhds (hI_ball ht))).differentiableAt one_ne_zero).hasDerivAt
    have hd_φS_t : HasDerivAt φS_t (deriv φS_t t) t :=
      ((W_t.hphiS_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδt0))).differentiableAt one_ne_zero).hasDerivAt
    have hd_φS_b : HasDerivAt φS_b (deriv φS_b t) t :=
      ((W_b.hphiS_cd.contDiffAt (isOpen_ball.mem_nhds (hI_ball ht))).differentiableAt one_ne_zero).hasDerivAt
    have hWA_rep : ∀ x ≥ 0,
        ouRep ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          ouRep ha₀ (dom0Incl ha₀ (t • deriv φA_b t)).1 x ∧
        ouRep ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          ouRep ha₀ (dom0Incl ha₀ (t • deriv φA_b t)).2 x := fun x hx => by
      have hev_eq : ∀ᶠ u in 𝓝[<] t,
          dom0Eval1 ha_t hx (φA_t u) = dom0Eval1 ha₀ hx (φA_b u) ∧
          dom0Eval2 ha_t hx (φA_t u) = dom0Eval2 ha₀ hx (φA_b u) := by
        filter_upwards [Ioo_mem_nhdsLT (show t - η < t by linarith only [hη0])] with u hu
        have hu_b : u ∈ I_b := hη_sub_b hu
        have ha_u := (hWG_all u (hsub_base hu_b)).choose
        have h1 := (P_b.hphiA_ball u (hI_ball hu_b)).2.2.2.2 ha_u
        have h2 := (W_t.hproj.hdom.hphiA_ball u (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hu.1, hu.2, min_le_right (t - (b - δ)) δ_t]))).2.2.2.2 ha_u
        exact ⟨(h2.1 x hx).trans (h1.1 x hx).symm, (h2.2 x hx).trans (h1.2 x hx).symm⟩
      have hd1_t := ((dom0Eval1 ha_t hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φA_t |>.hasDerivWithinAt (s := Iio t)
      have hd1_b := ((dom0Eval1 ha₀ hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φA_b |>.hasDerivWithinAt (s := Iio t)
      have h10 : dom0Eval1 ha_t hx (φA_t t) = dom0Eval1 ha₀ hx (φA_b t) := by
        dsimp only [φA_t]; rw [W_t.hproj.hdom.hphiA_0]; exact hrep_A x hx |>.1
      have h1d : dom0Eval1 ha_t hx (deriv φA_t t) = dom0Eval1 ha₀ hx (deriv φA_b t) :=
        (HasDerivWithinAt.derivWithin hd1_t (uniqueDiffWithinAt_Iio t)).symm.trans
          (HasDerivWithinAt.derivWithin (HasDerivWithinAt.congr_of_eventuallyEq hd1_b (hev_eq.mono fun _ h => h.1) h10) (uniqueDiffWithinAt_Iio t))
      have hd2_t := ((dom0Eval2 ha_t hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φA_t |>.hasDerivWithinAt (s := Iio t)
      have hd2_b := ((dom0Eval2 ha₀ hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φA_b |>.hasDerivWithinAt (s := Iio t)
      have h20 : dom0Eval2 ha_t hx (φA_t t) = dom0Eval2 ha₀ hx (φA_b t) := by
        dsimp only [φA_t]; rw [W_t.hproj.hdom.hphiA_0]; exact hrep_A x hx |>.2
      have h2d : dom0Eval2 ha_t hx (deriv φA_t t) = dom0Eval2 ha₀ hx (deriv φA_b t) :=
        (HasDerivWithinAt.derivWithin hd2_t (uniqueDiffWithinAt_Iio t)).symm.trans
          (HasDerivWithinAt.derivWithin (HasDerivWithinAt.congr_of_eventuallyEq hd2_b (hev_eq.mono fun _ h => h.2) h20) (uniqueDiffWithinAt_Iio t))
      refine ⟨?_, ?_⟩
      · change dom0Eval1 ha_t hx (t • deriv φA_t t) = dom0Eval1 ha₀ hx (t • deriv φA_b t)
        rw [(dom0Eval1 ha_t hx).map_smul_of_tower, (dom0Eval1 ha₀ hx).map_smul_of_tower, h1d]
      · change dom0Eval2 ha_t hx (t • deriv φA_t t) = dom0Eval2 ha₀ hx (t • deriv φA_b t)
        rw [(dom0Eval2 ha_t hx).map_smul_of_tower, (dom0Eval2 ha₀ hx).map_smul_of_tower, h2d]
    -- Left-derivative comparison for `WS` (sign = `signFn t`, locally constant on `𝓝[<] t`)
    have hsign_ev : ∀ᶠ u in 𝓝[<] t, ∀ (x : ℝ) (hx : 0 ≤ x),
        dom0Eval1 ha_t hx (φS_t u) = (signFn t : ℂ) * dom0Eval1 ha₀ hx (φS_b u) ∧
        dom0Eval2 ha_t hx (φS_t u) = (signFn t : ℂ) * dom0Eval2 ha₀ hx (φS_b u) := by
      -- For every `u ∈ Ioo (t - η) t`, there is `σ(u) ∈ {1, -1}` relating `φS_t u` and `φS_b u`
      have hrel_u : ∀ u ∈ Ioo (t - η) t, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ (x : ℝ) (hx : 0 ≤ x), dom0Eval1 ha_t hx (φS_t u) = (σ : ℂ) * dom0Eval1 ha₀ hx (φS_b u) ∧
            dom0Eval2 ha_t hx (φS_t u) = (σ : ℂ) * dom0Eval2 ha₀ hx (φS_b u) := by
        intro u hu
        have hu_b : u ∈ I_b := hη_sub_b hu
        have ha_u := (hWG_all u (hsub_base hu_b)).choose
        obtain ⟨sb, hsb_pm, hsb_eq, _, _⟩ := hsign_at b δ ha₀ hb_base hsub_base W_b u hu_b ha_u
        obtain ⟨st, hst_pm, hst_eq, _, _⟩ := hsign_at t η ha_t (hsub_base ht) hsub_t_base hW_t_shrunk u hu ha_u
        refine ⟨st * sb, by rcases hst_pm with rfl | rfl <;> rcases hsb_pm with rfl | rfl <;> norm_num, fun x hx => ?_⟩
        have hle_b : Canon.a K K' ν u ≤ Canon.a K K' ν b := (hmono_a (hsub_base hu_b) hb_base hu_b.2).le
        have hle_t : Canon.a K K' ν u ≤ Canon.a K K' ν t := (hmono_a (hsub_base hu_b) (hsub_base ht) hu.2).le
        have hb1 := congrArg (dom0Eval1 ha₀ hx) hsb_eq
        have hb2 := congrArg (dom0Eval2 ha₀ hx) hsb_eq
        have ht1 := congrArg (dom0Eval1 ha_t hx) hst_eq
        have ht2 := congrArg (dom0Eval2 ha_t hx) hst_eq
        rw [map_smul, smul_eq_mul] at hb1 hb2 ht1 ht2
        have hre_b1 := (ouEmbed_ouDomain ha_u ha₀ hle_b ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν u hν1 hν2.le ha_u).2).1⟩).choose_spec.2.1 x hx
        have hre_b2 := (ouEmbed_ouDomain ha_u ha₀ hle_b ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν u hν1 hν2.le ha_u).2).2⟩).choose_spec.2.1 x hx
        have hre_t1 := (ouEmbed_ouDomain ha_u ha_t hle_t ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν u hν1 hν2.le ha_u).2).1⟩).choose_spec.2.1 x hx
        have hre_t2 := (ouEmbed_ouDomain ha_u ha_t hle_t ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν u hν1 hν2.le ha_u).2).2⟩).choose_spec.2.1 x hx
        have hst_sq : (st : ℂ) * (st : ℂ) = 1 := by rcases hst_pm with rfl | rfl <;> norm_num
        have h1_u : (st : ℂ) * dom0Eval1 ha_t hx (φS_t u) = (sb : ℂ) * dom0Eval1 ha₀ hx (φS_b u) := by
          rw [← ht1, ← hb1]; exact hre_t1.trans hre_b1.symm
        have h2_u : (st : ℂ) * dom0Eval2 ha_t hx (φS_t u) = (sb : ℂ) * dom0Eval2 ha₀ hx (φS_b u) := by
          rw [← ht2, ← hb2]; exact hre_t2.trans hre_b2.symm
        constructor
        · calc dom0Eval1 ha_t hx (φS_t u) = ((st : ℂ) * (st : ℂ)) * dom0Eval1 ha_t hx (φS_t u) := by rw [hst_sq, one_mul]
            _ = (st : ℂ) * ((st : ℂ) * dom0Eval1 ha_t hx (φS_t u)) := by ring
            _ = (st : ℂ) * ((sb : ℂ) * dom0Eval1 ha₀ hx (φS_b u)) := by rw [h1_u]
            _ = ((st * sb : ℝ) : ℂ) * dom0Eval1 ha₀ hx (φS_b u) := by push_cast; ring
        · calc dom0Eval2 ha_t hx (φS_t u) = ((st : ℂ) * (st : ℂ)) * dom0Eval2 ha_t hx (φS_t u) := by rw [hst_sq, one_mul]
            _ = (st : ℂ) * ((st : ℂ) * dom0Eval2 ha_t hx (φS_t u)) := by ring
            _ = (st : ℂ) * ((sb : ℂ) * dom0Eval2 ha₀ hx (φS_b u)) := by rw [h2_u]
            _ = ((st * sb : ℝ) : ℂ) * dom0Eval2 ha₀ hx (φS_b u) := by push_cast; ring
      -- Pick a point `x₀ ≥ 0` and component where `ouRep ha_t (Canon.phiS t)` is nonzero
      have hne_pt : ∃ (x₀ : ℝ) (_ : 0 ≤ x₀),
          ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x₀ ≠ 0 ∨
          ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have h1 : (Canon.phiS K K' ν t hν1 hν2.le ha_t).1.1 = 0 := by
          apply Lp.ext
          filter_upwards [(ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t
              ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).1⟩)).2.1,
            Lp.coeFn_zero ℂ 2 (ouMeasure (Canon.a K K' ν t)),
            ae_ouMeasure_of_pos (b := Canon.a K K' ν t) fun x hx => hx] with x h1 h2 hpos
          rw [h1, h2, Pi.zero_apply]; exact (hall x hpos.le).1
        have h2 : (Canon.phiS K K' ν t hν1 hν2.le ha_t).1.2 = 0 := by
          apply Lp.ext
          filter_upwards [(ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t
              ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν t hν1 hν2.le ha_t).2).2⟩)).2.1,
            Lp.coeFn_zero ℂ 2 (ouMeasure (Canon.a K K' ν t)),
            ae_ouMeasure_of_pos (b := Canon.a K K' ν t) fun x hx => hx] with x h1 h2 hpos
          rw [h1, h2, Pi.zero_apply]; exact (hall x hpos.le).2
        have hhn := (hStat_all t (hsub_base ht) ha_t).2.2.2.2.2.2.2.2.1
        unfold Canon.hilbNormSq at hhn; rw [h1, h2] at hhn; simp at hhn
      obtain ⟨x₀, hx₀, hne_x₀⟩ := hne_pt
      have hpin_sign : ∀ (E_t : dom0Submodule ha_t →L[ℂ] ℂ) (E_b : dom0Submodule ha₀ →L[ℂ] ℂ),
          E_t (φS_t t) = (signFn t : ℂ) * E_b (φS_b t) → E_t (φS_t t) ≠ 0 →
          (∀ u ∈ Ioo (t - η) t, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            E_t (φS_t u) = (σ : ℂ) * E_b (φS_b u) ∧
            (∀ (x : ℝ) (hx : 0 ≤ x), dom0Eval1 ha_t hx (φS_t u) = (σ : ℂ) * dom0Eval1 ha₀ hx (φS_b u) ∧
              dom0Eval2 ha_t hx (φS_t u) = (σ : ℂ) * dom0Eval2 ha₀ hx (φS_b u))) →
          ∀ᶠ u in 𝓝[<] t, ∀ (x : ℝ) (hx : 0 ≤ x),
            dom0Eval1 ha_t hx (φS_t u) = (signFn t : ℂ) * dom0Eval1 ha₀ hx (φS_b u) ∧
            dom0Eval2 ha_t hx (φS_t u) = (signFn t : ℂ) * dom0Eval2 ha₀ hx (φS_b u) := by
        intro E_t E_b h0 hne0 hrel
        have hlim_t : Tendsto (fun u => E_t (φS_t u)) (𝓝[<] t) (𝓝 (E_t (φS_t t))) :=
          (E_t.continuous.continuousAt.comp hd_φS_t.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hlim_b : Tendsto (fun u => E_b (φS_b u)) (𝓝[<] t) (𝓝 (E_b (φS_b t))) :=
          (E_b.continuous.continuousAt.comp hd_φS_b.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hEb_ne : E_b (φS_b t) ≠ 0 := fun h0' => hne0 (by rw [h0, h0', mul_zero])
        have hdiv_lim : Tendsto (fun u => E_t (φS_t u) / E_b (φS_b u)) (𝓝[<] t) (𝓝 (signFn t : ℂ)) := by
          have h := hlim_t.div hlim_b hEb_ne
          rw [h0, mul_div_cancel_right₀ _ hEb_ne] at h; exact h
        have hne_ev : ∀ᶠ u in 𝓝[<] t, E_b (φS_b u) ≠ 0 :=
          hlim_b.eventually (isOpen_ne.mem_nhds hEb_ne)
        have hclose_ev : ∀ᶠ u in 𝓝[<] t, ‖E_t (φS_t u) / E_b (φS_b u) - (signFn t : ℂ)‖ < 1 :=
          (tendsto_iff_norm_sub_tendsto_zero.mp hdiv_lim).eventually (gt_mem_nhds one_pos)
        filter_upwards [Ioo_mem_nhdsLT (show t - η < t by linarith only [hη0]), hne_ev, hclose_ev] with u hu hne hcl
        obtain ⟨σ, hσ_pm, hσ_E, hσ_all⟩ := hrel u hu
        have hdiv : E_t (φS_t u) / E_b (φS_b u) = (σ : ℂ) := by rw [hσ_E, mul_div_cancel_right₀ _ hne]
        rw [hdiv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcl
        have hσ_eq : σ = signFn t := by
          rcases hσ_pm with rfl | rfl <;> rcases hsign_pm t ht with h1 | h1 <;> rw [h1] at hcl ⊢ <;> norm_num at hcl
        rw [← hσ_eq]; exact hσ_all
      rcases hne_x₀ with hne1 | hne2
      · exact hpin_sign (dom0Eval1 ha_t hx₀) (dom0Eval1 ha₀ hx₀)
          (by dsimp only [φS_t]; rw [W_t.hphiS_0]; exact (hrep_S x₀ hx₀).1)
          (by dsimp only [φS_t]; rw [W_t.hphiS_0]; exact hne1)
          (fun u hu => let ⟨σ, h1, h2⟩ := hrel_u u hu; ⟨σ, h1, (h2 x₀ hx₀).1, h2⟩)
      · exact hpin_sign (dom0Eval2 ha_t hx₀) (dom0Eval2 ha₀ hx₀)
          (by dsimp only [φS_t]; rw [W_t.hphiS_0]; exact (hrep_S x₀ hx₀).2)
          (by dsimp only [φS_t]; rw [W_t.hphiS_0]; exact hne2)
          (fun u hu => let ⟨σ, h1, h2⟩ := hrel_u u hu; ⟨σ, h1, (h2 x₀ hx₀).2, h2⟩)
    have hWS_rep : ∀ x ≥ 0,
        ouRep ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (t • deriv φS_b t)).1 x ∧
        ouRep ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
          (signFn t : ℂ) * ouRep ha₀ (dom0Incl ha₀ (t • deriv φS_b t)).2 x := fun x hx => by
      have hd1_t := ((dom0Eval1 ha_t hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φS_t |>.hasDerivWithinAt (s := Iio t)
      have hd1_b := (((dom0Eval1 ha₀ hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φS_b).const_mul (signFn t : ℂ) |>.hasDerivWithinAt (s := Iio t)
      have h10 : dom0Eval1 ha_t hx (φS_t t) = (signFn t : ℂ) * dom0Eval1 ha₀ hx (φS_b t) := by
        dsimp only [φS_t]; rw [W_t.hphiS_0]; exact (hrep_S x hx).1
      have h1d : dom0Eval1 ha_t hx (deriv φS_t t) = (signFn t : ℂ) * dom0Eval1 ha₀ hx (deriv φS_b t) :=
        (HasDerivWithinAt.derivWithin hd1_t (uniqueDiffWithinAt_Iio t)).symm.trans
          (HasDerivWithinAt.derivWithin (HasDerivWithinAt.congr_of_eventuallyEq hd1_b (hsign_ev.mono fun _ h => (h x hx).1) h10) (uniqueDiffWithinAt_Iio t))
      have hd2_t := ((dom0Eval2 ha_t hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φS_t |>.hasDerivWithinAt (s := Iio t)
      have hd2_b := (((dom0Eval2 ha₀ hx).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd_φS_b).const_mul (signFn t : ℂ) |>.hasDerivWithinAt (s := Iio t)
      have h20 : dom0Eval2 ha_t hx (φS_t t) = (signFn t : ℂ) * dom0Eval2 ha₀ hx (φS_b t) := by
        dsimp only [φS_t]; rw [W_t.hphiS_0]; exact (hrep_S x hx).2
      have h2d : dom0Eval2 ha_t hx (deriv φS_t t) = (signFn t : ℂ) * dom0Eval2 ha₀ hx (deriv φS_b t) :=
        (HasDerivWithinAt.derivWithin hd2_t (uniqueDiffWithinAt_Iio t)).symm.trans
          (HasDerivWithinAt.derivWithin (HasDerivWithinAt.congr_of_eventuallyEq hd2_b (hsign_ev.mono fun _ h => (h x hx).2) h20) (uniqueDiffWithinAt_Iio t))
      refine ⟨?_, ?_⟩
      · change dom0Eval1 ha_t hx (t • deriv φS_t t) = (signFn t : ℂ) * dom0Eval1 ha₀ hx (t • deriv φS_b t)
        rw [(dom0Eval1 ha_t hx).map_smul_of_tower, (dom0Eval1 ha₀ hx).map_smul_of_tower, h1d, Complex.real_smul, Complex.real_smul]; ring
      · change dom0Eval2 ha_t hx (t • deriv φS_t t) = (signFn t : ℂ) * dom0Eval2 ha₀ hx (t • deriv φS_b t)
        rw [(dom0Eval2 ha_t hx).map_smul_of_tower, (dom0Eval2 ha₀ hx).map_smul_of_tower, h2d, Complex.real_smul, Complex.real_smul]; ring
    -- Identify `ouEmbed (WS t)` and `ouEmbed (WA t)` in `H2 a₀`
    have hWS_emb : (ouEmbed hle (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1,
        ouEmbed hle (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2) =
        (signFn t : ℂ) • dom0Incl ha₀ (t • deriv φS_b t) := by
      have hemb_comp : ∀ (u_t : ouDomain ha_t) (u_0 : ouDomain ha₀)
          (hrep : ∀ x ≥ 0, ouRep ha_t u_t.1 x = (signFn t : ℂ) * ouRep ha₀ u_0.1 x),
          ouEmbed hle u_t.1 = (signFn t : ℂ) • u_0.1 := fun u_t u_0 hrep => by
        apply Lp.ext
        have hac := Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)
        filter_upwards [ouEmbed_ae hle u_t.1,
          hac.ae_le (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t u_t)).2.1,
          Lp.coeFn_smul (signFn t : ℂ) u_0.1,
          (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ u_0)).2.1,
          ae_ouMeasure_of_pos (b := Canon.a K K' ν b) fun x hx => hx] with x h1 h2 h3 h4 hpos
        rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]; exact hrep x hpos.le
      exact Prod.ext
        (hemb_comp ⟨_, (Submodule.mem_prod.mp (Canon.WS K K' ν t hν1 hν2.le ha_t).2).1⟩
          ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (t • deriv φS_b t)).2).1⟩ fun x hx => (hWS_rep x hx).1)
        (hemb_comp ⟨_, (Submodule.mem_prod.mp (Canon.WS K K' ν t hν1 hν2.le ha_t).2).2⟩
          ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (t • deriv φS_b t)).2).2⟩ fun x hx => (hWS_rep x hx).2)
    have hWA_emb : (ouEmbed hle (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).1,
        ouEmbed hle (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).2) =
        dom0Incl ha₀ (t • deriv φA_b t) := by
      have hemb_comp : ∀ (u_t : ouDomain ha_t) (u_0 : ouDomain ha₀)
          (hrep : ∀ x ≥ 0, ouRep ha_t u_t.1 x = ouRep ha₀ u_0.1 x),
          ouEmbed hle u_t.1 = u_0.1 := fun u_t u_0 hrep => by
        apply Lp.ext
        have hac := Measure.absolutelyContinuous_of_le (ouMeasure_le_of_le hle)
        filter_upwards [ouEmbed_ae hle u_t.1,
          hac.ae_le (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t u_t)).2.1,
          (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ u_0)).2.1,
          ae_ouMeasure_of_pos (b := Canon.a K K' ν b) fun x hx => hx] with x h1 h2 h4 hpos
        rw [h1, h2, h4]; exact hrep x hpos.le
      exact Prod.ext
        (hemb_comp ⟨_, (Submodule.mem_prod.mp (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t).2).1⟩
          ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (t • deriv φA_b t)).2).1⟩ fun x hx => (hWA_rep x hx).1)
        (hemb_comp ⟨_, (Submodule.mem_prod.mp (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t).2).2⟩
          ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (t • deriv φA_b t)).2).2⟩ fun x hx => (hWA_rep x hx).2)
    have hs_sq : (signFn t : ℂ) * (signFn t : ℂ) = 1 := by
      rcases hsign_pm t ht with h1 | h1 <;> rw [h1] <;> norm_num
    refine ⟨fun x hx => ⟨(hrep_S x hx).1, (hrep_S x hx).2, (hrep_A x hx).1, (hrep_A x hx).2,
      (hWS_rep x hx).1, (hWS_rep x hx).2, (hWA_rep x hx).1, (hWA_rep x hx).2⟩, ?_, ?_, ?_, ?_⟩
    · rw [(hdual_t _).1, hWS_emb, map_smul, smul_eq_mul, ← mul_assoc, hs_sq, one_mul]
    · rw [(hdual_t _).2, hWS_emb, map_smul, smul_eq_mul]
    · rw [(hdual_t _).1, hWA_emb]
    · rw [(hdual_t _).2, hWA_emb]
  -- Conclude Borel measurability on `I_b` for every `x ≥ 0`
  have hIb_meas : MeasurableSet I_b := isOpen_Ioo.measurableSet
  have hmeas_ite_cont : ∀ {f : ℝ → ℂ}, ContinuousOn f I_b →
      Measurable (fun t : ℝ => if t ∈ I_b then f t else 0) := fun {f} hf => by
    have hm : Measurable (fun x : I_b => f x.1) := hf.domRestrict.measurable
    intro B hB
    have hsplit : (fun t => if t ∈ I_b then f t else 0) ⁻¹' B =
        (if (0 : ℂ) ∈ B then I_bᶜ else ∅) ∪ (Subtype.val '' ((fun x : I_b => f x.1) ⁻¹' B)) := by
      ext t; by_cases ht : t ∈ I_b <;> simp [ht]
    rw [hsplit]
    refine MeasurableSet.union (by by_cases h0 : (0 : ℂ) ∈ B <;> simp [h0, hIb_meas.compl])
      ((MeasurableEmbedding.subtype_coe hIb_meas).measurableSet_image.mpr (hm hB))
  have hc_φS : ContinuousOn φS_b I_b := W_b.hphiS_cd.continuousOn.mono hI_ball
  have hc_φA : ContinuousOn φA_b I_b := P_b.hphiA_cd.continuousOn.mono hI_ball
  have hc_dφS : ContinuousOn (fun t => t • deriv φS_b t) I_b :=
    continuousOn_id.smul ((W_b.hphiS_cd.continuousOn_deriv_of_isOpen isOpen_ball le_rfl).mono hI_ball)
  have hc_dφA : ContinuousOn (fun t => t • deriv φA_b t) I_b :=
    continuousOn_id.smul ((P_b.hphiA_cd.continuousOn_deriv_of_isOpen isOpen_ball le_rfl).mono hI_ball)
  have hc_ψS : ContinuousOn ψS_b I_b := W_b.hpsiS_cd.continuousOn.mono hI_ball
  have hc_ℓA : ContinuousOn ℓA_b I_b := P_b.hellA_cd.continuousOn.mono hI_ball
  have hsignC_m : Measurable (fun t => (signFn t : ℂ)) := Complex.continuous_ofReal.measurable.comp hsign_meas
  have hSS_m : Measurable (fun t => if t ∈ I_b then ψS_b t (dom0Incl ha₀ (t • deriv φS_b t)) else 0) :=
    hmeas_ite_cont (hc_ψS.clm_apply ((dom0Incl ha₀).continuous.comp_continuousOn hc_dφS))
  have hAS_m : Measurable (fun t => if t ∈ I_b then ℓA_b t (dom0Incl ha₀ (t • deriv φS_b t)) else 0) :=
    hmeas_ite_cont (hc_ℓA.clm_apply ((dom0Incl ha₀).continuous.comp_continuousOn hc_dφS))
  have hSA_m : Measurable (fun t => if t ∈ I_b then ψS_b t (dom0Incl ha₀ (t • deriv φA_b t)) else 0) :=
    hmeas_ite_cont (hc_ψS.clm_apply ((dom0Incl ha₀).continuous.comp_continuousOn hc_dφA))
  have hAA_m : Measurable (fun t => if t ∈ I_b then ℓA_b t (dom0Incl ha₀ (t • deriv φA_b t)) else 0) :=
    hmeas_ite_cont (hc_ℓA.clm_apply ((dom0Incl ha₀).continuous.comp_continuousOn hc_dφA))
  intro x hx
  have h_e1_φS := hmeas_ite_cont ((dom0Eval1 ha₀ hx).continuous.comp_continuousOn hc_φS)
  have h_e2_φS := hmeas_ite_cont ((dom0Eval2 ha₀ hx).continuous.comp_continuousOn hc_φS)
  have h_e1_φA := hmeas_ite_cont ((dom0Eval1 ha₀ hx).continuous.comp_continuousOn hc_φA)
  have h_e2_φA := hmeas_ite_cont ((dom0Eval2 ha₀ hx).continuous.comp_continuousOn hc_φA)
  have h_e1_dS := hmeas_ite_cont ((dom0Eval1 ha₀ hx).continuous.comp_continuousOn hc_dφS)
  have h_e2_dS := hmeas_ite_cont ((dom0Eval2 ha₀ hx).continuous.comp_continuousOn hc_dφS)
  have h_e1_dA := hmeas_ite_cont ((dom0Eval1 ha₀ hx).continuous.comp_continuousOn hc_dφA)
  have h_e2_dA := hmeas_ite_cont ((dom0Eval2 ha₀ hx).continuous.comp_continuousOn hc_dφA)
  have hMS_lin : ∀ (t : ℝ) (ht : t ∈ I_b),
      let ha_t := (hWG_all t (hsub_base ht)).choose
      ouRep ha_t (Canon.MS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x =
        ouRep ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x -
        Canon.psiS K K' ν t hν1 hν2.le ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x -
        Canon.psiA K K' ν t hν1 hν2.le ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x ∧
      ouRep ha_t (Canon.MS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x =
        ouRep ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x -
        Canon.psiS K K' ν t hν1 hν2.le ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x -
        Canon.psiA K K' ν t hν1 hν2.le ha_t (Canon.WS K K' ν t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x ∧
      ouRep ha_t (Canon.MA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).1 x =
        ouRep ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).1 x -
        Canon.psiS K K' ν t hν1 hν2.le ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x -
        Canon.psiA K K' ν t hν1 hν2.le ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).1 x ∧
      ouRep ha_t (Canon.MA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).2 x =
        ouRep ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _).2 x -
        Canon.psiS K K' ν t hν1 hν2.le ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x -
        Canon.psiA K K' ν t hν1 hν2.le ha_t (Canon.WA K K' ν N₀ t hν1 hν2.le ha_t : Canon.H2 _) *
          ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : Canon.H2 _).2 x := by
    intro t ht
    let ha_t := (hWG_all t (hsub_base ht)).choose
    have hlin1 := fun (W : (ouDomain ha_t).prod (ouDomain ha_t)) (c1 c2 : ℂ) =>
      let w : dom0Submodule ha_t := dom0OfDom ha_t W
      let s : dom0Submodule ha_t := dom0OfDom ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t)
      let a' : dom0Submodule ha_t := dom0OfDom ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t)
      (by
        have := (dom0Eval1 ha_t hx).map_sub (w - c1 • s) (c2 • a')
        rw [(dom0Eval1 ha_t hx).map_sub w (c1 • s), map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
        exact this)
    have hlin2 := fun (W : (ouDomain ha_t).prod (ouDomain ha_t)) (c1 c2 : ℂ) =>
      let w : dom0Submodule ha_t := dom0OfDom ha_t W
      let s : dom0Submodule ha_t := dom0OfDom ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t)
      let a' : dom0Submodule ha_t := dom0OfDom ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t)
      (by
        have := (dom0Eval2 ha_t hx).map_sub (w - c1 • s) (c2 • a')
        rw [(dom0Eval2 ha_t hx).map_sub w (c1 • s), map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
        exact this)
    let Ws := Canon.WS K K' ν t hν1 hν2.le ha_t
    let Wa := Canon.WA K K' ν N₀ t hν1 hν2.le ha_t
    let H_t := Canon.H2 (Canon.a K K' ν t)
    let cS1 := Canon.psiS K K' ν t hν1 hν2.le ha_t (Ws : H_t)
    let cS2 := Canon.psiA K K' ν t hν1 hν2.le ha_t (Ws : H_t)
    let cA1 := Canon.psiS K K' ν t hν1 hν2.le ha_t (Wa : H_t)
    let cA2 := Canon.psiA K K' ν t hν1 hν2.le ha_t (Wa : H_t)
    have hMS_dom : dom0OfDom ha_t (Canon.MS K K' ν t hν1 hν2.le ha_t) =
        dom0OfDom ha_t Ws - cS1 • dom0OfDom ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t) -
          cS2 • dom0OfDom ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t) :=
      dom0Incl_injective ha_t (by simp only [map_sub, map_smul]; rfl)
    have hMA_dom : dom0OfDom ha_t (Canon.MA K K' ν N₀ t hν1 hν2.le ha_t) =
        dom0OfDom ha_t Wa - cA1 • dom0OfDom ha_t (Canon.phiS K K' ν t hν1 hν2.le ha_t) -
          cA2 • dom0OfDom ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t) :=
      dom0Incl_injective ha_t (by simp only [map_sub, map_smul]; rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change dom0Eval1 ha_t hx (dom0OfDom ha_t (Canon.MS K K' ν t hν1 hν2.le ha_t)) = _
      rw [hMS_dom]; exact hlin1 Ws cS1 cS2
    · change dom0Eval2 ha_t hx (dom0OfDom ha_t (Canon.MS K K' ν t hν1 hν2.le ha_t)) = _
      rw [hMS_dom]; exact hlin2 Ws cS1 cS2
    · change dom0Eval1 ha_t hx (dom0OfDom ha_t (Canon.MA K K' ν N₀ t hν1 hν2.le ha_t)) = _
      rw [hMA_dom]; exact hlin1 Wa cA1 cA2
    · change dom0Eval2 ha_t hx (dom0OfDom ha_t (Canon.MA K K' ν N₀ t hν1 hν2.le ha_t)) = _
      rw [hMA_dom]; exact hlin2 Wa cA1 cA2
  have hm_eq : ∀ {f g : ℝ → ℝ}, Measurable f → (∀ t, f t = g t) → Measurable g := fun {f g} hf h => by
    rwa [show g = f from funext fun t => (h t).symm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `srcMS_u`
    refine hm_eq (Complex.continuous_re.measurable.comp
      ((hsignC_m.mul h_e1_dS).sub (hSS_m.mul (hsignC_m.mul h_e1_φS)) |>.sub
        ((hsignC_m.mul hAS_m).mul h_e1_φA))) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, hSS, hAS, _, _⟩ := hW_id t ht
      have hml := (hMS_lin t ht).1
      simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, srcMS_u,
        dite_eq_left hc, hml, hSS, hAS, (hrep x hx).1, (hrep x hx).2.2.1, (hrep x hx).2.2.2.2.1]
      congr 1
    · simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte,
        mul_zero, sub_self, Complex.zero_re]
  · -- `srcMS_v`
    refine hm_eq (Complex.continuous_re.measurable.comp
      ((hsignC_m.mul h_e2_dS).sub (hSS_m.mul (hsignC_m.mul h_e2_φS)) |>.sub
        ((hsignC_m.mul hAS_m).mul h_e2_φA))) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, hSS, hAS, _, _⟩ := hW_id t ht
      have hml := (hMS_lin t ht).2.1
      simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, srcMS_v,
        dite_eq_left hc, hml, hSS, hAS, (hrep x hx).2.1, (hrep x hx).2.2.2.1, (hrep x hx).2.2.2.2.2.1]
      congr 1
    · simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte,
        mul_zero, sub_self, Complex.zero_re]
  · -- `srcMA_u`
    refine hm_eq (Complex.continuous_re.measurable.comp
      (h_e1_dA.sub ((hsignC_m.mul hSA_m).mul (hsignC_m.mul h_e1_φS)) |>.sub
        (hAA_m.mul h_e1_φA))) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, _, _, hSA, hAA⟩ := hW_id t ht
      have hml := (hMS_lin t ht).2.2.1
      simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, srcMA_u,
        dite_eq_left hc, hml, hSA, hAA, (hrep x hx).1, (hrep x hx).2.2.1, (hrep x hx).2.2.2.2.2.2.1]
      congr 1
    · simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte,
        mul_zero, sub_self, Complex.zero_re]
  · -- `srcMA_v`
    refine hm_eq (Complex.continuous_re.measurable.comp
      (h_e2_dA.sub ((hsignC_m.mul hSA_m).mul (hsignC_m.mul h_e2_φS)) |>.sub
        (hAA_m.mul h_e2_φA))) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, _, _, hSA, hAA⟩ := hW_id t ht
      have hml := (hMS_lin t ht).2.2.2
      simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, srcMA_v,
        dite_eq_left hc, hml, hSA, hAA, (hrep x hx).2.1, (hrep x hx).2.2.2.1, (hrep x hx).2.2.2.2.2.2.2]
      congr 1
    · simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, I_b, ht, ↓reduceIte,
        mul_zero, sub_self, Complex.zero_re]
  · -- `srcWS_u`
    refine hm_eq (Complex.continuous_re.measurable.comp (hsignC_m.mul h_e1_dS)) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, _, _, _, _⟩ := hW_id t ht
      simp only [Function.comp_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, srcWS_u, dite_eq_left hc,
        (hrep x hx).2.2.2.2.1]; rfl
    · simp only [Function.comp_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, mul_zero, Complex.zero_re]
  · -- `srcWS_v`
    refine hm_eq (Complex.continuous_re.measurable.comp (hsignC_m.mul h_e2_dS)) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, _, _, _, _⟩ := hW_id t ht
      simp only [Function.comp_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, srcWS_v, dite_eq_left hc,
        (hrep x hx).2.2.2.2.2.1]; rfl
    · simp only [Function.comp_apply, Pi.mul_apply, I_b, ht, ↓reduceIte, mul_zero, Complex.zero_re]
  · -- `srcWA_u`
    refine hm_eq (Complex.continuous_re.measurable.comp h_e1_dA) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, _, _, _, _⟩ := hW_id t ht
      simp only [Function.comp_apply, I_b, ht, ↓reduceIte, srcWA_u, dite_eq_left hc,
        (hrep x hx).2.2.2.2.2.2.1]; rfl
    · simp only [Function.comp_apply, I_b, ht, ↓reduceIte, Complex.zero_re]
  · -- `srcWA_v`
    refine hm_eq (Complex.continuous_re.measurable.comp h_e2_dA) fun t => ?_
    by_cases ht : t ∈ Ioo (b - δ) b
    · have ha_t := (hWG_all t (hsub_base ht)).choose
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν t := ⟨hx, hν1, hν2.le, ha_t⟩
      obtain ⟨hrep, _, _, _, _⟩ := hW_id t ht
      simp only [Function.comp_apply, I_b, ht, ↓reduceIte, srcWA_v, dite_eq_left hc,
        (hrep x hx).2.2.2.2.2.2.2]; rfl
    · simp only [Function.comp_apply, I_b, ht, ↓reduceIte, Complex.zero_re]

set_option maxHeartbeats 1500000 in
/-- Global pointwise `β`-measurability on `Ici β_m` for ALL modal sources
(`srcMS, srcMA, srcDMS, srcDMA, srcDWS, srcDWA`). -/
lemma modal_beta_measurable (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_m > 0, ∀ x ≥ 0,
      Measurable (fun β => if β_m ≤ β then srcMS_u K K' ν β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcMS_v K K' ν β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcMA_u K K' ν N₀ β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcMA_v K K' ν N₀ β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDMS_u K K' ν β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDMS_v K K' ν β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDMA_u K K' ν N₀ β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDMA_v K K' ν N₀ β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDWS_u K K' ν β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDWS_v K K' ν β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDWA_u K K' ν N₀ β x else 0) ∧
      Measurable (fun β => if β_m ≤ β then srcDWA_v K K' ν N₀ β x else 0) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_red, C_rhs, C_proj, C_wg, C_col, k_red, k_rhs, k_proj, k_wg, k_col, _, _, _, _, _, β_wg, hwg⟩ :=
    Canon.canon_weakgauge_bundle hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_inv, _, hmono_a, hcont_a, _⟩ := betaOfA_family_props hF hν1 hν2.le
  obtain ⟨_, _, _, _, _, _, _, _, _, β_pr, hpr⟩ := Canon.canon_proj_bundle hF hν1 hν2 hN₀
  let β_base : ℝ := max (max (max β_wg β_st) (max β_asm β_inv)) (max β_pr 1)
  let β_m : ℝ := β_base + 1
  have hβm0 : 0 < β_m := by
    have : (1 : ℝ) ≤ β_base := (le_max_right _ _).trans (le_max_right _ _); linarith
  have hwg_base : ∀ s ≥ β_base, ∃ (ha_s : 0 < Canon.a K K' ν s) (δ_s : ℝ),
      Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
        k_red k_rhs k_proj k_wg k_col s hν1 hν2 ha_s δ_s := fun s hs =>
    hwg s (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hs)
  have hStat_base : ∀ s ≥ β_base, ∀ ha_s : 0 < Canon.a K K' ν s,
      800 ≤ Canon.a K K' ν s ∧
      Canon.IsCanonProf K K' ν s (Canon.prof K K' ν s) ∧
      Canon.lamS K K' ν s < 0 ∧ |Canon.lamS K K' ν s| ≤ 1 ∧
      0 < Canon.lamA K K' ν s ∧ |Canon.lamA K K' ν s| ≤ 1 ∧
      sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν s) ⊆ nonEig (Canon.L K K' ν s hν1 hν2.le ha_s) ∧
      Canon.L K K' ν s hν1 hν2.le ha_s (Canon.phiS K K' ν s hν1 hν2.le ha_s) =
        (Canon.lamS K K' ν s : ℂ) • (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      Canon.hilbNormSq (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) = 1 ∧
      star (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) =
        (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 (Canon.a K K' ν s)) ∧
      Canon.HasCanonSign ha_s (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      Canon.L K K' ν s hν1 hν2.le ha_s (Canon.phiA K K' ν s hν1 hν2.le ha_s) =
        (Canon.lamA K K' ν s : ℂ) • (Canon.phiA K K' ν s hν1 hν2.le ha_s : Canon.H2 _) ∧
      (∀ g : Canon.H2 (Canon.a K K' ν s), Canon.rieszC K K' ν s hν1 hν2.le ha_s g =
        Canon.psiS K K' ν s hν1 hν2.le ha_s g • (Canon.phiS K K' ν s hν1 hν2.le ha_s : Canon.H2 _) +
        Canon.psiA K K' ν s hν1 hν2.le ha_s g • (Canon.phiA K K' ν s hν1 hν2.le ha_s : Canon.H2 _)) := by
    intro s hs ha_s
    obtain ⟨_, hst_s⟩ := hst s (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hs)
    obtain ⟨ha800, hprof, _, _, _, _, _, _, _, _, hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, _,
      _, _, _, _, _, _, _, _, hS0, _, hφS_eig, hφS_hilb, hφS_star, hφS_sign, _, _,
      hφA_eig, _, _, _, _, _, _, hrieszS_fac, hrieszA_fac, _, _, _, _, _⟩ := hst_s ha_s
    obtain ⟨_, _, Prj_s⟩ := hpr s ((le_max_left _ _).trans (le_max_right _ _) |>.trans hs)
    refine ⟨ha800, hprof, hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hS0,
      hφS_eig, hφS_hilb, hφS_star, hφS_sign, hφA_eig, fun g => ?_⟩
    rw [Prj_s.hrieszC_split, add_apply, hrieszS_fac g, hrieszA_fac g]
  -- Left-interval radius `δ_fn b = min (δ_b) (1 / 2) > 0` for every `b ≥ β_m`
  let δ_fn : ℝ → ℝ := fun b =>
    if h : β_m ≤ b then min (hwg_base b (by linarith)).choose_spec.choose (1 / 2) else 1
  have hδ_pos : ∀ b ≥ β_m, 0 < δ_fn b := fun b hb => by
    simp only [δ_fn, dite_eq_left hb]
    exact lt_min (hwg_base b (by linarith)).choose_spec.choose_spec.hproj.hdom.hδ (by norm_num)
  have hleft_all : ∀ b (hb : β_m ≤ b), ∀ x ≥ 0,
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcMS_u K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcMS_v K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcMA_u K K' ν N₀ t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcMA_v K K' ν N₀ t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcWS_u K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcWS_v K K' ν t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcWA_u K K' ν N₀ t x else 0) ∧
      Measurable (fun t => if t ∈ Ioo (b - δ_fn b) b then srcWA_v K K' ν N₀ t x else 0) := by
    intro b hb
    have hb_base : β_base ≤ b := by linarith
    let ha_b := (hwg_base b hb_base).choose
    let δ_b := (hwg_base b hb_base).choose_spec.choose
    have W_b := (hwg_base b hb_base).choose_spec.choose_spec
    have hδ_eq : δ_fn b = min δ_b (1 / 2) := by
      dsimp only [δ_fn, δ_b]; rw [dite_eq_left hb]
    have hδ_le : δ_fn b ≤ δ_b := by rw [hδ_eq]; exact min_le_left _ _
    have hδ_half : δ_fn b ≤ 1 / 2 := by rw [hδ_eq]; exact min_le_right _ _
    have hW_shrunk : Canon.CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
        k_red k_rhs k_proj k_wg k_col b hν1 hν2 ha_b (δ_fn b) :=
      ⟨W_b.hproj.mono (hδ_pos b hb) hδ_le,
        W_b.hphiS_cd.mono (Metric.ball_subset_ball hδ_le),
        W_b.hpsiS_cd.mono (Metric.ball_subset_ball hδ_le),
        W_b.hphiS_0, W_b.hpsiS_0,
        fun t ht => W_b.hball t (Metric.ball_subset_ball hδ_le ht),
        W_b.hcancel_S, W_b.hwg_bd, W_b.hcol_A_bd⟩
    exact modal_left_interval_measurable hν1 hν2 ha_b (hδ_pos b hb)
      (fun t ht => by show β_base ≤ t; linarith [ht.1, hδ_half, hb]) hb_base
      (hmono_a.mono (Ici_subset_Ici.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))))
      (hcont_a.mono (Ici_subset_Ici.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))))
      (fun s hs ξ => ((hasm s ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hs)).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
      (fun s hs ξ => ((hasm s ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hs)).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
      hwg_base hW_shrunk hStat_base
  -- Apply `measurable_Ici_of_left_open_cover` to `srcMS, srcMA, srcWS, srcWA`
  have hMSu_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcMS_u K K' ν β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).1
  have hMSv_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcMS_v K K' ν β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.1
  have hMAu_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcMA_u K K' ν N₀ β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.2.1
  have hMAv_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcMA_v K K' ν N₀ β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.2.2.1
  have hWSu_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcWS_u K K' ν β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.2.2.2.1
  have hWSv_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcWS_v K K' ν β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.2.2.2.2.1
  have hWAu_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcWA_u K K' ν N₀ β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.2.2.2.2.2.1
  have hWAv_m : ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then srcWA_v K K' ν N₀ β x else 0) := fun x hx =>
    measurable_Ici_of_left_open_cover hδ_pos fun b hb => (hleft_all b hb x hx).2.2.2.2.2.2.2
  -- Deduce `srcDMS, srcDMA, srcDWS, srcDWA` by right-hand `x`-difference quotients of `ouRep`!
  have hdil_of_rep : ∀ (f_rep f_dil : ℝ → ℝ → ℝ)
      (hU : ∀ β (hβ : β_m ≤ β), ∃ (ha : 0 < Canon.a K K' ν β) (u : ouDomain ha),
        (∀ y ≥ 0, f_rep β y = (ouRep ha u.1 y).re) ∧
        (∀ y ≥ 0, f_dil β y = -(y * (ouRepD ha u.1 y).re)))
      (hf_m : ∀ y ≥ 0, Measurable (fun β => if β_m ≤ β then f_rep β y else 0)),
      ∀ x ≥ 0, Measurable (fun β => if β_m ≤ β then f_dil β x else 0) := by
    intro f_rep f_dil hU hf_m x hx
    rcases hx.lt_or_eq with hx0 | rfl
    · let q : ℕ → ℝ → ℝ := fun n β =>
        -(x * (((n : ℝ) + 1) * ((if β_m ≤ β then f_rep β (x + 1 / ((n : ℝ) + 1)) else 0) -
          (if β_m ≤ β then f_rep β x else 0))))
      have hq_m : ∀ n, Measurable (q n) := fun n =>
        (measurable_const.mul (measurable_const.mul ((hf_m (x + 1 / ((n : ℝ) + 1)) (by positivity)).sub (hf_m x hx)))).neg
      refine measurable_of_tendsto_metrizable hq_m (tendsto_pi_nhds.mpr fun β => ?_)
      by_cases hβ : β_m ≤ β
      · obtain ⟨ha, u, hrep_u, hdil_u⟩ := hU β hβ
        simp only [hβ, ↓reduceIte, hdil_u x hx]
        have hd : HasDerivAt (fun y => (ouRep ha u.1 y).re) (ouRepD ha u.1 x).re x :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha u).2.2.1 x hx0)
        refine ((tendsto_right_diff_quot hd).const_mul x).neg.congr fun n => ?_
        simp only [q, hβ, ↓reduceIte, hrep_u x hx, hrep_u (x + 1 / ((n : ℝ) + 1)) (by positivity)]
      · simp only [hβ, ↓reduceIte]
        exact tendsto_const_nhds.congr fun n => by simp [q, hβ]
    · have h0 : (fun β => if β_m ≤ β then f_dil β 0 else 0) = fun _ => 0 := by
        ext β; by_cases hβ : β_m ≤ β
        · obtain ⟨_, _, _, hdil_u⟩ := hU β hβ; simp [hβ, hdil_u 0 le_rfl]
        · simp [hβ]
      rw [h0]; exact measurable_const
  refine ⟨β_m, hβm0, fun x hx => ⟨hMSu_m x hx, hMSv_m x hx, hMAu_m x hx, hMAv_m x hx,
    hdil_of_rep (srcMS_u K K' ν) (srcDMS_u K K' ν) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.MS K K' ν β hν1 hν2.le ha).2).1⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcMS_u, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDMS_u, dite_eq_left hc]⟩) hMSu_m x hx,
    hdil_of_rep (srcMS_v K K' ν) (srcDMS_v K K' ν) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.MS K K' ν β hν1 hν2.le ha).2).2⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcMS_v, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDMS_v, dite_eq_left hc]⟩) hMSv_m x hx,
    hdil_of_rep (srcMA_u K K' ν N₀) (srcDMA_u K K' ν N₀) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.MA K K' ν N₀ β hν1 hν2.le ha).2).1⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcMA_u, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDMA_u, dite_eq_left hc]⟩) hMAu_m x hx,
    hdil_of_rep (srcMA_v K K' ν N₀) (srcDMA_v K K' ν N₀) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.MA K K' ν N₀ β hν1 hν2.le ha).2).2⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcMA_v, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDMA_v, dite_eq_left hc]⟩) hMAv_m x hx,
    hdil_of_rep (srcWS_u K K' ν) (srcDWS_u K K' ν) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.WS K K' ν β hν1 hν2.le ha).2).1⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcWS_u, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDWS_u, dite_eq_left hc]⟩) hWSu_m x hx,
    hdil_of_rep (srcWS_v K K' ν) (srcDWS_v K K' ν) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.WS K K' ν β hν1 hν2.le ha).2).2⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcWS_v, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDWS_v, dite_eq_left hc]⟩) hWSv_m x hx,
    hdil_of_rep (srcWA_u K K' ν N₀) (srcDWA_u K K' ν N₀) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.WA K K' ν N₀ β hν1 hν2.le ha).2).1⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcWA_u, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDWA_u, dite_eq_left hc]⟩) hWAu_m x hx,
    hdil_of_rep (srcWA_v K K' ν N₀) (srcDWA_v K K' ν N₀) (fun β hβ => by
      let ha := (hwg_base β (by linarith)).choose
      exact ⟨ha, ⟨_, (Submodule.mem_prod.mp (Canon.WA K K' ν N₀ β hν1 hν2.le ha).2).2⟩,
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcWA_v, dite_eq_left hc],
        fun y hy => by have hc : 0 ≤ y ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β := ⟨hy, hν1, hν2.le, ha⟩; simp only [srcDWA_v, dite_eq_left hc]⟩) hWAv_m x hx⟩⟩

/-- Composing a `β`-measurable function on `Ici β₁` with a continuous path `t ↦ betaOfA (a t)`
mapping `E ⊆ I` into `Ici β₁` yields a Borel-measurable function `t ↦ if t ∈ E then f (betaOfA (a t)) else 0`. -/
lemma measurable_comp_path_beta {E I : Set ℝ} {a β_of f : ℝ → ℝ} {β₁ a_lo : ℝ}
    (hE : MeasurableSet E) (hEI : E ⊆ I) (hac : ContinuousOn a I)
    (hlow : ∀ t ∈ I, a_lo ≤ a t)
    (hβ_cont : ContinuousOn β_of (Ici a_lo))
    (hβ_ge : ∀ x ≥ a_lo, β₁ ≤ β_of x)
    (hf : Measurable (fun β => if β₁ ≤ β then f β else 0)) :
    Measurable (fun t => if t ∈ E then f (β_of (a t)) else 0) := by
  let β_path : ℝ → ℝ := fun t => if t ∈ E then β_of (a t) else β₁
  have hβp_m : Measurable β_path := by
    have hc : ContinuousOn (fun t => β_of (a t)) E :=
      hβ_cont.comp (hac.mono hEI) fun t ht => hlow t (hEI ht)
    have hm : Measurable (fun x : E => β_of (a x.1)) := hc.domRestrict.measurable
    intro B hB
    have hsplit : β_path ⁻¹' B =
        (if β₁ ∈ B then Eᶜ else ∅) ∪ (Subtype.val '' ((fun x : E => β_of (a x.1)) ⁻¹' B)) := by
      ext t; by_cases ht : t ∈ E <;> simp [β_path, ht]
    rw [hsplit]
    exact MeasurableSet.union (by by_cases h0 : β₁ ∈ B <;> simp [h0, hE.compl])
      ((MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr (hm hB))
  have heq : (fun t => if t ∈ E then f (β_of (a t)) else 0) =
      fun t => if t ∈ E then (if β₁ ≤ β_path t then f (β_path t) else 0) else 0 := by
    ext t; by_cases ht : t ∈ E
    · simp only [ht, ↓reduceIte, β_path, hβ_ge (a t) (hlow t (hEI ht))]
    · simp only [ht, ↓reduceIte]
  rw [heq]
  exact Measurable.ite hE (hf.comp hβp_m) measurable_const

end SourceMeasurability


/-! ### Section 6: Global Coarse `X2Space` Bounds & Nearby Modal Difference Factorization -/

section CoarseAndNearby

variable {K K' : ℝ → ℝ → ℝ}

/-- From a pointwise cubic physical envelope `|gu x| + |gv x| ≤ M * (1 + x)^3` on `[0, ∞)` with
`ContinuousOn gu, gv (Ici 0)` and `a ≥ 1`, deduce `MemLp` in `ouMeasure a` and the uniform `X2Space a`
norm bound `‖pairToX2 a gu gv‖ ≤ √G6 * M`. -/
lemma pairToX2_memLp_and_norm_le {a M G6 : ℝ} (ha1 : 1 ≤ a) (hM0 : 0 ≤ M) (hG6_0 : 0 < G6)
    (hG6 : IntegrableOn (fun x : ℝ => (1 + x) ^ 6 * Real.exp (-(a * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * Real.exp (-(a * x ^ 2) / 2) ≤ G6)
    {gu gv : ℝ → ℝ} (hcu : ContinuousOn gu (Ici 0)) (hcv : ContinuousOn gv (Ici 0))
    (henv : ∀ x ≥ 0, |gu x| + |gv x| ≤ M * (1 + x) ^ 3) :
    MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) ∧
    ‖pairToX2 a gu gv‖ ≤ √G6 * M := by
  have ha0 : 0 < a := by linarith
  have hcomp : ∀ (g : ℝ → ℝ), ContinuousOn g (Ici 0) → (∀ x ≥ 0, |g x| ≤ M * (1 + x) ^ 3) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) ∧ ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ≤ √G6 * M := by
    intro g hcg hgbd
    have hm : AEStronglyMeasurable (fun x => (g x : ℂ)) (ouMeasure a) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcg).aestronglyMeasurable measurableSet_Ici).mono_set
        Ioi_subset_Ici_self).mono_ac (withDensity_absolutelyContinuous _ _)
    have hdom : IntegrableOn (fun x => (M ^ 2) * ((1 + x) ^ 6 * Real.exp (-(a * x ^ 2) / 2))) (Ioi 0) volume :=
      hG6.1.const_mul (M ^ 2)
    have hg_int : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) volume := by
      refine hdom.mono' (((hcg.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self).pow 2).mul
          (continuous_gw a).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      have hsq : g x ^ 2 ≤ M ^ 2 * (1 + x) ^ 6 := by
        rw [← sq_abs (g x)]
        calc |g x| ^ 2 ≤ (M * (1 + x) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgbd x hx0) 2
          _ = M ^ 2 * (1 + x) ^ 6 := by ring
      have heq : gw a x = Real.exp (-(a * x ^ 2) / 2) := by unfold gw; congr 1
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans_eq (by ring)
    have hmem : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := by
      rw [memLp_two_iff_integrable_sq_norm hm, ouMeasure,
        integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hg_int.congr_fun (fun x _ => by
        dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw,
          ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm]) measurableSet_Ioi
    refine ⟨hmem, ?_⟩
    have hsq_eq : ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 = ∫ x in Ioi 0, g x ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, R10.toLpOU_eq_of_memLp hmem,
        integral_congr_ae (hmem.coeFn_toLp.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx),
        integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [smul_eq_mul, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
    have hint_le : ∫ x in Ioi 0, g x ^ 2 * gw a x ≤ G6 * M ^ 2 := by
      calc ∫ x in Ioi 0, g x ^ 2 * gw a x
          ≤ ∫ x in Ioi 0, (M ^ 2) * ((1 + x) ^ 6 * Real.exp (-(a * x ^ 2) / 2)) :=
            setIntegral_mono_on hg_int hdom measurableSet_Ioi fun x hx => by
              have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
              have hsq : g x ^ 2 ≤ M ^ 2 * (1 + x) ^ 6 := by
                rw [← sq_abs (g x)]
                calc |g x| ^ 2 ≤ (M * (1 + x) ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgbd x hx0) 2
                  _ = M ^ 2 * (1 + x) ^ 6 := by ring
              have heq : gw a x = Real.exp (-(a * x ^ 2) / 2) := by unfold gw; congr 1
              rw [heq]; exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans_eq (by ring)
        _ = M ^ 2 * ∫ x in Ioi 0, (1 + x) ^ 6 * Real.exp (-(a * x ^ 2) / 2) := integral_const_mul _ _
        _ ≤ M ^ 2 * G6 := mul_le_mul_of_nonneg_left hG6.2 (sq_nonneg M)
        _ = G6 * M ^ 2 := by ring
    calc ‖R10.toLpOU a (fun x => (g x : ℂ))‖
        = √(‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(G6 * M ^ 2) := Real.sqrt_le_sqrt (hsq_eq ▸ hint_le)
      _ = √G6 * M := by rw [Real.sqrt_mul hG6_0.le, Real.sqrt_sq hM0]
  have h1 := hcomp gu hcu fun x hx => (le_add_of_nonneg_right (abs_nonneg (gv x))).trans (henv x hx)
  have h2 := hcomp gv hcv fun x hx => (le_add_of_nonneg_left (abs_nonneg (gu x))).trans (henv x hx)
  exact ⟨h1.1, h2.1, by rw [pairToX2, Prod.norm_def]; exact max_le h1.2 h2.2⟩

/-- Uniform global supremum bounds on `profE` and `profF = profE * asmF`:
for all large `β ≥ β_ef` and all `x ≥ 0`, `0 ≤ E(x) ≤ 2 * famP^2` and `0 ≤ F(x) ≤ 100 * famP^2`. -/
lemma profile_EF_sup_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ∃ β_ef > 0, ∀ β ≥ β_ef,
      ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x) (Ici 0) ∧
      ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) (Ici 0) ∧
      ∀ x ≥ 0,
        0 ≤ profE K K' β ν (mZero K K' β ν) x ∧
        profE K K' β ν (mZero K K' β ν) x ≤ 2 * famP K K' ν β ^ 2 ∧
        0 ≤ profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) ∧
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) ≤
          100 * famP K K' ν β ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨βr, hr⟩ := react_sup_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨β_lg, hlg⟩ := family_a_mu_large hF (10 ^ 36) (μ₀ := 1) one_pos
  let β_ef : ℝ := max (max (max β_asm βr) (max βZ βA)) (max β_lg 1)
  have hβef0 : 0 < β_ef := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨β_ef, hβef0, fun β hβ => ?_⟩
  have hβ_asm : β_asm ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_r : βr ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_Z : βZ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_A : βA ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have hβ_lg : β_lg ≤ β := (le_max_left _ _).trans (le_max_right _ _) |>.trans hβ
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hνI
  have F := hA β hβ_A ν hνI _ hy hy0
  obtain ⟨_, _, _, _, hF_pos, _, _, _, _, _, _, _, hPmax, _⟩ := hasm β hβ_asm
  obtain ⟨ξm, _, hξm_max, _, _, hrat_P, _⟩ := hPmax
  have ha_big : 10 ^ 36 ≤ famA K K' ν β := (hlg β hβ_lg ν hνI).1
  have hP0 : 0 < famP K K' ν β := Pstar_pos (by linarith)
  have hP_ge : famA K K' ν β ^ 4 / 384 ≤ famP K K' ν β := Pstar_ge_pow4 (by linarith)
  have hrat1 : 10 ^ 32 * famA K K' ν β ^ 3 / famP K K' ν β ≤ 1 := by
    rw [div_le_one hP0]
    have h1 : 10 ^ 32 * 384 ≤ famA K K' ν β := by linarith
    have h2 : 10 ^ 32 * famA K K' ν β ^ 3 ≤ famA K K' ν β ^ 4 / 384 := by
      have ha3 : 0 ≤ famA K K' ν β ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    linarith
  have hPm_le : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * famP K K' ν β := by
    change |asmP K K' β ν (mZero K K' β ν) ξm / famP K K' ν β - 1| ≤
      10 ^ 32 * famA K K' ν β ^ 3 / famP K K' ν β at hrat_P
    have h1 := (abs_le.mp (hrat_P.trans hrat1)).2
    have h2 : asmP K K' β ν (mZero K K' β ν) ξm / famP K K' ν β ≤ 2 := by linarith
    exact (div_le_iff₀ hP0).mp h2
  have hcW : ContinuousOn (asmW K K' β ν (mZero K K' β ν)) (Ici 0) :=
    fun x hx => (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcF : ContinuousOn (asmF K K' β ν (mZero K K' β ν)) (Ici 0) :=
    fun x hx => (F.ode x hx).1.continuousAt.continuousWithinAt
  have hcE : ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x) (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn hcW).congr fun x hx => by
      unfold profE; rw [max_eq_left (mem_Ici.mp hx)]; rfl
  have hcEF : ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) (Ici 0) :=
    (hcE.mul hcF).congr fun x hx => by rw [max_eq_left (mem_Ici.mp hx)]; rfl
  refine ⟨hcE, hcEF, fun x hx => ?_⟩
  have hE_eq : profE K K' β ν (mZero K K' β ν) x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) := by
    unfold profE; rw [max_eq_left hx]
  refine ⟨by rw [hE_eq]; exact (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · rw [hE_eq]
    have hmax : Real.exp (asmW K K' β ν (mZero K K' β ν) x) ≤ Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) :=
      Real.exp_le_exp.mpr (hξm_max x hx)
    have hsq : Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) = ν / 2 * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := by
      unfold asmP; rw [Real.sq_sqrt (by positivity)]; field_simp [hν0.ne']
    rw [hsq] at hmax
    have hPm_sq : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 ≤ 4 * famP K K' ν β ^ 2 := by
      calc asmP K K' β ν (mZero K K' β ν) ξm ^ 2 ≤ (2 * famP K K' ν β) ^ 2 :=
            pow_le_pow_left₀ (by unfold asmP; positivity) hPm_le 2
        _ = 4 * famP K K' ν β ^ 2 := by ring
    nlinarith [hmax, hPm_sq, hν2, sq_nonneg (famP K K' ν β)]
  · rw [hE_eq, max_eq_left hx]; exact mul_nonneg (Real.exp_pos _).le (hF_pos x hx).le
  · rw [hE_eq, max_eq_left hx]
    have h1 := hr β hβ_r ν hνI x hx
    have h2 : 100 * ν * famP K K' ν β ^ 2 ≤ 100 * famP K K' ν β ^ 2 := by
      nlinarith [sq_nonneg (famP K K' ν β)]
    exact h1.trans h2

private lemma exists_bump_witness :
    ∃ bump : ℝ → ℝ, Continuous bump ∧ (∀ η, 1 ≤ |η| → bump η = 0) ∧
      ∫ η, bump η * deriv innerTheta η ≠ 0 := by
  let bump : ℝ → ℝ := fun η => if |η| < 1 then (1 - η ^ 2) ^ 2 else 0
  have hbump_cont : Continuous bump := by
    have h1 : ∀ η, HasDerivAt bump (if |η| < 1 then -4 * η * (1 - η ^ 2) else 0) η := fun η => by
      rcases lt_trichotomy |η| 1 with hlt | heq | hgt
      · have hnhds : {t : ℝ | |t| < 1} ∈ 𝓝 η := (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
        have hev : bump =ᶠ[𝓝 η] fun t => (1 - t ^ 2) ^ 2 := by
          filter_upwards [hnhds] with t ht; simp only [bump, ht, ↓reduceIte]
        have h1' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * η)) η := by
          simpa using (hasDerivAt_const η (1 : ℝ)).fun_sub (hasDerivAt_pow 2 η)
        have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (-4 * η * (1 - η ^ 2)) η :=
          (h1'.pow 2).congr_deriv (by ring)
        simp only [hlt, ↓reduceIte]; exact hd.congr_of_eventuallyEq hev
      · simp only [not_lt.mpr heq.ge, ↓reduceIte]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hsq : η ^ 2 = 1 := by have := sq_abs η; rw [heq, one_pow] at this; exact this.symm
        have hval : bump η = 0 := by simp only [bump, not_lt.mpr heq.ge, ↓reduceIte]
        refine squeeze_zero_norm' (a := fun t : ℝ => 9 * |t|) ?_ (by
          have ht0 : Tendsto (fun t : ℝ => 9 * |t|) (𝓝[≠] 0) (𝓝 (9 * |(0 : ℝ)|)) :=
            ((continuous_const.mul continuous_abs).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          simpa using ht0)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        dsimp only [bump]
        split_ifs with hlt
        · have hdiff : 1 - (η + t) ^ 2 = -(2 * η * t + t ^ 2) := by linear_combination -hsq
          rw [hdiff, neg_sq, abs_of_nonneg (a := (2 * η * t + t ^ 2) ^ 2) (sq_nonneg _)]
          have habs : |2 * η * t + t ^ 2| ≤ 3 * |t| := by
            calc |2 * η * t + t ^ 2| ≤ |2 * η * t| + |t ^ 2| := abs_add_le _ _
              _ = 2 * |η| * |t| + |t| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, sq]
              _ = 2 * |t| + |t| * |t| := by rw [heq, mul_one]
              _ ≤ 2 * |t| + 1 * |t| := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))
              _ = 3 * |t| := by ring
          rcases eq_or_ne t 0 with rfl | ht0
          · simp
          · calc |t|⁻¹ * (2 * η * t + t ^ 2) ^ 2
                ≤ |t|⁻¹ * (3 * |t|) ^ 2 := by
                  rw [← sq_abs (2 * η * t + t ^ 2)]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2) (inv_nonneg.mpr (abs_nonneg _))
              _ = 9 * |t| := by field_simp [abs_ne_zero.mpr ht0]; ring
        · simp
      · have hnhds : {t : ℝ | 1 < |t|} ∈ 𝓝 η := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
        have hev : bump =ᶠ[𝓝 η] fun _ => (0 : ℝ) := by
          filter_upwards [hnhds] with t ht; simp only [bump, not_lt.mpr ht.le, ↓reduceIte]
        simp only [not_lt.mpr hgt.le, ↓reduceIte]
        exact (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hev
    exact continuous_iff_continuousAt.mpr fun η => (h1 η).continuousAt
  have hbump_supp : ∀ η, 1 ≤ |η| → bump η = 0 := fun η hη => by simp only [bump, not_lt.mpr hη, ↓reduceIte]
  have hbump_int : ∫ η, bump η * deriv innerTheta η ≠ 0 := by
    have hneg : (fun η => -(bump η * deriv innerTheta η)) = fun η => bump η * Real.sqrt (innerF (innerTheta η)) := by
      ext η; rw [(hasDerivAt_innerTheta η).deriv]; ring
    have hc : Continuous (fun η => bump η * Real.sqrt (innerF (innerTheta η))) :=
      hbump_cont.mul (Real.continuous_sqrt.comp (continuous_innerF.comp continuous_innerTheta))
    have hcs : HasCompactSupport (fun η => bump η * Real.sqrt (innerF (innerTheta η))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun η hη => by
        by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
        have habs : 1 ≤ |η| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        exact Function.mem_support.mp hη (by rw [hbump_supp η habs, zero_mul])
    have hpos : 0 < ∫ η, bump η * Real.sqrt (innerF (innerTheta η)) :=
      (integral_pos_iff_support_of_nonneg (fun η => mul_nonneg (by dsimp only [bump]; split_ifs <;> positivity) (Real.sqrt_nonneg _))
        (hc.integrable_of_hasCompactSupport hcs)).mpr
        (hc.isOpen_support.measure_pos _ ⟨0, by
          change bump 0 * Real.sqrt (innerF (innerTheta 0)) ≠ 0
          have hb0 : bump 0 = 1 := by dsimp only [bump]; norm_num
          rw [hb0, one_mul]; exact (Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos 0))).ne'⟩)
    intro h0; have : ∫ η, -(bump η * deriv innerTheta η) = 0 := by rw [integral_neg, h0, neg_zero]
    rw [hneg] at this; linarith
  exact ⟨bump, hbump_cont, hbump_supp, hbump_int⟩

set_option maxHeartbeats 1800000 in
/-- Global coarse `X_s²` continuity, `MemLp`, and norm bound for `Actual.diffMS` and `Actual.diffMA`. -/
private lemma diffM_coarse_family (hF : ColdFamily K K') {ν N₀ H J : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hH : 6 ≤ H) (hJ : 3 ≤ J) :
    ∃ (Kin N_c d_c β_c : ℝ), 0 < Kin ∧ 1 ≤ N_c ∧ 0 ≤ d_c ∧ 0 < β_c ∧
      ∀ βs βt : ℝ, β_c ≤ βs → β_c ≤ βt →
        let as := famA K K' ν βs
        let at' := famA K K' ν βt
        ContinuousOn (diffM_u K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_u K K' ν βt)) (Ici 0) ∧
        ContinuousOn (diffM_v K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_v K K' ν βt)) (Ici 0) ∧
        ContinuousOn (diffM_u K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_u K K' ν N₀ βt)) (Ici 0) ∧
        ContinuousOn (diffM_v K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt)) (Ici 0) ∧
        MemLp (fun x => (diffM_u K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_u K K' ν βt) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (diffM_v K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_v K K' ν βt) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (diffM_u K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_u K K' ν N₀ βt) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (diffM_v K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt) x : ℂ)) 2 (ouMeasure as) ∧
        ‖diffMS K K' ν βs βt‖ ≤ N_c * (1 + max as at') ^ d_c * Pstar (max as at') ^ 3 ∧
        ‖diffMA K K' ν N₀ βs βt‖ ≤ N_c * (1 + max as at') ^ d_c * Pstar (max as at') ^ 3 ∧
        ContinuousOn (srcMS_u K K' ν βt) (Ici 0) ∧ ContinuousOn (srcMA_u K K' ν N₀ βt) (Ici 0) ∧
        ContinuousOn (srcDMS_u K K' ν βt) (Ici 0) ∧ ContinuousOn (srcDMS_v K K' ν βt) (Ici 0) ∧
        ContinuousOn (srcDMA_u K K' ν N₀ βt) (Ici 0) ∧ ContinuousOn (srcDMA_v K K' ν N₀ βt) (Ici 0) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  obtain ⟨G6, hG6_0, hG6_all⟩ := gaussian_poly_moment_uniform 6
  obtain ⟨Kin, K₀, m₀, β_env, hKin0, hK₀0, hm₀0, hβenv0, henv⟩ :=
    all_own_envelopes_family hF (K_strip := 0) hν1 hν2 hN₀ hH hJ le_rfl
  obtain ⟨β_ef, hβef0, hef⟩ := profile_EF_sup_family hF hν1 hν2.le
  obtain ⟨β_lg, hlg⟩ := family_a_mu_large hF 10 (μ₀ := 1) one_pos
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  let N_c : ℝ := max (√G6 * (2000 * K₀ + 1)) 1
  let d_c : ℝ := m₀ + 1
  let β_c : ℝ := max (max β_env β_ef) (max β_lg (max β_st 1))
  refine ⟨Kin, N_c, d_c, β_c, hKin0, le_max_right _ _, by positivity,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun βs βt hβs hβt => ?_⟩
  have hβs_ef : β_ef ≤ βs := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs
  have hβt_ef : β_ef ≤ βt := ((le_max_right _ _).trans (le_max_left _ _)).trans hβt
  have hβt_env : β_env ≤ βt := ((le_max_left _ _).trans (le_max_left _ _)).trans hβt
  have hβs_lg : β_lg ≤ βs := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβt_lg : β_lg ≤ βt := ((le_max_left _ _).trans (le_max_right _ _)).trans hβt
  have hβs_st : β_st ≤ βs := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs
  have hβt_st : β_st ≤ βt := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβt
  let as := famA K K' ν βs
  let at' := famA K K' ν βt
  let Ps := famP K K' ν βs
  let Pt := famP K K' ν βt
  let μs := famMu K K' ν βs
  let μt := famMu K K' ν βt
  let A := max as at'
  let Pmax := Pstar A
  obtain ⟨has10, _, hμs_le1⟩ := hlg βs hβs_lg ν ⟨hν1, hν2.le⟩
  obtain ⟨hat10, _, hμt_le1⟩ := hlg βt hβt_lg ν ⟨hν1, hν2.le⟩
  change 10 ≤ as at has10; change 10 ≤ at' at hat10
  change μs ≤ 1 at hμs_le1; change μt ≤ 1 at hμt_le1
  have has1 : 1 ≤ as := by linarith only [has10]
  have hat1 : 1 ≤ at' := by linarith only [hat10]
  have has0 : 0 < as := by linarith only [has10]
  have hat0 : 0 < at' := by linarith only [hat10]
  have hA1 : 1 ≤ A := has1.trans (le_max_left _ _)
  have hPs1 : 1 ≤ Ps := by
    have h1 := (Pstar_bounds has1).1
    have h2 : (1 : ℝ) ≤ √as := Real.one_le_sqrt.mpr has1
    have h3 : (1 : ℝ) ≤ Real.exp (as / 2) := Real.one_le_exp (by linarith only [has0])
    change √as * Real.exp (as / 2) ≤ Ps at h1
    nlinarith only [h1, h2, h3]
  have hPt1 : 1 ≤ Pt := by
    have h1 := (Pstar_bounds hat1).1
    have h2 : (1 : ℝ) ≤ √at' := Real.one_le_sqrt.mpr hat1
    have h3 : (1 : ℝ) ≤ Real.exp (at' / 2) := Real.one_le_exp (by linarith only [hat0])
    change √at' * Real.exp (at' / 2) ≤ Pt at h1
    nlinarith only [h1, h2, h3]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPt0 : 0 < Pt := by linarith only [hPt1]
  have hPstar_mono : ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → Pstar x ≤ Pstar y := fun {x y} hx hxy => by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
      (fun z hz => (hasDerivAt_Pstar (by linarith only [mem_Ici.mp hz])).continuousAt.continuousWithinAt)
      (fun z hz => (hasDerivAt_Pstar (by linarith only [mem_Ici.mp (interior_subset hz)])).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have hz0 : 0 < z := by linarith only [mem_Ici.mp (interior_subset hz)]
        rw [(hasDerivAt_Pstar hz0).deriv]; have := Pstar_pos hz0; positivity)
    exact hm hx (hx.trans hxy) hxy
  have hPs_le_Pm : Ps ≤ Pmax := hPstar_mono has1 (le_max_left _ _)
  have hPt_le_Pm : Pt ≤ Pmax := hPstar_mono hat1 (le_max_right _ _)
  have hPm1 : 1 ≤ Pmax := hPs1.trans hPs_le_Pm
  have hPm0 : 0 < Pmax := by linarith only [hPm1]
  obtain ⟨hEs_c, hFs_c, hEF_s⟩ := hef βs hβs_ef
  obtain ⟨hEt_c, hFt_c, hEF_t⟩ := hef βt hβt_ef
  obtain ⟨_, hst_s⟩ := hst βs hβs_st
  obtain ⟨_, hst_t⟩ := hst βt hβt_st
  obtain ⟨_, _, _, _, hμs0, _⟩ := hst_s has0
  obtain ⟨_, _, _, _, hμt0, _⟩ := hst_t hat0
  change 0 < μs at hμs0; change 0 < μt at hμt0
  obtain ⟨_, _, _, _, _, _, cDMSu, cDMSv, cDMAu, cDMAv, _, _, _, _, cMSu, cMSv, cMAu, cMAv,
      _, _, _, eDMS, eDMA, _, _, eMS, eMA, _⟩ := henv βt hβt_env
  have hcoarse_mode : ∀ (mu mv dmu dmv : ℝ → ℝ),
      ContinuousOn mu (Ici 0) → ContinuousOn mv (Ici 0) →
      ContinuousOn dmu (Ici 0) → ContinuousOn dmv (Ici 0) →
      OwnSourceEnvelope at' Pt innerC0 H J Kin (1 / 2) 2 K₀ m₀ (fun x => mu x / √Pt) (fun x => mv x / √Pt) →
      OwnSourceEnvelope at' Pt innerC0 H J Kin 1 3 K₀ m₀ (fun x => dmu x / Pt) (fun x => dmv x / Pt) →
      ContinuousOn (diffM_u K K' ν βs βt mu mv dmu) (Ici 0) ∧
      ContinuousOn (diffM_v K K' ν βs βt mu mv dmv) (Ici 0) ∧
      MemLp (fun x => (diffM_u K K' ν βs βt mu mv dmu x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (diffM_v K K' ν βs βt mu mv dmv x : ℂ)) 2 (ouMeasure as) ∧
      ‖pairToX2 as (diffM_u K K' ν βs βt mu mv dmu) (diffM_v K K' ν βs βt mu mv dmv)‖ ≤
        N_c * (1 + A) ^ d_c * Pmax ^ 3 := by
    intro mu mv dmu dmv hcmu hcmv hcdmu hcdmv heM heDM
    have hcu_d : ContinuousOn (diffM_u K K' ν βs βt mu mv dmu) (Ici 0) :=
      (((continuousOn_const.mul hcdmu).add (continuousOn_const.mul hcmu)).sub
        ((hEt_c.sub hEs_c).mul hcmu)).sub ((hFt_c.sub hFs_c).mul hcmv)
    have hcv_d : ContinuousOn (diffM_v K K' ν βs βt mu mv dmv) (Ici 0) :=
      (continuousOn_const.mul hcdmv).add (continuousOn_const.mul
        (((hEt_c.sub hEs_c).mul hcmu).add ((hFt_c.sub hFs_c).mul hcmv)))
    have hpt_bd : ∀ x ≥ 0,
        |diffM_u K K' ν βs βt mu mv dmu x| + |diffM_v K K' ν βs βt mu mv dmv x| ≤
          (2000 * K₀ + 1) * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 := fun x hx => by
      have h1x : 1 ≤ 1 + x := by linarith only [hx]
      have h23 : (1 + x) ^ (2 : ℝ) ≤ (1 + x) ^ 3 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_right₀ h1x (by norm_num)
      have h3r : (1 + x) ^ (3 : ℝ) = (1 + x) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have habs_sq : ∀ p q : ℝ, |p| + |q| ≤ 2 * √(p ^ 2 + q ^ 2) := fun p q => by
        have h1 : |p| ≤ √(p ^ 2 + q ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg q])
        have h2 : |q| ≤ √(p ^ 2 + q ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg p])
        linarith only [h1, h2]
      have hM_env : |mu x| + |mv x| ≤ 2 * K₀ * (1 + at') ^ m₀ * √Pt * (1 + x) ^ 3 := by
        have hsqP : 0 < √Pt := Real.sqrt_pos.mpr hPt0
        have h1 : |mu x / √Pt| + |mv x / √Pt| ≤ 2 * (K₀ * (1 + at') ^ m₀ * (1 + x) ^ (2 : ℝ)) :=
          (habs_sq _ _).trans (mul_le_mul_of_nonneg_left (heM.henv x hx) zero_le_two)
        rw [abs_div, abs_div, abs_of_pos hsqP] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hsqP.le
        rw [add_mul, div_mul_cancel₀ _ hsqP.ne', div_mul_cancel₀ _ hsqP.ne'] at h2
        calc |mu x| + |mv x| ≤ 2 * (K₀ * (1 + at') ^ m₀ * (1 + x) ^ (2 : ℝ)) * √Pt := h2
          _ ≤ 2 * (K₀ * (1 + at') ^ m₀ * (1 + x) ^ 3) * √Pt :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 (by positivity)) zero_le_two) hsqP.le
          _ = 2 * K₀ * (1 + at') ^ m₀ * √Pt * (1 + x) ^ 3 := by ring
      have hDM_env : |dmu x| + |dmv x| ≤ 2 * K₀ * (1 + at') ^ m₀ * Pt * (1 + x) ^ 3 := by
        have h1 : |dmu x / Pt| + |dmv x / Pt| ≤ 2 * (K₀ * (1 + at') ^ m₀ * (1 + x) ^ (3 : ℝ)) :=
          (habs_sq _ _).trans (mul_le_mul_of_nonneg_left (heDM.henv x hx) zero_le_two)
        rw [abs_div, abs_div, abs_of_pos hPt0, h3r] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hPt0.le
        rw [add_mul, div_mul_cancel₀ _ hPt0.ne', div_mul_cancel₀ _ hPt0.ne'] at h2
        linarith only [h2]
      have hE_diff : |profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x| ≤ 4 * Pmax ^ 2 := by
        obtain ⟨h1, h2, _, _⟩ := hEF_t x hx
        obtain ⟨h3, h4, _, _⟩ := hEF_s x hx
        have hp1 : Pt ^ 2 ≤ Pmax ^ 2 := pow_le_pow_left₀ hPt0.le hPt_le_Pm 2
        have hp2 : Ps ^ 2 ≤ Pmax ^ 2 := pow_le_pow_left₀ hPs0.le hPs_le_Pm 2
        rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hp1, hp2]
      have hF_diff : |profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) -
          profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)| ≤ 200 * Pmax ^ 2 := by
        obtain ⟨_, _, h1, h2⟩ := hEF_t x hx
        obtain ⟨_, _, h3, h4⟩ := hEF_s x hx
        have hp1 : Pt ^ 2 ≤ Pmax ^ 2 := pow_le_pow_left₀ hPt0.le hPt_le_Pm 2
        have hp2 : Ps ^ 2 ≤ Pmax ^ 2 := pow_le_pow_left₀ hPs0.le hPs_le_Pm 2
        rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hp1, hp2]
      have ha_diff : |at' - as| ≤ 1 + A := by
        rw [abs_le]; constructor <;> linarith only [has0, hat0, le_max_left as at', le_max_right as at']
      have hμ_diff : |μt - μs| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hμs0, hμt0, hμs_le1, hμt_le1]
      have hsqPt_le : √Pt ≤ Pmax := (Real.sqrt_le_left hPt0.le |>.mpr (by nlinarith only [hPt1])).trans hPt_le_Pm
      have hPm_pow : Pmax ≤ Pmax ^ 3 := by
        have : Pmax ^ 1 ≤ Pmax ^ 3 := pow_le_pow_right₀ hPm1 (by norm_num); simpa using this
      have hAt_le : (1 + at') ^ m₀ ≤ (1 + A) ^ m₀ :=
        Real.rpow_le_rpow (by linarith only [hat0]) (by linarith only [le_max_right as at']) hm₀0
      have hA_pow : (1 + at') ^ m₀ * (1 + A) ≤ (1 + A) ^ (m₀ + 1) := by
        rw [Real.rpow_add (by linarith only [hA1] : 0 < 1 + A), Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hAt_le (by linarith only [hA1])
      have hAt_le1 : (1 + at') ^ m₀ ≤ (1 + A) ^ (m₀ + 1) :=
        hAt_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hA1]) (by linarith only))
      have hu_tri : |diffM_u K K' ν βs βt mu mv dmu x| ≤
          |at' - as| * |dmu x| + |μt - μs| * |mu x| + 4 * Pmax ^ 2 * |mu x| + 200 * Pmax ^ 2 * |mv x| := by
        unfold diffM_u
        have h1 := abs_sub ((at' - as) * dmu x + (μt - μs) * mu x - (profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) * mu x)
          ((profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) - profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) * mv x)
        have h2 := abs_sub ((at' - as) * dmu x + (μt - μs) * mu x)
          ((profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) * mu x)
        have h3 := abs_add_le ((at' - as) * dmu x) ((μt - μs) * mu x)
        simp only [abs_mul] at h1 h2 h3
        have hbE := mul_le_mul_of_nonneg_right hE_diff (abs_nonneg (mu x))
        have hbF := mul_le_mul_of_nonneg_right hF_diff (abs_nonneg (mv x))
        linarith only [h1, h2, h3, hbE, hbF]
      have hv_tri : |diffM_v K K' ν βs βt mu mv dmv x| ≤
          |at' - as| * |dmv x| + 2 * (4 * Pmax ^ 2 * |mu x| + 200 * Pmax ^ 2 * |mv x|) := by
        unfold diffM_v
        have h1 := abs_add_le ((at' - as) * dmv x) (ν⁻¹ * ((profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) * mu x +
          (profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) - profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) * mv x))
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0)] at h1
        have h2 := abs_add_le ((profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) * mu x)
          ((profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) - profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) * mv x)
        rw [abs_mul, abs_mul] at h2
        have h3 : ν⁻¹ * (|profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x| * |mu x| +
            |profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) -
              profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)| * |mv x|) ≤
            2 * (4 * Pmax ^ 2 * |mu x| + 200 * Pmax ^ 2 * |mv x|) :=
          mul_le_mul hνinv (add_le_add (mul_le_mul_of_nonneg_right hE_diff (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hF_diff (abs_nonneg _))) (by positivity) zero_le_two
        have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hν0.le)
        linarith only [h1, h3, h4]
      have hterm1 : |at' - as| * (|dmu x| + |dmv x|) ≤ 2 * K₀ * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 := by
        calc |at' - as| * (|dmu x| + |dmv x|)
            ≤ (1 + A) * (2 * K₀ * (1 + at') ^ m₀ * Pt * (1 + x) ^ 3) :=
              mul_le_mul ha_diff hDM_env (by positivity) (by linarith only [hA1])
          _ = 2 * K₀ * ((1 + at') ^ m₀ * (1 + A)) * Pt * (1 + x) ^ 3 := by ring
          _ ≤ 2 * K₀ * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 := by
              have hP3 : Pt ≤ Pmax ^ 3 := hPt_le_Pm.trans hPm_pow
              exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hA_pow (by positivity)) hP3 hPt0.le (by positivity)) (by positivity)
      have hterm2 : (1 + 600 * Pmax ^ 2) * (|mu x| + |mv x|) ≤ 1202 * K₀ * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 := by
        have h1600 : 1 + 600 * Pmax ^ 2 ≤ 601 * Pmax ^ 2 := by nlinarith only [hPm1]
        calc (1 + 600 * Pmax ^ 2) * (|mu x| + |mv x|)
            ≤ (601 * Pmax ^ 2) * (2 * K₀ * (1 + at') ^ m₀ * √Pt * (1 + x) ^ 3) :=
              mul_le_mul h1600 hM_env (by positivity) (by positivity)
          _ = 1202 * K₀ * (1 + at') ^ m₀ * (Pmax ^ 2 * √Pt) * (1 + x) ^ 3 := by ring
          _ ≤ 1202 * K₀ * (1 + A) ^ (m₀ + 1) * (Pmax ^ 2 * Pmax) * (1 + x) ^ 3 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hAt_le1 (by positivity))
                (mul_le_mul_of_nonneg_left hsqPt_le (sq_nonneg Pmax)) (by positivity) (by positivity)
          _ = 1202 * K₀ * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 := by ring
      have hcomb : |diffM_u K K' ν βs βt mu mv dmu x| + |diffM_v K K' ν βs βt mu mv dmv x| ≤
          |at' - as| * (|dmu x| + |dmv x|) + (1 + 600 * Pmax ^ 2) * (|mu x| + |mv x|) := by
        have hμ1 : |μt - μs| * |mu x| ≤ 1 * |mu x| := mul_le_mul_of_nonneg_right hμ_diff (abs_nonneg _)
        have hnn : 0 ≤ Pmax ^ 2 := sq_nonneg Pmax
        nlinarith only [hu_tri, hv_tri, hμ1, hnn, abs_nonneg (mu x), abs_nonneg (mv x)]
      have hfin : (1204 * K₀) * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 ≤
          (2000 * K₀ + 1) * (1 + A) ^ (m₀ + 1) * Pmax ^ 3 * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith only [hK₀0]) (by positivity)) (by positivity)) (by positivity)
      linarith only [hcomb, hterm1, hterm2, hfin]
    obtain ⟨hm1, hm2, hnorm⟩ := pairToX2_memLp_and_norm_le has1 (by positivity) hG6_0 (hG6_all as has1)
      hcu_d hcv_d hpt_bd
    refine ⟨hcu_d, hcv_d, hm1, hm2, hnorm.trans ?_⟩
    have h1 : √G6 * ((2000 * K₀ + 1) * (1 + A) ^ (m₀ + 1) * Pmax ^ 3) =
        (√G6 * (2000 * K₀ + 1)) * (1 + A) ^ d_c * Pmax ^ 3 := by dsimp only [d_c]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  obtain ⟨hcSu, hcSv, hmSu, hmSv, hbdS⟩ := hcoarse_mode _ _ _ _ cMSu cMSv cDMSu cDMSv eMS eDMS
  obtain ⟨hcAu, hcAv, hmAu, hmAv, hbdA⟩ := hcoarse_mode _ _ _ _ cMAu cMAv cDMAu cDMAv eMA eDMA
  exact ⟨hcSu, hcSv, hcAu, hcAv, hmSu, hmSv, hmAu, hmAv, hbdS, hbdA, cMSu, cMAu, cDMSu, cDMSv, cDMAu, cDMAv⟩

private lemma preparedBound_scale_P {a P c0 H J Kout C : ℝ} {f g : ℝ → ℝ}
    (hP0 : 0 < P)
    (h1 : PreparedBound a P c0 H J Kout C (fun x => f x / P) (fun x => g x / P)) :
    PreparedBound a P c0 H J Kout (C * P) f g := by
  have hint : IntegrableOn (fun x => (f x ^ 2 + g x ^ 2) * gw a x) (Ioi 0) :=
    IntegrableOn.congr_fun (h1.1.const_mul (P ^ 2))
      (fun x _ => by dsimp only; field_simp [hP0.ne']) measurableSet_Ioi
  refine ⟨hint, ?_, fun x hx => ?_, fun x hx0 hxc => ?_⟩
  · have heq : ∫ x in Ioi 0, (f x ^ 2 + g x ^ 2) * gw a x =
        P ^ 2 * ∫ x in Ioi 0, ((f x / P) ^ 2 + (g x / P) ^ 2) * gw a x := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; field_simp [hP0.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP0.le]
    calc √P * (P * √_) = P * (√P * √_) := by ring
      _ ≤ P * C := mul_le_mul_of_nonneg_left h1.2.1 hP0.le
      _ = C * P := by ring
  · have h2 := h1.2.2.1 x hx
    have heq : f x ^ 2 + g x ^ 2 = P ^ 2 * ((f x / P) ^ 2 + (g x / P) ^ 2) := by field_simp [hP0.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP0.le]
    exact (mul_le_mul_of_nonneg_left h2 hP0.le).trans_eq (by ring)
  · have h2 := h1.2.2.2 x hx0 hxc
    rw [abs_div, abs_of_pos hP0] at h2
    calc P ^ H * ((1 + x) ^ (-J) * |f x|)
        = (P ^ H * ((1 + x) ^ (-J) * (|f x| / P))) * P := by field_simp [hP0.ne']
      _ ≤ C * P := mul_le_mul_of_nonneg_right h2 hP0.le

private lemma diffM_eq_decomp_of_ae {K K' : ℝ → ℝ → ℝ} {ν βs βt H J Kout : ℝ}
    (hprof_act : (prof K K' ν βs).E = profE K K' βs ν (mZero K K' βs ν))
    (mu mv dmu dmv : ℝ → ℝ)
    (hM1 : MemLp (fun x => (diffM_u K K' ν βs βt mu mv dmu x : ℂ)) 2 (ouMeasure (famA K K' ν βs)))
    (hM2 : MemLp (fun x => (diffM_v K K' ν βs βt mu mv dmv x : ℂ)) 2 (ouMeasure (famA K K' ν βs)))
    (gDM gMu0 : GSpace (famA K K' ν βs) (famP K K' ν βs) H J Kout)
    (hDM1 : ((embG K K' ν βs H J Kout gDM).1 : ℝ → ℂ) =ᵐ[ouMeasure (famA K K' ν βs)] fun x => (dmu x : ℂ))
    (hDM2 : ((embG K K' ν βs H J Kout gDM).2 : ℝ → ℂ) =ᵐ[ouMeasure (famA K K' ν βs)] fun x => (dmv x : ℂ))
    (hMu1 : ((embG K K' ν βs H J Kout gMu0).1 : ℝ → ℂ) =ᵐ[ouMeasure (famA K K' ν βs)] fun x => (mu x : ℂ))
    (hMu2 : ((embG K K' ν βs H J Kout gMu0).2 : ℝ → ℂ) =ᵐ[ouMeasure (famA K K' ν βs)] fun _ => (0 : ℂ))
    (h_src : XSpace (famA K K' ν βs))
    (hh_ae : ∀ᵐ x ∂(ouMeasure (famA K K' ν βs)), (h_src : ℝ → ℂ) x =
      (((profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) /
        √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (mu x : ℂ) +
      (((profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) -
         profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) /
        √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (mv x : ℂ)) :
    pairToX2 (famA K K' ν βs) (diffM_u K K' ν βs βt mu mv dmu) (diffM_v K K' ν βs βt mu mv dmv) =
      ((famA K K' ν βt - famA K K' ν βs : ℝ) : ℂ) • embG K K' ν βs H J Kout gDM +
      ((famMu K K' ν βt - famMu K K' ν βs : ℝ) : ℂ) • embG K K' ν βs H J Kout gMu0 +
      burnOp K K' ν βs h_src := by
  let as := famA K K' ν βs
  let at' := famA K K' ν βt
  let μs := famMu K K' ν βs
  let μt := famMu K K' ν βt
  have hburn1 : ((burnOp K K' ν βs h_src).1 : ℝ → ℂ) =ᵐ[ouMeasure as]
      fun x => -((√(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (h_src : ℝ → ℂ) x := by
    change ((-(prof K K' ν βs).SE.op h_src : XSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as] _
    filter_upwards [Lp.coeFn_neg ((prof K K' ν βs).SE.op h_src), (prof K K' ν βs).SE.op_ae h_src] with x h1 h2
    rw [h1, Pi.neg_apply, h2]; simp only [CoupledProfile.SE, hprof_act, neg_mul]
  have hburn2 : ((burnOp K K' ν βs h_src).2 : ℝ → ℂ) =ᵐ[ouMeasure as]
      fun x => ((ν⁻¹ * √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (h_src : ℝ → ℂ) x := by
    change ((((ν : ℂ)⁻¹ • (prof K K' ν βs).SE.op h_src) : XSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as] _
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((prof K K' ν βs).SE.op h_src),
      (prof K K' ν βs).SE.op_ae h_src] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]; simp only [CoupledProfile.SE, hprof_act]; push_cast; ring
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · rw [pairToX2, R10.toLpOU_eq_of_memLp hM1]
    filter_upwards [hM1.coeFn_toLp,
      Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (embG K K' ν βs H J Kout gDM).1 + ((μt - μs : ℝ) : ℂ) • (embG K K' ν βs H J Kout gMu0).1) (burnOp K K' ν βs h_src).1,
      Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (embG K K' ν βs H J Kout gDM).1) (((μt - μs : ℝ) : ℂ) • (embG K K' ν βs H J Kout gMu0).1),
      Lp.coeFn_smul ((at' - as : ℝ) : ℂ) (embG K K' ν βs H J Kout gDM).1,
      Lp.coeFn_smul ((μt - μs : ℝ) : ℂ) (embG K K' ν βs H J Kout gMu0).1,
      hDM1, hMu1, hburn1, hh_ae] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h1, h2, Pi.add_apply, h3, Pi.add_apply,
      h4, Pi.smul_apply, h5, Pi.smul_apply, h6, h7, h8, h9]
    have hEs_pos : 0 < profE K K' βs ν (mZero K K' βs ν) x := Real.exp_pos _
    have hsq : √(profE K K' βs ν (mZero K K' βs ν) x) ≠ 0 := (Real.sqrt_pos.mpr hEs_pos).ne'
    unfold diffM_u
    simp only [smul_eq_mul]; push_cast
    have hsqC : (√(profE K K' βs ν (mZero K K' βs ν) x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    field_simp [hsqC]; ring
  · rw [pairToX2, R10.toLpOU_eq_of_memLp hM2]
    filter_upwards [hM2.coeFn_toLp,
      Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (embG K K' ν βs H J Kout gDM).2 + ((μt - μs : ℝ) : ℂ) • (embG K K' ν βs H J Kout gMu0).2) (burnOp K K' ν βs h_src).2,
      Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (embG K K' ν βs H J Kout gDM).2) (((μt - μs : ℝ) : ℂ) • (embG K K' ν βs H J Kout gMu0).2),
      Lp.coeFn_smul ((at' - as : ℝ) : ℂ) (embG K K' ν βs H J Kout gDM).2,
      Lp.coeFn_smul ((μt - μs : ℝ) : ℂ) (embG K K' ν βs H J Kout gMu0).2,
      hDM2, hMu2, hburn2, hh_ae] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [Prod.snd_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h1, h2, Pi.add_apply, h3, Pi.add_apply,
      h4, Pi.smul_apply, h5, Pi.smul_apply, h6, h7, h8, h9]
    have hEs_pos : 0 < profE K K' βs ν (mZero K K' βs ν) x := Real.exp_pos _
    have hsq : √(profE K K' βs ν (mZero K K' βs ν) x) ≠ 0 := (Real.sqrt_pos.mpr hEs_pos).ne'
    unfold diffM_v
    simp only [smul_eq_mul, mul_zero, add_zero]; push_cast
    have hsqC : (√(profE K K' βs ν (mZero K K' βs ν) x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    field_simp [hsqC]; ring

set_option maxHeartbeats 2200000 in
/-- **Unified nearby operator identification + global coarse `X_s²` bound for `Actual.diffMS` and
`Actual.diffMA`**: combines `Canon6b.mixedreactv4_theorem_canon`, `mixedsourcev4_unnormalized_actual`,
and `diffM_coarse_family`. -/
lemma diffM_nearby_and_coarse_family (hF : ColdFamily K K') {ν N₀ H J : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hH : 6 ≤ H) (hJ : 3 ≤ J) :
    ∃ Kin : ℝ, 0 < Kin ∧
      ∀ {Kout : ℝ}, 16 * (Kin + |innerC0| + 1) ≤ Kout →
        ∃ (N_m d_m β_d : ℝ), 1 ≤ N_m ∧ 0 ≤ d_m ∧ 0 < β_d ∧
          ∀ βs βt : ℝ, β_d ≤ βs → β_d ≤ βt →
            let as := famA K K' ν βs
            let at' := famA K K' ν βt
            let Ps := famP K K' ν βs
            let μs := famMu K K' ν βs
            let μt := famMu K K' ν βt
            -- (1) Global coarse bound in `X_s²` (all pairs, nearby or separated!)
            ContinuousOn (diffM_u K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_u K K' ν βt)) (Ici 0) ∧
            ContinuousOn (diffM_v K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_v K K' ν βt)) (Ici 0) ∧
            ContinuousOn (diffM_u K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_u K K' ν N₀ βt)) (Ici 0) ∧
            ContinuousOn (diffM_v K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt)) (Ici 0) ∧
            MemLp (fun x => (diffM_u K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_u K K' ν βt) x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (diffM_v K K' ν βs βt (srcMS_u K K' ν βt) (srcMS_v K K' ν βt) (srcDMS_v K K' ν βt) x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (diffM_u K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_u K K' ν N₀ βt) x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (diffM_v K K' ν βs βt (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt) x : ℂ)) 2 (ouMeasure as) ∧
            ‖diffMS K K' ν βs βt‖ ≤ N_m * (1 + max as at') ^ d_m * Pstar (max as at') ^ 3 ∧
            ‖diffMA K K' ν N₀ βs βt‖ ≤ N_m * (1 + max as at') ^ d_m * Pstar (max as at') ^ 3 ∧
            -- (2) On nearby pairs `|at' - as| ≤ 1`: exact `mixedreactv4:theorem` split!
            (|at' - as| ≤ 1 →
              diffMS K K' ν βs βt =
                ((at' - as : ℝ) : ℂ) • embG K K' ν βs H J Kout
                  (gPrepOfReal as Ps H J Kout (srcDMS_u K K' ν βt) (srcDMS_v K K' ν βt)) +
                ((μt - μs : ℝ) : ℂ) • embG K K' ν βs H J Kout
                  (gPrepOfReal as Ps H J Kout (srcMS_u K K' ν βt) (fun _ => 0)) +
                burnOp K K' ν βs (hMixedS_at K K' ν βs βt) ∧
              ‖gPrepOfReal as Ps H J Kout (srcDMS_u K K' ν βt) (srcDMS_v K K' ν βt)‖ ≤ N_m * (1 + as) ^ d_m * Ps ∧
              ‖gPrepOfReal as Ps H J Kout (srcMS_u K K' ν βt) (fun _ => 0)‖ ≤ N_m * (1 + as) ^ d_m * √Ps ∧
              ‖hMixedS_at K K' ν βs βt‖ ≤ N_m * (1 + as) ^ d_m * |Real.log βt - Real.log βs| ∧
              diffMA K K' ν N₀ βs βt =
                ((at' - as : ℝ) : ℂ) • embG K K' ν βs H J Kout
                  (gPrepOfReal as Ps H J Kout (srcDMA_u K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt)) +
                ((μt - μs : ℝ) : ℂ) • embG K K' ν βs H J Kout
                  (gPrepOfReal as Ps H J Kout (srcMA_u K K' ν N₀ βt) (fun _ => 0)) +
                burnOp K K' ν βs (hMixedA_at K K' ν N₀ βs βt) ∧
              ‖gPrepOfReal as Ps H J Kout (srcDMA_u K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt)‖ ≤ N_m * (1 + as) ^ d_m * Ps ∧
              ‖gPrepOfReal as Ps H J Kout (srcMA_u K K' ν N₀ βt) (fun _ => 0)‖ ≤ N_m * (1 + as) ^ d_m * √Ps ∧
              ‖hMixedA_at K K' ν N₀ βs βt‖ ≤ N_m * (1 + as) ^ d_m * |Real.log βt - Real.log βs|) := by
  obtain ⟨Kin, N_c, d_c, β_c, hKin0, hNc1, hdc0, hβc0, hcoarse⟩ :=
    diffM_coarse_family hF hν1 hν2 hN₀ hH hJ
  obtain ⟨C_mr, C_mrn, β_mr, D_mr, hCmr0, _, hβmr0, hmr⟩ :=
    Canon.mixedreactv4_theorem_canon hF hν1 hν2 hN₀ (H₁ := 1) le_rfl
  obtain ⟨β_lg, hlg⟩ := family_a_mu_large hF 10 (μ₀ := 1) one_pos
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨ω_dum, hω_c, hω_s, hω_i⟩ := exists_bump_witness
  obtain ⟨_, _, _, _, _, _, β_pr, hpr⟩ :=
    Canon.centralenvv4_prepared_canon hF hν1 hν2 hN₀ le_rfl hH hJ hω_c hω_s hω_i
  obtain ⟨Kin_u, hKinu0, hun_all⟩ :=
    mixedsourcev4_unnormalized_actual hF (q := 0) (Ks := 1) (M := 1) hν1 hν2 hN₀ hH hJ le_rfl one_pos one_pos hω_c hω_s hω_i
  refine ⟨max Kin Kin_u, lt_of_lt_of_le hKin0 (le_max_left _ _), fun {Kout} hKout => ?_⟩
  have hKout_u : 16 * (Kin_u + |innerC0| + 1) ≤ Kout := by
    have hle := le_max_right Kin Kin_u; linarith only [hKout, hle]
  obtain ⟨C_u, m_u, β_u, hCu0, hmu0, hβu0, hun⟩ := hun_all hKout_u
  let N_m : ℝ := max (max (max N_c C_u) C_mr) 1
  let d_m : ℝ := max (max d_c m_u) (D_mr : ℝ)
  let β_d : ℝ := max (max β_c (max β_mr β_lg)) (max (max β_u β_st) (max β_pr 1))
  have hNm1 : 1 ≤ N_m := le_max_right _ _
  have hdm0 : 0 ≤ d_m := le_trans hdc0 ((le_max_left _ _).trans (le_max_left _ _))
  have hβd0 : 0 < β_d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨N_m, d_m, β_d, hNm1, hdm0, hβd0, fun βs βt hβs hβt => ?_⟩
  have hβs0 : 0 < βs := lt_of_lt_of_le hβd0 hβs
  have hβt0 : 0 < βt := lt_of_lt_of_le hβd0 hβt
  have hL_s := (le_max_left _ _).trans hβs
  have hR_s := (le_max_right _ _).trans hβs
  have hL_t := (le_max_left _ _).trans hβt
  have hR_t := (le_max_right _ _).trans hβt
  have hβs_c : β_c ≤ βs := (le_max_left _ _).trans hL_s
  have hβt_c : β_c ≤ βt := (le_max_left _ _).trans hL_t
  have hβs_lg : β_lg ≤ βs := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_s
  have hβt_lg : β_lg ≤ βt := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_t
  have hβs_mr : β_mr ≤ βs := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_s
  have hβt_mr : β_mr ≤ βt := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_t
  have hβs_u : β_u ≤ βs := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_s
  have hβt_u : β_u ≤ βt := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_t
  have hβs_st : β_st ≤ βs := ((le_max_right _ _).trans (le_max_left _ _)).trans hR_s
  have hβt_st : β_st ≤ βt := ((le_max_right _ _).trans (le_max_left _ _)).trans hR_t
  have hβt_pr : β_pr ≤ βt := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_t
  let as := famA K K' ν βs
  let at' := famA K K' ν βt
  let Ps := famP K K' ν βs
  let μs := famMu K K' ν βs
  let μt := famMu K K' ν βt
  obtain ⟨has10, _⟩ := hlg βs hβs_lg ν ⟨hν1, hν2.le⟩
  obtain ⟨hat10, _⟩ := hlg βt hβt_lg ν ⟨hν1, hν2.le⟩
  change 10 ≤ as at has10; change 10 ≤ at' at hat10
  have has1 : 1 ≤ as := by linarith only [has10]
  have hat1 : 1 ≤ at' := by linarith only [hat10]
  have has0 : 0 < as := by linarith only [has10]
  have hat0 : 0 < at' := by linarith only [hat10]
  have hPs0 : 0 < Ps := Pstar_pos has0
  obtain ⟨_, hst_s⟩ := hst βs hβs_st
  obtain ⟨_, hst_t⟩ := hst βt hβt_st
  obtain ⟨_, hprof_s, _⟩ := hst_s has0
  obtain ⟨_, hprof_t, _⟩ := hst_t hat0
  obtain ⟨hcSu, hcSv, hcAu, hcAv, hmSu, hmSv, hmAu, hmAv, hbdS0, hbdA0,
      cMSu, cMAu, cDMSu, cDMSv, cDMAu, cDMAv⟩ := hcoarse βs βt hβs_c hβt_c
  have hA_le : N_c * (1 + max as at') ^ d_c * Pstar (max as at') ^ 3 ≤
      N_m * (1 + max as at') ^ d_m * Pstar (max as at') ^ 3 := by
    have h1max : 0 ≤ 1 + max as at' := by linarith only [has1, le_max_left as at']
    have hPm0 : 0 ≤ Pstar (max as at') := (Pstar_pos (lt_of_lt_of_le has0 (le_max_left as at'))).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [has1, le_max_left as at']) ((le_max_left _ _).trans (le_max_left _ _)))
      (Real.rpow_nonneg h1max _) (by linarith only [hNm1])) (pow_nonneg hPm0 3)
  refine ⟨hcSu, hcSv, hcAu, hcAv, hmSu, hmSv, hmAu, hmAv, hbdS0.trans hA_le, hbdA0.trans hA_le, fun hnear => ?_⟩
  let s' := Real.log βs
  let t' := Real.log βt
  have hexp_s : Real.exp s' = βs := Real.exp_log hβs0
  have hexp_t : Real.exp t' = βt := Real.exp_log hβt0
  have hca_eq : ∀ β, Canon.a K K' ν β = famA K K' ν β := fun _ => rfl
  have hmr_st := hmr s' t' (by rwa [hexp_s]) (by rwa [hexp_t])
    (by rw [hca_eq, hca_eq, hexp_s, hexp_t]; exact hnear)
  obtain ⟨ha_s', ha_t', hMS_ae1, hMS_ae2, hS_ae, hS_norm, _, _, hMA_ae1, hMA_ae2, hA_ae, hA_norm, _, _, _⟩ := hmr_st
  have hun_st := hun s' t' (by rwa [hexp_s]) (by rwa [hexp_t]) (by simpa only [hexp_s, hexp_t, abs_sub_comm] using hnear)
  have hDMS_pb : PreparedBound as Ps innerC0 H J Kout (C_u * (1 + as) ^ m_u * Ps)
      (srcDMS_u K K' ν βt) (srcDMS_v K K' ν βt) := by
    have h1 := hun_st.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hexp_s, hexp_t] at h1
    exact preparedBound_scale_P hPs0 h1
  have hDMA_pb : PreparedBound as Ps innerC0 H J Kout (C_u * (1 + as) ^ m_u * Ps)
      (srcDMA_u K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt) := by
    have h1 := hun_st.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hexp_s, hexp_t] at h1
    exact preparedBound_scale_P hPs0 h1
  have hMS_pb0 : PreparedBound as Ps innerC0 H J Kout (C_u * (1 + as) ^ m_u * √Ps)
      (srcMS_u K K' ν βt) (fun _ => 0) := by
    have h1 := hun_st.2.2.2.2.2.2.2.1
    rw [hexp_s, hexp_t] at h1
    exact preparedBound_zero_v cMSu h1
  have hMA_pb0 : PreparedBound as Ps innerC0 H J Kout (C_u * (1 + as) ^ m_u * √Ps)
      (srcMA_u K K' ν N₀ βt) (fun _ => 0) := by
    have h1 := hun_st.2.2.2.2.2.2.2.2.1
    rw [hexp_s, hexp_t] at h1
    exact preparedBound_zero_v cMAu h1
  have hDMS_sp := gPrepOfReal_spec has0 hPs0 (by positivity) cDMSu cDMSv hDMS_pb
  have hDMA_sp := gPrepOfReal_spec has0 hPs0 (by positivity) cDMAu cDMAv hDMA_pb
  have hMS0_sp := gPrepOfReal_spec has0 hPs0 (by positivity) cMSu continuousOn_const hMS_pb0
  have hMA0_sp := gPrepOfReal_spec has0 hPs0 (by positivity) cMAu continuousOn_const hMA_pb0
  have hCu_le : C_u * (1 + as) ^ m_u ≤ N_m * (1 + as) ^ d_m :=
    mul_le_mul (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [has1]) ((le_max_right _ _).trans (le_max_left _ _)))
      (by positivity) (by linarith only [hNm1])
  have hCmr_le : C_mr * (as + 1) ^ D_mr ≤ N_m * (1 + as) ^ d_m := by
    rw [add_comm as 1, ← Real.rpow_natCast]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [has1]) (le_max_right _ _)) (by positivity) (by linarith only [hNm1])
  have hprof_act : (prof K K' ν βs).E = profE K K' βs ν (mZero K K' βs ν) :=
    (prof_spec ⟨Canon.prof K K' ν βs, hprof_s.1, hprof_s.2.1, fun x => congrFun hprof_s.2.2 x⟩).1
  obtain ⟨ha_pr, _, _, _, _, _, _, hMS_star_raw, _, _, _, _, _, _, _, _, _,
      _, _, hMA_star_raw, _⟩ := hpr βt hβt_pr
  have htr_norm : ∀ {a₁ a₂ : ℝ} (_ha : a₁ = a₂) (u : XSpace a₁) (g : ℝ → ℂ) {C : ℝ},
      ‖u‖ ≤ C →
      ((u : ℝ → ℂ) =ᵐ[ouMeasure a₁] g) →
      ‖R10.toLpOU a₂ g‖ ≤ C ∧
        ∀ᵐ x ∂(ouMeasure a₂), ((R10.toLpOU a₂ g : XSpace a₂) : ℝ → ℂ) x = g x := by
    rintro a₁ _ rfl u g C hu hae
    have hmem : MemLp g 2 (ouMeasure a₁) := (Lp.memLp u).ae_eq hae
    have heq : R10.toLpOU a₁ g = u := by
      rw [R10.toLpOU_eq_of_memLp hmem]
      exact Lp.ext (hmem.coeFn_toLp.trans hae.symm)
    exact ⟨heq ▸ hu, heq ▸ hae⟩
  have ha_eq_s : Canon.a K K' ν (Real.exp s') = as := by rw [hca_eq, hexp_s]
  have hMS_re : ∀ x ≥ 0,
      ouRep ha_t' (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).1 x =
        (srcMS_u K K' ν βt x : ℂ) ∧
      ouRep ha_t' (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).2 x =
        (srcMS_v K K' ν βt x : ℂ) := by
    have hstar : star (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 (Canon.a K K' ν (Real.exp t'))) =
        (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 (Canon.a K K' ν (Real.exp t'))) := by
      have hfn : ∀ {β₁ β₂ : ℝ} (hβ : β₁ = β₂) (ha1 : 0 < Canon.a K K' ν β₁) (ha2 : 0 < Canon.a K K' ν β₂),
          star (Canon.MS K K' ν β₂ hν1 hν2.le ha2 : Canon.H2 (Canon.a K K' ν β₂)) =
            (Canon.MS K K' ν β₂ hν1 hν2.le ha2 : Canon.H2 (Canon.a K K' ν β₂)) →
          star (Canon.MS K K' ν β₁ hν1 hν2.le ha1 : Canon.H2 (Canon.a K K' ν β₁)) =
            (Canon.MS K K' ν β₁ hν1 hν2.le ha1 : Canon.H2 (Canon.a K K' ν β₁)) := by
        rintro β₁ _ rfl ha1 ha2 h; exact h
      exact hfn hexp_t ha_t' ha_pr hMS_star_raw
    intro x hx
    have h1 := (ouRep_re_of_star ha_t' ⟨_, (Submodule.mem_prod.mp (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t').2).1⟩
      (congrArg Prod.fst hstar)).1 x hx |>.1
    have h2 := (ouRep_re_of_star ha_t' ⟨_, (Submodule.mem_prod.mp (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t').2).2⟩
      (congrArg Prod.snd hstar)).1 x hx |>.1
    have he1 : (ouRep ha_t' (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).1 x).re =
        srcMS_u K K' ν βt x := by
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t') := ⟨hx, hν1, hν2.le, ha_t'⟩
      rw [← hexp_t]; simp only [srcMS_u, dite_eq_left hc]
    have he2 : (ouRep ha_t' (Canon.MS K K' ν (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).2 x).re =
        srcMS_v K K' ν βt x := by
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t') := ⟨hx, hν1, hν2.le, ha_t'⟩
      rw [← hexp_t]; simp only [srcMS_v, dite_eq_left hc]
    exact ⟨h1.trans (congrArg Complex.ofReal he1), h2.trans (congrArg Complex.ofReal he2)⟩
  have hMA_re : ∀ x ≥ 0,
      ouRep ha_t' (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).1 x =
        (srcMA_u K K' ν N₀ βt x : ℂ) ∧
      ouRep ha_t' (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).2 x =
        (srcMA_v K K' ν N₀ βt x : ℂ) := by
    have hstar : star (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 (Canon.a K K' ν (Real.exp t'))) =
        (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 (Canon.a K K' ν (Real.exp t'))) := by
      have hfn : ∀ {β₁ β₂ : ℝ} (hβ : β₁ = β₂) (ha1 : 0 < Canon.a K K' ν β₁) (ha2 : 0 < Canon.a K K' ν β₂),
          star (Canon.MA K K' ν N₀ β₂ hν1 hν2.le ha2 : Canon.H2 (Canon.a K K' ν β₂)) =
            (Canon.MA K K' ν N₀ β₂ hν1 hν2.le ha2 : Canon.H2 (Canon.a K K' ν β₂)) →
          star (Canon.MA K K' ν N₀ β₁ hν1 hν2.le ha1 : Canon.H2 (Canon.a K K' ν β₁)) =
            (Canon.MA K K' ν N₀ β₁ hν1 hν2.le ha1 : Canon.H2 (Canon.a K K' ν β₁)) := by
        rintro β₁ _ rfl ha1 ha2 h; exact h
      exact hfn hexp_t ha_t' ha_pr hMA_star_raw
    intro x hx
    have h1 := (ouRep_re_of_star ha_t' ⟨_, (Submodule.mem_prod.mp (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t').2).1⟩
      (congrArg Prod.fst hstar)).1 x hx |>.1
    have h2 := (ouRep_re_of_star ha_t' ⟨_, (Submodule.mem_prod.mp (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t').2).2⟩
      (congrArg Prod.snd hstar)).1 x hx |>.1
    have he1 : (ouRep ha_t' (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).1 x).re =
        srcMA_u K K' ν N₀ βt x := by
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t') := ⟨hx, hν1, hν2.le, ha_t'⟩
      rw [← hexp_t]; simp only [srcMA_u, dite_eq_left hc]
    have he2 : (ouRep ha_t' (Canon.MA K K' ν N₀ (Real.exp t') hν1 hν2.le ha_t' : Canon.H2 _).2 x).re =
        srcMA_v K K' ν N₀ βt x := by
      have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t') := ⟨hx, hν1, hν2.le, ha_t'⟩
      rw [← hexp_t]; simp only [srcMA_v, dite_eq_left hc]
    exact ⟨h1.trans (congrArg Complex.ofReal he1), h2.trans (congrArg Complex.ofReal he2)⟩
  have hPrs_E : (Canon.prof K K' ν (Real.exp s')).E = profE K K' βs ν (mZero K K' βs ν) := by
    rw [hexp_s]; exact hprof_s.1
  have hPrt_E : (Canon.prof K K' ν (Real.exp t')).E = profE K K' βt ν (mZero K K' βt ν) := by
    rw [hexp_t]; exact hprof_t.1
  have hPrs_F : ∀ x, (Canon.prof K K' ν (Real.exp s')).F x =
      profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0) := by
    intro x; rw [hexp_s]; exact congrFun hprof_s.2.2 x
  have hPrt_F : ∀ x, (Canon.prof K K' ν (Real.exp t')).F x =
      profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) := by
    intro x; rw [hexp_t]; exact congrFun hprof_t.2.2 x
  have hS_tr := htr_norm ha_eq_s (Canon.hMixedS K K' ν s' t' hν1 hν2.le ha_s' ha_t')
    (fun x =>
      (((profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) /
        √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (srcMS_u K K' ν βt x : ℂ) +
      (((profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) -
         profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) /
        √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (srcMS_v K K' ν βt x : ℂ))
    hS_norm
    (by
      filter_upwards [hS_ae, hMS_ae1, hMS_ae2,
        ae_ouMeasure_of_pos (b := Canon.a K K' ν (Real.exp s')) fun x hx => hx] with x h1 h2 h3 hpos
      rw [h1, h2, h3, hPrs_E, hPrt_E, hPrs_F x, hPrt_F x, (hMS_re x hpos.le).1, (hMS_re x hpos.le).2])
  have hA_tr := htr_norm ha_eq_s (Canon.hMixedA K K' ν N₀ s' t' hν1 hν2.le ha_s' ha_t')
    (fun x =>
      (((profE K K' βt ν (mZero K K' βt ν) x - profE K K' βs ν (mZero K K' βs ν) x) /
        √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (srcMA_u K K' ν N₀ βt x : ℂ) +
      (((profE K K' βt ν (mZero K K' βt ν) x * asmF K K' βt ν (mZero K K' βt ν) (max x 0) -
         profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) /
        √(profE K K' βs ν (mZero K K' βs ν) x) : ℝ) : ℂ) * (srcMA_v K K' ν N₀ βt x : ℂ))
    hA_norm
    (by
      filter_upwards [hA_ae, hMA_ae1, hMA_ae2,
        ae_ouMeasure_of_pos (b := Canon.a K K' ν (Real.exp s')) fun x hx => hx] with x h1 h2 h3 hpos
      rw [h1, h2, h3, hPrs_E, hPrt_E, hPrs_F x, hPrt_F x, (hMA_re x hpos.le).1, (hMA_re x hpos.le).2])
  have hS_tr1 : ‖hMixedS_at K K' ν βs βt‖ ≤ N_m * (1 + as) ^ d_m * |t' - s'| := by
    have h1 := hS_tr.1
    rw [ha_eq_s] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCmr_le (abs_nonneg _))
  have hA_tr1 : ‖hMixedA_at K K' ν N₀ βs βt‖ ≤ N_m * (1 + as) ^ d_m * |t' - s'| := by
    have h1 := hA_tr.1
    rw [ha_eq_s] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCmr_le (abs_nonneg _))
  have hemb_ae : ∀ {u v : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hcu : ContinuousOn u (Ici 0)) (hcv : ContinuousOn v (Ici 0))
      (hpb : PreparedBound as Ps innerC0 H J Kout C u v),
      ((embG K K' ν βs H J Kout (gPrepOfReal as Ps H J Kout u v)).1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (u x : ℂ)) ∧
      ((embG K K' ν βs H J Kout (gPrepOfReal as Ps H J Kout u v)).2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (v x : ℂ)) := by
    intro u v C hC0 hcu hcv hpb
    have hsp := gPrepOfReal_spec has0 hPs0 hC0 hcu hcv hpb
    have hmem : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (v x : ℂ)) 2 (ouMeasure as) := by
      have hi := hpb.1
      have hfin : ∀ (f : ℝ → ℝ), ContinuousOn f (Ici 0) →
          (∀ x, f x ^ 2 ≤ u x ^ 2 + v x ^ 2) → MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) := fun f hcf hle => by
        have hmf_vol : AEStronglyMeasurable (fun x => (f x : ℂ)) (volume.restrict (Ioi 0)) :=
          ((Complex.continuous_ofReal.comp_continuousOn hcf).aestronglyMeasurable measurableSet_Ici).mono_measure
            (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
        have hmf : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure as) :=
          hmf_vol.mono_ac (withDensity_absolutelyContinuous _ _)
        rw [memLp_two_iff_integrable_sq_norm hmf]
        have hgi : Integrable (fun x => (u x ^ 2 + v x ^ 2) * gw as x) (volume.restrict (Ioi 0)) := hi
        unfold ouMeasure
        rw [integrable_withDensity_iff (measurable_ouDensity as) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine hgi.mono' ((hmf_vol.norm.pow 2).mul (measurable_ouDensity as).ennreal_toReal.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ENNReal.toReal_ofReal (ouW_pos as x).le, ouW_eq_gw]
        exact mul_le_mul_of_nonneg_right (hle x) (gw_pos as x).le
      exact ⟨hfin u hcu fun x => by linarith only [sq_nonneg (v x)],
        hfin v hcv fun x => by linarith only [sq_nonneg (u x)]⟩
    have h1 : (embG K K' ν βs H J Kout (gPrepOfReal as Ps H J Kout u v)).1 = (pairToX2 as u v).1 :=
      congrArg Prod.fst hsp.2.1
    have h2 : (embG K K' ν βs H J Kout (gPrepOfReal as Ps H J Kout u v)).2 = (pairToX2 as u v).2 :=
      congrArg Prod.snd hsp.2.1
    rw [h1, h2, pairToX2, R10.toLpOU_eq_of_memLp hmem.1, R10.toLpOU_eq_of_memLp hmem.2]
    exact ⟨hmem.1.coeFn_toLp, hmem.2.coeFn_toLp⟩
  have hDMS_ae := hemb_ae (by positivity) cDMSu cDMSv hDMS_pb
  have hDMA_ae := hemb_ae (by positivity) cDMAu cDMAv hDMA_pb
  have hMS0_ae := hemb_ae (by positivity) cMSu continuousOn_const hMS_pb0
  have hMA0_ae := hemb_ae (by positivity) cMAu continuousOn_const hMA_pb0
  refine ⟨?_, ?_, ?_, hS_tr1, ?_, ?_, ?_, hA_tr1⟩
  · exact diffM_eq_decomp_of_ae hprof_act (srcMS_u K K' ν βt) (srcMS_v K K' ν βt)
      (srcDMS_u K K' ν βt) (srcDMS_v K K' ν βt) hmSu hmSv
      (gPrepOfReal as Ps H J Kout (srcDMS_u K K' ν βt) (srcDMS_v K K' ν βt))
      (gPrepOfReal as Ps H J Kout (srcMS_u K K' ν βt) (fun _ => 0))
      hDMS_ae.1 hDMS_ae.2 hMS0_ae.1 hMS0_ae.2 (hMixedS_at K K' ν βs βt) hS_tr.2
  · exact hDMS_sp.1.trans (mul_le_mul_of_nonneg_right hCu_le hPs0.le)
  · exact hMS0_sp.1.trans (mul_le_mul_of_nonneg_right hCu_le (Real.sqrt_nonneg _))
  · exact diffM_eq_decomp_of_ae hprof_act (srcMA_u K K' ν N₀ βt) (srcMA_v K K' ν N₀ βt)
      (srcDMA_u K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt) hmAu hmAv
      (gPrepOfReal as Ps H J Kout (srcDMA_u K K' ν N₀ βt) (srcDMA_v K K' ν N₀ βt))
      (gPrepOfReal as Ps H J Kout (srcMA_u K K' ν N₀ βt) (fun _ => 0))
      hDMA_ae.1 hDMA_ae.2 hMA0_ae.1 hMA0_ae.2 (hMixedA_at K K' ν N₀ βs βt) hA_tr.2
  · exact hDMA_sp.1.trans (mul_le_mul_of_nonneg_right hCu_le hPs0.le)
  · exact hMA0_sp.1.trans (mul_le_mul_of_nonneg_right hCu_le (Real.sqrt_nonneg _))

set_option maxHeartbeats 1500000 in
/-- **Exact operator-difference characterization of `Actual.diffMS` and `Actual.diffMA`** on nearby
pairs (`|a_t - a_s| ≤ 1`): `diffMS K K' ν (exp s) (exp t)` and `diffMA K K' ν N₀ (exp s) (exp t)`
coincide identically in `X_s²` with the literal operator differences
`(𝓛_t - 𝓛_s) M_s(t)` and `(𝓛_t - 𝓛_s) M_amp(t)` of `Canon6b.mixedreactv4_theorem_canon`. -/
theorem diffMS_diffMA_eq_op_diff_actual (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β₁ > 0, ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
      |Canon.a K K' ν (Real.exp t) - Canon.a K K' ν (Real.exp s)| ≤ 1 →
      ∃ (ha_s : 0 < Canon.a K K' ν (Real.exp s)) (ha_t : 0 < Canon.a K K' ν (Real.exp t)),
        let βs := Real.exp s
        let βt := Real.exp t
        let Pr_s := Canon.prof K K' ν βs
        let Pr_t := Canon.prof K K' ν βt
        let MS_s := Canon.MS_in_s K K' ν s t hν1 hν2.le ha_s ha_t
        let MA_s := Canon.MA_in_s K K' ν N₀ s t hν1 hν2.le ha_s ha_t
        diffMS K K' ν βs βt =
          coupledOpFixedSpace ha_s hν1 hν2.le Pr_t (Canon.a K K' ν βt) MS_s -
            Pr_s.L ha_s hν1 hν2.le MS_s ∧
        diffMA K K' ν N₀ βs βt =
          coupledOpFixedSpace ha_s hν1 hν2.le Pr_t (Canon.a K K' ν βt) MA_s -
            Pr_s.L ha_s hν1 hν2.le MA_s := by
  obtain ⟨_, _, β_mr, _, _, _, hβmr0, hmr⟩ :=
    Canon.mixedreactv4_theorem_canon hF hν1 hν2 hN₀ (H₁ := 1) le_rfl
  obtain ⟨Kin, hKin0, hdiff_all⟩ :=
    diffM_nearby_and_coarse_family hF (H := 6) (J := 3) hν1 hν2 hN₀ le_rfl le_rfl
  let Kout : ℝ := 16 * (Kin + |innerC0| + 1)
  obtain ⟨_, _, β_d, _, _, hβd0, hdiff⟩ := hdiff_all (Kout := Kout) le_rfl
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨ω_dum, hω_c, hω_s, hω_i⟩ := exists_bump_witness
  obtain ⟨_, _, _, _, _, _, β_pr, hpr⟩ :=
    Canon.centralenvv4_prepared_canon hF hν1 hν2 hN₀ le_rfl (H := 6) (J := 3) le_rfl le_rfl hω_c hω_s hω_i
  let β₁ : ℝ := max (max β_mr β_d) (max β_st β_pr)
  refine ⟨β₁, lt_of_lt_of_le hβmr0 ((le_max_left _ _).trans (le_max_left _ _)), fun s t hs ht hnear => ?_⟩
  have hmr_st := hmr s t (((le_max_left _ _).trans (le_max_left _ _)).trans hs)
    (((le_max_left _ _).trans (le_max_left _ _)).trans ht) hnear
  obtain ⟨ha_s, ha_t, hMS_ae1, hMS_ae2, hS_ae, _, hS_op, _, hMA_ae1, hMA_ae2, hA_ae, _, hA_op, _, _⟩ := hmr_st
  obtain ⟨_, _, _, _, hmSu, hmSv, hmAu, hmAv, _, _, _⟩ :=
    hdiff (Real.exp s) (Real.exp t)
      (((le_max_right _ _).trans (le_max_left _ _)).trans hs)
      (((le_max_right _ _).trans (le_max_left _ _)).trans ht)
  obtain ⟨_, hst_s⟩ := hst (Real.exp s) (((le_max_left _ _).trans (le_max_right _ _)).trans hs)
  obtain ⟨_, hst_t⟩ := hst (Real.exp t) (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  obtain ⟨_, hprof_s, _⟩ := hst_s ha_s
  obtain ⟨_, hprof_t, _⟩ := hst_t ha_t
  obtain ⟨ha_pr, _, _, _, _, _, _, hMS_star, _, _, _, _, _, _, _, _, _, _, _, hMA_star, _⟩ :=
    hpr (Real.exp t) (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  -- Check both sides agree a.e. using `hS_op`/`hA_op` + `dilOp_ae` + `ouRep_re_of_star`
  have hcheck : ∀ (M_t : (ouDomain ha_t).prod (ouDomain ha_t))
      (M_s : (ouDomain ha_s).prod (ouDomain ha_s))
      (hM_star : star (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))) = M_t)
      (hM_ae1 : ((M_s : Canon.H2 (Canon.a K K' ν (Real.exp s))).1 : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν (Real.exp s))]
        ouRep ha_t (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))).1)
      (hM_ae2 : ((M_s : Canon.H2 (Canon.a K K' ν (Real.exp s))).2 : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν (Real.exp s))]
        ouRep ha_t (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))).2)
      (h_src : XSpace (Canon.a K K' ν (Real.exp s)))
      (hh_ae : ∀ᵐ x ∂(ouMeasure (Canon.a K K' ν (Real.exp s))), (h_src : ℝ → ℂ) x =
        (((Canon.prof K K' ν (Real.exp t)).E x - (Canon.prof K K' ν (Real.exp s)).E x) /
          √((Canon.prof K K' ν (Real.exp s)).E x) : ℝ) * (M_s : Canon.H2 (Canon.a K K' ν (Real.exp s))).1 x +
        (((Canon.prof K K' ν (Real.exp t)).F x - (Canon.prof K K' ν (Real.exp s)).F x) /
          √((Canon.prof K K' ν (Real.exp s)).E x) : ℝ) * (M_s : Canon.H2 (Canon.a K K' ν (Real.exp s))).2 x)
      (h_op : coupledOpFixedSpace ha_s hν1 hν2.le (Canon.prof K K' ν (Real.exp t)) (Canon.a K K' ν (Real.exp t)) M_s -
        (Canon.prof K K' ν (Real.exp s)).L ha_s hν1 hν2.le M_s =
          ((Canon.a K K' ν (Real.exp t) - Canon.a K K' ν (Real.exp s) : ℝ) : ℂ) • (-dilProd ha_s M_s) +
          (((Canon.prof K K' ν (Real.exp t)).μ - (Canon.prof K K' ν (Real.exp s)).μ : ℝ) : ℂ) •
            ((M_s : Canon.H2 (Canon.a K K' ν (Real.exp s))).1, (0 : Lp ℂ 2 (ouMeasure (Canon.a K K' ν (Real.exp s))))) +
          R10.burnSource (a := Canon.a K K' ν (Real.exp s)) ν (Canon.prof K K' ν (Real.exp s)) h_src)
      (mu mv dmu dmv : ℝ → ℝ)
      (hmu_eq : ∀ x ≥ 0, mu x = (ouRep ha_t (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))).1 x).re)
      (hmv_eq : ∀ x ≥ 0, mv x = (ouRep ha_t (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))).2 x).re)
      (hdmu_eq : ∀ x ≥ 0, dmu x = -(x * (ouRepD ha_t (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))).1 x).re))
      (hdmv_eq : ∀ x ≥ 0, dmv x = -(x * (ouRepD ha_t (M_t : Canon.H2 (Canon.a K K' ν (Real.exp t))).2 x).re))
      (hMlp1 : MemLp (fun x => (diffM_u K K' ν (Real.exp s) (Real.exp t) mu mv dmu x : ℂ)) 2
        (ouMeasure (Canon.a K K' ν (Real.exp s))))
      (hMlp2 : MemLp (fun x => (diffM_v K K' ν (Real.exp s) (Real.exp t) mu mv dmv x : ℂ)) 2
        (ouMeasure (Canon.a K K' ν (Real.exp s)))),
      pairToX2 (Canon.a K K' ν (Real.exp s))
        (diffM_u K K' ν (Real.exp s) (Real.exp t) mu mv dmu)
        (diffM_v K K' ν (Real.exp s) (Real.exp t) mu mv dmv) =
      coupledOpFixedSpace ha_s hν1 hν2.le (Canon.prof K K' ν (Real.exp t)) (Canon.a K K' ν (Real.exp t)) M_s -
        (Canon.prof K K' ν (Real.exp s)).L ha_s hν1 hν2.le M_s := by
    intro M_t M_s hM_star hM_ae1 hM_ae2 h_src hh_ae h_op mu mv dmu dmv hmu hmv hdmu hdmv hMlp1 hMlp2
    rw [h_op]
    let as := Canon.a K K' ν (Real.exp s)
    let at' := Canon.a K K' ν (Real.exp t)
    let Pr_s := Canon.prof K K' ν (Real.exp s)
    let Pr_t := Canon.prof K K' ν (Real.exp t)
    let hMs1 : ouDomain ha_s := ⟨(M_s : Canon.H2 as).1, (Submodule.mem_prod.mp M_s.2).1⟩
    let hMs2 : ouDomain ha_s := ⟨(M_s : Canon.H2 as).2, (Submodule.mem_prod.mp M_s.2).2⟩
    let hMt1 : ouDomain ha_t := ⟨(M_t : Canon.H2 at').1, (Submodule.mem_prod.mp M_t.2).1⟩
    let hMt2 : ouDomain ha_t := ⟨(M_t : Canon.H2 at').2, (Submodule.mem_prod.mp M_t.2).2⟩
    have hrep1 : ∀ x ≥ 0, ouRep ha_s hMs1.1 x = ouRep ha_t hMt1.1 x :=
      eqOn_Ici_of_ae_ouMeasure (ouRep_spec ha_s (mem_formDomain_of_ouDomain ha_s hMs1)).1
        (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t hMt1)).1
        ((ouRep_spec ha_s (mem_formDomain_of_ouDomain ha_s hMs1)).2.1.symm.trans hM_ae1)
    have hrep2 : ∀ x ≥ 0, ouRep ha_s hMs2.1 x = ouRep ha_t hMt2.1 x :=
      eqOn_Ici_of_ae_ouMeasure (ouRep_spec ha_s (mem_formDomain_of_ouDomain ha_s hMs2)).1
        (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t hMt2)).1
        ((ouRep_spec ha_s (mem_formDomain_of_ouDomain ha_s hMs2)).2.1.symm.trans hM_ae2)
    have hrepD1 : ∀ x > 0, ouRepD ha_s hMs1.1 x = ouRepD ha_t hMt1.1 x := fun x hx =>
      ((ouRep_domain ha_s hMs1).2.2.1 x hx).unique
        (((ouRep_domain ha_t hMt1).2.2.1 x hx).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact hrep1 y hy.le))
    have hrepD2 : ∀ x > 0, ouRepD ha_s hMs2.1 x = ouRepD ha_t hMt2.1 x := fun x hx =>
      ((ouRep_domain ha_s hMs2).2.2.1 x hx).unique
        (((ouRep_domain ha_t hMt2).2.2.1 x hx).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact hrep2 y hy.le))
    have hre1 := ouRep_re_of_star ha_t hMt1 (congrArg Prod.fst hM_star)
    have hre2 := ouRep_re_of_star ha_t hMt2 (congrArg Prod.snd hM_star)
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · rw [pairToX2, R10.toLpOU_eq_of_memLp hMlp1]
      have hdil1 : ((dilProd ha_s M_s).1 : Lp ℂ 2 (ouMeasure as)) = dilOp ha_s hMs1 := rfl
      have hburn1 : (R10.burnSource (a := as) ν Pr_s h_src).1 = -Pr_s.SE.op h_src := rfl
      filter_upwards [hMlp1.coeFn_toLp,
        Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_s).1 + ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (M_s : Canon.H2 as).1)
          (R10.burnSource (a := as) ν Pr_s h_src).1,
        Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_s).1) (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (M_s : Canon.H2 as).1),
        Lp.coeFn_smul ((at' - as : ℝ) : ℂ) (-dilProd ha_s M_s).1,
        Lp.coeFn_neg ((dilProd ha_s M_s).1), dilOp_ae ha_s hMs1,
        Lp.coeFn_smul ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) (M_s : Canon.H2 as).1,
        Lp.coeFn_neg (Pr_s.SE.op h_src), Pr_s.SE.op_ae h_src, hM_ae1, hM_ae2, hh_ae,
        ae_ouMeasure_of_pos (b := as) fun x hx => hx] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 hm1 hm2 hhs hpos
      rw [Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h1, h2, Pi.add_apply, h3, Pi.add_apply,
        h4, Pi.smul_apply, Prod.fst_neg, h5, Pi.neg_apply, hdil1,
        h6, h7, Pi.smul_apply, hburn1, h8, Pi.neg_apply, h9, hhs, hm1, hm2,
        hrepD1 x hpos, (hre1.1 x hpos.le).1, (hre2.1 x hpos.le).1, (hre1.2 x hpos).2.1,
        ← hmu x hpos.le, ← hmv x hpos.le]
      have hd1 : -((x : ℂ) * ((ouRepD ha_t hMt1.1 x).re : ℂ)) = (dmu x : ℂ) := by
        rw [hdmu x hpos.le]; push_cast; ring
      rw [smul_eq_mul, smul_eq_mul, hd1]
      have hEs_pos : 0 < Pr_s.E x := by rw [hprof_s.1]; exact Real.exp_pos _
      have hsqC : (√(Pr_s.E x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEs_pos).ne'
      unfold diffM_u
      change (((at' - as) * dmu x + (Canon.mu K K' ν (Real.exp t) - Canon.mu K K' ν (Real.exp s)) * mu x -
          (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x - profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) * mu x -
          (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x * asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
           profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x * asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) * mv x : ℝ) : ℂ) = _
      rw [← congrFun hprof_s.2.2 x, ← congrFun hprof_t.2.2 x, ← hprof_s.1, ← hprof_t.1, ← hprof_s.2.1, ← hprof_t.2.1]
      dsimp only [Pr_s, Pr_t] at hsqC ⊢
      simp only [CoupledProfile.SE]; push_cast; field_simp [hsqC]; ring
    · rw [pairToX2, R10.toLpOU_eq_of_memLp hMlp2]
      have hdil2 : ((dilProd ha_s M_s).2 : Lp ℂ 2 (ouMeasure as)) = dilOp ha_s hMs2 := rfl
      have hburn2 : (R10.burnSource (a := as) ν Pr_s h_src).2 = ((ν : ℂ)⁻¹) • Pr_s.SE.op h_src := rfl
      filter_upwards [hMlp2.coeFn_toLp,
        Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_s).2 + ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (0 : Lp ℂ 2 (ouMeasure as)))
          (R10.burnSource (a := as) ν Pr_s h_src).2,
        Lp.coeFn_add (((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_s).2) (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (0 : Lp ℂ 2 (ouMeasure as))),
        Lp.coeFn_smul ((at' - as : ℝ) : ℂ) (-dilProd ha_s M_s).2,
        Lp.coeFn_neg ((dilProd ha_s M_s).2), dilOp_ae ha_s hMs2,
        Lp.coeFn_smul ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) (0 : Lp ℂ 2 (ouMeasure as)),
        Lp.coeFn_zero ℂ 2 (ouMeasure as),
        Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr_s.SE.op h_src), Pr_s.SE.op_ae h_src, hM_ae1, hM_ae2, hh_ae,
        ae_ouMeasure_of_pos (b := as) fun x hx => hx] with x h1 h2 h3 h4 h5 h6 h7 h0 h8 h9 hm1 hm2 hhs hpos
      rw [Prod.snd_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h1, h2, Pi.add_apply, h3, Pi.add_apply,
        h4, Pi.smul_apply, Prod.snd_neg, h5, Pi.neg_apply, hdil2,
        h6, h7, Pi.smul_apply, h0, Pi.zero_apply, smul_zero, add_zero, hburn2, h8, Pi.smul_apply,
        h9, hhs, hm1, hm2, hrepD2 x hpos, (hre1.1 x hpos.le).1, (hre2.1 x hpos.le).1, (hre2.2 x hpos).2.1,
        ← hmu x hpos.le, ← hmv x hpos.le]
      have hd2 : -((x : ℂ) * ((ouRepD ha_t hMt2.1 x).re : ℂ)) = (dmv x : ℂ) := by
        rw [hdmv x hpos.le]; push_cast; ring
      rw [smul_eq_mul, smul_eq_mul, hd2]
      have hEs_pos : 0 < Pr_s.E x := by rw [hprof_s.1]; exact Real.exp_pos _
      have hsqC : (√(Pr_s.E x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEs_pos).ne'
      unfold diffM_v
      change (((at' - as) * dmv x + ν⁻¹ * ((profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x -
          profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) * mu x +
          (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x * asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
           profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x * asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) * mv x) : ℝ) : ℂ) = _
      rw [← congrFun hprof_s.2.2 x, ← congrFun hprof_t.2.2 x, ← hprof_s.1, ← hprof_t.1]
      dsimp only [Pr_s, Pr_t] at hsqC ⊢
      simp only [CoupledProfile.SE]; push_cast; field_simp [hsqC]
  refine ⟨ha_s, ha_t, ?_, ?_⟩
  · exact hcheck (Canon.MS K K' ν (Real.exp t) hν1 hν2.le ha_t)
      (Canon.MS_in_s K K' ν s t hν1 hν2.le ha_s ha_t) hMS_star hMS_ae1 hMS_ae2
      (Canon.hMixedS K K' ν s t hν1 hν2.le ha_s ha_t) hS_ae hS_op
      (srcMS_u K K' ν (Real.exp t)) (srcMS_v K K' ν (Real.exp t))
      (srcDMS_u K K' ν (Real.exp t)) (srcDMS_v K K' ν (Real.exp t))
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcMS_u, dite_eq_left hc])
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcMS_v, dite_eq_left hc])
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcDMS_u, dite_eq_left hc])
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcDMS_v, dite_eq_left hc]) hmSu hmSv
  · exact hcheck (Canon.MA K K' ν N₀ (Real.exp t) hν1 hν2.le ha_t)
      (Canon.MA_in_s K K' ν N₀ s t hν1 hν2.le ha_s ha_t) hMA_star hMA_ae1 hMA_ae2
      (Canon.hMixedA K K' ν N₀ s t hν1 hν2.le ha_s ha_t) hA_ae hA_op
      (srcMA_u K K' ν N₀ (Real.exp t)) (srcMA_v K K' ν N₀ (Real.exp t))
      (srcDMA_u K K' ν N₀ (Real.exp t)) (srcDMA_v K K' ν N₀ (Real.exp t))
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcMA_u, dite_eq_left hc])
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcMA_v, dite_eq_left hc])
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcDMA_u, dite_eq_left hc])
      (fun x hx => by have hc : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν (Real.exp t) := ⟨hx, hν1, hν2.le, ha_t⟩; simp only [srcDMA_v, dite_eq_left hc]) hmAu hmAv

end CoarseAndNearby


/-! ### Section 7: Unified Kernel & Source Packages and Headline Theorems (Item 9) -/

section AllPairHeadlines

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2500000 in
/-- Unified frozen kernel package at fixed `(H, J_g, Kg)`: combines prepared (`Kprep`/`KprepFull`),
burning (`Kburn`/`KburnFull`), and ordinary (`Kord`/`KordFull`) moments at a single exponential rate
`c_f > 0` and single diffusivity threshold `ε₀ > 0`, together with the exact restriction identities
`Kord ∘ embG = Kprep`, `Kord ∘ burnOp = Kburn`, `KordFull ∘ embG = KprepFull`,
`KordFull ∘ burnOp = KburnFull`. -/
private lemma allpair_kernels_bundle (hF : ColdFamily K K')
    {M H J_g c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJg0 : 0 ≤ J_g) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∀ {Kg : ℝ}, 0 ≤ Kg →
          ∃ c_f : ℝ, ∃ C_k : ℕ → ℝ, ∃ D_k : ℕ, ∃ β_k : ℝ,
            0 < c_f ∧ c_f < 1 / 1024 ∧ (∀ q, 0 < C_k q) ∧ 0 < β_k ∧
            ∀ β ≥ β_k,
              let a := famA K K' ν β
              let P := famP K K' ν β
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              -- (1) Reduced frozen kernel `Kord` at rate `P`
              AEStronglyMeasurable (Kord K K' ν β M ω P) volume ∧
              (∀ q : ℕ,
                Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) *
                  ‖(Kord K K' ν β M ω P τ).comp (embG K K' ν β H J_g Kg)‖) volume ∧
                (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) *
                  ‖(Kord K K' ν β M ω P τ).comp (embG K K' ν β H J_g Kg)‖) ≤
                    C_k q * (1 + a) ^ D_k / (P * a ^ q) ∧
                Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) *
                  ‖(Kord K K' ν β M ω P τ).comp (burnOp K K' ν β)‖) volume ∧
                (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) *
                  ‖(Kord K K' ν β M ω P τ).comp (burnOp K K' ν β)‖) ≤
                    C_k q * (1 + a) ^ D_k / a ^ q ∧
                Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) *
                  ‖Kord K K' ν β M ω P τ‖) volume ∧
                (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) *
                  ‖Kord K K' ν β M ω P τ‖) ≤
                    C_k q * (1 + a) ^ D_k * P / a ^ q) ∧
              -- (2) Full artificial frozen kernel `KordFull` at every admissible rate `ϖ`
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                AEStronglyMeasurable (KordFull K K' ν β M ω ϖ) volume ∧
                (∀ q : ℕ,
                  Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) *
                    ‖(KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J_g Kg)‖) volume ∧
                  (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) *
                    ‖(KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J_g Kg)‖) ≤
                      C_k q * (1 + a) ^ D_k / (P * a ^ q) ∧
                  Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) *
                    ‖(KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β)‖) volume ∧
                  (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) *
                    ‖(KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β)‖) ≤
                      C_k q * (1 + a) ^ D_k / a ^ q ∧
                  Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) *
                    ‖KordFull K K' ν β M ω ϖ τ‖) volume ∧
                  (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) *
                    ‖KordFull K K' ν β M ω ϖ τ‖) ≤
                      C_k q * (1 + a) ^ D_k * P / a ^ q) := by
  have hc₁' : 0 < min c₁ 1 := lt_min hc₁ one_pos
  have hc₁₂' : min c₁ 1 ≤ max c₂ 1 := (min_le_left _ _).trans (hc₁₂.trans (le_max_left _ _))
  obtain ⟨ε_p, hε_p, hprep_all⟩ :=
    family_prepared_and_full_uniform_Kg hF hM0 hH6 hJg0 hc₁' hc₁₂' hω hωs hd₀
  obtain ⟨ε_b, hε_b, hburn_all⟩ :=
    family_filtered_and_central_bounds hF (Kg := 100) hM0 hH6 hJg0 (by norm_num) hω hωs hd₀
  obtain ⟨ε_bf, hε_bf, hbfull_all⟩ :=
    artificialv4_fullkernel_actual hF (Kg := 100) hM0 hH6 hJg0 (by norm_num) hc₁' hc₁₂' hω hωs hd₀
  obtain ⟨ε_o, hε_o, hord_all⟩ :=
    ordinarykernelv4_theorem_actual hF hM0 hc₁' hc₁₂' hω hωs hd₀
  refine ⟨min (min ε_p ε_b) (min ε_bf ε_o), lt_min (lt_min hε_p hε_b) (lt_min hε_bf hε_o),
    fun {ν} hL1 hL2 => ?_⟩
  have hL2_p : ν⁻¹ < 1 + ε_p := hL2.trans_le (by linarith [min_le_left (min ε_p ε_b) (min ε_bf ε_o), min_le_left ε_p ε_b])
  have hL2_b : ν⁻¹ < 1 + ε_b := hL2.trans_le (by linarith [min_le_left (min ε_p ε_b) (min ε_bf ε_o), min_le_right ε_p ε_b])
  have hL2_bf : ν⁻¹ < 1 + ε_bf := hL2.trans_le (by linarith [min_le_right (min ε_p ε_b) (min ε_bf ε_o), min_le_left ε_bf ε_o])
  have hL2_o : ν⁻¹ < 1 + ε_o := hL2.trans_le (by linarith [min_le_right (min ε_p ε_b) (min ε_bf ε_o), min_le_right ε_bf ε_o])
  obtain ⟨hν1, hν2, hprep_Kg⟩ := hprep_all hL1 hL2_p
  obtain ⟨_, _, b_b, c_b, KN_b, DN_b, β_b, hcb0, hcbb, hbb_1024, hKNb1, hburn_fam⟩ := hburn_all hL1 hL2_b
  obtain ⟨_, _, b_bf, c_bf, _, Cmom_bf, DN_bf, β_bf, hcbf0, hcbfb, hbbf_1024, _, hCmom_bf0, hbfull_fam⟩ :=
    hbfull_all hL1 hL2_bf
  obtain ⟨b_o, hbo0, _, hord_c⟩ := hord_all hL1 hL2_o
  refine ⟨hν1, hν2, fun {Kg} hKg0 => ?_⟩
  obtain ⟨b_p, c_p, _, Cmom_p, D_p, β_p, hcp0, hcpb, hbp_1024, _, hCmom_p0, hβp0, hprep_fam⟩ := hprep_Kg hKg0
  let c_f : ℝ := min (min c_p c_b) (min c_bf (min (b_o / 2) (1 / 2048)))
  have hcf0 : 0 < c_f := lt_min (lt_min hcp0 hcb0) (lt_min hcbf0 (lt_min (by positivity) (by norm_num)))
  have hcf_lt_bo : c_f < b_o := by
    have h1 : c_f ≤ b_o / 2 :=
      (min_le_right (min c_p c_b) (min c_bf (min (b_o / 2) (1 / 2048)))).trans
        ((min_le_right c_bf (min (b_o / 2) (1 / 2048))).trans (min_le_left (b_o / 2) (1 / 2048)))
    linarith
  have hcf_lt_1024 : c_f < 1 / 1024 := by
    have h1 : c_f ≤ 1 / 2048 :=
      (min_le_right (min c_p c_b) (min c_bf (min (b_o / 2) (1 / 2048)))).trans
        ((min_le_right c_bf (min (b_o / 2) (1 / 2048))).trans (min_le_right (b_o / 2) (1 / 2048)))
    linarith
  obtain ⟨KN_o, DN_o, _, Cmom_o, β_o, hKNo1, _, hCmom_o0, hord_fam⟩ := hord_c hcf0 hcf_lt_bo
  let B_b : ℕ → ℝ := fun q => KN_b * (q.factorial : ℝ) / (b_b - c_b) ^ q
  have hBb0 : ∀ q, 0 < B_b q := fun q => by
    have : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    have : 0 < b_b - c_b := by linarith
    have : 0 < KN_b := by linarith
    positivity
  let C_k : ℕ → ℝ := fun q => max (max (Cmom_p q) (B_b q)) (max (Cmom_bf q) (Cmom_o q * KN_o))
  have hCk0 : ∀ q, 0 < C_k q := fun q => lt_of_lt_of_le (hCmom_p0 q) ((le_max_left _ _).trans (le_max_left _ _))
  let D_k : ℕ := max (max D_p DN_b) (max DN_bf DN_o)
  let β_k : ℝ := max (max β_p β_b) (max β_bf (max β_o 1))
  have hβk0 : 0 < β_k := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨c_f, C_k, D_k, β_k, hcf0, hcf_lt_1024, hCk0, hβk0, fun β hβ => ?_⟩
  obtain ⟨ha0, hP0, h2aP, hKp_ifc, _, hKp_mom, hKpFull_rates⟩ :=
    hprep_fam β (((le_max_left _ _).trans (le_max_left _ _)).trans hβ)
  obtain ⟨_, _, ha1, hP1, _, _, _, _, _, _, _, _, hKb_ifc, _, _, hKb_mom⟩ :=
    hburn_fam β (((le_max_right _ _).trans (le_max_left _ _)).trans hβ)
  obtain ⟨_, _, _, _, _, _, hbf_rates⟩ :=
    hbfull_fam β (((le_max_left _ _).trans (le_max_right _ _)).trans hβ)
  obtain ⟨_, _, _, _, _, hord_rates⟩ :=
    hord_fam β (((le_max_right _ _).trans (le_max_right _ _)).trans hβ |> fun h => (le_max_left _ _).trans h)
  let a := famA K K' ν β
  let P := famP K K' ν β
  change 0 < a at ha0; change 0 < P at hP0; change 2 * a ≤ P at h2aP
  change 1 ≤ a at ha1; change 1 ≤ P at hP1
  have h1a : 1 ≤ 1 + a := by linarith
  have hP_c1 : min c₁ 1 * P ≤ P := mul_le_of_le_one_left hP0.le (min_le_right _ _)
  have hP_c2 : P ≤ max c₂ 1 * P := le_mul_of_one_le_left hP0.le (le_max_right _ _)
  obtain ⟨hKordP_ifc, _, _, _, _, hKordP_mom⟩ := hord_rates P h2aP hP_c1 hP_c2
  -- Helper: mono in exponential rate `c_f ≤ c'` and polynomial constant
  have hmono_exp : ∀ {E : Type} [NormedAddCommGroup E] {Kfn : ℝ → E} {c' B1 B2 : ℝ} {q : ℕ},
      c_f ≤ c' → B1 ≤ B2 →
      Integrable (fun τ => |τ| ^ q * Real.exp (c' * a * |τ|) * ‖Kfn τ‖) volume →
      (∫ τ, |τ| ^ q * Real.exp (c' * a * |τ|) * ‖Kfn τ‖) ≤ B1 →
      Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kfn τ‖) volume ∧
      (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kfn τ‖) ≤ B2 := by
    intro E _ Kfn c' B1 B2 q hcc' hB12 hi hbd
    have hle : ∀ τ : ℝ, |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kfn τ‖ ≤
        |τ| ^ q * Real.exp (c' * a * |τ|) * ‖Kfn τ‖ := fun τ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcc' ha0.le) (abs_nonneg τ))) (by positivity)) (norm_nonneg _)
    have hm : AEStronglyMeasurable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kfn τ‖) volume := by
      have h1 : AEStronglyMeasurable (fun τ => (|τ| ^ q * Real.exp (c' * a * |τ|) * ‖Kfn τ‖) *
          Real.exp ((c_f - c') * a * |τ|)) volume :=
        hi.aestronglyMeasurable.mul (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      refine h1.congr (Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [mul_right_comm, mul_assoc (|τ| ^ q), ← Real.exp_add]; congr 3; ring
    have hi' : Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kfn τ‖) volume :=
      hi.mono' hm (Eventually.of_forall fun τ => by rw [Real.norm_of_nonneg (by positivity)]; exact hle τ)
    exact ⟨hi', (integral_mono hi' hi hle).trans (hbd.trans hB12)⟩
  have hcf_cp : c_f ≤ c_p := (min_le_left _ _).trans (min_le_left _ _)
  have hcf_cb : c_f ≤ c_b := (min_le_left _ _).trans (min_le_right _ _)
  have hcf_cbf : c_f ≤ c_bf := (min_le_right _ _).trans (min_le_left _ _)
  have hpow_p : (a + 1) ^ D_p ≤ (1 + a) ^ D_k := by
    rw [add_comm a 1]; exact pow_le_pow_right₀ h1a ((le_max_left _ _).trans (le_max_left _ _))
  have hpow_b : (a + 1) ^ DN_b ≤ (1 + a) ^ D_k := by
    rw [add_comm a 1]; exact pow_le_pow_right₀ h1a ((le_max_right _ _).trans (le_max_left _ _))
  have hpow_bf : (a + 1) ^ DN_bf ≤ (1 + a) ^ D_k := by
    rw [add_comm a 1]; exact pow_le_pow_right₀ h1a ((le_max_left _ _).trans (le_max_right _ _))
  have hpow_o : (a + 1) ^ DN_o ≤ (1 + a) ^ D_k := by
    rw [add_comm a 1]; exact pow_le_pow_right₀ h1a ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ha1, hP1, h2aP, hKordP_ifc.1.aestronglyMeasurable, fun q => ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  · -- Reduced `Kord(P)` moments (prepared, burning, ordinary)
    have hKord_emb : ∀ τ, (Kord K K' ν β M ω P τ).comp (embG K K' ν β H J_g Kg) =
        Kprep K K' ν β M H J_g Kg ω τ := Kord_comp_embG hKordP_ifc
    have hKord_burn : ∀ τ, (Kord K K' ν β M ω P τ).comp (burnOp K K' ν β) =
        Kburn K K' ν β M ω τ := Kord_comp_burnOp hKordP_ifc
    have hB1p : Cmom_p q * (a + 1) ^ D_p / (P * a ^ q) ≤ C_k q * (1 + a) ^ D_k / (P * a ^ q) :=
      div_le_div_of_nonneg_right
        (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hpow_p (by positivity) (hCk0 q).le) (by positivity)
    have h1 := hmono_exp hcf_cp hB1p (hKp_mom q).1 (hKp_mom q).2
    have hB2b : KN_b * (a + 1) ^ DN_b * (q.factorial : ℝ) / (b_b - c_b) ^ q / a ^ q ≤
        C_k q * (1 + a) ^ D_k / a ^ q := by
      rw [show KN_b * (a + 1) ^ DN_b * (q.factorial : ℝ) / (b_b - c_b) ^ q = B_b q * (a + 1) ^ DN_b by dsimp only [B_b]; ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hpow_b (by positivity) (hCk0 q).le) (by positivity)
    have h2 := hmono_exp hcf_cb hB2b (hKb_mom q).2.2.1 (hKb_mom q).2.2.2.1
    have h3 : Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kord K K' ν β M ω P τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kord K K' ν β M ω P τ‖) ≤ C_k q * (1 + a) ^ D_k * P / a ^ q :=
      ⟨(hKordP_mom q).1, (hKordP_mom q).2.2.2.2.1.trans (by
        rw [show Cmom_o q * (KN_o * (a + 1) ^ DN_o) * P = (Cmom_o q * KN_o) * (a + 1) ^ DN_o * P by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hpow_o (by positivity) (hCk0 q).le) hP0.le) (by positivity))⟩
    refine ⟨?_, ?_, ?_, ?_, h3.1, h3.2⟩
    · exact h1.1.congr (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kprep K K' ν β M H J_g Kg ω τ‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(Kord K K' ν β M ω P τ).comp (embG K K' ν β H J_g Kg)‖
        rw [hKord_emb τ])
    · exact (integral_congr_ae (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(Kord K K' ν β M ω P τ).comp (embG K K' ν β H J_g Kg)‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kprep K K' ν β M H J_g Kg ω τ‖
        rw [hKord_emb τ])).trans_le h1.2
    · exact h2.1.congr (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kburn K K' ν β M ω τ‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(Kord K K' ν β M ω P τ).comp (burnOp K K' ν β)‖
        rw [hKord_burn τ])
    · exact (integral_congr_ae (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(Kord K K' ν β M ω P τ).comp (burnOp K K' ν β)‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖Kburn K K' ν β M ω τ‖
        rw [hKord_burn τ])).trans_le h2.2
  · -- Full artificial `KordFull(ϖ)` moments (prepared, burning, ordinary)
    have hϖ1' : min c₁ 1 * P ≤ ϖ := (mul_le_mul_of_nonneg_right (min_le_left _ _) hP0.le).trans hϖ1
    have hϖ2' : ϖ ≤ max c₂ 1 * P := hϖ2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le)
    obtain ⟨_, _, hKpf_mom⟩ := hKpFull_rates ϖ hϖa hϖ1' hϖ2'
    obtain ⟨_, _, _, hbf_mom⟩ := hbf_rates ϖ hϖa hϖ1' hϖ2'
    obtain ⟨_, _, hKordF_ifc, _, _, hKordF_mom⟩ := hord_rates ϖ hϖa hϖ1' hϖ2'
    refine ⟨hKordF_ifc.1.aestronglyMeasurable, fun q => ?_⟩
    have hKordF_emb : ∀ τ, (KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J_g Kg) =
        KprepFull K K' ν β M H J_g Kg ω ϖ τ := KordFull_comp_embG hKordF_ifc
    have hKordF_burn : ∀ τ, (KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β) =
        KburnFull K K' ν β M ω ϖ τ := KordFull_comp_burnOp hKordF_ifc
    have hB1p : Cmom_p q * (a + 1) ^ D_p / (P * a ^ q) ≤ C_k q * (1 + a) ^ D_k / (P * a ^ q) :=
      div_le_div_of_nonneg_right
        (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hpow_p (by positivity) (hCk0 q).le) (by positivity)
    have h1 := hmono_exp hcf_cp hB1p (hKpf_mom q).1 (hKpf_mom q).2
    have hB2bf : Cmom_bf q * (a + 1) ^ DN_bf / a ^ q ≤ C_k q * (1 + a) ^ D_k / a ^ q :=
      div_le_div_of_nonneg_right
        (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpow_bf (by positivity) (hCk0 q).le) (by positivity)
    have h2 := hmono_exp hcf_cbf hB2bf (hbf_mom q).2.2.1 (hbf_mom q).2.2.2
    have h3 : Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖KordFull K K' ν β M ω ϖ τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖KordFull K K' ν β M ω ϖ τ‖) ≤ C_k q * (1 + a) ^ D_k * P / a ^ q :=
      ⟨(hKordF_mom q).2.2.1, (hKordF_mom q).2.2.2.2.2.2.1.trans (by
        rw [show Cmom_o q * (KN_o * (a + 1) ^ DN_o) * P = (Cmom_o q * KN_o) * (a + 1) ^ DN_o * P by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hpow_o (by positivity) (hCk0 q).le) hP0.le) (by positivity))⟩
    refine ⟨?_, ?_, ?_, ?_, h3.1, h3.2⟩
    · exact h1.1.congr (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖KprepFull K K' ν β M H J_g Kg ω ϖ τ‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J_g Kg)‖
        rw [hKordF_emb τ])
    · exact (integral_congr_ae (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J_g Kg)‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖KprepFull K K' ν β M H J_g Kg ω ϖ τ‖
        rw [hKordF_emb τ])).trans_le h1.2
    · exact h2.1.congr (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖KburnFull K K' ν β M ω ϖ τ‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β)‖
        rw [hKordF_burn τ])
    · exact (integral_congr_ae (Eventually.of_forall fun τ => by
        show |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖(KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β)‖ =
          |τ| ^ q * Real.exp (c_f * a * |τ|) * ‖KburnFull K K' ν β M ω ϖ τ‖
        rw [hKordF_burn τ])).trans_le h2.2

set_option maxHeartbeats 1200000 in
/-- Standalone path-source builder extracted from `actual_sources_path_bundle` (keeps kernel
checking fast by taking a concrete scaling function `divFn : ℝ → ℝ`, avoiding `rpow` rewrites). -/
private lemma build_norm_src_path
    {ν Kout Kin1 K₀ m₀ C_ms m_ms N_g d_g G6 a_src : ℝ}
    {I E : Set ℝ} {a βt : ℝ → ℝ} {s βs : ℝ}
    (hE : MeasurableSet E) (hEI : E ⊆ I) (hlow : ∀ t ∈ I, a_src ≤ a t)
    (hs : s ∈ I) (ha_src10 : 10 ≤ a_src)
    (hK₀0 : 0 ≤ K₀) (hCms0 : 0 ≤ C_ms) (hNg1 : 1 ≤ N_g)
    (hG6_0 : 0 < G6)
    (hG6_bd : IntegrableOn (fun x => (1 + x) ^ 6 * Real.exp (-(famA K K' ν βs * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * Real.exp (-(famA K K' ν βs * x ^ 2) / 2) ≤ G6)
    (hfas_eq : famA K K' ν βs = a s)
    (hP_eq_all : ∀ t ∈ E, famP K K' ν (βt t) = Pstar (a t))
    (hK0_le : 2 * √G6 * K₀ ≤ N_g) (hm0_le : m₀ ≤ d_g)
    (hCms_le : C_ms ≤ N_g) (hmms_le : m_ms ≤ d_g)
    (fu fv : ℝ → ℝ → ℝ) (divFn : ℝ → ℝ) (α q0 : ℝ) (hq0 : q0 ≤ 3)
    (hdiv_pos : ∀ P > 0, 0 < divFn P)
    (hdiv_m : Measurable (fun t => if t ∈ E then divFn (famP K K' ν (βt t)) else 0))
    (hfum : ∀ x ≥ 0, Measurable (fun t => if t ∈ E then fu (βt t) x else 0))
    (hfvm : ∀ x ≥ 0, Measurable (fun t => if t ∈ E then fv (βt t) x else 0))
    (hce : ∀ t ∈ E,
      ContinuousOn (fu (βt t)) (Ici 0) ∧ ContinuousOn (fv (βt t)) (Ici 0) ∧
      OwnSourceEnvelope (a t) (Pstar (a t)) innerC0 6 3 Kin1 α q0 K₀ m₀
        (fun x => fu (βt t) x / divFn (Pstar (a t))) (fun x => fv (βt t) x / divFn (Pstar (a t))))
    (hnpb : ∀ t ∈ E, |a t - a s| ≤ 1 →
      PreparedBound (famA K K' ν βs) (famP K K' ν βs) innerC0 6 3 Kout
        (C_ms * (1 + famA K K' ν βs) ^ m_ms)
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t))) ∧
      ‖gPrepOfReal (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))‖ ≤
          C_ms * (1 + famA K K' ν βs) ^ m_ms) :
    let as := famA K K' ν βs
    let Ps := famP K K' ν βs
    AEStronglyMeasurable (fun t => pairToX2 as
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))) (volume.restrict E) ∧
    (∀ t ∈ E, |a t - a s| ≤ 1 →
      pairToX2 as (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t))) =
      embG K K' ν βs 6 3 Kout (gPrepOfReal as Ps 6 3 Kout
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))) ∧
      ‖gPrepOfReal as Ps 6 3 Kout
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))‖ ≤ N_g * (1 + a s) ^ d_g) ∧
    (∀ t ∈ E, ‖pairToX2 as
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))‖ ≤ N_g * (1 + a t) ^ d_g) ∧
    (∀ t ∈ E, pairToX2 as (fu (βt t)) (fv (βt t)) =
      ((divFn (Pstar (a t)) : ℝ) : ℂ) • pairToX2 as
        (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))) := by
  let as := famA K K' ν βs
  let Ps := famP K K' ν βs
  have has10 : 10 ≤ as := by change 10 ≤ famA K K' ν βs; rw [hfas_eq]; exact ha_src10.trans (hlow s hs)
  have has1 : 1 ≤ as := by linarith only [has10]
  have has0 : 0 < as := by linarith only [has10]
  have hPs0 : 0 < Ps := Pstar_pos has0
  have hmem_norm : ∀ t ∈ E,
      MemLp (fun x => ((fu (βt t) x / divFn (famP K K' ν (βt t)) : ℝ) : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => ((fv (βt t) x / divFn (famP K K' ν (βt t)) : ℝ) : ℂ)) 2 (ouMeasure as) ∧
      ‖pairToX2 as (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
        (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))‖ ≤ N_g * (1 + a t) ^ d_g := by
    intro t ht
    obtain ⟨hcu, hcv, he⟩ := hce t ht
    have hP_eq := hP_eq_all t ht
    have h1at : 0 < 1 + a t := by linarith only [ha_src10, hlow t (hEI ht)]
    have henv3 : ∀ x ≥ 0, |fu (βt t) x / divFn (famP K K' ν (βt t))| +
        |fv (βt t) x / divFn (famP K K' ν (βt t))| ≤ (2 * K₀ * (1 + a t) ^ m₀) * (1 + x) ^ 3 := fun x hx => by
      rw [hP_eq]
      have habs : |fu (βt t) x / divFn (Pstar (a t))| + |fv (βt t) x / divFn (Pstar (a t))| ≤
          2 * √((fu (βt t) x / divFn (Pstar (a t))) ^ 2 + (fv (βt t) x / divFn (Pstar (a t))) ^ 2) := by
        have h1 : |fu (βt t) x / divFn (Pstar (a t))| ≤
            √((fu (βt t) x / divFn (Pstar (a t))) ^ 2 + (fv (βt t) x / divFn (Pstar (a t))) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (fv (βt t) x / divFn (Pstar (a t)))])
        have h2 : |fv (βt t) x / divFn (Pstar (a t))| ≤
            √((fu (βt t) x / divFn (Pstar (a t))) ^ 2 + (fv (βt t) x / divFn (Pstar (a t))) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (fu (βt t) x / divFn (Pstar (a t)))])
        linarith only [h1, h2]
      refine habs.trans ?_
      have h1 : (1 + x) ^ q0 ≤ (1 + x) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) hq0
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      calc 2 * √((fu (βt t) x / divFn (Pstar (a t))) ^ 2 + (fv (βt t) x / divFn (Pstar (a t))) ^ 2)
          ≤ 2 * (K₀ * (1 + a t) ^ m₀ * (1 + x) ^ q0) := mul_le_mul_of_nonneg_left (he.henv x hx) zero_le_two
        _ ≤ 2 * (K₀ * (1 + a t) ^ m₀ * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) zero_le_two
        _ = (2 * K₀ * (1 + a t) ^ m₀) * (1 + x) ^ 3 := by ring
    obtain ⟨hm1, hm2, hn⟩ := pairToX2_memLp_and_norm_le has1 (by positivity) hG6_0 hG6_bd
      (hcu.div_const _) (hcv.div_const _) henv3
    refine ⟨hm1, hm2, hn.trans ?_⟩
    rw [show √G6 * (2 * K₀ * (1 + a t) ^ m₀) = (2 * √G6 * K₀) * (1 + a t) ^ m₀ by ring]
    exact mul_le_mul hK0_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [ha_src10, hlow t (hEI ht)]) hm0_le)
      (by positivity) (by linarith only [hNg1])
  have hmeas : AEStronglyMeasurable (fun t => pairToX2 as
      (fun x => fu (βt t) x / divFn (famP K K' ν (βt t)))
      (fun x => fv (βt t) x / divFn (famP K K' ν (βt t)))) (volume.restrict E) := by
    refine aestronglyMeasurable_pairToX2_of_caratheodory has0 hE
      (fun t ht => (hce t ht).1.div_const _)
      (fun t ht => (hce t ht).2.1.div_const _)
      (fun t ht => (hmem_norm t ht).1) (fun t ht => (hmem_norm t ht).2.1)
      (fun x hx => by
        have heq : (fun t => if t ∈ E then fu (βt t) x / divFn (famP K K' ν (βt t)) else 0) =
            fun t => (if t ∈ E then fu (βt t) x else 0) / (if t ∈ E then divFn (famP K K' ν (βt t)) else 0) := by
          ext t; by_cases ht : t ∈ E <;> simp [ht]
        rw [heq]; exact (hfum x hx).div hdiv_m)
      (fun x hx => by
        have heq : (fun t => if t ∈ E then fv (βt t) x / divFn (famP K K' ν (βt t)) else 0) =
            fun t => (if t ∈ E then fv (βt t) x else 0) / (if t ∈ E then divFn (famP K K' ν (βt t)) else 0) := by
          ext t; by_cases ht : t ∈ E <;> simp [ht]
        rw [heq]; exact (hfvm x hx).div hdiv_m)
  refine ⟨hmeas, fun t ht hnear => ?_, fun t ht => (hmem_norm t ht).2.2, fun t ht => ?_⟩
  · obtain ⟨hpb, hgn⟩ := hnpb t ht hnear
    have hsp := gPrepOfReal_spec has0 hPs0 (by positivity) ((hce t ht).1.div_const _) ((hce t ht).2.1.div_const _) hpb
    refine ⟨hsp.2.1.symm, hgn.trans ?_⟩
    change C_ms * (1 + famA K K' ν βs) ^ m_ms ≤ N_g * (1 + a s) ^ d_g
    rw [hfas_eq]
    have h1as : 0 < 1 + a s := by linarith only [ha_src10, hlow s hs]
    exact mul_le_mul hCms_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [ha_src10, hlow s hs]) hmms_le)
      (by positivity) (by linarith only [hNg1])
  · have hP_eq := hP_eq_all t ht
    have hPt0 : 0 < Pstar (a t) := Pstar_pos (by linarith only [ha_src10, hlow t (hEI ht)])
    have hd_ne : divFn (Pstar (a t)) ≠ 0 := (hdiv_pos _ hPt0).ne'
    have hmem := hmem_norm t ht
    rw [hP_eq] at hmem ⊢
    have hmem_u : MemLp (fun x => (fu (βt t) x : ℂ)) 2 (ouMeasure as) :=
      (hmem.1.const_mul ((divFn (Pstar (a t)) : ℝ) : ℂ)).ae_eq (Eventually.of_forall fun x => by
        dsimp only; rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hd_ne])
    have hmem_v : MemLp (fun x => (fv (βt t) x : ℂ)) 2 (ouMeasure as) :=
      (hmem.2.1.const_mul ((divFn (Pstar (a t)) : ℝ) : ℂ)).ae_eq (Eventually.of_forall fun x => by
        dsimp only; rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hd_ne])
    exact pairToX2_eq_smul_div (a := as) (c := divFn (Pstar (a t))) hd_ne hmem_u hmem_v

set_option maxHeartbeats 3800000 in
/-- Unified actual-source package for all 9 normalized/unnormalized sources (`normVec*`, `srcVec*`)
and both modal coefficient differences (`diffMS`, `diffMA`) along any continuous profile path
`a : I → [a_src, ∞)`: establishes `AEStronglyMeasurable` on `volume.restrict E`, nearby prepared
representations in `GSpace` (at `H = 6, J_g = 3, Kout = 16*(Kin + |innerC0| + 1)`), global ordinary
bounds `≤ N_g (1 + a t)^{d_g}`, exact unnormalized scaling, and nearby/global modal difference bounds. -/
private lemma actual_sources_path_bundle (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (Kout N_g d_g β_src a_src : ℝ),
      0 ≤ Kout ∧ 1 ≤ N_g ∧ 0 ≤ d_g ∧ 0 < β_src ∧ 10 ≤ a_src ∧ famA K K' ν β_src = a_src ∧
      StrictMonoOn (famA K K' ν) (Ici β_src) ∧
      (∀ β ≥ β_src, betaOfA K K' ν (famA K K' ν β) = β) ∧
      StrictMonoOn (betaOfA K K' ν) (Ici a_src) ∧
      (∀ x ≥ a_src, β_src ≤ betaOfA K K' ν x ∧ famA K K' ν (betaOfA K K' ν x) = x ∧
        famP K K' ν (betaOfA K K' ν x) = Pstar x ∧
        0 < famMu K K' ν (betaOfA K K' ν x) ∧ famMu K K' ν (betaOfA K K' ν x) ≤ 1) ∧
      (∀ x₁ x₂ : ℝ, a_src ≤ x₁ → a_src ≤ x₂ →
        |Real.log (betaOfA K K' ν x₂) - Real.log (betaOfA K K' ν x₁)| ≤ (5 / 9) * |x₂ - x₁|) ∧
      (∀ x₁ x₂ : ℝ, a_src ≤ x₁ → a_src ≤ x₂ → |x₂ - x₁| ≤ 1 →
        |famMu K K' ν (betaOfA K K' ν x₂) - famMu K K' ν (betaOfA K K' ν x₁)| ≤
          (25 / 9) * Real.exp (25 / 9) * famMu K K' ν (betaOfA K K' ν x₁) * |x₂ - x₁|) ∧
      ∀ {I E : Set ℝ} {a : ℝ → ℝ}, MeasurableSet E → E ⊆ I → ContinuousOn a I →
        (∀ t ∈ I, a_src ≤ a t) → ∀ s ∈ I,
          let βs := betaOfA K K' ν (a s)
          let βt := fun t => betaOfA K K' ν (a t)
          let as := famA K K' ν βs
          let Ps := famP K K' ν βs
          let ιG := embG K K' ν βs 6 3 Kout
          -- Helper predicate for a normalized actual source `g` with unnormalized `u = P_t^κ • g`
          let NormSrc (g : ℝ → X2Space as) (gp : ℝ → GSpace as Ps 6 3 Kout) : Prop :=
            AEStronglyMeasurable g (volume.restrict E) ∧
            (∀ t ∈ E, |a t - a s| ≤ 1 → g t = ιG (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) ∧
            (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g)
          -- All 9 normalized sources (3 geometric + 6 modal)
          NormSrc (fun t => normVecDFa K K' ν βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcDFa_u K K' ν (βt t) x / famP K K' ν (βt t) ^ 2)
              (fun x => srcDFa_v K K' ν (βt t) x / famP K K' ν (βt t) ^ 2)) ∧
          NormSrc (fun t => normVecDG K K' ν βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcDG_u K K' ν (βt t) x / famP K K' ν (βt t) ^ 2)
              (fun x => srcDG_v K K' ν (βt t) x / famP K K' ν (βt t) ^ 2)) ∧
          NormSrc (fun t => normVecFaDot K K' ν βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcFaDot_u K K' ν (βt t) x / famP K K' ν (βt t) ^ 2)
              (fun x => srcFaDot_v K K' ν (βt t) x / famP K K' ν (βt t) ^ 2)) ∧
          NormSrc (fun t => normVecDMS K K' ν βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcDMS_u K K' ν (βt t) x / famP K K' ν (βt t))
              (fun x => srcDMS_v K K' ν (βt t) x / famP K K' ν (βt t))) ∧
          NormSrc (fun t => normVecDMA K K' ν N₀ βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcDMA_u K K' ν N₀ (βt t) x / famP K K' ν (βt t))
              (fun x => srcDMA_v K K' ν N₀ (βt t) x / famP K K' ν (βt t))) ∧
          NormSrc (fun t => normVecDWS K K' ν βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcDWS_u K K' ν (βt t) x / famP K K' ν (βt t))
              (fun x => srcDWS_v K K' ν (βt t) x / famP K K' ν (βt t))) ∧
          NormSrc (fun t => normVecDWA K K' ν N₀ βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcDWA_u K K' ν N₀ (βt t) x / famP K K' ν (βt t))
              (fun x => srcDWA_v K K' ν N₀ (βt t) x / famP K K' ν (βt t))) ∧
          NormSrc (fun t => normVecMS K K' ν βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcMS_u K K' ν (βt t) x / √(famP K K' ν (βt t)))
              (fun x => srcMS_v K K' ν (βt t) x / √(famP K K' ν (βt t)))) ∧
          NormSrc (fun t => normVecMA K K' ν N₀ βs (βt t))
            (fun t => gPrepOfReal as Ps 6 3 Kout (fun x => srcMA_u K K' ν N₀ (βt t) x / √(famP K K' ν (βt t)))
              (fun x => srcMA_v K K' ν N₀ (βt t) x / √(famP K K' ν (βt t)))) ∧
          -- Exact unnormalized scaling on `E`
          (∀ t ∈ E,
            srcVecMS K K' ν βs (βt t) = ((√(Pstar (a t)) : ℝ) : ℂ) • normVecMS K K' ν βs (βt t) ∧
            srcVecMA K K' ν N₀ βs (βt t) = ((√(Pstar (a t)) : ℝ) : ℂ) • normVecMA K K' ν N₀ βs (βt t) ∧
            srcVecDMS K K' ν βs (βt t) = ((Pstar (a t) : ℝ) : ℂ) • normVecDMS K K' ν βs (βt t) ∧
            srcVecDMA K K' ν N₀ βs (βt t) = ((Pstar (a t) : ℝ) : ℂ) • normVecDMA K K' ν N₀ βs (βt t) ∧
            srcVecDWS K K' ν βs (βt t) = ((Pstar (a t) : ℝ) : ℂ) • normVecDWS K K' ν βs (βt t) ∧
            srcVecDWA K K' ν N₀ βs (βt t) = ((Pstar (a t) : ℝ) : ℂ) • normVecDWA K K' ν N₀ βs (βt t) ∧
            srcVecDFa K K' ν βs (βt t) = ((Pstar (a t) ^ 2 : ℝ) : ℂ) • normVecDFa K K' ν βs (βt t) ∧
            srcVecDG K K' ν βs (βt t) = ((Pstar (a t) ^ 2 : ℝ) : ℂ) • normVecDG K K' ν βs (βt t) ∧
            srcVecFaDot K K' ν βs (βt t) = ((Pstar (a t) ^ 2 : ℝ) : ℂ) • normVecFaDot K K' ν βs (βt t)) ∧
          -- Modal coefficient differences `diffMS`, `diffMA`
          AEStronglyMeasurable (fun t => diffMS K K' ν βs (βt t)) (volume.restrict E) ∧
          AEStronglyMeasurable (fun t => diffMA K K' ν N₀ βs (βt t)) (volume.restrict E) ∧
          (∀ t ∈ E, |a t - a s| ≤ 1 →
            diffMS K K' ν βs (βt t) =
              ((a t - a s : ℝ) : ℂ) • ιG (gPrepOfReal as Ps 6 3 Kout (srcDMS_u K K' ν (βt t)) (srcDMS_v K K' ν (βt t))) +
              ((famMu K K' ν (βt t) - famMu K K' ν βs : ℝ) : ℂ) • ιG (gPrepOfReal as Ps 6 3 Kout (srcMS_u K K' ν (βt t)) (fun _ => 0)) +
              burnOp K K' ν βs (hMixedS_at K K' ν βs (βt t)) ∧
            ‖gPrepOfReal as Ps 6 3 Kout (srcDMS_u K K' ν (βt t)) (srcDMS_v K K' ν (βt t))‖ ≤ N_g * (1 + a s) ^ d_g * Pstar (a s) ∧
            ‖gPrepOfReal as Ps 6 3 Kout (srcMS_u K K' ν (βt t)) (fun _ => 0)‖ ≤ N_g * (1 + a s) ^ d_g * √(Pstar (a s)) ∧
            ‖hMixedS_at K K' ν βs (βt t)‖ ≤ N_g * (1 + a s) ^ d_g * |Real.log (βt t) - Real.log βs| ∧
            diffMA K K' ν N₀ βs (βt t) =
              ((a t - a s : ℝ) : ℂ) • ιG (gPrepOfReal as Ps 6 3 Kout (srcDMA_u K K' ν N₀ (βt t)) (srcDMA_v K K' ν N₀ (βt t))) +
              ((famMu K K' ν (βt t) - famMu K K' ν βs : ℝ) : ℂ) • ιG (gPrepOfReal as Ps 6 3 Kout (srcMA_u K K' ν N₀ (βt t)) (fun _ => 0)) +
              burnOp K K' ν βs (hMixedA_at K K' ν N₀ βs (βt t)) ∧
            ‖gPrepOfReal as Ps 6 3 Kout (srcDMA_u K K' ν N₀ (βt t)) (srcDMA_v K K' ν N₀ (βt t))‖ ≤ N_g * (1 + a s) ^ d_g * Pstar (a s) ∧
            ‖gPrepOfReal as Ps 6 3 Kout (srcMA_u K K' ν N₀ (βt t)) (fun _ => 0)‖ ≤ N_g * (1 + a s) ^ d_g * √(Pstar (a s)) ∧
            ‖hMixedA_at K K' ν N₀ βs (βt t)‖ ≤ N_g * (1 + a s) ^ d_g * |Real.log (βt t) - Real.log βs|) ∧
          (∀ t ∈ E,
            ‖diffMS K K' ν βs (βt t)‖ ≤ N_g * (1 + max (a s) (a t)) ^ d_g * Pstar (max (a s) (a t)) ^ 3 ∧
            ‖diffMA K K' ν N₀ βs (βt t)‖ ≤ N_g * (1 + max (a s) (a t)) ^ d_g * Pstar (max (a s) (a t)) ^ 3) := by
  obtain ⟨G6, hG6_0, hG6_all⟩ := gaussian_poly_moment_uniform 6
  obtain ⟨β_inv, hβinv0, hmono_a, hcont_a, hleft_inv, hright_inv, hmono_inv, hcont_inv,
      hlog_lip, hmu_lip, hmu_01⟩ := betaOfA_family_props hF hν1 hν2.le
  obtain ⟨β_g, hβg0, hgm⟩ := geom_beta_measurable hF hν1 hν2
  obtain ⟨β_m, hβm0, hmm⟩ := modal_beta_measurable hF hν1 hν2 hN₀
  obtain ⟨Kin1, K₀, m₀, β_env, hKin10, hK₀0, hm₀0, hβenv0, henv⟩ :=
    all_own_envelopes_family hF (K_strip := 0) hν1 hν2 hN₀ (H := 6) (J := 3) le_rfl le_rfl le_rfl
  obtain ⟨Kin2, hKin20, hms_all⟩ :=
    mixedsourcev4_theorem_actual hF (H := 6) (J := 3) (R := 4) (q := 0) (A := 0) hν1 hν2 hN₀ le_rfl le_rfl (by norm_num) le_rfl le_rfl
  obtain ⟨Kin3, hKin30, hdiff_all⟩ :=
    diffM_nearby_and_coarse_family hF (H := 6) (J := 3) hν1 hν2 hN₀ le_rfl le_rfl
  obtain ⟨β_rat, _, hrat⟩ := mixedsourcev4_ratio_four_family hF
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _⟩ := hasm_all ν ⟨hν1, hν2.le⟩
  obtain ⟨β_lg, hlg⟩ := family_a_mu_large hF 10 (μ₀ := 1) one_pos
  let Kin : ℝ := max (max Kin1 Kin2) Kin3
  let Kout : ℝ := 16 * (Kin + |innerC0| + 1)
  have hKout0 : 0 ≤ Kout := by
    have : 0 < Kin := lt_of_lt_of_le hKin10 ((le_max_left _ _).trans (le_max_left _ _))
    have : 0 ≤ |innerC0| := abs_nonneg _
    dsimp only [Kout]; linarith
  have hKout2 : 4 * 4 * (Kin2 + |innerC0| + 1) ≤ Kout := by
    have := (le_max_right Kin1 Kin2).trans (le_max_left _ Kin3); dsimp only [Kout]; linarith
  have hKout3 : 16 * (Kin3 + |innerC0| + 1) ≤ Kout := by
    have := le_max_right (max Kin1 Kin2) Kin3; dsimp only [Kout]; linarith
  obtain ⟨C_ms, m_ms, β_ms, hCms0, hmms0, hβms0, hms⟩ := hms_all hKout2
  obtain ⟨N_m, d_m, β_d, hNm1, hdm0, hβd0, hdiff⟩ := hdiff_all hKout3
  let N_g : ℝ := max (max (max (2 * √G6 * K₀) C_ms) N_m) 1
  let d_g : ℝ := max (max m₀ m_ms) d_m
  let β_src : ℝ := max (max (max β_inv β_g) (max β_m β_env)) (max (max β_ms β_d) (max (max β_rat β_asm) (max β_lg 1)))
  have hNg1 : 1 ≤ N_g := le_max_right _ _
  have hdg0 : 0 ≤ d_g := hm₀0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hβsrc0 : 0 < β_src := lt_of_lt_of_le one_pos
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hβ_inv : β_inv ≤ β_src := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβ_g : β_g ≤ β_src := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβ_m : β_m ≤ β_src := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβ_env : β_env ≤ β_src := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβ_ms : β_ms ≤ β_src := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβ_d : β_d ≤ β_src := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβ_rat : β_rat ≤ β_src := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hβ_asm : β_asm ≤ β_src := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hβ_lg : β_lg ≤ β_src := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let a_src : ℝ := famA K K' ν β_src
  have ha_src10 : 10 ≤ a_src := (hlg β_src hβ_lg ν ⟨hν1, hν2.le⟩).1
  have ha_inv_le : famA K K' ν β_inv ≤ a_src := hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hβ_inv) hβ_inv
  have hbeta_ge : ∀ x ≥ a_src, β_src ≤ betaOfA K K' ν x ∧ famA K K' ν (betaOfA K K' ν x) = x ∧
      famP K K' ν (betaOfA K K' ν x) = Pstar x ∧
      0 < famMu K K' ν (betaOfA K K' ν x) ∧ famMu K K' ν (betaOfA K K' ν x) ≤ 1 := fun x hx => by
    have hx_inv : famA K K' ν β_inv ≤ x := ha_inv_le.trans hx
    obtain ⟨hb_inv, hfa_eq⟩ := hright_inv x hx_inv
    have hge : β_src ≤ betaOfA K K' ν x := by
      rw [← hleft_inv β_src hβ_inv]; exact hmono_inv.monotoneOn ha_inv_le hx_inv hx
    obtain ⟨hμ0, hμ1⟩ := hmu_01 x hx_inv
    refine ⟨hge, hfa_eq, ?_, hμ0, hμ1⟩
    unfold famP; rw [hfa_eq]
  refine ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, ha_src10, rfl,
    hmono_a.mono (Ici_subset_Ici.mpr hβ_inv),
    fun β hβ => hleft_inv β (hβ_inv.trans hβ),
    hmono_inv.mono (Ici_subset_Ici.mpr ha_inv_le),
    hbeta_ge,
    fun x₁ x₂ h1 h2 => hlog_lip x₁ x₂ (ha_inv_le.trans h1) (ha_inv_le.trans h2),
    fun x₁ x₂ h1 h2 hd => hmu_lip x₁ x₂ (ha_inv_le.trans h1) (ha_inv_le.trans h2) hd,
    fun {I E a} hE hEI hac hlow s hs => ?_⟩
  let βs := betaOfA K K' ν (a s)
  let βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
  let as := famA K K' ν βs
  let Ps := famP K K' ν βs
  obtain ⟨hβs_ge, hfas_eq, hfps_eq, _, _⟩ := hbeta_ge (a s) (hlow s hs)
  have has10 : 10 ≤ as := by change 10 ≤ famA K K' ν βs; rw [hfas_eq]; exact ha_src10.trans (hlow s hs)
  have has1 : 1 ≤ as := by linarith
  have has0 : 0 < as := by linarith
  have hPs0 : 0 < Ps := Pstar_pos has0
  have hβs0 : 0 < βs := lt_of_lt_of_le hβsrc0 hβs_ge
  -- Measurability of `famA (βt t)`, `famMu (βt t)`, `famP (βt t)` on `E`
  have hcont_β : ContinuousOn (betaOfA K K' ν) (Ici a_src) := hcont_inv.mono (Ici_subset_Ici.mpr ha_inv_le)
  have hpath_m : ∀ {β₁ : ℝ} {f : ℝ → ℝ}, β₁ ≤ β_src →
      Measurable (fun β => if β₁ ≤ β then f β else 0) →
      Measurable (fun t => if t ∈ E then f (βt t) else 0) := fun {β₁} {f} hle hf =>
    measurable_comp_path_beta (a := a) (β_of := betaOfA K K' ν) hE hEI hac hlow hcont_β
      (fun x hx => hle.trans (hbeta_ge x hx).1) hf
  have hPt_m : Measurable (fun t => if t ∈ E then famP K K' ν (βt t) else 0) := by
    have hP_eq : (fun t => if t ∈ E then famP K K' ν (βt t) else 0) =
        fun t => if t ∈ E then Pstar (a t) else 0 := by
      ext t; by_cases ht : t ∈ E
      · dsimp only [βt]; simp only [ht, ↓reduceIte, (hbeta_ge (a t) (hlow t (hEI ht))).2.2.1]
      · simp only [ht, ↓reduceIte]
    rw [hP_eq]
    have hc : ContinuousOn (fun t => Pstar (a t)) E := fun t ht =>
      (hasDerivAt_Pstar (by linarith [ha_src10.trans (hlow t (hEI ht))])).continuousAt.continuousWithinAt.comp
        ((hac.mono hEI) t ht) (fun _ _ => Set.mem_univ _)
    have hm : Measurable (fun x : E => Pstar (a x.1)) := hc.domRestrict.measurable
    intro B hB
    have hsplit : (fun t => if t ∈ E then Pstar (a t) else 0) ⁻¹' B =
        (if (0 : ℝ) ∈ B then Eᶜ else ∅) ∪ (Subtype.val '' ((fun x : E => Pstar (a x.1)) ⁻¹' B)) := by
      ext t; by_cases ht : t ∈ E <;> simp [ht]
    rw [hsplit]
    exact MeasurableSet.union (by by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0, hE.compl])
      ((MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr (hm hB))
  -- Concrete scaling measurabilities (`P^2`, `P`, `√P`)
  have hPt2_m : Measurable (fun t => if t ∈ E then famP K K' ν (βt t) ^ 2 else 0) := by
    have heq : (fun t => if t ∈ E then famP K K' ν (βt t) ^ 2 else 0) =
        fun t => (if t ∈ E then famP K K' ν (βt t) else 0) ^ 2 := by
      ext t; by_cases ht : t ∈ E <;> simp [ht]
    rw [heq]; exact hPt_m.pow_const 2
  have hPtsq_m : Measurable (fun t => if t ∈ E then √(famP K K' ν (βt t)) else 0) := by
    have heq : (fun t => if t ∈ E then √(famP K K' ν (βt t)) else 0) =
        fun t => √(if t ∈ E then famP K K' ν (βt t) else 0) := by
      ext t; by_cases ht : t ∈ E <;> simp [ht]
    rw [heq]; exact hPt_m.sqrt
  have hP_eq_all : ∀ t ∈ E, famP K K' ν (βt t) = Pstar (a t) := fun t ht =>
    (hbeta_ge (a t) (hlow t (hEI ht))).2.2.1
  have hK0_le : 2 * √G6 * K₀ ≤ N_g := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hm0_le : m₀ ≤ d_g := (le_max_left _ _).trans (le_max_left _ _)
  have hCms_le : C_ms ≤ N_g := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hmms_le : m_ms ≤ d_g := (le_max_right _ _).trans (le_max_left _ _)
  -- Helper: get `hms` at any nearby `t ∈ E`
  have hms_near : ∀ t ∈ E, |a t - a s| ≤ 1 →
      let s' := Real.log βs
      let t' := Real.log (βt t)
      β_ms ≤ Real.exp s' ∧ β_ms ≤ Real.exp t' ∧
      |famA K K' ν (Real.exp s') - famA K K' ν (Real.exp t')| ≤ 1 ∧
      famP K K' ν (Real.exp s') / famP K K' ν (Real.exp t') ≤ 4 ∧
      famP K K' ν (Real.exp t') / famP K K' ν (Real.exp s') ≤ 4 := by
    intro t ht hnear
    obtain ⟨hβt_ge, hfat_eq, _, _, _⟩ := hbeta_ge (a t) (hlow t (hEI ht))
    have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 hβt_ge
    dsimp only
    rw [Real.exp_log hβs0, Real.exp_log hβt0]
    have hdiff : |famA K K' ν βs - famA K K' ν (βt t)| ≤ 1 := by
      rw [hfas_eq, hfat_eq, abs_sub_comm]; exact hnear
    obtain ⟨_, _, _, _, hr1, hr2, _⟩ := hrat ν ⟨hν1, hν2.le⟩ βs (βt t) (hβ_rat.trans hβs_ge) (hβ_rat.trans hβt_ge) hdiff
    exact ⟨hβ_ms.trans hβs_ge, hβ_ms.trans hβt_ge, hdiff, hr1.trans (by norm_num), hr2.trans (by norm_num)⟩
  -- Helper: unpack `henv` at `βt t`
  have henv_t : ∀ t ∈ E,
      famA K K' ν (βt t) = a t ∧ famP K K' ν (βt t) = Pstar (a t) ∧ β_env ≤ βt t := fun t ht =>
    ⟨(hbeta_ge (a t) (hlow t (hEI ht))).2.1, (hbeta_ge (a t) (hlow t (hEI ht))).2.2.1,
      hβ_env.trans (hbeta_ge (a t) (hlow t (hEI ht))).1⟩
  have hDFa_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcDFa_u K K' ν) (srcDFa_v K K' ν) (fun P => P ^ 2) 1 3 le_rfl
    (fun P hP => sq_pos_of_pos hP) hPt2_m
    (fun x hx => hpath_m hβ_g (hgm x hx).2.2.1) (fun x hx => hpath_m hβ_g (hgm x hx).2.2.2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.1, H.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.2.2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hDG_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcDG_u K K' ν) (srcDG_v K K' ν) (fun P => P ^ 2) 1 3 le_rfl
    (fun P hP => sq_pos_of_pos hP) hPt2_m
    (fun x hx => hpath_m hβ_g (hgm x hx).2.2.2.2.1) (fun x hx => hpath_m hβ_g (hgm x hx).2.2.2.2.2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.1, H.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.2.2.2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hFd_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcFaDot_u K K' ν) (srcFaDot_v K K' ν) (fun P => P ^ 2) 1 3 le_rfl
    (fun P hP => sq_pos_of_pos hP) hPt2_m
    (fun x hx => hpath_m hβ_g (hgm x hx).2.2.2.2.2.2.1) (fun x hx => hpath_m hβ_g (hgm x hx).2.2.2.2.2.2.2)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.1, H.2.2.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.2.2.2.2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hDMS_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcDMS_u K K' ν) (srcDMS_v K K' ν) id 1 3 le_rfl
    (fun _ hP => hP) hPt_m
    (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hDMA_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcDMA_u K K' ν N₀) (srcDMA_v K K' ν N₀) id 1 3 le_rfl
    (fun _ hP => hP) hPt_m
    (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hDWS_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcDWS_u K K' ν) (srcDWS_v K K' ν) id 1 3 le_rfl
    (fun _ hP => hP) hPt_m
    (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.2.2.2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hDWA_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcDWA_u K K' ν N₀) (srcDWA_v K K' ν N₀) id 1 3 le_rfl
    (fun _ hP => hP) hPt_m
    (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.2.2.2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.2.2.2.2.2)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hMS_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcMS_u K K' ν) (srcMS_v K K' ν) Real.sqrt (1 / 2) 2 (by norm_num)
    (fun _ hP => Real.sqrt_pos.mpr hP) hPtsq_m
    (fun x hx => hpath_m hβ_m (hmm x hx).1) (fun x hx => hpath_m hβ_m (hmm x hx).2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.2.2.2.2.2.1
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  have hMA_norm := build_norm_src_path (K := K) (K' := K') (ν := ν) (Kout := Kout) (Kin1 := Kin1)
    hE hEI hlow hs ha_src10 hK₀0 hCms0 hNg1 hG6_0 (hG6_all as has1) hfas_eq hP_eq_all
    hK0_le hm0_le hCms_le hmms_le (srcMA_u K K' ν N₀) (srcMA_v K K' ν N₀) Real.sqrt (1 / 2) 2 (by norm_num)
    (fun _ hP => Real.sqrt_pos.mpr hP) hPtsq_m
    (fun x hx => hpath_m hβ_m (hmm x hx).2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.1)
    (fun t ht => by
      obtain ⟨ha_e, hP_e, hbe⟩ := henv_t t ht
      have H := henv (βt t) hbe
      have e1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [ha_e, hP_e] at e1; exact ⟨H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e1.1⟩)
    (fun t ht hnear => by
      obtain ⟨hs', ht', hd', hr1, hr2⟩ := hms_near t ht hnear
      have h := (hms (Real.log βs) (Real.log (βt t)) hs' ht' hd' hr1 hr2).2.2.2.2.2.2.2.2
      have hβt0 : 0 < βt t := lt_of_lt_of_le hβsrc0 (hbeta_ge (a t) (hlow t (hEI ht))).1
      rw [Real.exp_log hβs0, Real.exp_log hβt0] at h; exact ⟨h.1, h.2.1⟩)
  -- `AEStronglyMeasurable` for `diffMS` and `diffMA` on `volume.restrict E`
  have hAt_m : Measurable (fun t => if t ∈ E then famA K K' ν (βt t) else 0) :=
    hpath_m hβ_asm (measurable_ite_Ici_of_cont hA_cd.continuousOn)
  have hMut_m : Measurable (fun t => if t ∈ E then famMu K K' ν (βt t) else 0) :=
    hpath_m hβ_asm (measurable_ite_Ici_of_cont hMu_cd.continuousOn)
  have hdiff_meas : ∀ (mu mv dmu dmv : ℝ → ℝ → ℝ),
      (∀ x ≥ 0, Measurable (fun t => if t ∈ E then mu (βt t) x else 0)) →
      (∀ x ≥ 0, Measurable (fun t => if t ∈ E then mv (βt t) x else 0)) →
      (∀ x ≥ 0, Measurable (fun t => if t ∈ E then dmu (βt t) x else 0)) →
      (∀ x ≥ 0, Measurable (fun t => if t ∈ E then dmv (βt t) x else 0)) →
      (∀ t ∈ E,
        ContinuousOn (diffM_u K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmu (βt t))) (Ici 0) ∧
        ContinuousOn (diffM_v K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmv (βt t))) (Ici 0) ∧
        MemLp (fun x => (diffM_u K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmu (βt t)) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (diffM_v K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmv (βt t)) x : ℂ)) 2 (ouMeasure as)) →
      AEStronglyMeasurable (fun t => pairToX2 as
        (diffM_u K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmu (βt t)))
        (diffM_v K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmv (βt t)))) (volume.restrict E) := by
    intro mu mv dmu dmv hmu_m hmv_m hdmu_m hdmv_m hcm
    refine aestronglyMeasurable_pairToX2_of_caratheodory has0 hE
      (fun t ht => (hcm t ht).1) (fun t ht => (hcm t ht).2.1)
      (fun t ht => (hcm t ht).2.2.1) (fun t ht => (hcm t ht).2.2.2)
      (fun x hx => by
        have hEt_m := hpath_m hβ_g (hgm x hx).1
        have hFt_m := hpath_m hβ_g (hgm x hx).2.1
        have heq : (fun t => if t ∈ E then diffM_u K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmu (βt t)) x else 0) =
            fun t => ((if t ∈ E then famA K K' ν (βt t) else 0) - as) * (if t ∈ E then dmu (βt t) x else 0) +
              ((if t ∈ E then famMu K K' ν (βt t) else 0) - famMu K K' ν βs) * (if t ∈ E then mu (βt t) x else 0) -
              ((if t ∈ E then profE K K' (βt t) ν (mZero K K' (βt t) ν) x else 0) -
                profE K K' βs ν (mZero K K' βs ν) x) * (if t ∈ E then mu (βt t) x else 0) -
              ((if t ∈ E then profE K K' (βt t) ν (mZero K K' (βt t) ν) x * asmF K K' (βt t) ν (mZero K K' (βt t) ν) (max x 0) else 0) -
                profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) * (if t ∈ E then mv (βt t) x else 0) := by
          ext t; by_cases ht : t ∈ E <;> simp [ht, diffM_u, as]
        rw [heq]
        exact ((((hAt_m.sub measurable_const).mul (hdmu_m x hx)).add
          ((hMut_m.sub measurable_const).mul (hmu_m x hx))).sub
          ((hEt_m.sub measurable_const).mul (hmu_m x hx))).sub
          ((hFt_m.sub measurable_const).mul (hmv_m x hx)))
      (fun x hx => by
        have hEt_m := hpath_m hβ_g (hgm x hx).1
        have hFt_m := hpath_m hβ_g (hgm x hx).2.1
        have heq : (fun t => if t ∈ E then diffM_v K K' ν βs (βt t) (mu (βt t)) (mv (βt t)) (dmv (βt t)) x else 0) =
            fun t => ((if t ∈ E then famA K K' ν (βt t) else 0) - as) * (if t ∈ E then dmv (βt t) x else 0) +
              ν⁻¹ * (((if t ∈ E then profE K K' (βt t) ν (mZero K K' (βt t) ν) x else 0) -
                profE K K' βs ν (mZero K K' βs ν) x) * (if t ∈ E then mu (βt t) x else 0) +
              ((if t ∈ E then profE K K' (βt t) ν (mZero K K' (βt t) ν) x * asmF K K' (βt t) ν (mZero K K' (βt t) ν) (max x 0) else 0) -
                profE K K' βs ν (mZero K K' βs ν) x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)) * (if t ∈ E then mv (βt t) x else 0)) := by
          ext t; by_cases ht : t ∈ E <;> simp [ht, diffM_v, as]
        rw [heq]
        exact ((hAt_m.sub measurable_const).mul (hdmv_m x hx)).add
          (measurable_const.mul (((hEt_m.sub measurable_const).mul (hmu_m x hx)).add
            ((hFt_m.sub measurable_const).mul (hmv_m x hx)))))
  have hNm_le : ∀ {x : ℝ}, 1 ≤ x → N_m * (1 + x) ^ d_m ≤ N_g * (1 + x) ^ d_g := fun {x} hx =>
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (le_max_right _ _)) (by positivity) (by linarith only [hNg1])
  refine ⟨⟨hDFa_norm.1, hDFa_norm.2.1, hDFa_norm.2.2.1⟩,
    ⟨hDG_norm.1, hDG_norm.2.1, hDG_norm.2.2.1⟩,
    ⟨hFd_norm.1, hFd_norm.2.1, hFd_norm.2.2.1⟩,
    ⟨hDMS_norm.1, hDMS_norm.2.1, hDMS_norm.2.2.1⟩,
    ⟨hDMA_norm.1, hDMA_norm.2.1, hDMA_norm.2.2.1⟩,
    ⟨hDWS_norm.1, hDWS_norm.2.1, hDWS_norm.2.2.1⟩,
    ⟨hDWA_norm.1, hDWA_norm.2.1, hDWA_norm.2.2.1⟩,
    ⟨hMS_norm.1, hMS_norm.2.1, hMS_norm.2.2.1⟩,
    ⟨hMA_norm.1, hMA_norm.2.1, hMA_norm.2.2.1⟩,
    fun t ht => ⟨hMS_norm.2.2.2 t ht, hMA_norm.2.2.2 t ht,
      hDMS_norm.2.2.2 t ht, hDMA_norm.2.2.2 t ht, hDWS_norm.2.2.2 t ht, hDWA_norm.2.2.2 t ht,
      hDFa_norm.2.2.2 t ht, hDG_norm.2.2.2 t ht, hFd_norm.2.2.2 t ht⟩,
    hdiff_meas (srcMS_u K K' ν) (srcMS_v K K' ν) (srcDMS_u K K' ν) (srcDMS_v K K' ν)
      (fun x hx => hpath_m hβ_m (hmm x hx).1) (fun x hx => hpath_m hβ_m (hmm x hx).2.1)
      (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.1)
      (fun t ht => by
        have hd := hdiff βs (βt t) (hβ_d.trans hβs_ge) (hβ_d.trans (hbeta_ge (a t) (hlow t (hEI ht))).1)
        exact ⟨hd.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1⟩),
    hdiff_meas (srcMA_u K K' ν N₀) (srcMA_v K K' ν N₀) (srcDMA_u K K' ν N₀) (srcDMA_v K K' ν N₀)
      (fun x hx => hpath_m hβ_m (hmm x hx).2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.1)
      (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.1) (fun x hx => hpath_m hβ_m (hmm x hx).2.2.2.2.2.2.2.1)
      (fun t ht => by
        have hd := hdiff βs (βt t) (hβ_d.trans hβs_ge) (hβ_d.trans (hbeta_ge (a t) (hlow t (hEI ht))).1)
        exact ⟨hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1⟩),
    fun t ht hnear => ?_, fun t ht => ?_⟩
  · have hbt_ge := (hbeta_ge (a t) (hlow t (hEI ht))).1
    have hfat_eq := (hbeta_ge (a t) (hlow t (hEI ht))).2.1
    have hd := (hdiff βs (βt t) (hβ_d.trans hβs_ge) (hβ_d.trans hbt_ge)).2.2.2.2.2.2.2.2.2.2
      (by show |famA K K' ν (βt t) - famA K K' ν βs| ≤ 1; rw [hfas_eq, hfat_eq]; exact hnear)
    have has_ge1 : 1 ≤ a s := by linarith only [ha_src10, hlow s hs]
    have hle := hNm_le has_ge1
    have hdiff_a : famA K K' ν (βt t) - famA K K' ν βs = a t - a s := by rw [hfas_eq, hfat_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hdiff_a]; exact hd.1
    · exact hd.2.1.trans (by
        show N_m * (1 + famA K K' ν βs) ^ d_m * famP K K' ν βs ≤ _
        rw [hfas_eq, hfps_eq]
        exact mul_le_mul_of_nonneg_right hle (Pstar_pos (by linarith only [has_ge1])).le)
    · exact hd.2.2.1.trans (by
        show N_m * (1 + famA K K' ν βs) ^ d_m * √(famP K K' ν βs) ≤ _
        rw [hfas_eq, hfps_eq]
        exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
    · exact hd.2.2.2.1.trans (by
        show N_m * (1 + famA K K' ν βs) ^ d_m * |Real.log (βt t) - Real.log βs| ≤ _
        rw [hfas_eq]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
    · rw [← hdiff_a]; exact hd.2.2.2.2.1
    · exact hd.2.2.2.2.2.1.trans (by
        show N_m * (1 + famA K K' ν βs) ^ d_m * famP K K' ν βs ≤ _
        rw [hfas_eq, hfps_eq]
        exact mul_le_mul_of_nonneg_right hle (Pstar_pos (by linarith only [has_ge1])).le)
    · exact hd.2.2.2.2.2.2.1.trans (by
        show N_m * (1 + famA K K' ν βs) ^ d_m * √(famP K K' ν βs) ≤ _
        rw [hfas_eq, hfps_eq]
        exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
    · exact hd.2.2.2.2.2.2.2.trans (by
        show N_m * (1 + famA K K' ν βs) ^ d_m * |Real.log (βt t) - Real.log βs| ≤ _
        rw [hfas_eq]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  · have hbt_ge := (hbeta_ge (a t) (hlow t (hEI ht))).1
    have hfat_eq := (hbeta_ge (a t) (hlow t (hEI ht))).2.1
    have hd := hdiff βs (βt t) (hβ_d.trans hβs_ge) (hβ_d.trans hbt_ge)
    have hA1 : 1 ≤ max (a s) (a t) := le_trans (by linarith only [ha_src10, hlow s hs]) (le_max_left _ _)
    have hle := hNm_le hA1
    have hP30 : 0 ≤ Pstar (max (a s) (a t)) ^ 3 := pow_nonneg (Pstar_pos (by linarith only [hA1])).le 3
    refine ⟨?_, ?_⟩
    · exact hd.2.2.2.2.2.2.2.2.1.trans (by
        show N_m * (1 + max (famA K K' ν βs) (famA K K' ν (βt t))) ^ d_m *
          Pstar (max (famA K K' ν βs) (famA K K' ν (βt t))) ^ 3 ≤ _
        rw [hfas_eq, hfat_eq]
        exact mul_le_mul_of_nonneg_right hle hP30)
    · exact hd.2.2.2.2.2.2.2.2.2.1.trans (by
        show N_m * (1 + max (famA K K' ν βs) (famA K K' ν (βt t))) ^ d_m *
          Pstar (max (famA K K' ν βs) (famA K K' ν (βt t))) ^ 3 ≤ _
        rw [hfas_eq, hfat_eq]
        exact mul_le_mul_of_nonneg_right hle hP30)

/-- Space-uniform version of `Wave2.allpairv4_theorem`: the threshold `a₁ ≥ 1` is produced BEFORE
quantifying over `{𝒢 𝒳 𝒴}` so that `s`-dependent Banach spaces (`GSpace (a s)`, `X2Space (a s)`,
`YSpace (a s)`) share a single uniform `a₁` independent of `s, I, E, a, h, B`. -/
private lemma allpairv4_uniform_spaces
    {p k Cv c_f C_A d_g CP J : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hcf : 0 < c_f)
    (hCA : 0 ≤ C_A) (hdg : 0 ≤ d_g) (hCP : 0 < CP) (hJ : 1 ≤ J) :
    let c_star : ℝ := c_f / 2
    ∃ a₁ : ℝ, 1 ≤ a₁ ∧
      ∀ {𝒢 𝒳 𝒴 : Type*}
        [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
        [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
        [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴],
      ∀ (a₀ : ℝ), a₁ ≤ a₀ →
      ∀ (P : ℝ → ℝ), (∀ x, 1 ≤ x → 1 ≤ P x ∧ P x ≤ CP * Pstar x) →
      ∀ (𝒜 𝒜' : ℝ → ℝ),
        (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
      ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ (a : ℝ → ℝ),
        (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
      ∀ (s : ℝ), s ∈ I →
      ∀ (B N_g : ℝ) (M_prep M_ord : ℕ → ℝ),
        0 ≤ B → 1 ≤ N_g → (∀ q, 0 ≤ M_prep q) → (∀ q, 0 ≤ M_ord q) →
      ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
        (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
      ∀ (ιG : 𝒢 →L[ℂ] 𝒳) (g : ℝ → 𝒳) (g_prep : ℝ → 𝒢),
        AEStronglyMeasurable g (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → g t = ιG (g_prep t) ∧ ‖g_prep t‖ ≤ N_g * (1 + a s) ^ d_g) →
        (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g) →
      ∀ (K_s : ℝ → 𝒳 →L[ℂ] 𝒴),
        AEStronglyMeasurable K_s volume →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          M_prep q / (P (a s) * a s ^ q)) →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          M_ord q * P (a s) / a s ^ q) →
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • g t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
          IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
            ‖K_s (s - t) (h t • g t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
            M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
            (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
  intro c_star
  set η : ℝ := c_f / 2
  have hη : 0 < η := by positivity
  obtain ⟨a₁, ha₁_1, habs⟩ := allpairv4_absorption hp hk hCv hη (J := J + 1) (by linarith)
    (D := C_A + 1) (by linarith) hdg hCP
  refine ⟨a₁, ha₁_1, fun {𝒢 𝒳 𝒴} _ _ _ _ _ _ a₀ ha₀ P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac
      hlow hspeed s hs B N_g M_prep M_ord hB hNg hMp hMo h hh_m hh_bd ιG g g_prep hg_m hg_near
      hg_ord K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd => ?_⟩
  have has_ge : a₀ ≤ a s := hlow s hs
  have has1 : 1 ≤ a s := (ha₁_1.trans ha₀).trans has_ge
  have has0 : 0 < a s := by linarith
  obtain ⟨hPs1, _⟩ := hP (a s) has1
  have hPs0 : 0 < P (a s) := by linarith
  have h𝒜s0 : 0 < 𝒜 (a s) := h𝒜0 (a s)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set E_far : Set ℝ := E ∩ {t : ℝ | 1 < |a t - a s|}
  set E_near : Set ℝ := E ∩ {t : ℝ | |a t - a s| ≤ 1}
  have hE_far_m : MeasurableSet E_far := measurableSet_separated_subset hE hEI hcont_a s
  have hE_near_m : MeasurableSet E_near := by
    have heq : E_near = E \ E_far := by
      ext t; simp only [E_near, E_far, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => not_lt_of_ge h2 h.2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, not_lt.mp fun hlt => h2 ⟨h1, hlt⟩⟩⟩
    rw [heq]; exact hE.diff hE_far_m
  have hE_union : E = E_near ∪ E_far := by
    ext t; simp only [E_near, E_far, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ht => (le_or_gt |a t - a s| 1).elim (fun h1 => Or.inl ⟨ht, h1⟩) (fun h1 => Or.inr ⟨ht, h1⟩),
      fun h => h.elim And.left And.left⟩
  have hE_disj : Disjoint E_near E_far :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2.2)
  have hKs_sub_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t)) (volume.restrict E) :=
    (hKs_m.comp_measurePreserving (Measure.measurePreserving_sub_left volume s)).restrict
  have hvec_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t) (h t • g t)) (volume.restrict E) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝒳) (F := 𝒴)).continuous.comp_aestronglyMeasurable
      (hKs_sub_m.prodMk (hh_m.smul hg_m))
  set C_near : ℝ := Real.exp C_A * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s)
  set C_far : ℝ := N_g * B * 𝒜 (a s) * P (a s) ^ (-(J + 1))
  have hnear_norm : ∀ t ∈ E_near, ‖K_s (s - t) (h t • g t)‖ ≤ C_near * ‖(K_s (s - t)).comp ιG‖ := by
    intro t ⟨htE, ht_near⟩
    obtain ⟨hgt, hgp⟩ := hg_near t htE ht_near
    have hArat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) :=
      (amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hCA ht_near)) h𝒜s0.le)
    have hht : ‖h t‖ ≤ B * (Real.exp C_A * 𝒜 (a s)) := (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    rw [hgt, map_smul, norm_smul]
    have h1 : ‖K_s (s - t) (ιG (g_prep t))‖ ≤ ‖(K_s (s - t)).comp ιG‖ * (N_g * (1 + a s) ^ d_g) :=
      (((K_s (s - t)).comp ιG).le_opNorm (g_prep t)).trans (mul_le_mul_of_nonneg_left hgp (norm_nonneg _))
    exact (mul_le_mul hht h1 (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C_near]; ring)
  have hfar_norm : ∀ t ∈ E_far,
      ‖K_s (s - t) (h t • g t)‖ ≤ C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by
    intro t ⟨htE, ht_far⟩
    have htI : t ∈ I := hEI htE
    have habs_st := habs a₀ ha₀ P (fun x hx => ⟨lt_of_lt_of_le one_pos (hP x hx).1, (hP x hx).2⟩)
      I a hI hac hlow hspeed s hs t htI (by rwa [abs_sub_comm])
    set A := max (a s) (a t)
    have hdiff_le_A : |a t - a s| ≤ A := by
      have hat_nn : 0 ≤ a t := le_trans (by linarith) (hlow t htI)
      rw [abs_le]; constructor <;> linarith [le_max_left (a s) (a t), le_max_right (a s) (a t)]
    have hArat : 𝒜 (a t) ≤ Real.exp ((C_A + 1) * A) * 𝒜 (a s) :=
      (amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [le_trans has0.le (le_max_left (a s) (a t))])) h𝒜s0.le)
    have hpow_le : (1 + a t) ^ d_g ≤ (1 + A) ^ d_g :=
      Real.rpow_le_rpow (by linarith [hlow t htI, ha₁_1.trans ha₀]) (by linarith [le_max_right (a s) (a t)]) hdg
    have hprod_abs : (1 + a t) ^ d_g * Real.exp ((C_A + 1) * A) ≤
        P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|) := by
      have h1 : Real.exp (-η * a s * |s - t|) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) ≤
          P (a s) ^ (-(J + 1)) :=
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq
          (by ring)).trans habs_st
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (η * a s * |s - t|)).le
      have hcancel : Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|) = 1 := by
        rw [← Real.exp_add]; simp [neg_mul]
      calc (1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)
          = (Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|)) *
              ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) := by rw [hcancel, one_mul]
        _ = Real.exp (-η * a s * |s - t|) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) *
              Real.exp (η * a s * |s - t|) := by ring
        _ ≤ P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|) := h2
    rw [map_smul, norm_smul]
    have h1 : ‖K_s (s - t) (g t)‖ ≤ ‖K_s (s - t)‖ * (N_g * (1 + a t) ^ d_g) :=
      ((K_s (s - t)).le_opNorm (g t)).trans (mul_le_mul_of_nonneg_left (hg_ord t htE) (norm_nonneg _))
    have h2 : ‖h t‖ ≤ B * (Real.exp ((C_A + 1) * A) * 𝒜 (a s)) :=
      (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    calc ‖h t‖ * ‖K_s (s - t) (g t)‖
        ≤ (B * (Real.exp ((C_A + 1) * A) * 𝒜 (a s))) * (‖K_s (s - t)‖ * (N_g * (1 + a t) ^ d_g)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = (N_g * B * 𝒜 (a s)) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) * ‖K_s (s - t)‖ := by ring
      _ ≤ (N_g * B * 𝒜 (a s)) * (P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|)) * ‖K_s (s - t)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_abs (by positivity)) (norm_nonneg _)
      _ = C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by dsimp only [C_far]; ring
  have hmain : ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
      IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
        ‖K_s (s - t) (h t • g t)‖) E volume ∧
      (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
      (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
        (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
          B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
    intro q σ hσ0 hσlt
    have hw_cont : Continuous (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|)) := by fun_prop
    have hwnorm_m := hw_cont.aestronglyMeasurable.mul hvec_m.norm
    have hKp_shift := (hKp_int q).comp_sub_left s
    have hKo_shift := (hKo_int q).comp_sub_left s
    have hnear_pt : ∀ t ∈ E_near,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
          C_near * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) := fun t ht => by
      have hexp : Real.exp (σ * a s * |s - t|) ≤ Real.exp (c_f * a s * |s - t|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [c_star] at hσlt; linarith) has0.le) (abs_nonneg _))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
        (hnear_norm t ht) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hfar_pt : ∀ t ∈ E_far,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
          C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) := fun t ht => by
      have hexp : Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|) ≤
          Real.exp (c_f * a s * |s - t|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show σ + η ≤ c_f by dsimp only [η, c_star] at *; linarith) has0.le) (abs_nonneg (s - t))
          linarith)
      calc |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖
          ≤ |s - t| ^ q * Real.exp (σ * a s * |s - t|) * (C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left (hfar_norm t ht) (by positivity)
        _ = C_far * (|s - t| ^ q * (Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|)) * ‖K_s (s - t)‖) := by ring
        _ ≤ C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)) (by positivity)
    have hint_near : IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E_near volume :=
      (hKp_shift.const_mul C_near).integrableOn.mono' (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_near_m).mpr (ae_of_all _ fun t ht => by rw [Real.norm_of_nonneg (by positivity)]; exact hnear_pt t ht))
    have hint_far : IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E_far volume :=
      (hKo_shift.const_mul C_far).integrableOn.mono' (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_far_m).mpr (ae_of_all _ fun t ht => by rw [Real.norm_of_nonneg (by positivity)]; exact hfar_pt t ht))
    have hint_E : IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E volume := by
      rw [hE_union]; exact hint_near.union hint_far
    have hnear_int_bd : ∫ t in E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
        Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
      have h1 := setIntegral_mono_on hint_near (hKp_shift.const_mul C_near).integrableOn hE_near_m hnear_pt
      have h2 := (setIntegral_le_integral (s := E_near) (hKp_shift.const_mul C_near) (ae_of_all _ fun _ => by positivity)).trans_eq
        (by rw [integral_const_mul, integral_sub_left_eq_self
          (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume s])
      have h3 := mul_le_mul_of_nonneg_left (hKp_bd q) (by positivity : 0 ≤ C_near)
      linarith [show C_near * (M_prep q / (P (a s) * a s ^ q)) =
        Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) by dsimp only [C_near]; ring]
    have hfar_int_bd : ∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
      have h1 := setIntegral_mono_on hint_far (hKo_shift.const_mul C_far).integrableOn hE_far_m hfar_pt
      have h2 := (setIntegral_le_integral (s := E_far) (hKo_shift.const_mul C_far) (ae_of_all _ fun _ => by positivity)).trans_eq
        (by rw [integral_const_mul, integral_sub_left_eq_self
          (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume s])
      have h3 := mul_le_mul_of_nonneg_left (hKo_bd q) (by positivity : 0 ≤ C_far)
      have hP_cancel : P (a s) ^ (-(J + 1)) * P (a s) = (P (a s) ^ J)⁻¹ := by
        calc P (a s) ^ (-(J + 1)) * P (a s) = P (a s) ^ (-(J + 1)) * P (a s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = P (a s) ^ (-(J + 1) + 1) := (Real.rpow_add hPs0 _ _).symm
          _ = P (a s) ^ (-J) := by congr 1; ring
          _ = (P (a s) ^ J)⁻¹ := Real.rpow_neg hPs0.le J
      have h4 : C_far * (M_ord q * P (a s) / a s ^ q) = M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
        dsimp only [C_far]
        calc N_g * B * 𝒜 (a s) * P (a s) ^ (-(J + 1)) * (M_ord q * P (a s) / a s ^ q)
            = M_ord q * N_g * B * 𝒜 (a s) * (P (a s) ^ (-(J + 1)) * P (a s)) / a s ^ q := by ring
          _ = M_ord q * N_g * B * 𝒜 (a s) * (P (a s) ^ J)⁻¹ / a s ^ q := by rw [hP_cancel]
          _ = M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      linarith
    have hsplit_int : ∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ =
        (∫ t in E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) +
        (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) := by
      conv_lhs => rw [hE_union]
      exact setIntegral_union hE_disj hE_far_m hint_near hint_far
    have hPJ : P (a s) ≤ P (a s) ^ J := by
      conv_lhs => rw [← Real.rpow_one (P (a s))]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 hJ
    have hfar_P1 : M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ≤
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) :=
      div_le_div_of_nonneg_left (by have := hMo q; positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hPJ (pow_nonneg has0.le q))
    refine ⟨hint_E, hfar_int_bd, ?_⟩
    rw [hsplit_int]
    have hrhs : (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) * B * 𝒜 (a s) / (P (a s) * a s ^ q) =
        Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) +
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) := by ring
    linarith
  exact ⟨(hmain 0 0 le_rfl (by positivity)).1.mono' hvec_m (ae_of_all _ fun t => by simp), hmain⟩

/-- Global `C¹` positive extension of `Pstar` agreeing with `Pstar` on `[10, ∞)` and satisfying
`|Pext' x / Pext x| ≤ 1` everywhere on `ℝ` (for rescaling unnormalized inputs). -/
private lemma exists_Pstar_global_ext :
    ∃ (Pext Pext' : ℝ → ℝ),
      (∀ x, 10 ≤ x → Pext x = Pstar x) ∧
      (∀ x, 0 < Pext x) ∧
      (∀ x, HasDerivAt Pext (Pext' x) x) ∧
      (∀ x, |Pext' x / Pext x| ≤ 1) := by
  let d10 : ℝ := (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) / Pstar 10
  have hP10_0 : 0 < Pstar 10 := Pstar_pos (by norm_num)
  have hd10_bd : |d10| ≤ 1 := by
    have hP4 : (10 : ℝ) ^ 4 / 384 ≤ Pstar 10 := Pstar_ge_pow4 (by norm_num)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hP10_0]; nlinarith
  let Pext : ℝ → ℝ := fun x => if 10 ≤ x then Pstar x else Pstar 10 * Real.exp (d10 * (x - 10))
  let Pext' : ℝ → ℝ := fun x =>
    if 10 ≤ x then Pstar x * (1 / 2 + 1 / (2 * x)) + 1
    else Pstar 10 * Real.exp (d10 * (x - 10)) * d10
  refine ⟨Pext, Pext', fun x hx => by simp [Pext, hx],
    fun x => by by_cases hx : 10 ≤ x <;> simp [Pext, hx]; exact Pstar_pos (by linarith); positivity,
    fun x => ?_, fun x => ?_⟩
  · rcases lt_trichotomy x 10 with hx | rfl | hx
    · have h1 : HasDerivAt (fun y => Pstar 10 * Real.exp (d10 * (y - 10)))
          (Pstar 10 * (Real.exp (d10 * (x - 10)) * (d10 * 1))) x :=
        ((((hasDerivAt_id x).sub_const 10).const_mul d10).exp).const_mul (Pstar 10)
      have hev : Pext =ᶠ[𝓝 x] fun y => Pstar 10 * Real.exp (d10 * (y - 10)) := by
        filter_upwards [gt_mem_nhds hx] with y hy; simp [Pext, not_le.mpr hy]
      exact (h1.congr_of_eventuallyEq hev).congr_deriv (by simp [Pext', not_le.mpr hx]; ring)
    · have hright : HasDerivWithinAt Pext (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) (Ici 10) 10 :=
        (hasDerivAt_Pstar (by norm_num)).hasDerivWithinAt.congr
          (fun y hy => by simp [Pext, mem_Ici.mp hy]) (by simp [Pext])
      have hleft : HasDerivWithinAt Pext (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) (Iic 10) 10 := by
        have h1 : HasDerivAt (fun y => Pstar 10 * Real.exp (d10 * (y - 10)))
            (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) 10 :=
          (((((hasDerivAt_id' (10 : ℝ)).sub_const 10).const_mul d10).exp).const_mul (Pstar 10)).congr_deriv (by
            simp only [sub_self, mul_zero, Real.exp_zero, mul_one, d10]; field_simp [hP10_0.ne'])
        refine h1.hasDerivWithinAt.congr (fun y hy => ?_) (by simp [Pext])
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hlt
        · simp [Pext]
        · simp [Pext, not_le.mpr hlt]
      have hu := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      simpa [Pext'] using hu
    · have hev : Pext =ᶠ[𝓝 x] Pstar := by
        filter_upwards [lt_mem_nhds hx] with y hy; simp [Pext, le_of_lt hy]
      simpa [Pext', le_of_lt hx] using (hasDerivAt_Pstar (by linarith)).congr_of_eventuallyEq hev
  · by_cases hx : 10 ≤ x
    · simp only [Pext, Pext', hx, ↓reduceIte]
      have hPx0 : 0 < Pstar x := Pstar_pos (by linarith)
      have hP4 : x ^ 4 / 384 ≤ Pstar x := Pstar_ge_pow4 (by linarith)
      have h2x : 2 * x ≤ Pstar x := by
        have : 2 * x ≤ x ^ 4 / 384 := by nlinarith [sq_nonneg (x - 10), sq_nonneg x]
        linarith
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hPx0]
      have h1 : 1 / (2 * x) ≤ 1 / 20 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 1 ≤ Pstar x / 20 := by linarith
      have h3 : Pstar x * (1 / 2 + 1 / (2 * x)) ≤ Pstar x * (1 / 2 + 1 / 20) :=
        mul_le_mul_of_nonneg_left (by linarith) hPx0.le
      linarith
    · simp only [Pext, Pext', hx, ↓reduceIte]
      have he0 : Pstar 10 * Real.exp (d10 * (x - 10)) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ d10 he0]; exact hd10_bd

set_option maxHeartbeats 1500000 in
/-- Space-uniform version of `Wave2.modalpairv4_theorem`: the threshold `a₁ ≥ 2` is produced BEFORE
quantifying over `{𝒢 X 𝒳 𝒴}` so that `s`-dependent spaces share a single uniform `a₁`. -/
private lemma modalpairv4_uniform_spaces
    {p k Cv c_f C_A d_m cP CP C_b C_μ J : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hcf : 0 < c_f)
    (hCA : 0 ≤ C_A) (hdm : 0 ≤ d_m) (hcP : 0 < cP) (hCP : 0 < CP)
    (hCb : 0 ≤ C_b) (hCμ : 0 ≤ C_μ) (hJ : max 1 (p + 1) ≤ J) :
    let c_star : ℝ := c_f / 2
    let C_vel : ℝ := Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k * CP ^ p
    ∃ a₁ : ℝ, 2 ≤ a₁ ∧
      ∀ {𝒢 X 𝒳 𝒴 : Type*}
        [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
        [NormedAddCommGroup X] [NormedSpace ℂ X]
        [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
        [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴],
      ∀ (a₀ : ℝ), a₁ ≤ a₀ →
      ∀ (P : ℝ → ℝ), (∀ x, 1 ≤ x → 1 ≤ P x ∧ cP * Pstar x ≤ P x ∧ P x ≤ CP * Pstar x) →
      ∀ (𝒜 𝒜' : ℝ → ℝ),
        (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
      ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ (a b_par μ_par : ℝ → ℝ),
        (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
      ∀ (s : ℝ), s ∈ I →
        (0 ≤ μ_par s ∧ μ_par s ≤ 1) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          |b_par t - b_par s| ≤ C_b * |a t - a s| ∧
          |μ_par t - μ_par s| ≤ C_μ * μ_par s * |a t - a s|) →
      ∀ (B N_m : ℝ) (M_prep M_burn M_ord : ℕ → ℝ),
        0 ≤ B → 1 ≤ N_m → (∀ q, 0 ≤ M_prep q) → (∀ q, 0 ≤ M_burn q) → (∀ q, 0 ≤ M_ord q) →
      ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
        (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
      ∀ (ιG : 𝒢 →L[ℂ] 𝒳) (Cr : X →L[ℂ] 𝒳)
        (diffM : ℝ → 𝒳) (dM_prep Mu_prep : ℝ → 𝒢) (H_ts : ℝ → X),
        AEStronglyMeasurable diffM (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          diffM t =
            ((a t - a s : ℝ) : ℂ) • ιG (dM_prep t) +
            ((μ_par t - μ_par s : ℝ) : ℂ) • ιG (Mu_prep t) +
            Cr (H_ts t) ∧
          ‖dM_prep t‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) ∧
          ‖Mu_prep t‖ ≤ N_m * (1 + a s) ^ d_m * √(P (a s)) ∧
          ‖H_ts t‖ ≤ N_m * (1 + a s) ^ d_m * |b_par t - b_par s|) →
        (∀ t ∈ E, ‖diffM t‖ ≤ N_m * (1 + max (a s) (a t)) ^ d_m * Pstar (max (a s) (a t)) ^ 3) →
      ∀ (K_s : ℝ → 𝒳 →L[ℂ] 𝒴),
        AEStronglyMeasurable K_s volume →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          M_prep q / (P (a s) * a s ^ q)) →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) ≤
          M_burn q / a s ^ q) →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          M_ord q * P (a s) / a s ^ q) →
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • diffM t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
          IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
            ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
              ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
              B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
  intro c_star C_vel
  set η : ℝ := c_f / 2
  have hη : 0 < η := by positivity
  obtain ⟨a_abs, ha_abs1, habs⟩ := allpairv4_absorption hp hk hCv hη (J := J + 1) (by linarith [le_max_left 1 (p + 1)])
    (D := C_A + 4) (by linarith) (d := d_m + 2) (by linarith) hCP
  obtain ⟨a_lin, ha_lin⟩ := (tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2) (by norm_num)).eventually_ge_atTop (1 / cP)
    |>.exists_forall_of_atTop
  refine ⟨max (max a_abs 6) (max a_lin 2), (le_max_right _ _).trans (le_max_right _ _),
    fun {𝒢 X 𝒳 𝒴} _ _ _ _ _ _ _ _ a₀ ha₀ P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a b_par μ_par
      hac hlow hspeed s hs hμs hpar_near B N_m M_prep M_burn M_ord hB hNm hMp hMb hMo h hh_m hh_bd
      ιG Cr diffM dM_prep Mu_prep H_ts hdiff_m hsplit hcoarse K_s hKs_m hKp_int hKp_bd hKb_int hKb_bd
      hKo_int hKo_bd => ?_⟩
  have ha_abs_le : a_abs ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha₀
  have ha6_le : 6 ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha₀
  have ha_lin_le : a_lin ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha₀
  have ha2_le : 2 ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha₀
  have has_ge : a₀ ≤ a s := hlow s hs
  have has1 : 1 ≤ a s := by linarith
  have has0 : 0 < a s := by linarith
  obtain ⟨hPs1, hPs_lo, hPs_hi⟩ := hP (a s) has1
  have hPs0 : 0 < P (a s) := by linarith
  have h𝒜s0 : 0 < 𝒜 (a s) := h𝒜0 (a s)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set E_far : Set ℝ := E ∩ {t : ℝ | 1 < |a t - a s|}
  set E_near : Set ℝ := E ∩ {t : ℝ | |a t - a s| ≤ 1}
  have hE_far_m : MeasurableSet E_far := measurableSet_separated_subset hE hEI hcont_a s
  have hE_near_m : MeasurableSet E_near := by
    have heq : E_near = E \ E_far := by
      ext t; simp only [E_near, E_far, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => not_lt_of_ge h2 h.2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, not_lt.mp fun hlt => h2 ⟨h1, hlt⟩⟩⟩
    rw [heq]; exact hE.diff hE_far_m
  have hE_union : E = E_near ∪ E_far := by
    ext t; simp only [E_near, E_far, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ht => (le_or_gt |a t - a s| 1).elim (fun h1 => Or.inl ⟨ht, h1⟩) (fun h1 => Or.inr ⟨ht, h1⟩),
      fun h => h.elim And.left And.left⟩
  have hE_disj : Disjoint E_near E_far :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2.2)
  have hKs_sub_m := (hKs_m.comp_measurePreserving (Measure.measurePreserving_sub_left volume s)).restrict (s := E)
  have hvec_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t) (h t • diffM t)) (volume.restrict E) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝒳) (F := 𝒴)).continuous.comp_aestronglyMeasurable
      (hKs_sub_m.prodMk (hh_m.smul hdiff_m))
  have has_le_Ps : a s ≤ P (a s) := by
    have h1 := ha_lin (a s) (ha_lin_le.trans has_ge)
    rw [Real.rpow_one, div_le_div_iff₀ hcP has0] at h1
    have h2 : Real.exp (1 / 2 * a s) ≤ Pstar (a s) := by
      have hsq : 1 ≤ √(a s) := Real.one_le_sqrt.mpr has1
      rw [show (1 : ℝ) / 2 * a s = a s / 2 by ring]
      nlinarith [(Pstar_bounds has1).1, Real.exp_pos (a s / 2)]
    linarith [mul_le_mul_of_nonneg_left h2 hcP.le]
  have hPJ_ge : P (a s) ^ p * a s ≤ P (a s) ^ J :=
    (mul_le_mul_of_nonneg_left has_le_Ps (by positivity)).trans_eq
      (by rw [Real.rpow_add hPs0, Real.rpow_one]) |>.trans
      (Real.rpow_le_rpow_of_exponent_le hPs1 ((le_max_right 1 (p + 1)).trans hJ))
  set N_near : ℝ := Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m * B * 𝒜 (a s) * P (a s) ^ (-p)
  have hPstar_to_P : Pstar (a s) ^ (-p) ≤ CP ^ p * P (a s) ^ (-p) := by
    have h1 : P (a s) / CP ≤ Pstar (a s) := (div_le_iff₀ hCP).mpr (by linarith)
    calc Pstar (a s) ^ (-p) ≤ (P (a s) / CP) ^ (-p) := Real.rpow_le_rpow_of_nonpos (div_pos hPs0 hCP) h1 (by linarith)
      _ = CP ^ p * P (a s) ^ (-p) := by rw [Real.div_rpow hPs0.le hCP.le, Real.rpow_neg hCP.le, div_inv_eq_mul]; ring
  have hnear_norm : ∀ t ∈ E_near,
      ‖K_s (s - t) (h t • diffM t)‖ ≤
        N_near * |s - t| * (((1 + C_μ) * P (a s)) * ‖(K_s (s - t)).comp ιG‖ + C_b * ‖(K_s (s - t)).comp Cr‖) := by
    intro t ⟨htE, ht_near⟩
    obtain ⟨hsp, hdM, hMu, hH⟩ := hsplit t htE ht_near
    obtain ⟨hb_diff, hμ_diff⟩ := hpar_near t htE ht_near
    have hvel0 := modalpairv4_nearvelocity hp hk hCv ha2_le hI hac hlow hspeed hs (hEI htE) ht_near
    have hvel : |a t - a s| ≤ C_vel * a s ^ k * P (a s) ^ (-p) * |s - t| :=
      (hvel0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPstar_to_P (by positivity))
        (abs_nonneg _))).trans_eq (by dsimp only [C_vel]; ring)
    have hArat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) :=
      (amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hCA ht_near)) h𝒜s0.le)
    have hht : ‖h t‖ ≤ B * (Real.exp C_A * 𝒜 (a s)) := (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    have hsqP_le : √(P (a s)) ≤ P (a s) := by rw [Real.sqrt_le_left hPs0.le]; nlinarith
    have h1 : ‖K_s (s - t) (ιG (dM_prep t))‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ :=
      ((((K_s (s - t)).comp ιG).le_opNorm (dM_prep t)).trans (mul_le_mul_of_nonneg_left hdM (norm_nonneg _))).trans_eq (by ring)
    have h2 : ‖K_s (s - t) (ιG (Mu_prep t))‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ :=
      ((((K_s (s - t)).comp ιG).le_opNorm (Mu_prep t)).trans
        (mul_le_mul_of_nonneg_left (hMu.trans (mul_le_mul_of_nonneg_left hsqP_le (by positivity))) (norm_nonneg _))).trans_eq (by ring)
    have h3 : ‖K_s (s - t) (Cr (H_ts t))‖ ≤ N_m * (1 + a s) ^ d_m * |b_par t - b_par s| * ‖(K_s (s - t)).comp Cr‖ :=
      ((((K_s (s - t)).comp Cr).le_opNorm (H_ts t)).trans (mul_le_mul_of_nonneg_left hH (norm_nonneg _))).trans_eq (by ring)
    have hdiff_norm : ‖K_s (s - t) (diffM t)‖ ≤
        |a t - a s| * (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖) +
        |μ_par t - μ_par s| * (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖) +
        |b_par t - b_par s| * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖) := by
      rw [hsp, map_add, map_add, map_smul, map_smul]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))) (by linarith)
    have hμ_le : |μ_par t - μ_par s| ≤ C_μ * (C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) :=
      (hμ_diff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμs.2 hCμ) (abs_nonneg _))).trans_eq
        (by ring) |>.trans (mul_le_mul_of_nonneg_left hvel hCμ)
    have hsum_step : ‖K_s (s - t) (diffM t)‖ ≤
        (C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) * (N_m * (1 + a s) ^ d_m) *
          (((1 + C_μ) * P (a s)) * ‖(K_s (s - t)).comp ιG‖ + C_b * ‖(K_s (s - t)).comp Cr‖) := by
      have hb1 := mul_le_mul_of_nonneg_right hb_diff (by positivity : 0 ≤ N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)
      have hb2 := mul_le_mul_of_nonneg_right hvel (by positivity : 0 ≤ C_b * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖))
      have h1' := mul_le_mul_of_nonneg_right hvel (by positivity : 0 ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖)
      have h2' := mul_le_mul_of_nonneg_right hμ_le (by positivity : 0 ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖)
      have hcomb : ‖K_s (s - t) (diffM t)‖ ≤
          C_vel * a s ^ k * P (a s) ^ (-p) * |s - t| *
            (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ +
              C_μ * (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖) +
              C_b * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)) := by linarith
      exact hcomb.trans_eq (by ring)
    rw [map_smul, norm_smul]
    exact (mul_le_mul hht hsum_step (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [N_near]; ring)
  set C_far : ℝ := N_m * B * 𝒜 (a s) * P (a s) ^ (-(J + 1))
  have hfar_norm : ∀ t ∈ E_far,
      ‖K_s (s - t) (h t • diffM t)‖ ≤ C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by
    intro t ⟨htE, ht_far⟩
    have htI : t ∈ I := hEI htE
    have habs_st := habs a₀ ha_abs_le P (fun x hx => ⟨lt_of_lt_of_le one_pos (hP x hx).1, (hP x hx).2.2⟩)
      I a hI hac hlow hspeed s hs t htI (by rwa [abs_sub_comm])
    set A := max (a s) (a t)
    have hA6 : 6 ≤ A := le_trans (ha6_le.trans has_ge) (le_max_left _ _)
    have hA1 : 1 ≤ A := by linarith
    have hA0 : 0 < A := by linarith
    have hdiff_le_A : |a t - a s| ≤ A := by
      have hat_nn : 0 ≤ a t := le_trans (by linarith) (hlow t htI)
      rw [abs_le]; constructor <;> linarith [le_max_left (a s) (a t), le_max_right (a s) (a t)]
    have hArat : 𝒜 (a t) ≤ Real.exp (C_A * A) * 𝒜 (a s) :=
      (amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff_le_A hCA)) h𝒜s0.le)
    have hPstar3 : Pstar A ^ 3 ≤ (1 + A) ^ (2 : ℝ) * Real.exp (4 * A) := by
      have hsq : √A ^ 3 ≤ (1 + A) ^ 2 := by
        have hsq_le : √A ≤ 1 + A := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        calc √A ^ 3 = (√A * √A) * √A := by ring
          _ = A * √A := by rw [Real.mul_self_sqrt hA0.le]
          _ ≤ (1 + A) * (1 + A) := mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by linarith)
          _ = (1 + A) ^ 2 := by ring
      have h64 : (64 : ℝ) ≤ Real.exp (5 / 2 * A) := by
        have h2 : (1 + 5 / 2 * A / 2) ^ 2 ≤ Real.exp (5 / 2 * A) := by
          have := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (5 / 2 * A / 2)) 2
          calc (1 + 5 / 2 * A / 2) ^ 2 = (5 / 2 * A / 2 + 1) ^ 2 := by ring
            _ ≤ Real.exp (5 / 2 * A / 2) ^ 2 := this
            _ = Real.exp (5 / 2 * A) := by rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith
      calc Pstar A ^ 3 ≤ (4 * √A * Real.exp (A / 2)) ^ 3 := pow_le_pow_left₀ (Pstar_pos hA0).le (Pstar_bounds hA1).2 3
        _ = 64 * √A ^ 3 * Real.exp (3 / 2 * A) := by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (5 / 2 * A) * (1 + A) ^ 2 * Real.exp (3 / 2 * A) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h64 hsq (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = (1 + A) ^ (2 : ℝ) * Real.exp (4 * A) := by
            rw [show (1 + A) ^ (2 : ℝ) = (1 + A) ^ 2 by norm_cast, mul_right_comm, ← Real.exp_add,
              show 5 / 2 * A + 3 / 2 * A = 4 * A by ring]; ring
    have hprod_abs : (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A) ≤
        P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|) := by
      have hprod_le : (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A) ≤
          (1 + A) ^ (d_m + 2) * Real.exp ((C_A + 4) * A) := by
        calc (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)
            ≤ (1 + A) ^ d_m * ((1 + A) ^ (2 : ℝ) * Real.exp (4 * A)) * Real.exp (C_A * A) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPstar3 (by positivity)) (Real.exp_pos _).le
          _ = ((1 + A) ^ d_m * (1 + A) ^ (2 : ℝ)) * (Real.exp (C_A * A) * Real.exp (4 * A)) := by ring
          _ = (1 + A) ^ (d_m + 2) * Real.exp ((C_A + 4) * A) := by
              rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + A), ← Real.exp_add,
                show C_A * A + 4 * A = (C_A + 4) * A by ring]
      have h1 : Real.exp (-η * a s * |s - t|) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) ≤
          P (a s) ^ (-(J + 1)) :=
        ((mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans_eq (by ring)).trans habs_st
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (η * a s * |s - t|)).le
      have hcancel : Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|) = 1 := by
        rw [← Real.exp_add]; simp [neg_mul]
      calc (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)
          = (Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|)) *
              ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) := by rw [hcancel, one_mul]
        _ = Real.exp (-η * a s * |s - t|) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) *
              Real.exp (η * a s * |s - t|) := by ring
        _ ≤ P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|) := h2
    rw [map_smul, norm_smul]
    have h1 := ((K_s (s - t)).le_opNorm (diffM t)).trans (mul_le_mul_of_nonneg_left (hcoarse t htE) (norm_nonneg _))
    have h2 := (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    calc ‖h t‖ * ‖K_s (s - t) (diffM t)‖
        ≤ (B * (Real.exp (C_A * A) * 𝒜 (a s))) * (‖K_s (s - t)‖ * (N_m * (1 + A) ^ d_m * Pstar A ^ 3)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = (N_m * B * 𝒜 (a s)) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) * ‖K_s (s - t)‖ := by ring
      _ ≤ (N_m * B * 𝒜 (a s)) * (P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|)) * ‖K_s (s - t)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_abs (by positivity)) (norm_nonneg _)
      _ = C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by dsimp only [C_far]; ring
  have hmain : ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
      IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
      (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
      (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
        (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
          B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
    intro q σ hσ0 hσlt
    have hw_cont : Continuous (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|)) := by fun_prop
    have hwnorm_m := hw_cont.aestronglyMeasurable.mul hvec_m.norm
    have hKp1_shift := (hKp_int (q + 1)).comp_sub_left s
    have hKb1_shift := (hKb_int (q + 1)).comp_sub_left s
    have hKo_shift := (hKo_int q).comp_sub_left s
    set dom_near : ℝ → ℝ := fun t =>
      N_near * ((1 + C_μ) * P (a s)) * (|s - t| ^ (q + 1) * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) +
      N_near * C_b * (|s - t| ^ (q + 1) * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp Cr‖)
    have hdom_near_int : Integrable dom_near volume := (hKp1_shift.const_mul _).add (hKb1_shift.const_mul _)
    have hnear_pt : ∀ t ∈ E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤ dom_near t := fun t ht => by
      have hexp : Real.exp (σ * a s * |s - t|) ≤ Real.exp (c_f * a s * |s - t|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [c_star] at hσlt; linarith) has0.le) (abs_nonneg _))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (hnear_norm t ht) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [dom_near]; rw [pow_succ]; ring)
    have hfar_pt : ∀ t ∈ E_far,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
          C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) := fun t ht => by
      have hexp : Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|) ≤ Real.exp (c_f * a s * |s - t|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show σ + η ≤ c_f by dsimp only [η, c_star] at *; linarith) has0.le) (abs_nonneg (s - t))
          linarith)
      calc |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖
          ≤ |s - t| ^ q * Real.exp (σ * a s * |s - t|) * (C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left (hfar_norm t ht) (by positivity)
        _ = C_far * (|s - t| ^ q * (Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|)) * ‖K_s (s - t)‖) := by ring
        _ ≤ C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)) (by positivity)
    have hint_near : IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E_near volume :=
      hdom_near_int.integrableOn.mono' (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_near_m).mpr (ae_of_all _ fun t ht => by rw [Real.norm_of_nonneg (by positivity)]; exact hnear_pt t ht))
    have hint_far : IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E_far volume :=
      (hKo_shift.const_mul C_far).integrableOn.mono' (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_far_m).mpr (ae_of_all _ fun t ht => by rw [Real.norm_of_nonneg (by positivity)]; exact hfar_pt t ht))
    have hint_E : IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E volume := by
      rw [hE_union]; exact hint_near.union hint_far
    have hnear_int_bd : ∫ t in E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
        Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
      have h1 := setIntegral_mono_on hint_near hdom_near_int.integrableOn hE_near_m hnear_pt
      have h2 := setIntegral_le_integral (s := E_near) hdom_near_int
        (ae_of_all _ fun _ => by dsimp only [dom_near]; positivity)
      have hdom_eval : ∫ t : ℝ, dom_near t =
          N_near * ((1 + C_μ) * P (a s)) * (∫ τ : ℝ, |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) +
          N_near * C_b * (∫ τ : ℝ, |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) := by
        dsimp only [dom_near]
        rw [integral_add (hKp1_shift.const_mul _) (hKb1_shift.const_mul _), integral_const_mul, integral_const_mul,
          integral_sub_left_eq_self (fun τ : ℝ => |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume s,
          integral_sub_left_eq_self (fun τ : ℝ => |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) volume s]
      have h3 : ∫ t : ℝ, dom_near t ≤
          N_near * ((1 + C_μ) * P (a s)) * (M_prep (q + 1) / (P (a s) * a s ^ (q + 1))) +
          N_near * C_b * (M_burn (q + 1) / a s ^ (q + 1)) := by
        rw [hdom_eval]
        exact add_le_add (mul_le_mul_of_nonneg_left (hKp_bd (q + 1)) (by positivity))
          (mul_le_mul_of_nonneg_left (hKb_bd (q + 1)) (by positivity))
      have h4 : N_near * ((1 + C_μ) * P (a s)) * (M_prep (q + 1) / (P (a s) * a s ^ (q + 1))) +
            N_near * C_b * (M_burn (q + 1) / a s ^ (q + 1)) =
          Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
            ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
        dsimp only [N_near]; rw [Real.rpow_neg hPs0.le]
        have hPp : P (a s) ^ p ≠ 0 := (Real.rpow_pos_of_pos hPs0 p).ne'
        have haq1 : a s ^ (q + 1) ≠ 0 := (pow_pos has0 (q + 1)).ne'
        field_simp [hPs0.ne', hPp, haq1]
      linarith
    have hfar_int_bd : ∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
      have h1 := setIntegral_mono_on hint_far (hKo_shift.const_mul C_far).integrableOn hE_far_m hfar_pt
      have h2 := (setIntegral_le_integral (s := E_far) (hKo_shift.const_mul C_far)
        (ae_of_all _ fun _ => by positivity)).trans_eq
        (by rw [integral_const_mul, integral_sub_left_eq_self
          (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume s])
      have h3 := mul_le_mul_of_nonneg_left (hKo_bd q) (by positivity : 0 ≤ C_far)
      have hP_cancel : P (a s) ^ (-(J + 1)) * P (a s) = (P (a s) ^ J)⁻¹ := by
        calc P (a s) ^ (-(J + 1)) * P (a s) = P (a s) ^ (-(J + 1)) * P (a s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = P (a s) ^ (-(J + 1) + 1) := (Real.rpow_add hPs0 _ _).symm
          _ = P (a s) ^ (-J) := by congr 1; ring
          _ = (P (a s) ^ J)⁻¹ := Real.rpow_neg hPs0.le J
      have h4 : C_far * (M_ord q * P (a s) / a s ^ q) = M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
        dsimp only [C_far]
        calc N_m * B * 𝒜 (a s) * P (a s) ^ (-(J + 1)) * (M_ord q * P (a s) / a s ^ q)
            = M_ord q * N_m * B * 𝒜 (a s) * (P (a s) ^ (-(J + 1)) * P (a s)) / a s ^ q := by ring
          _ = M_ord q * N_m * B * 𝒜 (a s) * (P (a s) ^ J)⁻¹ / a s ^ q := by rw [hP_cancel]
          _ = M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      linarith
    have hfar_absorbed : M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ≤
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
      have hden : P (a s) ^ p * a s ^ (q + 1) ≤ P (a s) ^ J * a s ^ q := by
        rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right hPJ_ge (pow_nonneg has0.le q)]
      exact div_le_div_of_nonneg_left (by have := hMo q; positivity) (by positivity) hden
    have hsplit_int : ∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ =
        (∫ t in E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) +
        (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) := by
      conv_lhs => rw [hE_union]
      exact setIntegral_union hE_disj hE_far_m hint_near hint_far
    refine ⟨hint_E, hfar_int_bd, ?_⟩
    rw [hsplit_int]
    have hrhs : (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
          B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) =
        Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) +
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by ring
    linarith
  exact ⟨(hmain 0 0 le_rfl (by positivity)).1.mono' hvec_m (ae_of_all _ fun t => by simp), hmain⟩

set_option maxHeartbeats 2500000 in
/-- **Theorem `allpairv4:theorem` (Constructed-family headline theorem, `paper.txt` lines
20632–20763)**:
For every fixed `M > 0`, `0 < c₁ ≤ c₂`, `N₀ ≥ pocketN0`, admissible pin weight `ω`, slow-path speed
exponents `p > 0, k ≥ 0, Cv > 0`, amplitude log-derivative bound `C_A ≥ 0`, and separated-pair power
`J ≥ 1`, there exists a diffusivity threshold `ε₀ > 0` such that for every `ν` with
`1 < ν⁻¹ < 1 + ε₀`, there exist uniform constants `c_star > 0`, `a₁ ≥ 10`, `N_c : ℕ → ℝ` (`> 0`),
and `D_c : ℕ` such that:
1. **Unconditional monomial admissibility (`allpairv4:monomial`)**: every monomial
   `a_val ↦ P_*(a_val)^r * μ(β(a_val))^m * a_val^n` (`r, m, n ∈ ℝ`) is strictly positive and `C¹`
   on `[a_mon, ∞)` with `|∂_a log 𝒜| ≤ (5/3)|r| + (25/9)|m| + (11/9)|n|`.
2. For EVERY locally AC slow profile path `a : I → [a₀, ∞)` (`a₀ ≥ a₁`, `I` order-connected)
   satisfying `|a' t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)` a.e. on `I`, EVERY measurable `E ⊆ I`,
   EVERY admissible `C¹` amplitude `𝒜 > 0` with `|𝒜'/𝒜| ≤ C_A`, EVERY measurable `h : ℝ → ℂ` with
   `‖h t‖ ≤ B * 𝒜 (a t)` (`B ≥ 0`), EVERY `s ∈ I`, EVERY frozen kernel `K_s` among the ACTUAL
   reduced kernel `Actual.Kord` (at rate `P_s`) and full artificial kernel `Actual.KordFull` (at
   every admissible rate `ϖ ∈ [c₁ P_s, c₂ P_s]` with `2 a_s ≤ ϖ`), and ALL NINE normalized actual
   physical sources (`Actual.normVecDFa/DG/FaDot/DMS/DMA/DWS/DWA/MS/MA`):
   - `t ↦ K_s (s - t) (h t • g(β(a s), β(a t)))` is Bochner integrable on `E`,
   - for every `q : ℕ` and `0 ≤ σ < c_star`:
     - separated-pair bound (`allpairv4:far`):
       `∫_{E ∩ {|a t - a s| > 1}} |s - t|^q e^{σ a_s |s - t|} ‖K_s(s-t)(h t • g t)‖ ≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) / (P_s^J a_s^q)`,
     - full bound (`allpairv4:convolution`):
       `∫_E |s - t|^q e^{σ a_s |s - t|} ‖K_s(s-t)(h t • g t)‖ ≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) / (P_s a_s^q)`.

Existential binders: strictly constants (`ε₀, c_star, a₁, N_c, D_c`, `a_mon`) and proofs (`hν1, hν2`).
The only hypotheses beyond parameter ranges are the paper's conditional path/amplitude hypotheses. -/
theorem allpairv4_theorem_actual (hF : ColdFamily K K')
    {M c₁ c₂ N₀ p k Cv C_A J : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hN₀ : pocketN0 ≤ N₀)
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hJ : 1 ≤ J)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ (c_star a₁ : ℝ) (N_c : ℕ → ℝ) (D_c : ℕ),
          0 < c_star ∧ 10 ≤ a₁ ∧ (∀ q, 0 < N_c q) ∧
          -- (A) Unconditional `allpairv4:monomial` admissibility for all `(r, m, n : ℝ)`
          (∀ r m n : ℝ,
            let C_mon : ℝ := (5 / 3) * |r| + (25 / 9) * |m| + (11 / 9) * |n|
            ∃ a_mon : ℝ, 10 ≤ a_mon ∧
              ∀ x ≥ a_mon,
                let A_mon := fun y => Pstar y ^ r * famMu K K' ν (betaOfA K K' ν y) ^ m * y ^ n
                0 < A_mon x ∧ DifferentiableAt ℝ A_mon x ∧ |deriv A_mon x / A_mon x| ≤ C_mon) ∧
          -- (B) All-pair frozen convolution bounds for all 9 actual normalized sources & both kernels
          ∀ (a₀ : ℝ), a₁ ≤ a₀ →
          ∀ (𝒜 𝒜' : ℝ → ℝ),
            (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
          ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
          ∀ (a : ℝ → ℝ),
            (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
            (∀ t ∈ I, a₀ ≤ a t) →
            (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
          ∀ (s : ℝ), s ∈ I →
          ∀ (B : ℝ), 0 ≤ B →
          ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
            (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
            let βs := betaOfA K K' ν (a s)
            let βt := fun t => betaOfA K K' ν (a t)
            let Ps := Pstar (a s)
            let AllNine (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M) : Prop :=
              let OneSrc (g : ℝ → X2Space (famA K K' ν βs)) : Prop :=
                IntegrableOn (fun t => K_s (s - t) (h t • g t)) E volume ∧
                ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
                  IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
                    ‖K_s (s - t) (h t • g t)‖) E volume ∧
                  (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
                  (∫ t in E,
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps * a s ^ q)
              OneSrc (fun t => normVecDFa K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDG K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecFaDot K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDMS K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDMA K K' ν N₀ βs (βt t)) ∧
              OneSrc (fun t => normVecDWS K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDWA K K' ν N₀ βs (βt t)) ∧
              OneSrc (fun t => normVecMS K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecMA K K' ν N₀ βs (βt t))
            2 * a s ≤ Ps ∧
            AllNine (Kord K K' ν βs M ω (famP K K' ν βs)) ∧
            ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
              AllNine (KordFull K K' ν βs M ω ϖ) := by
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    allpair_kernels_bundle hF (H := 6) (J_g := 3) hM0 le_rfl (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, hasrc10, hasrc_eq,
      hmono_a, hleft_inv, hmono_inv, hbeta_ge, _, _, hsrc_path⟩ :=
    actual_sources_path_bundle hF hν1 hν2 hN₀
  obtain ⟨c_f, C_k, D_k, β_k, hcf0, _, hCk0, hβk0, hker⟩ := hker_Kg hKout0
  obtain ⟨a_ap, haap1, hap_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 hCA hdg0 (CP := 1) one_pos hJ
  let β_hi : ℝ := max β_k β_src
  let a_hi : ℝ := famA K K' ν β_hi
  have hasrc_le_ahi : a_src ≤ a_hi := by
    rw [← hasrc_eq]
    exact hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right β_k β_src)) (le_max_right β_k β_src)
  let a₁ : ℝ := max (max a_ap a_hi) 10
  let D_c : ℕ := D_k + Nat.ceil d_g
  let N_c : ℕ → ℝ := fun q => (Real.exp C_A + 1) * C_k q * N_g
  have hNc0 : ∀ q, 0 < N_c q := fun q => by have := hCk0 q; positivity
  refine ⟨hν1, hν2, c_f / 2, a₁, N_c, D_c, by positivity, le_max_right _ _, hNc0, ?_, ?_⟩
  · -- (A) Unconditional `allpairv4:monomial`
    intro r m n
    obtain ⟨a_mon, hamon10, 𝒜_ext, 𝒜_ext', hext_eq, hext_pos, hext_d, hext_bd⟩ :=
      monomial_admissible_actual hF hν1 hν2.le r m n
    refine ⟨a_mon + 1, by linarith, fun x hx => ?_⟩
    have hx_gt : a_mon < x := by linarith
    have hev : (fun y => Pstar y ^ r * famMu K K' ν (betaOfA K K' ν y) ^ m * y ^ n) =ᶠ[𝓝 x] 𝒜_ext := by
      filter_upwards [lt_mem_nhds hx_gt] with y hy; exact (hext_eq y hy.le).symm
    have hd := (hext_d x).congr_of_eventuallyEq hev
    dsimp only
    rw [hd.deriv, ← hext_eq x hx_gt.le]
    exact ⟨hext_pos x, hd.differentiableAt, hext_bd x⟩
  · -- (B) All 9 actual normalized sources & both frozen kernels
    intro a₀ ha₀ 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs B hB h hh_m hh_bd
    have ha_ap_le : a_ap ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha₀
    have ha_hi_le : a_hi ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha₀
    have ha_src_le : a_src ≤ a₀ := hasrc_le_ahi.trans ha_hi_le
    have hlow_src : ∀ t ∈ I, a_src ≤ a t := fun t ht => ha_src_le.trans (hlow t ht)
    have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
    set βs := betaOfA K K' ν (a s)
    set βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
    set Ps := Pstar (a s)
    obtain ⟨hβs_src, hfas_eq, hfps_eq, _, _⟩ := hbeta_ge (a s) (hlow_src s hs)
    have hβs_k : β_k ≤ βs := by
      have h1 : β_hi = betaOfA K K' ν a_hi := (hleft_inv β_hi (le_max_right _ _)).symm
      exact (le_max_left _ _).trans (h1.trans_le (hmono_inv.monotoneOn hasrc_le_ahi (hlow_src s hs)
        (ha_hi_le.trans (hlow s hs))))
    obtain ⟨_, _, h2aP, hKord_m, hKord_mom, hKordFull_all⟩ := hker βs hβs_k
    obtain ⟨sDFa, sDG, sFd, sDMS, sDMA, sDWS, sDWA, sMS, sMA, _, _, _, _, _⟩ :=
      hsrc_path hE hEI hcont_a hlow_src s hs
    have hPstar_ok : ∀ x, 1 ≤ x → 1 ≤ Pstar x ∧ Pstar x ≤ 1 * Pstar x := fun x hx => by
      rw [one_mul]
      have h1 := (Pstar_bounds hx).1
      have h2 : (1 : ℝ) ≤ √x := Real.one_le_sqrt.mpr hx
      have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
      exact ⟨by nlinarith, le_rfl⟩
    have h1as : 1 ≤ 1 + a s := by linarith [hasrc10.trans (hlow_src s hs)]
    have hpow_le : (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_c := by
      have hd_ceil : (1 + a s) ^ d_g ≤ (1 + a s) ^ (Nat.ceil d_g : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil d_g)
      rw [Real.rpow_natCast] at hd_ceil
      calc (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_k * (1 + a s) ^ Nat.ceil d_g :=
            mul_le_mul_of_nonneg_left hd_ceil (by positivity)
        _ = (1 + a s) ^ D_c := (pow_add _ _ _).symm
    have hpow_k : (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c := pow_le_pow_right₀ h1as (Nat.le_add_right _ _)
    have hrun_kernel : ∀ (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
        AEStronglyMeasurable K_s volume →
        (∀ q : ℕ,
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
            (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
            (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
        ∀ (g : ℝ → X2Space (famA K K' ν βs)) (gp : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout),
          (AEStronglyMeasurable g (volume.restrict E) ∧
           (∀ t ∈ E, |a t - a s| ≤ 1 → g t = embG K K' ν βs 6 3 Kout (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) ∧
           (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g)) →
          IntegrableOn (fun t => K_s (s - t) (h t • g t)) E volume ∧
          ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
            IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E volume ∧
            (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
              N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
            (∫ t in E,
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
              N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps * a s ^ q) := by
      intro K_s hKs_m hKs_mom g gp ⟨hg_m, hg_n, hg_o⟩
      obtain ⟨hboch, hres⟩ := hap_all a₀ ha_ap_le Pstar hPstar_ok 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI
        a hac hlow hspeed s hs B N_g (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k)
        hB hNg1 (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        h hh_m hh_bd (embG K K' ν βs 6 3 Kout) g gp hg_m hg_n hg_o K_s hKs_m
        (fun q => (hKs_mom q).1) (fun q => (hKs_mom q).2.1) (fun q => (hKs_mom q).2.2.1) (fun q => (hKs_mom q).2.2.2)
      refine ⟨hboch, fun q σ hσ0 hσlt => ?_⟩
      obtain ⟨hi, hfar, hfull⟩ := hres q σ hσ0 hσlt
      have hck0 := hCk0 q
      have hAs0 := h𝒜0 (a s)
      have has0' : 0 < a s := by linarith [hasrc10.trans (hlow_src s hs)]
      have hPs0' : 0 < Ps := Pstar_pos has0'
      have hden0 : 0 ≤ Ps ^ J * a s ^ q := by positivity
      have hden1 : 0 ≤ Ps * a s ^ q := by positivity
      refine ⟨hi, hfar.trans ?_, hfull.trans ?_⟩
      · refine div_le_div_of_nonneg_right ?_ hden0
        have hcoef : C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
          dsimp only [N_c]
          have he1 : (1 : ℝ) ≤ Real.exp C_A + 1 := by linarith [Real.exp_pos C_A]
          calc C_k q * (1 + a s) ^ D_k * N_g = (1 * C_k q * N_g) * (1 + a s) ^ D_k := by ring
            _ ≤ ((Real.exp C_A + 1) * C_k q * N_g) * (1 + a s) ^ D_c :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1 hck0.le) (by linarith))
                  hpow_k (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
      · refine div_le_div_of_nonneg_right ?_ hden1
        have hcoef : Real.exp C_A * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
            C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
          dsimp only [N_c]
          have h1 : Real.exp C_A * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g ≤
              Real.exp C_A * C_k q * N_g * (1 + a s) ^ D_c := by
            calc Real.exp C_A * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g
                = (Real.exp C_A * C_k q * N_g) * ((1 + a s) ^ D_k * (1 + a s) ^ d_g) := by ring
              _ ≤ (Real.exp C_A * C_k q * N_g) * (1 + a s) ^ D_c :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
          have h2 : C_k q * (1 + a s) ^ D_k * N_g ≤ C_k q * N_g * (1 + a s) ^ D_c := by
            calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
              _ ≤ (C_k q * N_g) * (1 + a s) ^ D_c := mul_le_mul_of_nonneg_left hpow_k (by positivity)
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
    have htr_prep : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
        a₁ = a₂ → P₁ = P₂ →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / (P₁ * a₁ ^ q)) →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / (P₂ * a₂ ^ q)) := by
      rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
    have htr_ord : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
        a₁ = a₂ → P₁ = P₂ →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k * P₁ / a₁ ^ q) →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k * P₂ / a₂ ^ q) := by
      rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
    rw [hfas_eq, hfps_eq] at h2aP
    refine ⟨h2aP, ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
    · have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
            (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) ≤
            (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
        let hq := hKord_mom q
        let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
        let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
        ⟨h1.1, h1.2, h2.1, h2.2⟩
      exact ⟨hrun_kernel _ hKord_m hKm _ _ sDFa, hrun_kernel _ hKord_m hKm _ _ sDG,
        hrun_kernel _ hKord_m hKm _ _ sFd, hrun_kernel _ hKord_m hKm _ _ sDMS,
        hrun_kernel _ hKord_m hKm _ _ sDMA, hrun_kernel _ hKord_m hKm _ _ sDWS,
        hrun_kernel _ hKord_m hKm _ _ sDWA, hrun_kernel _ hKord_m hKm _ _ sMS,
        hrun_kernel _ hKord_m hKm _ _ sMA⟩
    · obtain ⟨hKF_m, hKF_mom⟩ := hKordFull_all ϖ (by rwa [hfas_eq]) (by rwa [hfps_eq]) (by rwa [hfps_eq])
      have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
            (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖KordFull K K' ν βs M ω ϖ τ‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖KordFull K K' ν βs M ω ϖ τ‖) ≤
            (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
        let hq := hKF_mom q
        let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
        let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
        ⟨h1.1, h1.2, h2.1, h2.2⟩
      exact ⟨hrun_kernel _ hKF_m hKm _ _ sDFa, hrun_kernel _ hKF_m hKm _ _ sDG,
        hrun_kernel _ hKF_m hKm _ _ sFd, hrun_kernel _ hKF_m hKm _ _ sDMS,
        hrun_kernel _ hKF_m hKm _ _ sDMA, hrun_kernel _ hKF_m hKm _ _ sDWS,
        hrun_kernel _ hKF_m hKm _ _ sDWA, hrun_kernel _ hKF_m hKm _ _ sMS,
        hrun_kernel _ hKF_m hKm _ _ sMA⟩

set_option maxHeartbeats 2500000 in
/-- **Corollary `allpairv4:unnormalized` (Constructed-family headline theorem, `paper.txt` lines
20765–20794)**:
All three rows of the paper's unnormalized convolution table simultaneously (all 9 actual
unnormalized sources: Row 1 `srcVecMS, srcVecMA`; Row 2 `srcVecDMS, srcVecDMA, srcVecDWS, srcVecDWA`;
Row 3 `srcVecDFa, srcVecDG, srcVecFaDot`) for BOTH the actual reduced frozen kernel `Actual.Kord`
(at rate `P_s`) and the full artificial frozen kernel `Actual.KordFull` (at every admissible rate
`ϖ ∈ [c₁ P_s, c₂ P_s]` with `2 a_s ≤ ϖ`), including Bochner integrability on every measurable
`E ⊆ I` and separated-pair `P_s^{-J} / a_s^q` bounds for every fixed `J ≥ 1`:
- Row 1 (`M_s`, `M_amp`): `≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) / (√P_s * a_s^q)`.
- Row 2 (`DM_s`, `DM_amp`, `Dφ̇_s`, `Dφ̇_amp`): `≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) / a_s^q`.
- Row 3 (`DF_a`, `DG`, `Ḟ_a`): `≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) P_s / a_s^q`.

Existential binders: strictly constants (`ε₀, c_star, a₁, N_c, D_c`) and proofs (`hν1, hν2`). -/
theorem allpairv4_unnormalized_actual (hF : ColdFamily K K')
    {M c₁ c₂ N₀ p k Cv C_A J : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hN₀ : pocketN0 ≤ N₀)
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hJ : 1 ≤ J)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ (c_star a₁ : ℝ) (N_c : ℕ → ℝ) (D_c : ℕ),
          0 < c_star ∧ 10 ≤ a₁ ∧ (∀ q, 0 < N_c q) ∧
          ∀ (a₀ : ℝ), a₁ ≤ a₀ →
          ∀ (𝒜 𝒜' : ℝ → ℝ),
            (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
          ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
          ∀ (a : ℝ → ℝ),
            (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
            (∀ t ∈ I, a₀ ≤ a t) →
            (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
          ∀ (s : ℝ), s ∈ I →
          ∀ (B : ℝ), 0 ≤ B →
          ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
            (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
            let βs := betaOfA K K' ν (a s)
            let βt := fun t => betaOfA K K' ν (a t)
            let Ps := Pstar (a s)
            let AllRows (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M) : Prop :=
              let Row (u : ℝ → X2Space (famA K K' ν βs)) (scale : ℝ) : Prop :=
                IntegrableOn (fun t => K_s (s - t) (h t • u t)) E volume ∧
                ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
                  IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
                    ‖K_s (s - t) (h t • u t)‖) E volume ∧
                  (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
                  (∫ t in E,
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q
              -- Row 1: `M_s`, `M_amp` (`1 / √P_s`)
              Row (fun t => srcVecMS K K' ν βs (βt t)) (√Ps)⁻¹ ∧
              Row (fun t => srcVecMA K K' ν N₀ βs (βt t)) (√Ps)⁻¹ ∧
              -- Row 2: `DM_s`, `DM_amp`, `Dφ̇_s`, `Dφ̇_amp` (`1`)
              Row (fun t => srcVecDMS K K' ν βs (βt t)) 1 ∧
              Row (fun t => srcVecDMA K K' ν N₀ βs (βt t)) 1 ∧
              Row (fun t => srcVecDWS K K' ν βs (βt t)) 1 ∧
              Row (fun t => srcVecDWA K K' ν N₀ βs (βt t)) 1 ∧
              -- Row 3: `DF_a`, `DG`, `Ḟ_a` (`P_s`)
              Row (fun t => srcVecDFa K K' ν βs (βt t)) Ps ∧
              Row (fun t => srcVecDG K K' ν βs (βt t)) Ps ∧
              Row (fun t => srcVecFaDot K K' ν βs (βt t)) Ps
            2 * a s ≤ Ps ∧
            AllRows (Kord K K' ν βs M ω (famP K K' ν βs)) ∧
            ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
              AllRows (KordFull K K' ν βs M ω ϖ) := by
  obtain ⟨Pext, Pext', hPext_eq, hPext_pos, hPext_d, hPext_bd⟩ := exists_Pstar_global_ext
  have hPext_cont : Continuous Pext := continuous_iff_continuousAt.mpr fun x => (hPext_d x).continuousAt
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    allpair_kernels_bundle hF (H := 6) (J_g := 3) hM0 le_rfl (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, hasrc10, hasrc_eq,
      hmono_a, hleft_inv, hmono_inv, hbeta_ge, _, _, hsrc_path⟩ :=
    actual_sources_path_bundle hF hν1 hν2 hN₀
  obtain ⟨c_f, C_k, D_k, β_k, hcf0, _, hCk0, hβk0, hker⟩ := hker_Kg hKout0
  obtain ⟨a_r1, har1, hr1_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 (C_A := C_A + 1 / 2) (by linarith) hdg0 (CP := 1) one_pos (J := J + 1 / 2) (by linarith)
  obtain ⟨a_r2, har2, hr2_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 (C_A := C_A + 1) (by linarith) hdg0 (CP := 1) one_pos (J := J + 1) (by linarith)
  obtain ⟨a_r3, har3, hr3_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 (C_A := C_A + 2) (by linarith) hdg0 (CP := 1) one_pos (J := J + 2) (by linarith)
  let β_hi : ℝ := max β_k β_src
  let a_hi : ℝ := famA K K' ν β_hi
  have hasrc_le_ahi : a_src ≤ a_hi := by
    rw [← hasrc_eq]
    exact hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right β_k β_src)) (le_max_right β_k β_src)
  let a₁ : ℝ := max (max (max a_r1 a_r2) (max a_r3 a_hi)) 10
  let D_c : ℕ := D_k + Nat.ceil d_g
  let N_c : ℕ → ℝ := fun q => (Real.exp (C_A + 2) + 1) * C_k q * N_g
  have hNc0 : ∀ q, 0 < N_c q := fun q => by have := hCk0 q; positivity
  refine ⟨hν1, hν2, c_f / 2, a₁, N_c, D_c, by positivity, le_max_right _ _, hNc0, ?_⟩
  intro a₀ ha₀ 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs B hB h hh_m hh_bd
  have ha_r1_le : a_r1 ≤ a₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha₀
  have ha_r2_le : a_r2 ≤ a₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha₀
  have ha_r3_le : a_r3 ≤ a₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha₀
  have ha_hi_le : a_hi ≤ a₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha₀
  have ha10_le : 10 ≤ a₀ := (le_max_right _ _).trans ha₀
  have ha_src_le : a_src ≤ a₀ := hasrc_le_ahi.trans ha_hi_le
  have hlow_src : ∀ t ∈ I, a_src ≤ a t := fun t ht => ha_src_le.trans (hlow t ht)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set βs := betaOfA K K' ν (a s)
  set βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
  set Ps := Pstar (a s)
  have has10 : 10 ≤ a s := ha10_le.trans (hlow s hs)
  have has0 : 0 < a s := by linarith
  have hPs0 : 0 < Ps := Pstar_pos has0
  obtain ⟨hβs_src, hfas_eq, hfps_eq, _, _⟩ := hbeta_ge (a s) (hlow_src s hs)
  have hβs_k : β_k ≤ βs := by
    have h1 : β_hi = betaOfA K K' ν a_hi := (hleft_inv β_hi (le_max_right _ _)).symm
    exact (le_max_left _ _).trans (h1.trans_le (hmono_inv.monotoneOn hasrc_le_ahi (hlow_src s hs)
      (ha_hi_le.trans (hlow s hs))))
  obtain ⟨_, _, h2aP, hKord_m, hKord_mom, hKordFull_all⟩ := hker βs hβs_k
  obtain ⟨sDFa, sDG, sFd, sDMS, sDMA, sDWS, sDWA, sMS, sMA, hscale_E, _, _, _, _⟩ :=
    hsrc_path hE hEI hcont_a hlow_src s hs
  have hPstar_ok : ∀ x, 1 ≤ x → 1 ≤ Pstar x ∧ Pstar x ≤ 1 * Pstar x := fun x hx => by
    rw [one_mul]
    have h1 := (Pstar_bounds hx).1
    have h2 : (1 : ℝ) ≤ √x := Real.one_le_sqrt.mpr hx
    have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
    exact ⟨by nlinarith, le_rfl⟩
  have h1as : 1 ≤ 1 + a s := by linarith
  have hpow_le : (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_c := by
    have hd_ceil : (1 + a s) ^ d_g ≤ (1 + a s) ^ (Nat.ceil d_g : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil d_g)
    rw [Real.rpow_natCast] at hd_ceil
    calc (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_k * (1 + a s) ^ Nat.ceil d_g :=
          mul_le_mul_of_nonneg_left hd_ceil (by positivity)
      _ = (1 + a s) ^ D_c := (pow_add _ _ _).symm
  have hpow_k : (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c := pow_le_pow_right₀ h1as (Nat.le_add_right _ _)
  -- Generic row runner for `κ ∈ [0, 2]` with `u t = Pstar(a t)^κ • g t`
  have hrun_row : ∀ (κ scale : ℝ) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hscale : Ps ^ κ / Ps = scale)
      (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      AEStronglyMeasurable K_s volume →
      (∀ q : ℕ,
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
      (∀ (𝒜κ 𝒜κ' : ℝ → ℝ),
        (∀ x, 0 < 𝒜κ x) → (∀ x, HasDerivAt 𝒜κ (𝒜κ' x) x) → (∀ x, |𝒜κ' x / 𝒜κ x| ≤ C_A + κ) →
        ∀ (hκ : ℝ → ℂ), AEStronglyMeasurable hκ (volume.restrict E) → (∀ t ∈ E, ‖hκ t‖ ≤ B * 𝒜κ (a t)) →
        ∀ (g : ℝ → X2Space (famA K K' ν βs)) (gp : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout),
          AEStronglyMeasurable g (volume.restrict E) →
          (∀ t ∈ E, |a t - a s| ≤ 1 → g t = embG K K' ν βs 6 3 Kout (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) →
          (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g) →
          IntegrableOn (fun t => K_s (s - t) (hκ t • g t)) E volume ∧
          ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
            IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ t • g t)‖) E volume ∧
            (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ t • g t)‖) ≤
              (C_k q * (1 + a s) ^ D_k) * N_g * B * 𝒜κ (a s) / (Ps ^ (J + κ) * a s ^ q) ∧
            (∫ t in E,
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ t • g t)‖) ≤
              (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
                (C_k q * (1 + a s) ^ D_k) * N_g) * B * 𝒜κ (a s) / (Ps * a s ^ q)) →
      ∀ (u g : ℝ → X2Space (famA K K' ν βs)) (gp : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout),
        (∀ t ∈ E, u t = ((Pstar (a t) ^ κ : ℝ) : ℂ) • g t) →
        (AEStronglyMeasurable g (volume.restrict E) ∧
         (∀ t ∈ E, |a t - a s| ≤ 1 → g t = embG K K' ν βs 6 3 Kout (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) ∧
         (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g)) →
        IntegrableOn (fun t => K_s (s - t) (h t • u t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q := by
    intro κ scale hκ0 hκ2 hscale K_s hKs_m hKs_mom hr_κ u g gp hu_eq ⟨hg_m, hg_n, hg_o⟩
    let 𝒜κ : ℝ → ℝ := fun x => 𝒜 x * Pext x ^ κ
    let 𝒜κ' : ℝ → ℝ := fun x => (𝒜' x / 𝒜 x + κ * (Pext' x / Pext x)) * 𝒜κ x
    have h𝒜κ_pos : ∀ x, 0 < 𝒜κ x := fun x => mul_pos (h𝒜0 x) (Real.rpow_pos_of_pos (hPext_pos x) κ)
    have h𝒜κ_d : ∀ x, HasDerivAt 𝒜κ (𝒜κ' x) x := fun x => by
      have hlog := (log_deriv_rescale (κ := κ) (h𝒜d x) (hPext_d x) (h𝒜0 x) (hPext_pos x) (h𝒜b x) (hPext_bd x)).1
      have hexp := hlog.exp
      have heq : (fun y => Real.exp (Real.log (𝒜κ y))) = 𝒜κ := funext fun y => Real.exp_log (h𝒜κ_pos y)
      rw [heq] at hexp
      exact hexp.congr_deriv (by rw [Real.exp_log (h𝒜κ_pos x)]; dsimp only [𝒜κ', 𝒜κ]; ring)
    have h𝒜κ_bd : ∀ x, |𝒜κ' x / 𝒜κ x| ≤ C_A + κ := fun x => by
      dsimp only [𝒜κ']; rw [mul_div_cancel_right₀ _ (h𝒜κ_pos x).ne']
      have h := (log_deriv_rescale (κ := κ) (h𝒜d x) (hPext_d x) (h𝒜0 x) (hPext_pos x) (h𝒜b x) (hPext_bd x)).2
      rwa [mul_one, abs_of_nonneg hκ0] at h
    let hκ_fun : ℝ → ℂ := fun t => ((Pext (a t) ^ κ : ℝ) : ℂ) * h t
    have hκ_meas : AEStronglyMeasurable hκ_fun (volume.restrict E) := by
      have hpc : Continuous (fun x => Pext x ^ κ) := hPext_cont.rpow_const fun x => Or.inl (hPext_pos x).ne'
      exact (((Complex.continuous_ofReal.comp hpc).comp_continuousOn (hcont_a.mono hEI)).aestronglyMeasurable hE).mul hh_m
    have hκ_bd : ∀ t ∈ E, ‖hκ_fun t‖ ≤ B * 𝒜κ (a t) := fun t ht => by
      dsimp only [hκ_fun, 𝒜κ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hPext_pos (a t)).le κ)]
      linarith [mul_le_mul_of_nonneg_left (hh_bd t ht) (Real.rpow_nonneg (hPext_pos (a t)).le κ)]
    have hvec_eq : ∀ t ∈ E, K_s (s - t) (h t • u t) = K_s (s - t) (hκ_fun t • g t) := fun t ht => by
      rw [hu_eq t ht, smul_smul]; congr 2
      dsimp only [hκ_fun]; rw [hPext_eq (a t) (ha10_le.trans (hlow t (hEI ht))), mul_comm]
    obtain ⟨hboch, hres⟩ := hr_κ 𝒜κ 𝒜κ' h𝒜κ_pos h𝒜κ_d h𝒜κ_bd hκ_fun hκ_meas hκ_bd g gp hg_m hg_n hg_o
    refine ⟨hboch.congr_fun (fun t ht => (hvec_eq t ht).symm) hE, fun q σ hσ0 hσlt => ?_⟩
    obtain ⟨hi, hfar, hfull⟩ := hres q σ hσ0 hσlt
    have h𝒜κ_s : 𝒜κ (a s) = 𝒜 (a s) * Ps ^ κ := by dsimp only [𝒜κ, Ps]; rw [hPext_eq (a s) has10]
    have hck0 := hCk0 q
    have hAs0 := h𝒜0 (a s)
    refine ⟨hi.congr_fun (fun t ht => by rw [hvec_eq t ht]) hE, ?_, ?_⟩
    · rw [setIntegral_congr_fun (measurableSet_separated_subset hE hEI hcont_a s) fun t ht => by rw [hvec_eq t ht.1]]
      refine hfar.trans ?_
      rw [h𝒜κ_s]
      have hP_can : Ps ^ κ / Ps ^ (J + κ) = 1 / Ps ^ J := by
        rw [Real.rpow_add hPs0]
        field_simp [(Real.rpow_pos_of_pos hPs0 J).ne', (Real.rpow_pos_of_pos hPs0 κ).ne']
      have hcoef : C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have he1 : (1 : ℝ) ≤ Real.exp (C_A + 2) + 1 := by linarith [Real.exp_pos (C_A + 2)]
        calc C_k q * (1 + a s) ^ D_k * N_g = (1 * C_k q * N_g) * (1 + a s) ^ D_k := by ring
          _ ≤ ((Real.exp (C_A + 2) + 1) * C_k q * N_g) * (1 + a s) ^ D_c :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1 hck0.le) (by linarith))
                hpow_k (by positivity) (by positivity)
      calc (C_k q * (1 + a s) ^ D_k) * N_g * B * (𝒜 (a s) * Ps ^ κ) / (Ps ^ (J + κ) * a s ^ q)
          = (C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) * (Ps ^ κ / Ps ^ (J + κ)) / a s ^ q := by ring
        _ = (C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) := by rw [hP_can]; ring
        _ ≤ N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le) (by positivity)
    · rw [setIntegral_congr_fun hE fun t ht => by rw [hvec_eq t ht]]
      refine hfull.trans ?_
      rw [h𝒜κ_s]
      have hscale0 : 0 ≤ scale := by rw [← hscale]; positivity
      have hexp_le : Real.exp (C_A + κ) ≤ Real.exp (C_A + 2) := Real.exp_le_exp.mpr (by linarith)
      have hcoef : Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
          (C_k q * (1 + a s) ^ D_k) * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have h1 : Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g ≤
            Real.exp (C_A + 2) * C_k q * N_g * (1 + a s) ^ D_c := by
          calc Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g
              = (Real.exp (C_A + κ) * C_k q * N_g) * ((1 + a s) ^ D_k * (1 + a s) ^ d_g) := by ring
            _ ≤ (Real.exp (C_A + 2) * C_k q * N_g) * (1 + a s) ^ D_c :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le hck0.le) (by linarith))
                  hpow_le (by positivity) (by positivity)
        have h2 : C_k q * (1 + a s) ^ D_k * N_g ≤ C_k q * N_g * (1 + a s) ^ D_c := by
          calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
            _ ≤ (C_k q * N_g) * (1 + a s) ^ D_c := mul_le_mul_of_nonneg_left hpow_k (by positivity)
        linarith
      calc (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
              C_k q * (1 + a s) ^ D_k * N_g) * B * (𝒜 (a s) * Ps ^ κ) / (Ps * a s ^ q)
          = (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
              C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) * (Ps ^ κ / Ps) / a s ^ q := by ring
        _ = (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
              C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) * scale / a s ^ q := by rw [hscale]
        _ ≤ N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le) hscale0) (by positivity)
  have hsc1 : Ps ^ ((1 : ℝ) / 2) / Ps = (√Ps)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : √Ps * √Ps = Ps := Real.mul_self_sqrt hPs0.le
    have hs0 : √Ps ≠ 0 := (Real.sqrt_pos.mpr hPs0).ne'
    calc √Ps / Ps = √Ps / (√Ps * √Ps) := by rw [hsq]
      _ = (√Ps)⁻¹ := by field_simp [hs0]
  have hsc2 : Ps ^ (1 : ℝ) / Ps = 1 := by rw [Real.rpow_one, div_self hPs0.ne']
  have hsc3 : Ps ^ (2 : ℝ) / Ps = Ps := by rw [Real.rpow_two, sq, mul_div_cancel_right₀ _ hPs0.ne']
  have hrun_all9 : ∀ (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      AEStronglyMeasurable K_s volume →
      (∀ q : ℕ,
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
      let Row (u : ℝ → X2Space (famA K K' ν βs)) (scale : ℝ) : Prop :=
        IntegrableOn (fun t => K_s (s - t) (h t • u t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q
      Row (fun t => srcVecMS K K' ν βs (βt t)) (√Ps)⁻¹ ∧
      Row (fun t => srcVecMA K K' ν N₀ βs (βt t)) (√Ps)⁻¹ ∧
      Row (fun t => srcVecDMS K K' ν βs (βt t)) 1 ∧
      Row (fun t => srcVecDMA K K' ν N₀ βs (βt t)) 1 ∧
      Row (fun t => srcVecDWS K K' ν βs (βt t)) 1 ∧
      Row (fun t => srcVecDWA K K' ν N₀ βs (βt t)) 1 ∧
      Row (fun t => srcVecDFa K K' ν βs (βt t)) Ps ∧
      Row (fun t => srcVecDG K K' ν βs (βt t)) Ps ∧
      Row (fun t => srcVecFaDot K K' ν βs (βt t)) Ps := by
    intro K_s hKm hKmom
    have hR1 := fun 𝒜κ 𝒜κ' h1 h2 h3 hκ h4 h5 g gp h6 h7 h8 =>
      hr1_all a₀ ha_r1_le Pstar hPstar_ok 𝒜κ 𝒜κ' h1 h2 h3 I E hI hE hEI a hac hlow hspeed s hs B N_g
        (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) hB hNg1
        (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        hκ h4 h5 (embG K K' ν βs 6 3 Kout) g gp h6 h7 h8 K_s hKm
        (fun q => (hKmom q).1) (fun q => (hKmom q).2.1) (fun q => (hKmom q).2.2.1) (fun q => (hKmom q).2.2.2)
    have hR2 := fun 𝒜κ 𝒜κ' h1 h2 h3 hκ h4 h5 g gp h6 h7 h8 =>
      hr2_all a₀ ha_r2_le Pstar hPstar_ok 𝒜κ 𝒜κ' h1 h2 h3 I E hI hE hEI a hac hlow hspeed s hs B N_g
        (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) hB hNg1
        (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        hκ h4 h5 (embG K K' ν βs 6 3 Kout) g gp h6 h7 h8 K_s hKm
        (fun q => (hKmom q).1) (fun q => (hKmom q).2.1) (fun q => (hKmom q).2.2.1) (fun q => (hKmom q).2.2.2)
    have hR3 := fun 𝒜κ 𝒜κ' h1 h2 h3 hκ h4 h5 g gp h6 h7 h8 =>
      hr3_all a₀ ha_r3_le Pstar hPstar_ok 𝒜κ 𝒜κ' h1 h2 h3 I E hI hE hEI a hac hlow hspeed s hs B N_g
        (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) hB hNg1
        (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        hκ h4 h5 (embG K K' ν βs 6 3 Kout) g gp h6 h7 h8 K_s hKm
        (fun q => (hKmom q).1) (fun q => (hKmom q).2.1) (fun q => (hKmom q).2.2.1) (fun q => (hKmom q).2.2.2)
    exact ⟨hrun_row (1 / 2) (√Ps)⁻¹ (by norm_num) (by norm_num) hsc1 K_s hKm hKmom hR1 _ _ _
        (fun t ht => by rw [← Real.sqrt_eq_rpow]; exact (hscale_E t ht).1) sMS,
      hrun_row (1 / 2) (√Ps)⁻¹ (by norm_num) (by norm_num) hsc1 K_s hKm hKmom hR1 _ _ _
        (fun t ht => by rw [← Real.sqrt_eq_rpow]; exact (hscale_E t ht).2.1) sMA,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.1) sDMS,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.2.1) sDMA,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.2.2.1) sDWS,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.2.2.2.1) sDWA,
      hrun_row 2 Ps (by norm_num) (by norm_num) hsc3 K_s hKm hKmom hR3 _ _ _
        (fun t ht => by rw [Real.rpow_two]; exact (hscale_E t ht).2.2.2.2.2.2.1) sDFa,
      hrun_row 2 Ps (by norm_num) (by norm_num) hsc3 K_s hKm hKmom hR3 _ _ _
        (fun t ht => by rw [Real.rpow_two]; exact (hscale_E t ht).2.2.2.2.2.2.2.1) sDG,
      hrun_row 2 Ps (by norm_num) (by norm_num) hsc3 K_s hKm hKmom hR3 _ _ _
        (fun t ht => by rw [Real.rpow_two]; exact (hscale_E t ht).2.2.2.2.2.2.2.2) sFd⟩
  have htr_prep : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / (P₁ * a₁ ^ q)) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / (P₂ * a₂ ^ q)) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  have htr_ord : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k * P₁ / a₁ ^ q) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k * P₂ / a₂ ^ q) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  rw [hfas_eq, hfps_eq] at h2aP
  refine ⟨h2aP, ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  · exact hrun_all9 _ hKord_m fun q =>
      let hq := hKord_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2⟩
  · obtain ⟨hKF_m, hKF_mom⟩ := hKordFull_all ϖ (by rwa [hfas_eq]) (by rwa [hfps_eq]) (by rwa [hfps_eq])
    exact hrun_all9 _ hKF_m fun q =>
      let hq := hKF_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2⟩

set_option maxHeartbeats 2500000 in
/-- **Theorem `modalpairv4:theorem` (Constructed-family headline theorem, `paper.txt` lines
20810–20935)**:
For BOTH actual central modal coefficient differences `Actual.diffMS` (`(𝓛_t - 𝓛_s) M_s(t)`) and
`Actual.diffMA` (`(𝓛_t - 𝓛_s) M_amp(t)`) (characterized as literal operator differences on nearby
pairs by `diffMS_diffMA_eq_op_diff_actual`) and BOTH actual frozen kernels (`Actual.Kord` at rate
`P_s` and `Actual.KordFull` at every admissible rate `ϖ ∈ [c₁ P_s, c₂ P_s]` with `2 a_s ≤ ϖ`),
under the slow-path bound (`allpairv4:speed`) with `p > 0, k ≥ 0, Cv > 0`, admissible `𝒜`
(`|𝒜'/𝒜| ≤ C_A`), measurable `h` (`‖h t‖ ≤ B 𝒜(a t)`), and `J ≥ max 1 (p + 1)`:
1. `t ↦ K_s (s - t) (h t • diffM(β(a s), β(a t)))` is Bochner integrable on every measurable `E ⊆ I`.
2. For every `q : ℕ` and `0 ≤ σ < c_star`:
   - separated-pair bound (`|a t - a s| > 1`):
     `≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) / (P_s^J a_s^q)`,
   - full bound (`modalpairv4:bound`):
     `≤ N_c q (1 + a_s)^{D_c} B 𝒜(a_s) / (P_s^p a_s^{q + 1})`.

Existential binders: strictly constants (`ε₀, c_star, a₁, N_c, D_c`) and proofs (`hν1, hν2`). -/
theorem modalpairv4_theorem_actual (hF : ColdFamily K K')
    {M c₁ c₂ N₀ p k Cv C_A J : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hN₀ : pocketN0 ≤ N₀)
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hJ : max 1 (p + 1) ≤ J)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ (c_star a₁ : ℝ) (N_c : ℕ → ℝ) (D_c : ℕ),
          0 < c_star ∧ 10 ≤ a₁ ∧ (∀ q, 0 < N_c q) ∧
          ∀ (a₀ : ℝ), a₁ ≤ a₀ →
          ∀ (𝒜 𝒜' : ℝ → ℝ),
            (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
          ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
          ∀ (a : ℝ → ℝ),
            (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
            (∀ t ∈ I, a₀ ≤ a t) →
            (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
          ∀ (s : ℝ), s ∈ I →
          ∀ (B : ℝ), 0 ≤ B →
          ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
            (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
            let βs := betaOfA K K' ν (a s)
            let βt := fun t => betaOfA K K' ν (a t)
            let Ps := Pstar (a s)
            let BothModes (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M) : Prop :=
              let OneMode (diffM : ℝ → X2Space (famA K K' ν βs)) : Prop :=
                IntegrableOn (fun t => K_s (s - t) (h t • diffM t)) E volume ∧
                ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
                  IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
                    ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
                  (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
                  (∫ t in E,
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ p * a s ^ (q + 1))
              OneMode (fun t => diffMS K K' ν βs (βt t)) ∧
              OneMode (fun t => diffMA K K' ν N₀ βs (βt t))
            2 * a s ≤ Ps ∧
            BothModes (Kord K K' ν βs M ω (famP K K' ν βs)) ∧
            ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
              BothModes (KordFull K K' ν βs M ω ϖ) := by
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    allpair_kernels_bundle hF (H := 6) (J_g := 3) hM0 le_rfl (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, hasrc10, hasrc_eq,
      hmono_a, hleft_inv, hmono_inv, hbeta_ge, hlog_lip, hmu_lip, hsrc_path⟩ :=
    actual_sources_path_bundle hF hν1 hν2 hN₀
  obtain ⟨c_f, C_k, D_k, β_k, hcf0, _, hCk0, hβk0, hker⟩ := hker_Kg hKout0
  let C_b : ℝ := 5 / 9
  let C_μ : ℝ := (25 / 9) * Real.exp (25 / 9)
  have hCb0 : 0 ≤ C_b := by positivity
  have hCμ0 : 0 ≤ C_μ := by positivity
  obtain ⟨a_mp, hamp2, hmp_all⟩ :=
    modalpairv4_uniform_spaces hp hk hCv hcf0 hCA hdg0 (cP := 1) (CP := 1) one_pos one_pos hCb0 hCμ0 hJ
  let β_hi : ℝ := max β_k β_src
  let a_hi : ℝ := famA K K' ν β_hi
  have hasrc_le_ahi : a_src ≤ a_hi := by
    rw [← hasrc_eq]
    exact hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right β_k β_src)) (le_max_right β_k β_src)
  let a₁ : ℝ := max (max a_mp a_hi) 10
  let C_vel : ℝ := Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k * (1 : ℝ) ^ p
  have hCvel0 : 0 < C_vel := by positivity
  let D_c : ℕ := D_k + Nat.ceil d_g + Nat.ceil k
  let N_c : ℕ → ℝ := fun q =>
    Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) + C_k q * N_g
  have hNc0 : ∀ q, 0 < N_c q := fun q => by
    have h1 := hCk0 q; have h2 := hCk0 (q + 1); positivity
  refine ⟨hν1, hν2, c_f / 2, a₁, N_c, D_c, by positivity, le_max_right _ _, hNc0, ?_⟩
  intro a₀ ha₀ 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs B hB h hh_m hh_bd
  have ha_mp_le : a_mp ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha₀
  have ha_hi_le : a_hi ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha₀
  have ha_src_le : a_src ≤ a₀ := hasrc_le_ahi.trans ha_hi_le
  have hlow_src : ∀ t ∈ I, a_src ≤ a t := fun t ht => ha_src_le.trans (hlow t ht)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set βs := betaOfA K K' ν (a s)
  set βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
  set Ps := Pstar (a s)
  have has10 : 10 ≤ a s := hasrc10.trans (hlow_src s hs)
  have has0 : 0 < a s := by linarith
  have hPs0 : 0 < Ps := Pstar_pos has0
  obtain ⟨hβs_src, hfas_eq, hfps_eq, hμs0, hμs1⟩ := hbeta_ge (a s) (hlow_src s hs)
  have hβs_k : β_k ≤ βs := by
    have h1 : β_hi = betaOfA K K' ν a_hi := (hleft_inv β_hi (le_max_right _ _)).symm
    exact (le_max_left _ _).trans (h1.trans_le (hmono_inv.monotoneOn hasrc_le_ahi (hlow_src s hs)
      (ha_hi_le.trans (hlow s hs))))
  obtain ⟨_, _, h2aP, hKord_m, hKord_mom, hKordFull_all⟩ := hker βs hβs_k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMS_m, hMA_m, hnear_both, hcoarse_both⟩ :=
    hsrc_path hE hEI hcont_a hlow_src s hs
  have hPstar_ok : ∀ x, 1 ≤ x → 1 ≤ Pstar x ∧ 1 * Pstar x ≤ Pstar x ∧ Pstar x ≤ 1 * Pstar x := fun x hx => by
    rw [one_mul]
    have h1 := (Pstar_bounds hx).1
    have h2 : (1 : ℝ) ≤ √x := Real.one_le_sqrt.mpr hx
    have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
    exact ⟨by nlinarith, le_rfl, le_rfl⟩
  have h1as : 1 ≤ 1 + a s := by linarith
  have hpow_tot : a s ^ k * (1 + a s) ^ d_g * (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c := by
    have hk_le : a s ^ k ≤ (1 + a s) ^ (Nat.ceil k : ℝ) :=
      (Real.rpow_le_rpow has0.le (by linarith) hk).trans (Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil k))
    have hd_le : (1 + a s) ^ d_g ≤ (1 + a s) ^ (Nat.ceil d_g : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil d_g)
    rw [Real.rpow_natCast] at hk_le hd_le
    calc a s ^ k * (1 + a s) ^ d_g * (1 + a s) ^ D_k
        ≤ (1 + a s) ^ Nat.ceil k * (1 + a s) ^ Nat.ceil d_g * (1 + a s) ^ D_k :=
          mul_le_mul_of_nonneg_right (mul_le_mul hk_le hd_le (by positivity) (by positivity)) (by positivity)
      _ = (1 + a s) ^ D_c := by dsimp only [D_c]; rw [pow_add, pow_add]; ring
  have hpow_k : (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c :=
    pow_le_pow_right₀ h1as ((Nat.le_add_right D_k _).trans (Nat.le_add_right _ _))
  have hrun_mode : ∀ (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      AEStronglyMeasurable K_s volume →
      (∀ q : ℕ,
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (burnOp K K' ν βs)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (burnOp K K' ν βs)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / a s ^ q ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
      ∀ (diffM : ℝ → X2Space (famA K K' ν βs)) (dMp Mup : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout)
        (Hts : ℝ → XSpace (famA K K' ν βs)),
        AEStronglyMeasurable diffM (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          diffM t =
            ((a t - a s : ℝ) : ℂ) • embG K K' ν βs 6 3 Kout (dMp t) +
            ((famMu K K' ν (βt t) - famMu K K' ν βs : ℝ) : ℂ) • embG K K' ν βs 6 3 Kout (Mup t) +
            burnOp K K' ν βs (Hts t) ∧
          ‖dMp t‖ ≤ N_g * (1 + a s) ^ d_g * Ps ∧
          ‖Mup t‖ ≤ N_g * (1 + a s) ^ d_g * √Ps ∧
          ‖Hts t‖ ≤ N_g * (1 + a s) ^ d_g * |Real.log (βt t) - Real.log βs|) →
        (∀ t ∈ E, ‖diffM t‖ ≤ N_g * (1 + max (a s) (a t)) ^ d_g * Pstar (max (a s) (a t)) ^ 3) →
        IntegrableOn (fun t => K_s (s - t) (h t • diffM t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ p * a s ^ (q + 1)) := by
    intro K_s hKs_m hKs_mom diffM dMp Mup Hts hdm_m hdm_sp hdm_co
    obtain ⟨hboch, hres⟩ := hmp_all a₀ ha_mp_le Pstar hPstar_ok 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI
      a (fun t => Real.log (βt t)) (fun t => famMu K K' ν (βt t)) hac hlow hspeed s hs
      ⟨hμs0.le, hμs1⟩
      (fun t ht hnear => ⟨hlog_lip (a s) (a t) (hlow_src s hs) (hlow_src t (hEI ht)),
        hmu_lip (a s) (a t) (hlow_src s hs) (hlow_src t (hEI ht)) hnear⟩)
      B N_g (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k)
      hB hNg1 (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
      h hh_m hh_bd (embG K K' ν βs 6 3 Kout) (burnOp K K' ν βs) diffM dMp Mup Hts hdm_m hdm_sp hdm_co
      K_s hKs_m (fun q => (hKs_mom q).1) (fun q => (hKs_mom q).2.1)
      (fun q => (hKs_mom q).2.2.1) (fun q => (hKs_mom q).2.2.2.1)
      (fun q => (hKs_mom q).2.2.2.2.1) (fun q => (hKs_mom q).2.2.2.2.2)
    refine ⟨hboch, fun q σ hσ0 hσlt => ?_⟩
    obtain ⟨hi, hfar, hfull⟩ := hres q σ hσ0 hσlt
    have hck0 := hCk0 q
    have hck1 := hCk0 (q + 1)
    have hAs0 := h𝒜0 (a s)
    refine ⟨hi, hfar.trans ?_, hfull.trans ?_⟩
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcoef : C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have hterm1 : 0 ≤ Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) := by positivity
        calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
          _ ≤ (Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) + C_k q * N_g) * (1 + a s) ^ D_c :=
              mul_le_mul (by linarith) hpow_k (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcoef : Real.exp C_A * C_vel * a s ^ k * N_g * (1 + a s) ^ d_g *
            ((1 + C_μ) * (C_k (q + 1) * (1 + a s) ^ D_k) + C_b * (C_k (q + 1) * (1 + a s) ^ D_k)) +
          C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have h1 : Real.exp C_A * C_vel * a s ^ k * N_g * (1 + a s) ^ d_g *
              ((1 + C_μ) * (C_k (q + 1) * (1 + a s) ^ D_k) + C_b * (C_k (q + 1) * (1 + a s) ^ D_k)) ≤
            Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) * (1 + a s) ^ D_c := by
          calc Real.exp C_A * C_vel * a s ^ k * N_g * (1 + a s) ^ d_g *
                ((1 + C_μ) * (C_k (q + 1) * (1 + a s) ^ D_k) + C_b * (C_k (q + 1) * (1 + a s) ^ D_k))
              = (Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1))) *
                  (a s ^ k * (1 + a s) ^ d_g * (1 + a s) ^ D_k) := by ring
            _ ≤ (Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1))) * (1 + a s) ^ D_c :=
                mul_le_mul_of_nonneg_left hpow_tot (by positivity)
        have h2 : C_k q * (1 + a s) ^ D_k * N_g ≤ C_k q * N_g * (1 + a s) ^ D_c := by
          calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
            _ ≤ (C_k q * N_g) * (1 + a s) ^ D_c := mul_le_mul_of_nonneg_left hpow_k (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
  have htr_prep : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / (P₁ * a₁ ^ q)) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / (P₂ * a₂ ^ q)) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  have htr_burn : ∀ {a₁ a₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / a₁ ^ q) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / a₂ ^ q) := by
    rintro a₁ _ φ q rfl h; exact h
  have htr_ord : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k * P₁ / a₁ ^ q) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k * P₂ / a₂ ^ q) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  rw [hfas_eq, hfps_eq] at h2aP
  refine ⟨h2aP, ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  · have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (burnOp K K' ν βs)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (burnOp K K' ν βs)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / a s ^ q ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
      let hq := hKord_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_burn hfas_eq ⟨hq.2.2.1, hq.2.2.2.1⟩
      let h3 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
    exact ⟨hrun_mode _ hKord_m hKm _ _ _ _ hMS_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun t ht => (hcoarse_both t ht).1),
      hrun_mode _ hKord_m hKm _ _ _ _ hMA_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
        (fun t ht => (hcoarse_both t ht).2)⟩
  · obtain ⟨hKF_m, hKF_mom⟩ := hKordFull_all ϖ (by rwa [hfas_eq]) (by rwa [hfps_eq]) (by rwa [hfps_eq])
    have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (burnOp K K' ν βs)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (burnOp K K' ν βs)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / a s ^ q ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖KordFull K K' ν βs M ω ϖ τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖KordFull K K' ν βs M ω ϖ τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
      let hq := hKF_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_burn hfas_eq ⟨hq.2.2.1, hq.2.2.2.1⟩
      let h3 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
    exact ⟨hrun_mode _ hKF_m hKm _ _ _ _ hMS_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun t ht => (hcoarse_both t ht).1),
      hrun_mode _ hKF_m hKm _ _ _ _ hMA_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
        (fun t ht => (hcoarse_both t ht).2)⟩

end AllPairHeadlines

end ThermoBlowup.Actual
