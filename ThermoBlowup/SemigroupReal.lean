/-
Copyright (c) 2026. All rights reserved.

# Task J (Part 1, Milestones M1–M2): Sectoriality of the Realized Operators

This file proves `ThermoBlowup.Sectorial.IsSectorial` for the concrete differential operators
used in Part IV of the paper (`paper.txt`, Lemma `uc8:laplace`, Proposition `fimiv7:representation`):

* **Section 0 — General sectorial combinators**: uniqueness of two-sided resolvents, upgrading
  `IsSectorial` to `nonEig T` (matching `RieszProj.coupled_resolvent`), shrinking the sector angle,
  block-diagonal products `diagLin`, the zero operator on a Banach space (for scalar extensions),
  and density of product domains.
* **Section 1 (M1) — The Neumann Ornstein–Uhlenbeck realization `ouGenLin ha`**: density of
  `ouDomain ha` in `Lp ℂ 2 (ouMeasure a)` (`ouDomain_dense`), the explicit diagonal resolvent
  `ouRes ha` on `Complex.slitPlane`, and `ouGenLin_isSectorial` on `sector 0 θ` for every
  `θ ∈ (π / 2, π)` with `ω = 0` and `M = √((sectorSlope θ)² + 1)` (also upgraded to
  `thermal_resolvent_family` on `nonEig (ouGenLin ha)`).
* **Section 2 (M1) — The fuel operators `freeOpLin` (`Λ𝒜₁ = ν∂² - ax∂`) and `commonLin`
  (`Λ𝒜₁ + M_V`)** for `ν ∈ [1/2, 1]`: explicit Neumann-series resolvent `freeRes` on the open
  sector `freeOpen = {z | 0 < z.re + (5/4)|z.im|}` using the relative-bound identity
  `(z - Λ𝒜₁) R₀(z) = I + (1 - ν) K(z)` with `‖(1 - ν) K(z)‖ ≤ 3/4` on `sector 0 (3π/4)`
  (`freeOpLin_isSectorial` with `ω = 0`, `θ = 3π/4`, `M = 6`), and bounded multiplier
  perturbation `commonLin_isSectorial` via `Sectorial.IsSectorial.add_bounded`.
* **Section 3 (M2) — The coupled operator `coupledLin`**: written as
  `diagLin (freeOpLin ...) (ouGenLin ha) + coupledPerturb`, giving `coupledLin_isSectorial` for
  the global resolvent `R` of `coupled_resolvent` on `nonEig (coupledLin ...)` with explicit
  `(ω_c, 3π/4, 36)`, and `coupledLin_exists_analyticSemigroup` via `Sectorial.exists_analyticSemigroup`.
-/
import ThermoBlowup.Sectorial
import ThermoBlowup.FreeGraph
import ThermoBlowup.CoupledRank

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.SemigroupReal

open ThermoBlowup.Sectorial

/-! ## 0. General sectorial combinators -/

section Combinators

variable {E E₁ E₂ : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]

/-- Two-sided resolvents of the same operator agree on the overlap of their domains. -/
lemma resolvent_eq_of_isResolventOn {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U₁ U₂ : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T U₁ R₁) (H₂ : IsResolventOn T U₂ R₂)
    {z : ℂ} (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) : R₁ z = R₂ z := by
  ext g
  have h1 := H₁.right z hz₁ g
  have h2 := H₂.left z hz₂ ⟨R₁ z g, H₁.mem z hz₁ g⟩
  rw [h1] at h2
  exact h2.symm

/-- Every point of a two-sided resolvent domain is a non-eigenvalue. -/
lemma subset_nonEig_of_isResolventOn {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U : Set ℂ} {R : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R) :
    U ⊆ nonEig T := by
  intro z hz u hu
  have h1 := H.left z hz u
  rw [hu, sub_self, map_zero] at h1
  exact h1.symm

/-- Congruence of `IsSectorial` along equality of linear maps on the same domain. -/
lemma isSectorial_congr_linear {D : Submodule ℂ E} {T₁ T₂ : D →ₗ[ℂ] E}
    {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ω θ M : ℝ}
    (hS : IsSectorial T₁ U R ω θ M) (hT : ∀ u : D, T₁ u = T₂ u) :
    IsSectorial T₂ U R ω θ M := by
  have heq : T₁ = T₂ := LinearMap.ext hT
  subst heq
  exact hS

/-- Transfer `IsSectorial` to another open resolvent domain `U'` and resolvent `R'` containing
the same closed sector `sector ω θ`. -/
lemma isSectorial_of_resolvent {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U U' : Set ℂ} {R R' : ℂ → E →L[ℂ] E} {ω θ M : ℝ}
    (hS : IsSectorial T U R ω θ M) (hU' : IsOpen U') (H' : IsResolventOn T U' R')
    (hsub : sector ω θ ⊆ U') : IsSectorial T U' R' ω θ M := by
  refine ⟨hU', H', hS.theta_gt, hS.theta_lt, hS.M_ge_one, hsub, fun z hz => ?_⟩
  rw [resolvent_eq_of_isResolventOn H' hS.resolvent (hsub hz) (hS.sector_sub hz)]
  exact hS.bound z hz

/-- Upgrade `IsSectorial` directly to the global resolvent `R'` on `nonEig T` (as produced by
`RieszProj.coupled_resolvent`, `thermal_resolvent_family`, and `fuel_resolvent_family`). -/
theorem isSectorial_on_nonEig {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U : Set ℂ} {R R' : ℂ → E →L[ℂ] E} {ω θ M : ℝ}
    (hS : IsSectorial T U R ω θ M) (hU' : IsOpen (nonEig T))
    (H' : IsResolventOn T (nonEig T) R') :
    IsSectorial T (nonEig T) R' ω θ M :=
  isSectorial_of_resolvent hS hU' H'
    (hS.sector_sub.trans (subset_nonEig_of_isResolventOn hS.resolvent))

/-- Increasing the constant `M` preserves `IsSectorial`. -/
lemma isSectorial_mono_M {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ω θ M M' : ℝ}
    (hS : IsSectorial T U R ω θ M) (hMM' : M ≤ M') :
    IsSectorial T U R ω θ M' :=
  ⟨hS.open_U, hS.resolvent, hS.theta_gt, hS.theta_lt, hS.M_ge_one.trans hMM', hS.sector_sub,
    fun z hz => (hS.bound z hz).trans (div_le_div_of_nonneg_right hMM' (norm_nonneg _))⟩

/-- Shrinking the sector half-angle `θ' ≤ θ` preserves `IsSectorial`. -/
lemma isSectorial_mono_angle {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ω θ θ' M : ℝ}
    (hS : IsSectorial T U R ω θ M) (hθ'1 : π / 2 < θ') (hθ'2 : θ' ≤ θ) :
    IsSectorial T U R ω θ' M := by
  have hsub : sector ω θ' ⊆ sector ω θ := fun z hz => ⟨hz.1, hz.2.trans hθ'2⟩
  exact ⟨hS.open_U, hS.resolvent, hθ'1, lt_of_le_of_lt hθ'2 hS.theta_lt, hS.M_ge_one,
    hsub.trans hS.sector_sub, fun z hz => hS.bound z (hsub hz)⟩

/-- `sectorSlope θ = tan (θ - π / 2)`. -/
lemma sectorSlope_eq_tan (θ : ℝ) : sectorSlope θ = Real.tan (θ - π / 2) := by
  unfold sectorSlope
  have hθ : θ = (θ - π / 2) + π / 2 := by ring
  conv_lhs => rw [hθ]
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg, Real.tan_eq_sin_div_cos]

/-- At `θ = 3π/4`, `sectorSlope (3π/4) = 1`. -/
lemma sectorSlope_three_pi_div_four : sectorSlope (3 * π / 4) = 1 := by
  rw [sectorSlope_eq_tan]
  have h : 3 * π / 4 - π / 2 = π / 4 := by ring
  rw [h, Real.tan_pi_div_four]

/-- Every positive slope `α > 0` is realized as `sectorSlope θ` for `θ = π / 2 + arctan α ∈ (π/2, π)`. -/
lemma exists_angle_sectorSlope {α : ℝ} (hα : 0 < α) :
    ∃ θ : ℝ, π / 2 < θ ∧ θ < π ∧ sectorSlope θ = α := by
  refine ⟨π / 2 + Real.arctan α, ?_, ?_, ?_⟩
  · linarith [Real.arctan_pos.mpr hα]
  · linarith [Real.arctan_lt_pi_div_two α]
  · rw [sectorSlope_eq_tan, add_sub_cancel_left, Real.tan_arctan]

/-- Shifting the vertex rightward `ω ≤ ω'` preserves `IsSectorial` with an explicit factor
`2 + sectorSlope θ`. -/
lemma isSectorial_shift_vertex {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ω ω' θ M : ℝ}
    (hS : IsSectorial T U R ω θ M) (hω : ω ≤ ω') :
    IsSectorial T U R ω' θ (M * (2 + sectorSlope θ)) := by
  set α := sectorSlope θ
  have hα : 0 < α := sectorSlope_pos hS.theta_gt hS.theta_lt
  have hgeom : ∀ z ∈ sector ω' θ, z ∈ sector ω θ ∧ ‖z - (ω' : ℂ)‖ ≤ (2 + α) * ‖z - (ω : ℂ)‖ := by
    intro z hz
    rw [mem_sector_iff hS.theta_gt hS.theta_lt] at hz
    have hre_ge : ω' - ω ≤ (z - (ω : ℂ)).re + α * |(z - (ω : ℂ)).im| := by
      simp only [sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      linarith [hz.2]
    have hdist_ge : ω' - ω ≤ (1 + α) * ‖z - (ω : ℂ)‖ := by
      have h1 : (z - (ω : ℂ)).re ≤ ‖z - (ω : ℂ)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have h2 : |(z - (ω : ℂ)).im| ≤ ‖z - (ω : ℂ)‖ := Complex.abs_im_le_norm _
      nlinarith
    have hne_ω : z ≠ (ω : ℂ) := by
      rcases eq_or_lt_of_le hω with rfl | hlt
      · exact hz.1
      · intro h0
        rw [h0, sub_self, norm_zero, mul_zero] at hdist_ge
        linarith
    have hz_mem : z ∈ sector ω θ := by
      rw [mem_sector_iff hS.theta_gt hS.theta_lt]
      exact ⟨hne_ω, by linarith [hz.2]⟩
    have hcomp : ‖z - (ω' : ℂ)‖ ≤ (2 + α) * ‖z - (ω : ℂ)‖ := by
      have heq : z - (ω' : ℂ) = (z - (ω : ℂ)) - ((ω' - ω : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      calc ‖(z - (ω : ℂ)) - ((ω' - ω : ℝ) : ℂ)‖
          ≤ ‖z - (ω : ℂ)‖ + ‖((ω' - ω : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖z - (ω : ℂ)‖ + (ω' - ω) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hω)]
        _ ≤ ‖z - (ω : ℂ)‖ + (1 + α) * ‖z - (ω : ℂ)‖ := by linarith
        _ = (2 + α) * ‖z - (ω : ℂ)‖ := by ring
    exact ⟨hz_mem, hcomp⟩
  refine ⟨hS.open_U, hS.resolvent, hS.theta_gt, hS.theta_lt, ?_, fun z hz =>
      hS.sector_sub (hgeom z hz).1, fun z hz => ?_⟩
  · have := hS.M_ge_one; nlinarith
  · obtain ⟨hz_mem, hcomp⟩ := hgeom z hz
    have hnorm_ω : 0 < ‖z - (ω : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_mem.1)
    have hnorm_ω' : 0 < ‖z - (ω' : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.1)
    calc ‖R z‖ ≤ M / ‖z - (ω : ℂ)‖ := hS.bound z hz_mem
      _ = (M * (2 + α)) / ((2 + α) * ‖z - (ω : ℂ)‖) := by
          field_simp [hnorm_ω.ne', show (2 + α) ≠ 0 by linarith]
      _ ≤ (M * (2 + α)) / ‖z - (ω' : ℂ)‖ := by
          gcongr; exact mul_nonneg hS.M_pos.le (by linarith)

/-- Block-diagonal linear operator `(u, v) ↦ (T₁ u, T₂ v)` on `D₁.prod D₂`. -/
def diagLin {D₁ : Submodule ℂ E₁} {D₂ : Submodule ℂ E₂}
    (T₁ : D₁ →ₗ[ℂ] E₁) (T₂ : D₂ →ₗ[ℂ] E₂) : D₁.prod D₂ →ₗ[ℂ] E₁ × E₂ where
  toFun w := (T₁ ⟨(w : E₁ × E₂).1, (Submodule.mem_prod.mp w.2).1⟩,
    T₂ ⟨(w : E₁ × E₂).2, (Submodule.mem_prod.mp w.2).2⟩)
  map_add' w₁ w₂ := by
    refine Prod.ext ?_ ?_
    · change T₁ _ = T₁ _ + T₁ _
      rw [← T₁.map_add]; rfl
    · change T₂ _ = T₂ _ + T₂ _
      rw [← T₂.map_add]; rfl
  map_smul' c w := by
    refine Prod.ext ?_ ?_
    · change T₁ _ = c • T₁ _
      rw [← T₁.map_smul]; rfl
    · change T₂ _ = c • T₂ _
      rw [← T₂.map_smul]; rfl

lemma diagLin_apply {D₁ : Submodule ℂ E₁} {D₂ : Submodule ℂ E₂}
    (T₁ : D₁ →ₗ[ℂ] E₁) (T₂ : D₂ →ₗ[ℂ] E₂) (w : D₁.prod D₂) :
    diagLin T₁ T₂ w = (T₁ ⟨(w : E₁ × E₂).1, (Submodule.mem_prod.mp w.2).1⟩,
      T₂ ⟨(w : E₁ × E₂).2, (Submodule.mem_prod.mp w.2).2⟩) := rfl

/-- Norm bound for `ContinuousLinearMap.prodMap`: `‖A.prodMap B‖ ≤ max ‖A‖ ‖B‖`. -/
lemma norm_prodMap_le (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) :
    ‖A.prodMap B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun w => ?_
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.norm_def, Prod.norm_def]
  refine max_le ?_ ?_
  · exact (A.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)))
  · exact (B.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)))

/-- Product of two sectorial operators on the same sector `sector ω θ`. -/
theorem isSectorial_prod {D₁ : Submodule ℂ E₁} {D₂ : Submodule ℂ E₂}
    {T₁ : D₁ →ₗ[ℂ] E₁} {T₂ : D₂ →ₗ[ℂ] E₂}
    {U₁ U₂ : Set ℂ} {R₁ : ℂ → E₁ →L[ℂ] E₁} {R₂ : ℂ → E₂ →L[ℂ] E₂}
    {ω θ M₁ M₂ : ℝ}
    (hS₁ : IsSectorial T₁ U₁ R₁ ω θ M₁) (hS₂ : IsSectorial T₂ U₂ R₂ ω θ M₂) :
    IsSectorial (diagLin T₁ T₂) (U₁ ∩ U₂) (fun z => (R₁ z).prodMap (R₂ z)) ω θ (max M₁ M₂) := by
  have hres : IsResolventOn (diagLin T₁ T₂) (U₁ ∩ U₂) (fun z => (R₁ z).prodMap (R₂ z)) := by
    refine ⟨fun z hz g => Submodule.mem_prod.mpr ⟨hS₁.resolvent.mem z hz.1 g.1,
        hS₂.resolvent.mem z hz.2 g.2⟩, fun z hz g => ?_, fun z hz u => ?_⟩
    · rw [diagLin_apply]
      refine Prod.ext ?_ ?_
      · exact hS₁.resolvent.right z hz.1 g.1
      · exact hS₂.resolvent.right z hz.2 g.2
    · rw [diagLin_apply]
      refine Prod.ext ?_ ?_
      · exact hS₁.resolvent.left z hz.1 ⟨(u : E₁ × E₂).1, (Submodule.mem_prod.mp u.2).1⟩
      · exact hS₂.resolvent.left z hz.2 ⟨(u : E₁ × E₂).2, (Submodule.mem_prod.mp u.2).2⟩
  refine ⟨hS₁.open_U.inter hS₂.open_U, hres, hS₁.theta_gt, hS₁.theta_lt,
    hS₁.M_ge_one.trans (le_max_left _ _), subset_inter hS₁.sector_sub hS₂.sector_sub, fun z hz => ?_⟩
  refine (norm_prodMap_le (R₁ z) (R₂ z)).trans (max_le ?_ ?_)
  · exact (hS₁.bound z hz).trans (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hS₂.bound z hz).trans (div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- The zero operator on `(⊤ : Submodule ℂ E)` is sectorial on `sector 0 θ` for any
`θ ∈ (π/2, π)` with `ω = 0` and `M = 1`. -/
theorem zeroLin_isSectorial {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    IsSectorial (0 : (⊤ : Submodule ℂ E) →ₗ[ℂ] E) {z : ℂ | z ≠ 0}
      (fun z => z⁻¹ • (1 : E →L[ℂ] E)) 0 θ 1 := by
  have hres : IsResolventOn (0 : (⊤ : Submodule ℂ E) →ₗ[ℂ] E) {z : ℂ | z ≠ 0}
      (fun z => z⁻¹ • (1 : E →L[ℂ] E)) := by
    refine ⟨fun _ _ _ => trivial, fun z hz g => ?_, fun z hz u => ?_⟩
    · simp only [LinearMap.zero_apply, sub_zero, smul_apply, one_apply_eq_self, smul_smul,
        mul_inv_cancel₀ hz, one_smul]
    · simp only [LinearMap.zero_apply, sub_zero, smul_apply, one_apply_eq_self, map_smul,
        smul_smul, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz, one_smul]
  refine ⟨isOpen_ne, hres, hθ1, hθ2, le_rfl, fun z hz => by simpa using hz.1, fun z hz => ?_⟩
  simp only [Complex.ofReal_zero, sub_zero, norm_smul, norm_inv, one_div]
  calc ‖z‖⁻¹ * ‖(1 : E →L[ℂ] E)‖ ≤ ‖z‖⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖z‖⁻¹ := mul_one _

/-- Product of dense submodules is dense in the product Banach space. -/
lemma dense_prod_submodule {D₁ : Submodule ℂ E₁} {D₂ : Submodule ℂ E₂}
    (h₁ : Dense (D₁ : Set E₁)) (h₂ : Dense (D₂ : Set E₂)) :
    Dense ((D₁.prod D₂ : Submodule ℂ (E₁ × E₂)) : Set (E₁ × E₂)) := by
  have heq : ((D₁.prod D₂ : Submodule ℂ (E₁ × E₂)) : Set (E₁ × E₂)) =
      (D₁ : Set E₁) ×ˢ (D₂ : Set E₂) := by
    ext ⟨x, y⟩; simp [Submodule.mem_prod]
  rw [heq]
  exact h₁.prod h₂

end Combinators

/-! ## 1. M1 — Sectoriality of the Neumann Ornstein–Uhlenbeck realization `ouGenLin` -/

section OUSectorial

variable {a : ℝ}

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2
local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Sector denominator bound (part 1)**: if `α ≥ 0`, `t ≥ 0`, and `z.re ≥ -α |z.im|`, then
`‖z‖ ≤ √(α² + 1) * ‖z + t‖`. -/
lemma norm_le_sqrt_mul_norm_add_ofReal {α t : ℝ} {z : ℂ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hz : -(α * |z.im|) ≤ z.re) :
    ‖z‖ ≤ Real.sqrt (α ^ 2 + 1) * ‖z + (t : ℂ)‖ := by
  have hsq : ‖z‖ ^ 2 ≤ (α ^ 2 + 1) * ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    rcases le_or_gt 0 z.re with hre | hre
    · nlinarith [sq_nonneg α, sq_nonneg z.im, sq_nonneg (z.re + t), mul_nonneg hre ht]
    · have habs : -z.re ≤ α * |z.im| := by linarith
      have hre_sq : z.re ^ 2 ≤ α ^ 2 * z.im ^ 2 := by
        have h1 : (-z.re) ^ 2 ≤ (α * |z.im|) ^ 2 :=
          pow_le_pow_left₀ (by linarith) habs 2
        rw [neg_sq, mul_pow, sq_abs] at h1
        exact h1
      nlinarith [sq_nonneg α, sq_nonneg (z.re + t)]
  have hroot : (Real.sqrt (α ^ 2 + 1) * ‖z + (t : ℂ)‖) ^ 2 = (α ^ 2 + 1) * ‖z + (t : ℂ)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hroot] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Sector denominator bound (part 2)**: if `α > 0`, `t ≥ 0`, and `z.re ≥ -α |z.im|`, then
`t ≤ √(α² + 1) * ‖z + t‖`. Uses the exact square identity
`α²((α² + 1)((x + t)² + y²) - t²) = (α²t + (α² + 1)x)² + (α² + 1)(α²y² - x²) ≥ 0`. -/
lemma ofReal_le_sqrt_mul_norm_add {α t : ℝ} {z : ℂ}
    (hα : 0 < α) (ht : 0 ≤ t) (hz : -(α * |z.im|) ≤ z.re) :
    t ≤ Real.sqrt (α ^ 2 + 1) * ‖z + (t : ℂ)‖ := by
  have hsq : t ^ 2 ≤ (α ^ 2 + 1) * ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    rcases le_or_gt 0 z.re with hre | hre
    · nlinarith [sq_nonneg α, sq_nonneg z.im, sq_nonneg z.re, mul_nonneg hre ht]
    · have habs : -z.re ≤ α * |z.im| := by linarith
      have hre_sq : z.re ^ 2 ≤ α ^ 2 * z.im ^ 2 := by
        have h1 : (-z.re) ^ 2 ≤ (α * |z.im|) ^ 2 :=
          pow_le_pow_left₀ (by linarith) habs 2
        rw [neg_sq, mul_pow, sq_abs] at h1
        exact h1
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      have hid : α ^ 2 * ((α ^ 2 + 1) * ((z.re + t) * (z.re + t) + z.im * z.im) - t ^ 2) =
          (α ^ 2 * t + (α ^ 2 + 1) * z.re) ^ 2 + (α ^ 2 + 1) * (α ^ 2 * z.im ^ 2 - z.re ^ 2) := by
        ring
      have hnn : 0 ≤ α ^ 2 * ((α ^ 2 + 1) * ((z.re + t) * (z.re + t) + z.im * z.im) - t ^ 2) := by
        rw [hid]
        have : 0 ≤ α ^ 2 * z.im ^ 2 - z.re ^ 2 := sub_nonneg.mpr hre_sq
        nlinarith [sq_nonneg (α ^ 2 * t + (α ^ 2 + 1) * z.re), sq_nonneg α]
      have hsub : 0 ≤ (α ^ 2 + 1) * ((z.re + t) * (z.re + t) + z.im * z.im) - t ^ 2 :=
        nonneg_of_mul_nonneg_right hnn hα2
      linarith
  have hroot : (Real.sqrt (α ^ 2 + 1) * ‖z + (t : ℂ)‖) ^ 2 = (α ^ 2 + 1) * ‖z + (t : ℂ)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hroot] at hsq
  exact (pow_le_pow_iff_left₀ ht (by positivity) two_ne_zero).mp hsq

/-- Tightening the operator norm bound of `lpDiag` when a smaller uniform bound holds. -/
lemma lpDiag_norm_le_of {d : ℕ → ℂ} {D B : ℝ} (hD0 : 0 ≤ D) (hD : ∀ n, ‖d n‖ ≤ D)
    (hB0 : 0 ≤ B) (hB : ∀ n, ‖d n‖ ≤ B) :
    ‖lpDiag d D hD0 hD‖ ≤ B := by
  have heq : lpDiag d D hD0 hD = lpDiag d B hB0 hB := by
    ext c n; rfl
  rw [heq]
  exact lpDiag_norm_le d B hB0 hB

/-- **M1 (Density of the OU domain)**: `ouDomain ha` is dense in `Lp ℂ 2 (ouMeasure a)` because it
contains the Hermite Hilbert basis `hermiteBasis ha`. -/
theorem ouDomain_dense (ha : 0 < a) :
    Dense ((ouDomain ha : Submodule ℂ (Lp ℂ 2 (ouMeasure a))) : Set (Lp ℂ 2 (ouMeasure a))) := by
  have hle : Submodule.span ℂ (Set.range (hermiteBasis ha)) ≤ ouDomain ha := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hermiteBasis_mem_ouDomain ha n
  have htop : (ouDomain ha).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← (hermiteBasis ha).dense_span]
    exact Submodule.topologicalClosure_mono hle
  intro x
  have hx : x ∈ (ouDomain ha).topologicalClosure := by rw [htop]; trivial
  exact hx

/-- Positive lower bound `max z.re |z.im|` for `‖z + t‖` (`t ≥ 0`) on `Complex.slitPlane`. -/
def slitDist (z : ℂ) : ℝ := max z.re |z.im|

lemma slitDist_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < slitDist z := by
  rw [Complex.mem_slitPlane_iff] at hz
  unfold slitDist
  rcases hz with hre | him
  · exact lt_of_lt_of_le hre (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr him) (le_max_right _ _)

lemma slitDist_le_norm_add {z : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    slitDist z ≤ ‖z + (t : ℂ)‖ := by
  unfold slitDist
  refine max_le ?_ ?_
  · calc z.re ≤ z.re + t := by linarith
      _ = (z + (t : ℂ)).re := by simp
      _ ≤ |(z + (t : ℂ)).re| := le_abs_self _
      _ ≤ ‖z + (t : ℂ)‖ := Complex.abs_re_le_norm _
  · calc |z.im| = |(z + (t : ℂ)).im| := by simp
      _ ≤ ‖z + (t : ℂ)‖ := Complex.abs_im_le_norm _

lemma ou_den_ne_zero (ha : 0 < a) {z : ℂ} (hz : z ∈ Complex.slitPlane) (n : ℕ) :
    z + 2 * (a : ℂ) * (n : ℂ) ≠ 0 := by
  have hpos : 0 < ‖z + ((2 * a * n : ℝ) : ℂ)‖ :=
    lt_of_lt_of_le (slitDist_pos hz) (slitDist_le_norm_add (by positivity))
  have hne : z + ((2 * a * n : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp hpos
  simpa [mul_assoc] using hne

lemma resCoeff_le_slit (ha : 0 < a) {z : ℂ} (hz : z ∈ Complex.slitPlane) (n : ℕ) :
    ‖resCoeff a z n‖ ≤ (slitDist z)⁻¹ := by
  rw [norm_resCoeff]
  have hle : slitDist z ≤ ‖z + 2 * (a : ℂ) * (n : ℂ)‖ := by
    have h := slitDist_le_norm_add (z := z) (t := 2 * a * n) (by positivity)
    simpa [mul_assoc] using h
  exact inv_anti₀ (slitDist_pos hz) hle

lemma sector_zero_subset_slitPlane {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    sector 0 θ ⊆ Complex.slitPlane := by
  intro z hz
  rw [mem_sector_iff hθ1 hθ2] at hz
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hre : 0 ≤ z.re := by simp [him] at hz; linarith
    rcases eq_or_lt_of_le hre with h0 | hpos
    · exfalso; apply hz.1; apply Complex.ext <;> simp [← h0, him]
    · exact hpos
  · exact Or.inr him

open Classical in
/-- **The global diagonal OU resolvent** `(z - 𝒜₁)⁻¹` on `Complex.slitPlane` (`0` outside). -/
noncomputable def ouRes (ha : 0 < a) (z : ℂ) : 𝓗 →L[ℂ] 𝓗 :=
  if hz : z ∈ Complex.slitPlane then
    hermOp ha (lpDiag (resCoeff a z) (slitDist z)⁻¹ (inv_nonneg.mpr (slitDist_pos hz).le)
      (resCoeff_le_slit ha hz))
  else 0

lemma repr_ouRes (ha : 0 < a) {z : ℂ} (hz : z ∈ Complex.slitPlane) (u : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (ouRes ha z u) : ℕ → ℂ) n =
      resCoeff a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  simp only [ouRes, hz, ↓reduceDIte, repr_hermOp, lpDiag_apply]

lemma ouRes_mem_ouDomain (ha : 0 < a) {z : ℂ} (hz : z ∈ Complex.slitPlane) (u : 𝓗) :
    ouRes ha z u ∈ ouDomain ha := by
  show Memℓp _ 2
  have hb : ∀ n : ℕ, ‖(2 * (a : ℂ) * (n : ℂ)) * resCoeff a z n‖ ≤ 1 + ‖z‖ * (slitDist z)⁻¹ := by
    intro n
    have hne := ou_den_ne_zero ha hz n
    have heq : (2 * (a : ℂ) * (n : ℂ)) * resCoeff a z n = 1 - z * resCoeff a z n := by
      unfold resCoeff
      have h1 : (z + 2 * (a : ℂ) * (n : ℂ)) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ = 1 :=
        mul_inv_cancel₀ hne
      linear_combination h1
    rw [heq]
    calc ‖1 - z * resCoeff a z n‖ ≤ ‖(1 : ℂ)‖ + ‖z * resCoeff a z n‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖resCoeff a z n‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + ‖z‖ * (slitDist z)⁻¹ := by gcongr; exact resCoeff_le_slit ha hz n
  have := memℓp_weight hb ((hermiteBasis ha).repr u)
  convert this using 1
  funext n
  rw [repr_ouRes ha hz u n]; ring

/-- `ouRes ha` is a two-sided resolvent of `ouGenLin ha` on `Complex.slitPlane`. -/
theorem ouRes_isResolventOn (ha : 0 < a) :
    IsResolventOn (ouGenLin ha) Complex.slitPlane (ouRes ha) := by
  refine ⟨fun z hz g => ouRes_mem_ouDomain ha hz g, fun z hz g => ?_, fun z hz u => ?_⟩
  · apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
    have hmul : (z + 2 * (a : ℂ) * (n : ℂ)) * resCoeff a z n = 1 :=
      mul_inv_cancel₀ (ou_den_ne_zero ha hz n)
    change ((hermiteBasis ha).repr (z • ouRes ha z g - ouGen ha ⟨ouRes ha z g, _⟩) : ℕ → ℂ) n = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, repr_ouGen, repr_ouRes ha hz g n]
    linear_combination ((hermiteBasis ha).repr g : ℕ → ℂ) n * hmul
  · apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
    have hmul : (z + 2 * (a : ℂ) * (n : ℂ)) * resCoeff a z n = 1 :=
      mul_inv_cancel₀ (ou_den_ne_zero ha hz n)
    change ((hermiteBasis ha).repr (ouRes ha z (z • (u : 𝓗) - ouGen ha u)) : ℕ → ℂ) n = _
    rw [repr_ouRes ha hz _ n, map_sub, lp.coeFn_sub, Pi.sub_apply, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, repr_ouGen]
    linear_combination ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) n * hmul

/-- Sector norm bound for `ouRes ha`: on `sector 0 θ`, `‖ouRes ha z‖ ≤ √((sectorSlope θ)² + 1) / ‖z‖`. -/
lemma norm_ouRes_le_sector (ha : 0 < a) {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
    {z : ℂ} (hz : z ∈ sector 0 θ) :
    ‖ouRes ha z‖ ≤ Real.sqrt ((sectorSlope θ) ^ 2 + 1) / ‖z - ((0 : ℝ) : ℂ)‖ := by
  have hz_slit : z ∈ Complex.slitPlane := sector_zero_subset_slitPlane hθ1 hθ2 hz
  have hz_lin := (mem_sector_iff hθ1 hθ2).mp hz
  have hα0 : 0 < sectorSlope θ := sectorSlope_pos hθ1 hθ2
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz_lin.1)
  have hre : -(sectorSlope θ * |z.im|) ≤ z.re := by linarith [hz_lin.2]
  simp only [ouRes, hz_slit, ↓reduceDIte, Complex.ofReal_zero, sub_zero]
  refine (norm_hermOp_le ha _).trans (lpDiag_norm_le_of _ _ (by positivity) fun n => ?_)
  rw [norm_resCoeff]
  have hden := norm_le_sqrt_mul_norm_add_ofReal (α := sectorSlope θ) (t := 2 * a * n)
    hα0.le (by positivity) hre
  have hden' : ‖z‖ ≤ Real.sqrt ((sectorSlope θ) ^ 2 + 1) * ‖z + 2 * (a : ℂ) * (n : ℂ)‖ := by
    simpa [mul_assoc] using hden
  have hpos_den : 0 < ‖z + 2 * (a : ℂ) * (n : ℂ)‖ :=
    norm_pos_iff.mpr (ou_den_ne_zero ha hz_slit n)
  rw [le_div_iff₀ hz_pos, inv_mul_le_iff₀ hpos_den]
  linarith

/-- **M1 (Sectoriality of the Neumann OU operator `𝒜₁`)**: for every `θ ∈ (π/2, π)`, `ouGenLin ha`
is sectorial on `sector 0 θ` with `ω = 0` and `M = √((sectorSlope θ)² + 1)`. -/
theorem ouGenLin_isSectorial (ha : 0 < a) {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    IsSectorial (ouGenLin ha) Complex.slitPlane (ouRes ha) 0 θ
      (Real.sqrt ((sectorSlope θ) ^ 2 + 1)) := by
  refine ⟨Complex.isOpen_slitPlane, ouRes_isResolventOn ha, hθ1, hθ2, ?_,
    sector_zero_subset_slitPlane hθ1 hθ2, fun z hz => norm_ouRes_le_sector ha hθ1 hθ2 hz⟩
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (sectorSlope θ)]

/-- **M1 (Sectoriality of `ouGenLin ha` on `nonEig (ouGenLin ha)`)** with the global compact
resolvent family `Γ` of `thermal_resolvent_family`. -/
theorem ouGenLin_isSectorial_nonEig (ha : 0 < a) {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    ∃ Γ : ℂ → 𝓗 →L[ℂ] 𝓗,
      IsSectorial (ouGenLin ha) (nonEig (ouGenLin ha)) Γ 0 θ
        (Real.sqrt ((sectorSlope θ) ^ 2 + 1)) ∧
      (∀ z, IsCompactOperator (Γ z)) := by
  obtain ⟨Γ, HΓ, -, hU, hcpt⟩ := thermal_resolvent_family ha
  exact ⟨Γ, isSectorial_on_nonEig (ouGenLin_isSectorial ha hθ1 hθ2) hU HΓ, hcpt⟩

end OUSectorial

/-! ## 2. M1 (part 2) — Sectoriality of the fuel operators `freeOpLin` (`Λ𝒜₁`) and `commonLin` -/

section FuelSectorial

variable {a ν : ℝ}

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2
local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The free fuel operator `𝒜_ν = Λ𝒜₁ = ν∂² - ax∂` as a linear map on `ouDomain ha`. -/
noncomputable def freeOpLin (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ouDomain ha →ₗ[ℂ] 𝓗 where
  toFun := freeOp ha hν1 hν2
  map_add' u v := by simp only [freeOp, ouGen_add, map_add]
  map_smul' c u := by simp only [freeOp, ouGen_smul, map_smul, RingHom.id_apply]

lemma freeOpLin_apply (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) :
    freeOpLin ha hν1 hν2 u = freeOp ha hν1 hν2 u := rfl

/-- `freeOpLin = ν • ouGen - ((1 - ν) a) • dilOp` (`FreeGraph.freeOp_eq`). -/
lemma freeOpLin_eq_ouGen_dilOp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : ouDomain ha) :
    freeOpLin ha hν1 hν2 u = (ν : ℂ) • ouGen ha u - (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u :=
  freeOp_eq ha hν1 hν2 u

/-- Open sector `{z : ℂ | 0 < z.re + (5/4)|z.im|}` strictly containing `sector 0 (3π/4)`. -/
def freeOpen : Set ℂ := {z : ℂ | 0 < z.re + (5 / 4 : ℝ) * |z.im|}

lemma isOpen_freeOpen : IsOpen freeOpen := by
  have hc : Continuous (fun z : ℂ => z.re + (5 / 4 : ℝ) * |z.im|) :=
    Complex.continuous_re.add (continuous_const.mul Complex.continuous_im.abs)
  exact isOpen_lt continuous_const hc

lemma freeOpen_subset_slitPlane : freeOpen ⊆ Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left; simp only [freeOpen, mem_setOf_eq, him, abs_zero, mul_zero, add_zero] at hz; exact hz
  · exact Or.inr him

lemma sector_three_pi_div_four_subset_freeOpen : sector 0 (3 * π / 4) ⊆ freeOpen := by
  intro z hz
  have h1 : π / 2 < 3 * π / 4 := by linarith [Real.pi_pos]
  have h2 : 3 * π / 4 < π := by linarith [Real.pi_pos]
  rw [mem_sector_iff h1 h2, sectorSlope_three_pi_div_four] at hz
  simp only [freeOpen, mem_setOf_eq]
  by_cases him : z.im = 0
  · have hre : 0 ≤ z.re := by simp [him] at hz; linarith
    rcases eq_or_lt_of_le hre with h0 | hpos
    · exfalso; apply hz.1; apply Complex.ext <;> simp [← h0, him]
    · simp [him, hpos]
  · have hpos : 0 < |z.im| := abs_pos.mpr him
    linarith [hz.2]

/-- Complex relative-perturbation coefficient
`κ_n(z) = (1 - ν) θ_n (2a(n+1)) / (z + 2a(n+1))` in `(z - Λ𝒜₁) R₀(z) = I + K(z)`. -/
noncomputable def freeKappa (a ν : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ((1 - ν : ℝ) : ℂ) * thetaC n * ((2 * a * ((n : ℝ) + 1) : ℝ) : ℂ) * resCoeff a z (n + 1)

lemma norm_freeKappa_le_open (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (hz : z ∈ freeOpen) (n : ℕ) :
    ‖freeKappa a ν z n‖ ≤ 7 / 8 := by
  have hz_slit := freeOpen_subset_slitPlane hz
  have hre : -((5 / 4 : ℝ) * |z.im|) ≤ z.re := by
    simp only [freeOpen, mem_setOf_eq] at hz; linarith
  have hden := ofReal_le_sqrt_mul_norm_add (α := 5 / 4) (t := 2 * a * ((n : ℝ) + 1))
    (by norm_num) (by positivity) hre
  have hsqrt : Real.sqrt ((5 / 4 : ℝ) ^ 2 + 1) ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hden_pos : 0 < ‖z + 2 * (a : ℂ) * ((n + 1 : ℕ) : ℂ)‖ :=
    norm_pos_iff.mpr (ou_den_ne_zero ha hz_slit (n + 1))
  have hden' : 2 * a * ((n : ℝ) + 1) ≤ (7 / 4) * ‖z + 2 * (a : ℂ) * ((n + 1 : ℕ) : ℂ)‖ := by
    have h1 : 2 * a * ((n : ℝ) + 1) ≤
        Real.sqrt ((5 / 4 : ℝ) ^ 2 + 1) * ‖z + 2 * (a : ℂ) * ((n + 1 : ℕ) : ℂ)‖ := by
      simpa [mul_assoc, Nat.cast_add, Nat.cast_one] using hden
    exact h1.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
  have hratio : (2 * a * ((n : ℝ) + 1)) * ‖resCoeff a z (n + 1)‖ ≤ 7 / 4 := by
    rw [norm_resCoeff, ← div_eq_mul_inv, div_le_iff₀ hden_pos]
    exact hden'
  unfold freeKappa
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - ν),
    abs_of_nonneg (by positivity : 0 ≤ 2 * a * ((n : ℝ) + 1))]
  have hθ := thetaC_le n
  have hν : 1 - ν ≤ 1 / 2 := by linarith
  calc (1 - ν) * ‖thetaC n‖ * (2 * a * ((n : ℝ) + 1)) * ‖resCoeff a z (n + 1)‖
      = (1 - ν) * ‖thetaC n‖ * ((2 * a * ((n : ℝ) + 1)) * ‖resCoeff a z (n + 1)‖) := by ring
    _ ≤ (1 / 2) * 1 * (7 / 4) := by
        gcongr
        all_goals first | exact norm_nonneg _ | positivity
    _ = 7 / 8 := by norm_num

lemma norm_freeKappa_le_sector (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (hz : z ∈ sector 0 (3 * π / 4)) (n : ℕ) :
    ‖freeKappa a ν z n‖ ≤ 3 / 4 := by
  have hz_open := sector_three_pi_div_four_subset_freeOpen hz
  have hz_slit := freeOpen_subset_slitPlane hz_open
  have h1 : π / 2 < 3 * π / 4 := by linarith [Real.pi_pos]
  have h2 : 3 * π / 4 < π := by linarith [Real.pi_pos]
  have hz_lin := (mem_sector_iff h1 h2).mp hz
  rw [sectorSlope_three_pi_div_four] at hz_lin
  have hre : -((1 : ℝ) * |z.im|) ≤ z.re := by linarith [hz_lin.2]
  have hden := ofReal_le_sqrt_mul_norm_add (α := 1) (t := 2 * a * ((n : ℝ) + 1))
    one_pos (by positivity) hre
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 1) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hden_pos : 0 < ‖z + 2 * (a : ℂ) * ((n + 1 : ℕ) : ℂ)‖ :=
    norm_pos_iff.mpr (ou_den_ne_zero ha hz_slit (n + 1))
  have hden' : 2 * a * ((n : ℝ) + 1) ≤ (3 / 2) * ‖z + 2 * (a : ℂ) * ((n + 1 : ℕ) : ℂ)‖ := by
    have h1' : 2 * a * ((n : ℝ) + 1) ≤
        Real.sqrt ((1 : ℝ) ^ 2 + 1) * ‖z + 2 * (a : ℂ) * ((n + 1 : ℕ) : ℂ)‖ := by
      simpa [mul_assoc, Nat.cast_add, Nat.cast_one] using hden
    exact h1'.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
  have hratio : (2 * a * ((n : ℝ) + 1)) * ‖resCoeff a z (n + 1)‖ ≤ 3 / 2 := by
    rw [norm_resCoeff, ← div_eq_mul_inv, div_le_iff₀ hden_pos]
    exact hden'
  unfold freeKappa
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - ν),
    abs_of_nonneg (by positivity : 0 ≤ 2 * a * ((n : ℝ) + 1))]
  have hθ := thetaC_le n
  have hν : 1 - ν ≤ 1 / 2 := by linarith
  calc (1 - ν) * ‖thetaC n‖ * (2 * a * ((n : ℝ) + 1)) * ‖resCoeff a z (n + 1)‖
      = (1 - ν) * ‖thetaC n‖ * ((2 * a * ((n : ℝ) + 1)) * ‖resCoeff a z (n + 1)‖) := by ring
    _ ≤ (1 / 2) * 1 * (3 / 2) := by
        gcongr
        all_goals first | exact norm_nonneg _ | positivity
    _ = 3 / 4 := by norm_num

open Classical in
/-- The shift operator `K(z)` on `ℓ²` appearing in `(z - Λ𝒜₁) R₀(z) = I + K(z)`. -/
noncomputable def freeShiftOp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (z : ℂ) :
    ℓ² →L[ℂ] ℓ² :=
  if hz : z ∈ freeOpen then
    (lpDiag (freeKappa a ν z) (7 / 8) (by norm_num)
      (norm_freeKappa_le_open ha hν1 hν2 hz)).comp lpShift
  else 0

lemma norm_freeShiftOp_lt_one (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (hz : z ∈ freeOpen) :
    ‖freeShiftOp ha hν1 hν2 z‖ < 1 := by
  simp only [freeShiftOp, hz, ↓reduceDIte]
  calc ‖(lpDiag (freeKappa a ν z) (7 / 8) (by norm_num)
          (norm_freeKappa_le_open ha hν1 hν2 hz)).comp lpShift‖
      ≤ ‖lpDiag (freeKappa a ν z) (7 / 8) (by norm_num)
          (norm_freeKappa_le_open ha hν1 hν2 hz)‖ * ‖lpShift‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (7 / 8) * 1 := mul_le_mul (lpDiag_norm_le _ _ _ _) lpShift_norm_le (norm_nonneg _)
        (by norm_num)
    _ < 1 := by norm_num

lemma norm_freeShiftOp_le_sector (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (hz : z ∈ sector 0 (3 * π / 4)) :
    ‖freeShiftOp ha hν1 hν2 z‖ ≤ 3 / 4 := by
  have hz_open := sector_three_pi_div_four_subset_freeOpen hz
  simp only [freeShiftOp, hz_open, ↓reduceDIte]
  have hdiag : ‖lpDiag (freeKappa a ν z) (7 / 8) (by norm_num)
      (norm_freeKappa_le_open ha hν1 hν2 hz_open)‖ ≤ 3 / 4 :=
    lpDiag_norm_le_of (by norm_num) _ (by norm_num) (norm_freeKappa_le_sector ha hν1 hν2 hz)
  calc ‖(lpDiag (freeKappa a ν z) (7 / 8) (by norm_num)
          (norm_freeKappa_le_open ha hν1 hν2 hz_open)).comp lpShift‖
      ≤ ‖lpDiag (freeKappa a ν z) (7 / 8) (by norm_num)
          (norm_freeKappa_le_open ha hν1 hν2 hz_open)‖ * ‖lpShift‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (3 / 4) * 1 := mul_le_mul hdiag lpShift_norm_le (norm_nonneg _) (by norm_num)
    _ = 3 / 4 := mul_one _

/-- If `‖A‖ < 1` in a Banach algebra of bounded operators, `Ring.inverse (1 + A)` is a two-sided
inverse of `1 + A`. -/
lemma inverse_one_add_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {A : F →L[ℂ] F} (hA : ‖A‖ < 1) :
    (1 + A) * Ring.inverse (1 + A) = 1 ∧ Ring.inverse (1 + A) * (1 + A) = 1 := by
  have hneg : ‖-A‖ < 1 := by simpa using hA
  set u := Units.oneSub (-A) hneg
  have hval : (u : F →L[ℂ] F) = 1 + A := by
    rw [Units.val_oneSub, sub_neg_eq_add]
  have hinv : Ring.inverse (1 + A) = (u⁻¹ : (F →L[ℂ] F)ˣ) := by
    rw [← hval, Ring.inverse_unit]
  constructor
  · rw [hinv, ← hval, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [hinv, ← hval, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Norm bound `‖Ring.inverse (1 + A)‖ ≤ 4` when `‖A‖ ≤ 3 / 4`. -/
lemma norm_inverse_one_add_le_four {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {A : F →L[ℂ] F} (hA : ‖A‖ ≤ 3 / 4) :
    ‖Ring.inverse (1 + A)‖ ≤ 4 := by
  have hlt : ‖A‖ < 1 := lt_of_le_of_lt hA (by norm_num)
  have hmul := (inverse_one_add_mul hlt).1
  have heq : Ring.inverse (1 + A) = 1 - A * Ring.inverse (1 + A) := by
    linear_combination (norm := noncomm_ring) hmul
  have hle : ‖Ring.inverse (1 + A)‖ ≤ 1 + (3 / 4) * ‖Ring.inverse (1 + A)‖ := by
    calc ‖Ring.inverse (1 + A)‖ = ‖1 - A * Ring.inverse (1 + A)‖ := congrArg norm heq
      _ ≤ ‖(1 : F →L[ℂ] F)‖ + ‖A * Ring.inverse (1 + A)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖A‖ * ‖Ring.inverse (1 + A)‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
      _ ≤ 1 + (3 / 4) * ‖Ring.inverse (1 + A)‖ := by gcongr
  linarith

/-- Key algebraic identity for complex `z ∈ freeOpen`:
`(z - Λ𝒜₁)(ouRes ha z v) = hermOp ha (1 + freeShiftOp ha hν1 hν2 z) v`. -/
lemma freeOp_ouRes_identity (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (hz : z ∈ freeOpen) (v : 𝓗) :
    z • ouRes ha z v - freeOp ha hν1 hν2 ⟨ouRes ha z v,
        ouRes_mem_ouDomain ha (freeOpen_subset_slitPlane hz) v⟩ =
      hermOp ha (1 + freeShiftOp ha hν1 hν2 z) v := by
  have hz_slit := freeOpen_subset_slitPlane hz
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  have hmul : (z + 2 * (a : ℂ) * (n : ℂ)) * resCoeff a z n = 1 :=
    mul_inv_cancel₀ (ou_den_ne_zero ha hz_slit n)
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    freeOp, repr_hermOp, lamUnit_apply, repr_ouGen, repr_ouGen,
    repr_ouRes ha hz_slit v n, repr_ouRes ha hz_slit v (n + 1),
    repr_hermOp, add_apply, one_apply_eq_self, lp.coeFn_add, Pi.add_apply]
  simp only [freeShiftOp, hz, ↓reduceDIte, ContinuousLinearMap.comp_apply, lpDiag_apply, lpShift_apply,
    freeKappa]
  push_cast
  linear_combination ((hermiteBasis ha).repr v : ℕ → ℂ) n * hmul

/-- **Explicit resolvent of the free fuel operator `𝒜_ν = Λ𝒜₁`** on `freeOpen`:
`R_free(z) = (z - 𝒜₁)⁻¹ (I + K(z))⁻¹`. -/
noncomputable def freeRes (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (z : ℂ) : 𝓗 →L[ℂ] 𝓗 :=
  ouRes ha z * hermOp ha (Ring.inverse (1 + freeShiftOp ha hν1 hν2 z))

/-- `freeRes` is a two-sided resolvent of `freeOpLin` on `freeOpen`. -/
theorem freeRes_isResolventOn (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    IsResolventOn (freeOpLin ha hν1 hν2) freeOpen (freeRes ha hν1 hν2) := by
  refine ⟨fun z hz g => ouRes_mem_ouDomain ha (freeOpen_subset_slitPlane hz) _,
    fun z hz g => ?_, fun z hz u => ?_⟩
  · have hlt := norm_freeShiftOp_lt_one ha hν1 hν2 hz
    have hmul := (inverse_one_add_mul hlt).1
    have hz_slit : z ∈ Complex.slitPlane := freeOpen_subset_slitPlane hz
    change z • ouRes ha z (hermOp ha (Ring.inverse (1 + freeShiftOp ha hν1 hν2 z)) g) -
        freeOp ha hν1 hν2 ⟨ouRes ha z (hermOp ha (Ring.inverse (1 + freeShiftOp ha hν1 hν2 z)) g),
          ouRes_mem_ouDomain ha hz_slit _⟩ = g
    rw [freeOp_ouRes_identity ha hν1 hν2 hz, hermOp_hermOp, hmul, hermOp_one]
  · have hz_slit := freeOpen_subset_slitPlane hz
    have hlt := norm_freeShiftOp_lt_one ha hν1 hν2 hz
    have hmul := (inverse_one_add_mul hlt).2
    set w : 𝓗 := z • (u : 𝓗) - ouGen ha u
    have hu_eq : ouRes ha z w = (u : 𝓗) := (ouRes_isResolventOn ha).left z hz_slit u
    have hsub_eq : (⟨ouRes ha z w, ouRes_mem_ouDomain ha hz_slit w⟩ : ouDomain ha) = u :=
      Subtype.ext hu_eq
    have hid : z • (u : 𝓗) - freeOp ha hν1 hν2 u =
        hermOp ha (1 + freeShiftOp ha hν1 hν2 z) w := by
      have h := freeOp_ouRes_identity ha hν1 hν2 hz w
      simpa only [hu_eq, hsub_eq] using h
    change ouRes ha z (hermOp ha (Ring.inverse (1 + freeShiftOp ha hν1 hν2 z))
      (z • (u : 𝓗) - freeOp ha hν1 hν2 u)) = (u : 𝓗)
    rw [hid, hermOp_hermOp, hmul, hermOp_one, hu_eq]

/-- **M1 (Sectoriality of the free fuel operator `𝒜_ν = Λ𝒜₁ = ν∂² - ax∂`)**: for every
`ν ∈ [1/2, 1]`, `freeOpLin ha hν1 hν2` is sectorial on `sector 0 (3π/4)` with `ω = 0` and `M = 6`. -/
theorem freeOpLin_isSectorial (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    IsSectorial (freeOpLin ha hν1 hν2) freeOpen (freeRes ha hν1 hν2) 0 (3 * π / 4) 6 := by
  have h1 : π / 2 < 3 * π / 4 := by linarith [Real.pi_pos]
  have h2 : 3 * π / 4 < π := by linarith [Real.pi_pos]
  refine ⟨isOpen_freeOpen, freeRes_isResolventOn ha hν1 hν2, h1, h2, by norm_num,
    sector_three_pi_div_four_subset_freeOpen, fun z hz => ?_⟩
  have hR0 := norm_ouRes_le_sector ha h1 h2 hz
  rw [sectorSlope_three_pi_div_four] at hR0
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 1) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hR0' : ‖ouRes ha z‖ ≤ (3 / 2) / ‖z - ((0 : ℝ) : ℂ)‖ :=
    hR0.trans (div_le_div_of_nonneg_right hsqrt (norm_nonneg _))
  have hinv : ‖hermOp ha (Ring.inverse (1 + freeShiftOp ha hν1 hν2 z))‖ ≤ 4 :=
    (norm_hermOp_le ha _).trans
      (norm_inverse_one_add_le_four (norm_freeShiftOp_le_sector ha hν1 hν2 hz))
  calc ‖freeRes ha hν1 hν2 z‖
      ≤ ‖ouRes ha z‖ * ‖hermOp ha (Ring.inverse (1 + freeShiftOp ha hν1 hν2 z))‖ := norm_mul_le _ _
    _ ≤ ((3 / 2) / ‖z - ((0 : ℝ) : ℂ)‖) * 4 :=
        mul_le_mul hR0' hinv (norm_nonneg _) (by positivity)
    _ = 6 / ‖z - ((0 : ℝ) : ℂ)‖ := by ring

/-- **M1 (Sectoriality of the common-weight fuel operator `commonLin = Λ𝒜₁ + M_V`)** via bounded
perturbation `Sectorial.IsSectorial.add_bounded`, with explicit shift `ω_V = 24‖M_V‖ + 1`,
angle `3π/4`, and constant `36`. -/
theorem commonLin_isSectorial (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult) :
    IsSectorial (commonLin ha hν1 hν2 Vm)
      {z ∈ freeOpen | ‖(Vm.op : 𝓗 →L[ℂ] 𝓗) * freeRes ha hν1 hν2 z‖ < 1}
      (fun z => freeRes ha hν1 hν2 z * Ring.inverse (1 - (Vm.op : 𝓗 →L[ℂ] 𝓗) * freeRes ha hν1 hν2 z))
      (24 * ‖(Vm.op : 𝓗 →L[ℂ] 𝓗)‖ + 1) (3 * π / 4) 36 := by
  have hpert := (freeOpLin_isSectorial ha hν1 hν2).add_bounded (Vm.op : 𝓗 →L[ℂ] 𝓗)
  have hω : (0 : ℝ) + 2 * 6 * (1 + sectorSlope (3 * π / 4)) * ‖(Vm.op : 𝓗 →L[ℂ] 𝓗)‖ + 1 =
      24 * ‖(Vm.op : 𝓗 →L[ℂ] 𝓗)‖ + 1 := by
    rw [sectorSlope_three_pi_div_four]; ring
  have hM : (2 : ℝ) * 6 * (2 + sectorSlope (3 * π / 4)) = 36 := by
    rw [sectorSlope_three_pi_div_four]; norm_num
  rw [hω, hM] at hpert
  exact isSectorial_congr_linear hpert fun _ => rfl

/-- **M1 (Sectoriality of `commonLin` on `nonEig`)** with the global compact resolvent `Φ` of
`fuel_resolvent_family`. -/
theorem commonLin_isSectorial_nonEig (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult) :
    ∃ Φ : ℂ → 𝓗 →L[ℂ] 𝓗,
      IsSectorial (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ
        (24 * ‖(Vm.op : 𝓗 →L[ℂ] 𝓗)‖ + 1) (3 * π / 4) 36 ∧
      (∀ z, IsCompactOperator (Φ z)) := by
  obtain ⟨Φ, HΦ, -, hU, hcpt⟩ := fuel_resolvent_family ha hν1 hν2 Vm
  exact ⟨Φ, isSectorial_on_nonEig (commonLin_isSectorial ha hν1 hν2 Vm) hU HΦ, hcpt⟩

end FuelSectorial

/-! ## 3. M2 — Sectoriality and analytic semigroup of the coupled operator `coupledLin` -/

section CoupledSectorial

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The bounded multiplier perturbation `(u, v) ↦ (M_V u + M_β v, M_γ u + M_ρ v)` taking the
block-diagonal free operator `(𝒜_ν, 𝒜₁)` to `coupledLin`. -/
noncomputable def coupledPerturb (Vm β γ ρ : Mult) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  ((Vm.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) +
      (β.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗)).prod
    ((γ.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) +
      (ρ.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗))

lemma coupledPerturb_apply (Vm β γ ρ : Mult) (w : 𝓗 × 𝓗) :
    coupledPerturb (a := a) Vm β γ ρ w =
      (Vm.op w.1 + β.op w.2, γ.op w.1 + ρ.op w.2) := rfl

lemma norm_coupledPerturb_le (Vm β γ ρ : Mult) :
    ‖coupledPerturb (a := a) Vm β γ ρ‖ ≤ max (Vm.K + β.K) (γ.K + ρ.K) := by
  have hnn : 0 ≤ max (Vm.K + β.K) (γ.K + ρ.K) :=
    le_max_of_le_left (add_nonneg Vm.K0 β.K0)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun w => ?_
  rw [coupledPerturb_apply, Prod.norm_def, Prod.norm_def]
  have nV := Vm.norm_op_le (μ := ouMeasure a)
  have nβ := β.norm_op_le (μ := ouMeasure a)
  have nγ := γ.norm_op_le (μ := ouMeasure a)
  have nρ := ρ.norm_op_le (μ := ouMeasure a)
  have m1 : ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_left _ _
  have m2 : ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_right _ _
  have hM : 0 ≤ max ‖w.1‖ ‖w.2‖ := le_max_of_le_left (norm_nonneg _)
  refine max_le ?_ ?_
  · calc ‖Vm.op w.1 + β.op w.2‖ ≤ ‖Vm.op w.1‖ + ‖β.op w.2‖ := norm_add_le _ _
      _ ≤ Vm.K * max ‖w.1‖ ‖w.2‖ + β.K * max ‖w.1‖ ‖w.2‖ :=
          add_le_add (((Vm.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.1).trans
              (mul_le_mul nV m1 (norm_nonneg _) Vm.K0))
            (((β.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.2).trans
              (mul_le_mul nβ m2 (norm_nonneg _) β.K0))
      _ = (Vm.K + β.K) * max ‖w.1‖ ‖w.2‖ := by ring
      _ ≤ max (Vm.K + β.K) (γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · calc ‖γ.op w.1 + ρ.op w.2‖ ≤ ‖γ.op w.1‖ + ‖ρ.op w.2‖ := norm_add_le _ _
      _ ≤ γ.K * max ‖w.1‖ ‖w.2‖ + ρ.K * max ‖w.1‖ ‖w.2‖ :=
          add_le_add (((γ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.1).trans
              (mul_le_mul nγ m1 (norm_nonneg _) γ.K0))
            (((ρ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.2).trans
              (mul_le_mul nρ m2 (norm_nonneg _) ρ.K0))
      _ = (γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ := by ring
      _ ≤ max (Vm.K + β.K) (γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hM

/-- The explicit sector shift `ω_c = 24‖coupledPerturb‖ + 1` for `coupledLin`. -/
noncomputable def coupledShift (a : ℝ) (Vm β γ ρ : Mult) : ℝ :=
  24 * ‖coupledPerturb (a := a) Vm β γ ρ‖ + 1

/-- Density of the coupled domain `(ouDomain ha).prod (ouDomain ha)` in `𝓗 × 𝓗`. -/
theorem coupledDomain_dense (ha : 0 < a) :
    Dense (((ouDomain ha).prod (ouDomain ha) : Submodule ℂ (𝓗 × 𝓗)) : Set (𝓗 × 𝓗)) :=
  dense_prod_submodule (ouDomain_dense ha) (ouDomain_dense ha)

/-- **M2 (Sectoriality of the block-diagonal free coupled operator `(𝒜_ν, 𝒜₁)`)** on
`sector 0 (3π/4)` with `ω = 0` and `M = 6`. -/
theorem freeDiag_isSectorial (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    IsSectorial (diagLin (freeOpLin ha hν1 hν2) (ouGenLin ha))
      (freeOpen ∩ Complex.slitPlane)
      (fun z => (freeRes ha hν1 hν2 z).prodMap (ouRes ha z)) 0 (3 * π / 4) 6 := by
  have h1 : π / 2 < 3 * π / 4 := by linarith [Real.pi_pos]
  have h2 : 3 * π / 4 < π := by linarith [Real.pi_pos]
  have hou : IsSectorial (ouGenLin ha) Complex.slitPlane (ouRes ha) 0 (3 * π / 4) 6 := by
    have h := ouGenLin_isSectorial ha h1 h2
    rw [sectorSlope_three_pi_div_four] at h
    refine isSectorial_mono_M h ?_
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hprod := isSectorial_prod (freeOpLin_isSectorial ha hν1 hν2) hou
  simpa only [max_self] using hprod

/-- **M2 (Sectoriality of `coupledLin` with explicit Neumann resolvent)** via `IsSectorial.add_bounded`. -/
theorem coupledLin_isSectorial_explicit (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) :
    let R₀ : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := fun z => (freeRes ha hν1 hν2 z).prodMap (ouRes ha z)
    let K : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := coupledPerturb (a := a) Vm β γ ρ
    IsSectorial (coupledLin ha hν1 hν2 Vm β γ ρ)
      {z ∈ freeOpen ∩ Complex.slitPlane | ‖K * R₀ z‖ < 1}
      (fun z => R₀ z * Ring.inverse (1 - K * R₀ z))
      (coupledShift a Vm β γ ρ) (3 * π / 4) 36 := by
  intro R₀ K
  have hpert := (freeDiag_isSectorial ha hν1 hν2).add_bounded K
  have hω : (0 : ℝ) + 2 * 6 * (1 + sectorSlope (3 * π / 4)) * ‖K‖ + 1 =
      coupledShift a Vm β γ ρ := by
    unfold coupledShift; rw [sectorSlope_three_pi_div_four]; ring
  have hM : (2 : ℝ) * 6 * (2 + sectorSlope (3 * π / 4)) = 36 := by
    rw [sectorSlope_three_pi_div_four]; norm_num
  rw [hω, hM] at hpert
  refine isSectorial_congr_linear hpert fun w => ?_
  refine Prod.ext ?_ ?_
  · show freeOp ha hν1 hν2 ⟨(w : 𝓗 × 𝓗).1, _⟩ + (Vm.op (w : 𝓗 × 𝓗).1 + β.op (w : 𝓗 × 𝓗).2) =
      (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨(w : 𝓗 × 𝓗).1, _⟩) + β.op (w : 𝓗 × 𝓗).2
    simp only [freeOp, commonOp, Mult.op]
    abel
  · show ouGen ha ⟨(w : 𝓗 × 𝓗).2, _⟩ + (γ.op (w : 𝓗 × 𝓗).1 + ρ.op (w : 𝓗 × 𝓗).2) =
      ouGen ha ⟨(w : 𝓗 × 𝓗).2, _⟩ + (γ.op (w : 𝓗 × 𝓗).1 + ρ.op (w : 𝓗 × 𝓗).2)
    rfl

/-- **M2 (Sectoriality of `coupledLin` on `nonEig (coupledLin ...)`)**: upgrades any global
two-sided resolvent `R` on `nonEig (coupledLin ...)` (in particular the one from
`RieszProj.coupled_resolvent` and `RieszProj.coupled_riesz`) to `IsSectorial` with explicit
parameters `(coupledShift a Vm β γ ρ, 3π/4, 36)`. -/
theorem coupledLin_isSectorial_of_resolvent (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R) :
    IsSectorial (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R
      (coupledShift a Vm β γ ρ) (3 * π / 4) 36 :=
  isSectorial_on_nonEig (coupledLin_isSectorial_explicit ha hν1 hν2 Vm β γ ρ) hU HR

/-- **M2 (Existence of sectorial global compact resolvent for `coupledLin`)**. -/
theorem coupledLin_isSectorial (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) :
    ∃ R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗,
      IsSectorial (coupledLin ha hν1 hν2 Vm β γ ρ)
        (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R
        (coupledShift a Vm β γ ρ) (3 * π / 4) 36 ∧
      (∀ z, IsCompactOperator (R z)) := by
  obtain ⟨R, HR, -, hU, hcpt⟩ := coupled_resolvent ha hν1 hν2 Vm β γ ρ
  exact ⟨R, coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR, hcpt⟩

/-- **M2 (Analytic semigroup generated by the realized coupled operator `coupledLin`)**:
bundles `S 0 = 1`, semigroup law, sharp growth `‖S t‖ ≤ C e^{ω_c t}`, commutation with `R w` for
every non-eigenvalue `w`, strong continuity on `[0, ∞)`, smoothing into `D(𝓛)`, two-sided and
one-sided derivatives along `D(𝓛)`, and the Laplace identity for all real `lam > ω_c`. -/
theorem coupledLin_exists_analyticSemigroup (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) :
    let L := coupledLin ha hν1 hν2 Vm β γ ρ
    let ωc := coupledShift a Vm β γ ρ
    ∃ (R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) (S : ℝ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) (C : ℝ),
      IsResolventOn L (nonEig L) R ∧
      (∀ z, IsCompactOperator (R z)) ∧
      0 < C ∧
      S 0 = 1 ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S t * S s = S (t + s)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C * Real.exp (ωc * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ nonEig L, S t * R w = R w * S t) ∧
      (∀ x : 𝓗 × 𝓗, ContinuousOn (fun t => S t x) (Ici 0)) ∧
      (∀ t : ℝ, 0 < t → ∀ x : 𝓗 × 𝓗, S t x ∈ (ouDomain ha).prod (ouDomain ha)) ∧
      (∀ (u : (ouDomain ha).prod (ouDomain ha)) (t : ℝ), 0 < t →
        HasDerivAt (fun τ => S τ u) (S t (L u)) t) ∧
      (∀ (u : (ouDomain ha).prod (ouDomain ha)) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun τ => S τ u) (S t (L u)) (Ici 0) t) ∧
      (∀ (lam : ℝ), ωc < lam → ∀ x : 𝓗 × 𝓗,
        (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S t x) = R (lam : ℂ) x) := by
  intro L ωc
  obtain ⟨R, hS, hcpt⟩ := coupledLin_isSectorial ha hν1 hν2 Vm β γ ρ
  obtain ⟨S, C, hC, h0, hmul, hnorm, hcomm, hcont, hdom, hderiv, hderivW, hlap⟩ :=
    exists_analyticSemigroup hS (coupledDomain_dense ha)
  exact ⟨R, S, C, hS.resolvent, hcpt, hC, h0, hmul, hnorm, hcomm, hcont, hdom,
    hderiv, hderivW, hlap⟩

end CoupledSectorial

end ThermoBlowup.SemigroupReal
