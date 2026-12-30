/-
# Eigenrows of rank-one Riesz projections

A continuous functional `ℓ` with `ℓ(Tu) = λℓ(u)` on `D` (a left eigenvector, or eigenrow) is fixed
by the Riesz projection of a circle around `λ` (`ℓ ∘ Π = ℓ`) and killed by one that leaves `λ`
outside. A rank-one Riesz projection `Π` with `Πφ = φ ≠ 0` is `Π = φ ⊗ ψ` for a unique continuous
row `ψ` with `ψ(φ) = 1`, and `ψ(Tu) = λψ(u)`; every eigenrow `ℓ` for the only eigenvalue `λ`
inside the circle is `ℓ = ℓ(φ)ψ`. This is the **uniqueness of the rank-one dual row** used in
Lemma `ampparamv4:functional` to identify the core row with the normalized eigenrow.
-/
import ThermoBlowup.RieszProj
import Mathlib.Analysis.Normed.Module.HahnBanach

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup

section Row

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- An eigenrow on the resolvent: `(z - λ)ℓ(R(z)g) = ℓ(g)`. -/
lemma functional_resolvent (H : IsResolventOn T U R) (ℓ : E →L[ℂ] ℂ) {lam : ℂ}
    (hℓ : ∀ u : D, ℓ (T u) = lam * ℓ u) {z : ℂ} (hz : z ∈ U) (g : E) :
    (z - lam) * ℓ (R z g) = ℓ g := by
  have h := congrArg ℓ (H.right z hz g)
  rw [map_sub, map_smul, hℓ, smul_eq_mul] at h
  rw [← h]
  ring

/-- **An eigenrow is fixed by the Riesz projection of a circle around its eigenvalue** and killed
by one that leaves the eigenvalue outside. -/
theorem functional_rieszP (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (ℓ : E →L[ℂ] ℂ) {lam : ℂ}
    (hℓ : ∀ u : D, ℓ (T u) = lam * ℓ u) (g : E) :
    (dist lam c < r → ℓ (rieszP R c r g) = ℓ g) ∧
      (r < dist lam c → ℓ (rieszP R c r g) = 0) := by
  have hi := cInt_integrable hr hRc (φ := fun _ => (1 : ℂ)) continuousOn_const
  have hRg : ContinuousOn (fun z => R z g) (sphere c r) :=
    (ContinuousLinearMap.apply ℂ E g).continuous.comp_continuousOn hRc
  have hig : CircleIntegrable (fun z => (1 : ℂ) • R z g) c r :=
    (continuousOn_const.smul hRg).circleIntegrable hr
  have key : ∀ lam' : ℂ, dist lam' c ≠ r → lam' = lam →
      ℓ (rieszP R c r g) = (2 * π * I : ℂ)⁻¹ * ((∮ z in C(c, r), (z - lam')⁻¹) * ℓ g) := by
    intro lam' hne he
    subst he
    unfold rieszP
    rw [ContinuousLinearMap.smul_apply, map_smul, cInt_apply hi, ← clm_circleIntegral ℓ hig,
      smul_eq_mul]
    congr 1
    rw [← smul_eq_mul, ← circleIntegral.integral_smul_const]
    refine circleIntegral.integral_congr hr fun z hz => ?_
    have hne' : z - lam' ≠ 0 := by
      rw [sub_ne_zero]; rintro rfl; exact hne (mem_sphere.mp hz)
    have := functional_resolvent H ℓ hℓ (hS hz) g
    simp only [one_smul, smul_eq_mul]
    rw [← this, ← mul_assoc, inv_mul_cancel₀ hne', one_mul]
  constructor
  · intro hin
    rw [key lam hin.ne rfl, circleIntegral_sub_inv_in hin, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne,
      one_mul]
  · intro hout
    rw [key lam hout.ne' rfl, circleIntegral_sub_inv_out hr hout, zero_mul, mul_zero]

/-- **The row of a rank-one projection**: a rank-one idempotent `Π` with `Πφ = φ ≠ 0` is
`Π = φ ⊗ ψ` for a continuous `ψ` with `ψ(φ) = 1`. -/
theorem exists_row_of_rank_one {P : E →L[ℂ] E}
    (hrank : Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 1) {φ : E} (hφ : P φ = φ)
    (hφ0 : φ ≠ 0) : ∃ ψ : E →L[ℂ] ℂ, (∀ g, P g = ψ g • φ) ∧ ψ φ = 1 := by
  set V := LinearMap.range (P : E →ₗ[ℂ] E)
  have hφV : φ ∈ V := ⟨φ, hφ⟩
  have hne : (⟨φ, hφV⟩ : V) ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
  have hspan := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hrank
  obtain ⟨g₀, -, hg₀⟩ := exists_dual_vector ℂ φ (norm_ne_zero_iff.mpr hφ0)
  have hg₀φ : g₀ φ ≠ 0 := by
    rw [hg₀]; simpa using hφ0
  refine ⟨(g₀ φ)⁻¹ • g₀.comp P, fun g => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hspan ⟨P g, ⟨g, rfl⟩⟩
    have hPg : P g = t • φ := (congrArg Subtype.val ht).symm
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [hPg, map_smul, smul_eq_mul]
    congr 1
    field_simp
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [hφ, inv_mul_cancel₀ hg₀φ]

/-- **Uniqueness of the rank-one dual row**: two continuous functionals fixed by a rank-one
idempotent `Π` (`ℓᵢ ∘ Π = ℓᵢ`) that agree on a nonzero `φ` with `Πφ = φ` are equal. -/
theorem rank_one_dual_unique {P : E →L[ℂ] E}
    (hrank : Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 1) {φ : E} (hφ : P φ = φ)
    (hφ0 : φ ≠ 0) (ℓ₁ ℓ₂ : E →L[ℂ] ℂ) (h1 : ∀ g, ℓ₁ (P g) = ℓ₁ g) (h2 : ∀ g, ℓ₂ (P g) = ℓ₂ g)
    (hn : ℓ₁ φ = ℓ₂ φ) : ℓ₁ = ℓ₂ := by
  obtain ⟨ψ, hψ, -⟩ := exists_row_of_rank_one hrank hφ hφ0
  ext g
  rw [← h1 g, ← h2 g, hψ g, map_smul, map_smul, hn]

/-- **The normalized eigenrow of a rank-one Riesz projection** (the rows of Theorem
`ampv4:theorem` and Lemma `ampparamv4:functional`): if `Π_C` has rank one about the only
eigenvalue `λ` inside `C`, and `φ ≠ 0` is an eigenvector for `λ`, then `Π = φ ⊗ ψ` with `ψ(φ) = 1`
and `ψ(Tu) = λψ(u)`; and every eigenrow `ℓ` for `λ` (`ℓ(Tu) = λℓ(u)` on `D`) is `ℓ = ℓ(φ)ψ`, so
an eigenrow normalized by `ℓ(φ) = 1` is `ψ`. -/
theorem rank_one_eigenrow (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) {lam : ℂ}
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam)
    (hin : dist lam c < r) (φ : D) (hφ0 : (φ : E) ≠ 0) (hφ : T φ = lam • (φ : E)) :
    ∃ ψ : E →L[ℂ] ℂ, (∀ g, rieszP R c r g = ψ g • (φ : E)) ∧ ψ φ = 1 ∧
      (∀ u : D, ψ (T u) = lam * ψ u) ∧
      ∀ ℓ : E →L[ℂ] ℂ, (∀ u : D, ℓ (T u) = lam * ℓ u) → ℓ = ℓ φ • ψ := by
  have hRc := hRd.continuousOn.mono hS
  have hPφ : rieszP R c r φ = φ := rieszP_eigen_in H hr.le hS hRc φ hφ hin
  obtain ⟨ψ, hψ, hψφ⟩ := exists_row_of_rank_one hrank hPφ hφ0
  refine ⟨ψ, hψ, hψφ, fun u => ?_, fun ℓ hℓ => ?_⟩
  · have h1 := rieszP_T_rank_one H hU hRd hcpt hr hS hrank honly u
    rw [hψ, hψ, smul_smul] at h1
    have h2 := congrArg ψ h1
    rw [map_smul, map_smul, hψφ, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
    exact h2
  · ext g
    have hfix := (functional_rieszP H hr.le hS hRc ℓ hℓ g).1 hin
    rw [hψ g, map_smul, smul_eq_mul] at hfix
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, ← hfix, mul_comm]

end Row

end ThermoBlowup
