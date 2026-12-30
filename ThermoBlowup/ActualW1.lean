/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 1: a real normalized eigenvector of a real simple eigenvalue.

If the Riesz projection `Π` of a circle about a real point has rank one and contains an
eigenvector `w` of the real coupled operator `𝓛` for a real eigenvalue `λ`, then `w̄` is again an
eigenvector, `Πw̄ = w̄`, so `w̄ = tw`; `w + w̄` (if `t ≠ -1`) or `iw` (if `t = -1`) is a real
eigenvector, and its normalization `φ`, `‖φ‖ = 1`, is real, fixed by `Π`, with `𝓛φ = λφ`
(`real_eigvec_rank_one`).
-/
import ThermoBlowup.ActualB29

open MeasureTheory Set Filter Topology Metric ComplexConjugate

namespace ThermoBlowup

section RealEig

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma Lp_star_star' (u : 𝓗) : star (star u) = u := by
  apply Lp.ext
  filter_upwards [Lp_star_ae (star u), Lp_star_ae u] with x h1 h2
  rw [h1, h2, Complex.conj_conj]

lemma Prod_Lp_star_star (p : 𝓗 × 𝓗) : star (star p) = p :=
  Prod.ext (by simp only [Prod.fst_star, Lp_star_star']) (by simp only [Prod.snd_star, Lp_star_star'])

/-- **A real normalized eigenvector in a rank-one Riesz range.** -/
theorem real_eigvec_rank_one (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → ((𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗))}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere c r))
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) = 1)
    {lam : ℝ} (hlam : dist (lam : ℂ) c < r)
    (w : (ouDomain ha).prod (ouDomain ha)) (hw0 : (w : 𝓗 × 𝓗) ≠ 0)
    (hwe : coupledOp ha hν1 hν2 Vm β γ ρ w = (lam : ℂ) • (w : 𝓗 × 𝓗)) :
    ∃ φ : (ouDomain ha).prod (ouDomain ha), (φ : 𝓗 × 𝓗) ≠ 0 ∧ ‖(φ : 𝓗 × 𝓗)‖ = 1 ∧
      star (φ : 𝓗 × 𝓗) = φ ∧
      coupledOp ha hν1 hν2 Vm β γ ρ φ = (lam : ℂ) • (φ : 𝓗 × 𝓗) ∧
      rieszP R c r (φ : 𝓗 × 𝓗) = φ := by
  -- the conjugate eigenvector
  have hse : coupledOp ha hν1 hν2 Vm β γ ρ (starProdDom ha w) =
      (lam : ℂ) • ((starProdDom ha w : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) := by
    rw [coupledOp_star, hwe, Prod_Lp_star_smul, Complex.conj_ofReal, coe_starProdDom]
  have hfw : rieszP R c r (w : 𝓗 × 𝓗) = w := rieszP_eigen_in H hr hS hRc w hwe hlam
  have hfs : rieszP R c r (star (w : 𝓗 × 𝓗)) = star (w : 𝓗 × 𝓗) := by
    have := rieszP_eigen_in H hr hS hRc (starProdDom ha w) hse hlam
    rwa [coe_starProdDom] at this
  -- rank one: `w̄ = tw`
  obtain ⟨t, ht⟩ : ∃ t : ℂ, star (w : 𝓗 × 𝓗) = t • (w : 𝓗 × 𝓗) := by
    have hmem : (⟨(w : 𝓗 × 𝓗), ⟨(w : 𝓗 × 𝓗), hfw⟩⟩ :
        LinearMap.range (rieszP R c r : (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) ≠ 0 :=
      fun h => hw0 (congrArg Subtype.val h)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hmem).mp hrank
      ⟨star (w : 𝓗 × 𝓗), ⟨star (w : 𝓗 × 𝓗), hfs⟩⟩
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  -- a real eigenvector `φ₀`
  obtain ⟨φ₀, hφ₀0, hφ₀r, hφ₀e⟩ : ∃ φ₀ : (ouDomain ha).prod (ouDomain ha),
      (φ₀ : 𝓗 × 𝓗) ≠ 0 ∧ star (φ₀ : 𝓗 × 𝓗) = φ₀ ∧
      coupledOp ha hν1 hν2 Vm β γ ρ φ₀ = (lam : ℂ) • (φ₀ : 𝓗 × 𝓗) := by
    by_cases ht1 : t = -1
    · refine ⟨(Complex.I : ℂ) • w, ?_, ?_, ?_⟩
      · rw [Submodule.coe_smul]
        exact smul_ne_zero Complex.I_ne_zero hw0
      · rw [Submodule.coe_smul, Prod_Lp_star_smul, ht, ht1, Complex.conj_I, smul_smul]
        congr 1; ring
      · rw [coupledOp_smul, hwe, Submodule.coe_smul, smul_comm]
    · refine ⟨w + starProdDom ha w, ?_, ?_, ?_⟩
      · rw [Submodule.coe_add, coe_starProdDom, ht]
        have e : (w : 𝓗 × 𝓗) + t • (w : 𝓗 × 𝓗) = (1 + t) • (w : 𝓗 × 𝓗) := by
          rw [add_smul, one_smul]
        rw [e]
        refine smul_ne_zero ?_ hw0
        intro h0
        apply ht1
        linear_combination h0
      · rw [Submodule.coe_add, coe_starProdDom, Prod_Lp_star_add, Prod_Lp_star_star, add_comm]
      · rw [coupledOp_add, hwe, hse, Submodule.coe_add, smul_add]
  -- normalization
  have hn0 : ‖(φ₀ : 𝓗 × 𝓗)‖ ≠ 0 := norm_ne_zero_iff.mpr hφ₀0
  set s : ℝ := ‖(φ₀ : 𝓗 × 𝓗)‖⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero hn0
  refine ⟨(s : ℂ) • φ₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.coe_smul]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) hφ₀0
  · rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hφ₀0)), inv_mul_cancel₀ hn0]
  · rw [Submodule.coe_smul, Prod_Lp_star_smul, Complex.conj_ofReal, hφ₀r]
  · rw [coupledOp_smul, hφ₀e, Submodule.coe_smul, smul_comm]
  · have he : coupledOp ha hν1 hν2 Vm β γ ρ ((s : ℂ) • φ₀) =
        (lam : ℂ) • (((s : ℂ) • φ₀ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) := by
      rw [coupledOp_smul, hφ₀e, Submodule.coe_smul, smul_comm]
    exact rieszP_eigen_in H hr hS hRc _ he hlam

end RealEig

end ThermoBlowup
