/-
Copyright (c) 2026. All rights reserved.

# Rank-one Riesz projections of the coupled operator (Corollary `lowv4:coupled-spectrum`)

With holomorphic scalar resolvent families `Φ_z = (z - T)⁻¹`, `Γ_z = (z - A)⁻¹`, the block inverse of
`CoupledBlock.lean` writes the coupled resolvent as

`(z - 𝓛)⁻¹ = 𝓐(z) + 𝔅(z)(I - S_z)⁻¹ℭ(z)`,

`𝓐(g) = (Φ(g_u + Bw₀), w₀)`, `w₀ = Γg_v + ΓCΦg_u`, `𝔅h = (ΦBA₁h, A₁h)`, `ℭg = √r w₀`,
`A₁ = Γ(I - EΦ)√r`, all holomorphic where the scalar resolvents are. If the Schur block of
`I - S_z` with respect to `e` is invertible near a closed disc and the Schur scalar vanishes in it
only at `z₀`, simply, then `z₀` is an eigenvalue of `𝓛`, the boundary circle lies in the resolvent
set, and the Riesz projection of `𝓛` about `z₀` has rank exactly one
(`coupled_rieszP_rank_one`): the identification of the ranks in Corollary
`lowv4:coupled-spectrum` ("the scalar Schur complement has a simple zero at each `z_j`; its block
factorization makes `(I - S_z)⁻¹` meromorphic with a first-order pole and rank-one residue; the
reconstruction formulas transfer this to `(z - 𝓛)⁻¹`").
-/
import ThermoBlowup.SchurResidue
import ThermoBlowup.CoupledBlock
import ThermoBlowup.RealPencil

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup

section CoupledRank

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The thermal generator `A = 𝒜₁` as a linear map on its Hermite domain. -/
noncomputable def ouGenLin (ha : 0 < a) : ouDomain ha →ₗ[ℂ] 𝓗 where
  toFun := ouGen ha
  map_add' := ouGen_add ha
  map_smul' := ouGen_smul ha

/-- The fuel operator `T` as a linear map on the Hermite domain. -/
noncomputable def commonLin (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult) :
    ouDomain ha →ₗ[ℂ] 𝓗 where
  toFun := commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
  map_add' := commonOp_add ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
  map_smul' := commonOp_smul ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound

/-- **The holomorphic thermal resolvent family** `Γ_z = (z - A)⁻¹` on the non-eigenvalues of `A`. -/
theorem thermal_resolvent_family (ha : 0 < a) :
    ∃ Γ : ℂ → 𝓗 →L[ℂ] 𝓗, IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
      DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) ∧ IsOpen (nonEig (ouGenLin ha)) ∧
      ∀ z, IsCompactOperator (Γ z) := by
  obtain ⟨R, hm, hc, -, hi⟩ := freeResolvent_compact ha (s := 1) one_pos
  exact ⟨resFam R ((1 : ℝ) : ℂ), resFam_spec (ouGenLin ha) R hc _ hm hi⟩

/-- **The holomorphic fuel resolvent family** `Φ_z = (z - T)⁻¹` on the non-eigenvalues of `T`. -/
theorem fuel_resolvent_family (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult) :
    ∃ Φ : ℂ → 𝓗 →L[ℂ] 𝓗, IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ ∧
      DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 Vm)) ∧
      IsOpen (nonEig (commonLin ha hν1 hν2 Vm)) ∧ ∀ z, IsCompactOperator (Φ z) := by
  obtain ⟨R, hm, hc, -, hi⟩ := commonOp_compact_rightInv ha hν1 hν2 Vm.meas Vm.K0 Vm.bound
    (s := 8 * Vm.K + 1) (by linarith [Vm.K0]) (by linarith [Vm.K0])
  exact ⟨resFam R ((8 * Vm.K + 1 : ℝ) : ℂ), resFam_spec (commonLin ha hν1 hν2 Vm) R hc _ hm hi⟩

/-- **The Schur pencil is conjugation symmetric**: `S_{z̄} = J S_z J` with `J` the complex
conjugation, because `A = 𝒜₁`, `T = Λ𝒜₁ + V` and the multipliers `√r`, `E` are real, so that
`Γ_{z̄} = JΓ_zJ` and `Φ_{z̄} = JΦ_zJ`. -/
theorem schurOp_conj (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm sr ME : Mult)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm))
    (h : 𝓗) :
    schurOp sr ME (Γ (conj z)) (Φ (conj z)) h =
      lpConj (schurOp sr ME (Γ z) (Φ z) (lpConj h)) := by
  have hJΓ : ∀ g, Γ (conj z) g = lpConj (Γ z (lpConj g)) := fun g =>
    resolvent_conj HΓ lpConj lpConj_add lpConj_smul lpConj_lpConj (lpConj_mem_ouDomain ha)
      (ouGen_lpConj ha) hzΓ (nonEig_conj lpConj lpConj_smul lpConj_lpConj lpConj_zero
        (lpConj_mem_ouDomain ha) (ouGen_lpConj ha) hzΓ) g
  have hJΦ : ∀ g, Φ (conj z) g = lpConj (Φ z (lpConj g)) := fun g =>
    resolvent_conj HΦ lpConj lpConj_add lpConj_smul lpConj_lpConj (lpConj_mem_ouDomain ha)
      (commonOp_lpConj ha hν1 hν2 Vm) hzΦ (nonEig_conj lpConj lpConj_smul lpConj_lpConj
        lpConj_zero (lpConj_mem_ouDomain ha) (commonOp_lpConj ha hν1 hν2 Vm) hzΦ) g
  have hsr : ∀ u : 𝓗, lpConj (sr.op u) = sr.op (lpConj u) := fun u => (Mult.op_lpConj sr u).symm
  have hME : ∀ u : 𝓗, lpConj (ME.op u) = ME.op (lpConj u) := fun u => (Mult.op_lpConj ME u).symm
  rw [schurOp_apply, schurOp_apply, hJΓ, hJΦ]
  simp only [hsr, hME, lpConj_sub, lpConj_lpConj]

/-- **`I - S_{z̄}` is invertible iff `I - S_z` is**: the characteristic values of the Schur pencil
are symmetric under conjugation. -/
theorem isUnit_one_sub_schurOp_conj (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm sr ME : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm)) :
    IsUnit (1 - schurOp sr ME (Γ (conj z)) (Φ (conj z))) ↔
      IsUnit (1 - schurOp sr ME (Γ z) (Φ z)) := by
  apply isUnit_iff_of_conj lpConj lpConj_lpConj
  intro x
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, schurOp_conj ha hν1 hν2 Vm sr ME HΓ HΦ hzΓ hzΦ, lpConj_sub,
    lpConj_lpConj]

/-- `A₁ = Γ(I - EΦ)√r` as an operator-valued function. -/
noncomputable def aOneF (sr ME : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) : 𝓗 →L[ℂ] 𝓗 :=
  aOne sr ME (Γ z) (Φ z)

/-- `w₀ = Γg_v + ΓCΦg_u`. -/
noncomputable def wZero (γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
  (Γ z).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗) +
    (Γ z).comp ((γ.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗)))

/-- The regular part `𝓐g = (Φ(g_u + Bw₀), w₀)` of the coupled resolvent. -/
noncomputable def blockA (β γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) :
    𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  (ContinuousLinearMap.inl ℂ 𝓗 𝓗).comp ((Φ z).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗 +
    (β.op : 𝓗 →L[ℂ] 𝓗).comp (wZero γ Γ Φ z))) +
    (ContinuousLinearMap.inr ℂ 𝓗 𝓗).comp (wZero γ Γ Φ z)

/-- The column `𝔅h = (ΦBA₁h, A₁h)`. -/
noncomputable def blockB (sr ME β : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) : 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  (ContinuousLinearMap.inl ℂ 𝓗 𝓗).comp ((Φ z).comp ((β.op : 𝓗 →L[ℂ] 𝓗).comp
    (aOneF sr ME Γ Φ z))) + (ContinuousLinearMap.inr ℂ 𝓗 𝓗).comp (aOneF sr ME Γ Φ z)

/-- The row `ℭg = √r w₀`. -/
noncomputable def blockC (sr γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
  (sr.op : 𝓗 →L[ℂ] 𝓗).comp (wZero γ Γ Φ z)

lemma aOneF_differentiableOn (sr ME : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {W : Set ℂ} (hΓ : DifferentiableOn ℂ Γ W)
    (hΦ : DifferentiableOn ℂ Φ W) : DifferentiableOn ℂ (aOneF sr ME Γ Φ) W := by
  have h1 : DifferentiableOn ℂ (fun z => ((ContinuousLinearMap.id ℂ 𝓗 -
      (ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp (sr.op : 𝓗 →L[ℂ] 𝓗))) W :=
    ((differentiableOn_const _).sub ((differentiableOn_const _).clm_comp hΦ)).clm_comp
      (differentiableOn_const _)
  exact hΓ.clm_comp h1

lemma wZero_differentiableOn (γ : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {W : Set ℂ} (hΓ : DifferentiableOn ℂ Γ W)
    (hΦ : DifferentiableOn ℂ Φ W) : DifferentiableOn ℂ (wZero γ Γ Φ) W :=
  (hΓ.clm_comp (differentiableOn_const _)).add
    (hΓ.clm_comp ((differentiableOn_const _).clm_comp (hΦ.clm_comp (differentiableOn_const _))))

lemma schurOpF_differentiableOn (sr ME : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {W : Set ℂ} (hΓ : DifferentiableOn ℂ Γ W)
    (hΦ : DifferentiableOn ℂ Φ W) : DifferentiableOn ℂ (fun z => schurOp sr ME (Γ z) (Φ z)) W :=
  (differentiableOn_const _).clm_comp (aOneF_differentiableOn sr ME hΓ hΦ)

lemma blockA_differentiableOn (β γ : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {W : Set ℂ} (hΓ : DifferentiableOn ℂ Γ W)
    (hΦ : DifferentiableOn ℂ Φ W) : DifferentiableOn ℂ (blockA β γ Γ Φ) W :=
  ((differentiableOn_const _).clm_comp (hΦ.clm_comp ((differentiableOn_const _).add
    ((differentiableOn_const _).clm_comp (wZero_differentiableOn γ hΓ hΦ))))).add
    ((differentiableOn_const _).clm_comp (wZero_differentiableOn γ hΓ hΦ))

lemma blockB_differentiableOn (sr ME β : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {W : Set ℂ} (hΓ : DifferentiableOn ℂ Γ W)
    (hΦ : DifferentiableOn ℂ Φ W) : DifferentiableOn ℂ (blockB sr ME β Γ Φ) W :=
  ((differentiableOn_const _).clm_comp (hΦ.clm_comp ((differentiableOn_const _).clm_comp
    (aOneF_differentiableOn sr ME hΓ hΦ)))).add
    ((differentiableOn_const _).clm_comp (aOneF_differentiableOn sr ME hΓ hΦ))

lemma blockC_differentiableOn (sr γ : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {W : Set ℂ} (hΓ : DifferentiableOn ℂ Γ W)
    (hΦ : DifferentiableOn ℂ Φ W) : DifferentiableOn ℂ (blockC sr γ Γ Φ) W :=
  (differentiableOn_const _).clm_comp (wZero_differentiableOn γ hΓ hΦ)

/-- **The block inverse in the form `𝓐 + 𝔅(I - S)⁻¹ℭ`**. -/
lemma block_inverse_eq {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} (sr ME β γ : Mult) (z : ℂ) (Ji : 𝓗 →L[ℂ] 𝓗)
    (gu gv : 𝓗) :
    (Φ z (gu + β.op (((1 + aOne sr ME (Γ z) (Φ z) * Ji * (sr.op : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗))
        (Γ z gv + Γ z (γ.op (Φ z gu))))),
      ((1 + aOne sr ME (Γ z) (Φ z) * Ji * (sr.op : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗)) (Γ z gv + Γ z (γ.op (Φ z gu)))) =
    (blockA β γ Γ Φ z + (blockB sr ME β Γ Φ z).comp (Ji.comp (blockC sr γ Γ Φ z))) (gu, gv) := by
  set w := Γ z gv + Γ z (γ.op (Φ z gu)) with hwdef
  have hw : wZero γ Γ Φ z (gu, gv) = w := rfl
  have hC : blockC sr γ Γ Φ z (gu, gv) = sr.op w := by
    show (sr.op : 𝓗 →L[ℂ] 𝓗) (wZero γ Γ Φ z (gu, gv)) = sr.op w
    rw [hw]
  have hA : blockA β γ Γ Φ z (gu, gv) = (Φ z (gu + β.op w), w) := by
    show ((Φ z (gu + β.op (wZero γ Γ Φ z (gu, gv))), 0) : 𝓗 × 𝓗) + (0, wZero γ Γ Φ z (gu, gv)) =
      (Φ z (gu + β.op w), w)
    rw [hw, Prod.mk_add_mk, add_zero, zero_add]
  have hB : ∀ h, blockB sr ME β Γ Φ z h =
      (Φ z (β.op (aOne sr ME (Γ z) (Φ z) h)), aOne sr ME (Γ z) (Φ z) h) := by
    intro h
    show ((Φ z (β.op (aOne sr ME (Γ z) (Φ z) h)), 0) : 𝓗 × 𝓗) +
      (0, aOne sr ME (Γ z) (Φ z) h) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hJ : ((1 + aOne sr ME (Γ z) (Φ z) * Ji * (sr.op : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗)) w =
      w + aOne sr ME (Γ z) (Φ z) (Ji (sr.op w)) := rfl
  rw [hJ, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hC, hA, hB, Prod.mk_add_mk]
  simp only [map_add, add_assoc]

/-- **Corollary `lowv4:coupled-spectrum`, the ranks**: with holomorphic scalar resolvent families
`Γ`, `Φ` on a neighbourhood `V` of the closed disc `|z - c| ≤ r`, suppose the Schur block of
`I - S_z` (`S_z = √rΓ_z(I - EΦ_z)√r`) with respect to the unit vector `e` is invertible on `V`
and the Schur scalar `s(z)` vanishes in the closed disc only at `z₀`, simply. Then the circle
`|z - c| = r` lies in the resolvent set of the coupled operator `𝓛`, `z₀` is an eigenvalue of
`𝓛`, and the Riesz projection of `𝓛` on the circle has rank exactly one. -/
theorem coupled_rieszP_rank_one (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓc : ∀ z, IsCompactOperator (Γ z))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    {e : 𝓗} (he : ⟪e, e⟫_ℂ = 1) {V : Set ℂ} (hV : IsOpen V)
    (hVΓ : V ⊆ nonEig (ouGenLin ha)) (hVΦ : V ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    {c z₀ : ℂ} {r : ℝ} (hcV : closedBall c r ⊆ V)
    (hB : ∀ z ∈ V, IsUnit (schurB e (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))))
    (hz₀ : z₀ ∈ ball c r) (hs0 : schurS e (1 - schurOp (P.Sr hν) P.ME (Γ z₀) (Φ z₀)) = 0)
    (hs' : deriv (fun z => schurS e (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) z₀ ≠ 0)
    (hsne : ∀ z ∈ closedBall c r, z ≠ z₀ →
      schurS e (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ≠ 0) :
    sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) ∧
      (∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
        coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = z₀ • (w : 𝓗 × 𝓗)) ∧
      Module.finrank ℂ (LinearMap.range (rieszP R c r : (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) = 1 := by
  set sr := P.Sr hν with hsr
  set S : ℂ → 𝓗 →L[ℂ] 𝓗 := fun z => schurOp sr P.ME (Γ z) (Φ z) with hSdef
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.mp hz₀)
  have hsphere : ∀ z ∈ sphere c r, z ≠ z₀ := by
    intro z hz h
    rw [h, mem_sphere] at hz
    have := mem_ball.mp hz₀
    linarith
  -- the exact spectral correspondence at a point of `V`
  have hcorr : ∀ z ∈ V, ((∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = z • (w : 𝓗 × 𝓗)) ↔
      ∃ h : 𝓗, h ≠ 0 ∧ S z h = h) := fun z hz =>
    coupled_eigen_iff_schur ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) sr P.ME (P.hβ hν) (P.hγ hν)
      (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z (hVΓ hz)) (HΓ.right z (hVΓ hz)) (HΓ.left z (hVΓ hz))
      (HΦ.mem z (hVΦ hz)) (HΦ.right z (hVΦ hz)) (hVΦ hz)
  -- invertibility of `I - S_z` excludes eigenvalues of `𝓛`
  have hnonEig : ∀ z ∈ V, IsUnit (1 - S z) →
      z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := by
    intro z hz hu w hw
    by_contra hw0
    obtain ⟨h, hh0, hSh⟩ := (hcorr z hz).mp ⟨w, hw0, hw⟩
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    apply hh0
    apply hinj
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSh, sub_self,
      map_zero]
  have hunit : ∀ z ∈ sphere c r, IsUnit (1 - S z) := fun z hz =>
    (schur_inverse_formula he (hB z (hcV (sphere_subset_closedBall hz)))
      (hsne z (sphere_subset_closedBall hz) (hsphere z hz))).1
  have hSU : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) :=
    fun z hz => hnonEig z (hcV (sphere_subset_closedBall hz)) (hunit z hz)
  -- the resolvent on the circle through the block inverse
  have hrep : ∀ z ∈ sphere c r, R z = blockA P.Bm (P.Cm hν) Γ Φ z +
      (blockB sr P.ME P.Bm Γ Φ z).comp ((Ring.inverse (1 - S z)).comp
        (blockC sr (P.Cm hν) Γ Φ z)) := by
    intro z hz
    have hzV := hcV (sphere_subset_closedBall hz)
    have hu := hunit z hz
    have hzU := hSU hz
    have hK := kOp_inverse_of_schur sr P.ME (Γ z) (Φ z) (Ring.mul_inverse_cancel _ hu)
      (Ring.inverse_mul_cancel _ hu)
    have key : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (g : 𝓗 × 𝓗),
        z • (u : 𝓗 × 𝓗) - coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) u = g →
        R z g = u := fun u g h => h ▸ HR.left z hzU u
    refine ContinuousLinearMap.ext fun g => ?_
    obtain ⟨gu, gv⟩ := g
    obtain ⟨hm, heq⟩ := coupled_block_inverse ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) sr P.ME
      (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z (hVΓ hzV)) (HΓ.right z (hVΓ hzV))
      (HΦ.mem z (hVΦ hzV)) (HΦ.right z (hVΦ hzV)) hK.1 gu gv
    rw [key _ _ heq]
    exact block_inverse_eq sr P.ME P.Bm (P.Cm hν) z (Ring.inverse (1 - S z)) gu gv
  -- an eigenvector at `z₀`
  have hz₀V : z₀ ∈ V := hcV (ball_subset_closedBall hz₀)
  have hnu : ¬ IsUnit (1 - S z₀) := by
    intro hu
    exact (schur_isUnit_iff he (T := 1 - S z₀) (hB z₀ hz₀V)).mp hu hs0
  have hSc : IsCompactOperator (S z₀) := by
    have h1 : IsCompactOperator ((Γ z₀).comp ((ContinuousLinearMap.id ℂ 𝓗 -
        (P.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z₀)).comp sr.op)) := (hΓc z₀).comp_clm _
    exact h1.clm_comp (sr.op : 𝓗 →L[ℂ] 𝓗)
  have hev : Module.End.HasEigenvalue ((S z₀ : 𝓗 →L[ℂ] 𝓗) : Module.End ℂ 𝓗) 1 := by
    rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hSc one_ne_zero with h | h
    · exact h
    · exfalso
      apply hnu
      rw [spectrum.mem_resolventSet_iff] at h
      convert h using 2
      simp
  obtain ⟨h, hh⟩ := hev.exists_hasEigenvector
  have hSh : S z₀ h = h := by
    have := hh.apply_eq_smul
    rwa [one_smul] at this
  obtain ⟨w, hw0, hw⟩ := (hcorr z₀ hz₀V).mpr ⟨h, hh.2, hSh⟩
  have hRc : ContinuousOn R (sphere c r) := hRd.continuousOn.mono hSU
  have hΓV : DifferentiableOn ℂ Γ V := hΓd.mono hVΓ
  have hΦV : DifferentiableOn ℂ Φ V := hΦd.mono hVΦ
  obtain ⟨-, hrank⟩ := rieszP_rank_one_of_schur HR hRc hSU he hV hcV
    (schurOpF_differentiableOn sr P.ME hΓV hΦV) (blockA_differentiableOn P.Bm (P.Cm hν) hΓV hΦV)
    (blockB_differentiableOn sr P.ME P.Bm hΓV hΦV) (blockC_differentiableOn sr (P.Cm hν) hΓV hΦV)
    hB hz₀ hs0 hs' hsne hrep
  exact ⟨hSU, ⟨w, hw0, hw⟩, hrank ⟨w, hw0, hw⟩⟩

/-- **The thermal spectrum off the frame region**: `z - A` is injective for `Re z ≥ -a/8`,
`z ≠ 0` (the free resolvent is a left inverse). -/
lemma mem_nonEig_ouGenLin (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    z ∈ nonEig (ouGenLin ha) := by
  intro u hu
  have h := resolvent_left_inverse ha hz hz0 u
  have h0 : z • (u : 𝓗) - ouGen ha u = 0 := by
    have : ouGen ha u = z • (u : 𝓗) := hu
    rw [this, sub_self]
  rw [h0, map_zero] at h
  exact h.symm

/-- The fuel operator depends only on the potential, not on the bound used to realize it. -/
lemma commonOp_congr (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
    (hV hV' : Measurable V) {K K' : ℝ} (hK0 : 0 ≤ K) (hK0' : 0 ≤ K') (hK : ∀ x, |V x| ≤ K)
    (hK' : ∀ x, |V x| ≤ K') (u : ouDomain ha) :
    commonOp ha hν1 hν2 V hV hK0 hK u = commonOp ha hν1 hν2 V hV' hK0' hK' u := rfl

/-- **The fuel spectrum off the frame region**: for a fuel operator with the common-weight
resolvent of `fuelcommonv4` (`CommonHyp`, which holds for the constructed family), `z - T` is
injective for `Re z ≥ -a/16`, `z ≠ 0`. -/
lemma mem_nonEig_commonLin (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (Vm : Mult) (hVm : Vm.f = V)
    {z : ℂ} (hz : -(a / 16) ≤ z.re) (hz0 : z ≠ 0) : z ∈ nonEig (commonLin ha hν1 hν2 Vm) := by
  obtain ⟨-, -, h3, -, -⟩ := H.conclusions
  intro u hu
  have hcongr : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u =
      commonOp ha hν1 hν2 V hV hK0 hK u := by
    subst hVm
    exact commonOp_congr ha hν1 hν2 _ _ _ _ _ _ u
  have hu' : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = 0 := by
    have h1 : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = z • (u : 𝓗) := hu
    rw [← hcongr, h1, sub_self]
  obtain ⟨-, -, huniq⟩ := h3 z hz0 hz 0
  rw [huniq u hu', map_zero, smul_zero, map_zero, add_zero]

/-- **The scaled frame region avoids the scalar spectra**: if `Re b ≥ -1/32` on `Ω` and `0` is not
in the closure of `Ω`, then for `z = 2ab`, `b ∈ Ω`, both `z - A` and `z - T` are injective (for a
fuel operator with the common-weight resolvent). -/
theorem frame_region_nonEig (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Ω : Set ℂ}
    (hΩs : ∀ b ∈ Ω, -(1 / 32) ≤ b.re) (hΩ0 : ∀ b ∈ Ω, b ≠ 0) {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (Vm : Mult) (hVm : Vm.f = V) :
    (∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha)) ∧
      (∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (commonLin ha hν1 hν2 Vm)) := by
  have hre : ∀ b ∈ Ω, (2 * (a : ℂ) * b).re = 2 * a * b.re := by
    intro b _
    simp [Complex.mul_re]
  have hne : ∀ b ∈ Ω, 2 * (a : ℂ) * b ≠ 0 := by
    intro b hb
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) (hΩ0 b hb)
  have hlow : ∀ b ∈ Ω, -(a / 16) ≤ (2 * (a : ℂ) * b).re := by
    intro b hb
    rw [hre b hb]
    have := hΩs b hb
    nlinarith
  refine ⟨fun b hb => mem_nonEig_ouGenLin ha (by linarith [hlow b hb, ha]) (hne b hb),
    fun b hb => mem_nonEig_commonLin ha hν1 hν2 H Vm hVm (hlow b hb) (hne b hb)⟩

/-- Two points of the discs of radius `1/16` about `1` and `1/2` lie in the same disc. -/
lemma mem_ball_of_mem_closedBall_frame {p b : ℂ} (hp : p = 1 ∨ p = 1 / 2)
    (hb : b ∈ closedBall p (1 / 16)) (hu : b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) :
    b ∈ ball p (1 / 16) := by
  rw [mem_closedBall] at hb
  rcases hp with rfl | rfl
  · rcases hu with hu | hu
    · exact hu
    · exfalso
      rw [mem_ball] at hu
      have h := dist_triangle (1 : ℂ) b (1 / 2)
      rw [dist_comm (1 : ℂ) b] at h
      have h12 : dist (1 : ℂ) (1 / 2) = 1 / 2 := by
        rw [dist_eq_norm]; norm_num
      linarith
  · rcases hu with hu | hu
    · exfalso
      rw [mem_ball] at hu
      have h := dist_triangle (1 / 2 : ℂ) b 1
      rw [dist_comm (1 / 2 : ℂ) b] at h
      have h12 : dist (1 / 2 : ℂ) 1 = 1 / 2 := by
        rw [dist_eq_norm]; norm_num
      linarith
    · exact hu

set_option maxHeartbeats 1600000 in
/-- **Theorem `lowv4:theorem` and Corollary `lowv4:coupled-spectrum` for the coupled operator**:
given uniform bounds `M`, `N`, `T` for the threshold data, for all large `a`, if the Schur family
`S_z = √rΓ_z(I - EΦ_z)√r` of a coupled profile satisfies the reduction estimate
`‖S_{2ab} - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ ε ≤ a⁻³` on `Ω` (equation `lowv4:reduction`) and the scaled
set `2aΩ` avoids the scalar spectra, then for `p = 1` and `p = 1/2` the circle
`|z - 2ap| = a/8` lies in the resolvent set of `𝓛`, the disc inside contains exactly one
eigenvalue `z_p` of `𝓛`, with `|z_p/(2a) - p| ≤ K(a⁻¹ + μ)` (so `z₁/a → 1`, `z₂/a → 2`), and the
Riesz projection of `𝓛` on the circle has rank one. -/
theorem lowv4_coupled_rank_one {ν μ₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 ≤ μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩK : IsCompact (closure Ω))
    (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0) (hΩre : ∀ b ∈ closure Ω, -1 < b.re)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω)
    {M N T : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N) (hT0 : 0 ≤ T) :
    ∃ A K : ℝ, 0 < K ∧ ∀ (a : ℝ) (ha : 0 < a), A ≤ a → ∀ (P : CoupledProfile), P.μ ∈ Icc 0 μ₀ →
      ∀ {e u v : Lp ℂ 2 (ouMeasure a)} (_he : ⟪e, e⟫_ℂ = 1)
        {S₀ : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)} (_hS₀e : S₀ e = e)
        (_hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (_huv : ⟪e, u⟫_ℂ * ⟪v, e⟫_ℂ = 3 / 2)
        (_hB₀ : IsUnit ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e))
        (_hM : ‖Ring.inverse ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)‖ ≤ M)
        (_hN : ‖u‖ * ‖v‖ ≤ N) (_hTb : ‖(1 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) - S₀‖ ≤ T)
        {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
        (_HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
        (_hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (_hΓc : ∀ z, IsCompactOperator (Γ z))
        (_HΦ : IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ)
        (_hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)))
        {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
        (_HR : IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith)))) R)
        (_hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))))
        (_hΩΓ : ∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha))
        (_hΩΦ : ∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (commonLin ha hν1 hν2.le P.Vm)) (ε : ℝ)
        (_hred : ∀ b ∈ Ω, ‖schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b)) (Φ (2 * a * b)) - S₀ -
          cOut a ν P.μ (2 * a * b) • (innerSL ℂ v).smulRight u‖ ≤ ε) (_hε : ε ≤ 1 / a ^ 3)
        (p : ℂ), p = 1 ∨ p = 1 / 2 →
        sphere (2 * a * p) (a / 8) ⊆ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) ∧
        (∃ z₀ ∈ ball (2 * a * p) (a / 8),
          (∃ w : (ouDomain ha).prod (ouDomain ha), (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)) w =
              z₀ • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) ∧
          (z₀.im = 0 ∧ 0 < z₀.re) ∧
          ‖z₀ / (2 * a) - p‖ ≤ K * (1 / a + P.μ) ∧
          ∀ z ∈ ball (2 * a * p) (a / 8),
            (∃ w : (ouDomain ha).prod (ouDomain ha),
              (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
              coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)) w =
                z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) → z = z₀) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R (2 * a * p) (a / 8) :
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 := by
  obtain ⟨A, K, hK, hmain⟩ := lowv4_count_uniform hν1 hν2 hμ₀ hμ₀s hΩ hΩK hΩ0 hΩre h1 h2
    hM0 hN0 hT0
  refine ⟨A, K, hK, ?_⟩
  intro a ha haA P hPμ e u v he S₀ hS₀e hS₀l huv hB₀ hM hN hTb Γ Φ HΓ hΓd hΓc HΦ hΦd R HR hRd
    hΩΓ hΩΦ ε hred hε p hp
  have hν : 0 < ν := by linarith
  have ha0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha2 : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero ha0'
  set S : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z) with hSdef
  have hscale : ∀ z : ℂ, 2 * (a : ℂ) * (z / (2 * a)) = z := fun z => by field_simp
  have hscale' : ∀ b : ℂ, 2 * (a : ℂ) * b / (2 * a) = b := fun b => by field_simp
  set V : Set ℂ := (fun z => z / (2 * (a : ℂ))) ⁻¹' Ω with hVdef
  have hVo : IsOpen V := hΩ.preimage (continuous_id.div_const _)
  have hVΓ : V ⊆ nonEig (ouGenLin ha) := fun z hz => by
    have := hΩΓ (z / (2 * a)) hz
    rwa [hscale] at this
  have hVΦ : V ⊆ nonEig (commonLin ha hν1 hν2.le P.Vm) := fun z hz => by
    have := hΩΦ (z / (2 * a)) hz
    rwa [hscale] at this
  have hSd : DifferentiableOn ℂ S V :=
    schurOpF_differentiableOn (P.Sr hν) P.ME (hΓd.mono hVΓ) (hΦd.mono hVΦ)
  have hmap : MapsTo (fun b : ℂ => 2 * (a : ℂ) * b) Ω V := fun b hb => by
    show 2 * (a : ℂ) * b / (2 * a) ∈ Ω
    rwa [hscale']
  have hŠd : DifferentiableOn ℂ (fun b => S (2 * a * b)) Ω :=
    hSd.comp ((differentiable_const _).mul differentiable_id).differentiableOn hmap
  obtain ⟨r1, r2, r3, r4, -, -, r7, r8, r9, r10⟩ := hmain (Lp ℂ 2 (ouMeasure a)) he hS₀e hS₀l
    huv hB₀ hM hN hTb a haA P.μ hPμ S ε hŠd hred hε
  have hB : ∀ z ∈ V, IsUnit (schurB e (1 - S z)) := fun z hz => by
    have := r8 (z / (2 * a)) hz
    rwa [hscale] at this
  have huniq_p : ∃! b, b ∈ ball p (1 / 16) ∧ ¬ IsUnit (1 - S (2 * a * b)) := by
    rcases hp with rfl | rfl
    · exact r1
    · exact r2
  obtain ⟨b₀, ⟨hb₀, hnb₀⟩, huniq⟩ := huniq_p
  have hpball : closedBall p (1 / 8) ⊆ Ω := by rcases hp with rfl | rfl; exacts [h1, h2]
  have hb₀Ω : b₀ ∈ Ω := hpball (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num)) hb₀)
  have hb₀u : b₀ ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
    rcases hp with rfl | rfl
    · exact Or.inl hb₀
    · exact Or.inr hb₀
  set z₀ := 2 * (a : ℂ) * b₀ with hz₀def
  -- distances scale by `2a`
  have hdist : ∀ z : ℂ, ‖z / (2 * a) - p‖ = ‖z - 2 * a * p‖ / (2 * a) := by
    intro z
    have e1 : z / (2 * (a : ℂ)) - p = (z - 2 * a * p) / (2 * a) := by field_simp
    rw [e1, norm_div]
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    norm_num
  have hcV : closedBall (2 * a * p) (a / 8) ⊆ V := by
    intro z hz
    show z / (2 * a) ∈ Ω
    apply hpball
    rw [mem_closedBall, dist_eq_norm, hdist z]
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hz₀ : z₀ ∈ ball (2 * a * p) (a / 8) := by
    rw [mem_ball, dist_eq_norm]
    have := hdist z₀
    rw [hz₀def, hscale'] at this
    have hb := mem_ball.mp hb₀
    rw [dist_eq_norm] at hb
    rw [this] at hb
    rw [div_lt_iff₀ (by positivity)] at hb
    linarith
  have hz₀V : z₀ ∈ V := hcV (ball_subset_closedBall hz₀)
  have hs0 : schurS e (1 - S z₀) = 0 := (r9 b₀ hb₀Ω).mp hnb₀
  have hs' : deriv (fun z => schurS e (1 - S z)) z₀ ≠ 0 := by
    have hσd : DifferentiableAt ℂ (fun z => schurS e (1 - S z)) z₀ :=
      ((schur_data_differentiableOn (e := e) hSd hB).1).differentiableAt (hVo.mem_nhds hz₀V)
    intro h0
    apply r10 b₀ hb₀u
    have hcomp : (fun b => schurS e (1 - S (2 * a * b))) =
        (fun z => schurS e (1 - S z)) ∘ (fun b : ℂ => 2 * (a : ℂ) * b) := rfl
    have hd : deriv ((fun z => schurS e (1 - S z)) ∘ (fun b : ℂ => 2 * (a : ℂ) * b)) b₀ =
        deriv (fun z => schurS e (1 - S z)) z₀ * deriv (fun b : ℂ => 2 * (a : ℂ) * b) b₀ :=
      deriv_comp b₀ hσd (((differentiable_const _).mul differentiable_id).differentiableAt)
    rw [hcomp, hd, h0, zero_mul]
  -- the non-units of the scaled disc
  have hnonunit : ∀ z ∈ closedBall (2 * a * p) (a / 8), ¬ IsUnit (1 - S z) → z = z₀ := by
    intro z hz hnz
    have hzV := hcV hz
    have hnz' : ¬ IsUnit (1 - S (2 * a * (z / (2 * a)))) := by rwa [hscale]
    have hu := r3 (z / (2 * a)) hzV hnz'
    have hcb : z / (2 * a) ∈ closedBall p (1 / 16) := by
      rw [mem_closedBall, dist_eq_norm, hdist z]
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb := mem_ball_of_mem_closedBall_frame hp hcb hu
    have := huniq _ ⟨hb, hnz'⟩
    rw [← hscale z, this]
  have hsne : ∀ z ∈ closedBall (2 * a * p) (a / 8), z ≠ z₀ → schurS e (1 - S z) ≠ 0 := by
    intro z hz hzz h0
    apply hzz
    apply hnonunit z hz
    have hzV := hcV hz
    have := (r9 (z / (2 * a)) hzV).mpr (by rwa [hscale])
    rwa [hscale] at this
  obtain ⟨hSU, hev, hrank⟩ := coupled_rieszP_rank_one P ha hν1 hν2.le hν HΓ hΓd hΓc HΦ hΦd HR hRd
    he hVo hVΓ hVΦ hcV hB hz₀ hs0 hs' hsne
  -- reality: the pencil is conjugation symmetric
  have hsymm : ∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
      IsUnit (1 - S (2 * a * conj b)) ↔ IsUnit (1 - S (2 * a * b)) := by
    intro b hb
    have hbΩ : b ∈ Ω := by
      rcases hb with hb | hb
      · exact h1 (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hb)
      · exact h2 (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hb)
    have hc : (2 * (a : ℂ) * conj b) = conj (2 * a * b) := by
      simp only [map_mul, Complex.conj_ofReal, map_ofNat]
    rw [hc]
    exact isUnit_one_sub_schurOp_conj ha hν1 hν2.le P.Vm (P.Sr hν) P.ME HΓ HΦ (hΩΓ b hbΩ)
      (hΩΦ b hbΩ)
  obtain ⟨hb₀im, hb₀re⟩ := r7 hsymm b₀ hb₀u hnb₀
  have hz₀real : z₀.im = 0 ∧ 0 < z₀.re := by
    have e1 : z₀ = ((2 * a : ℝ) : ℂ) * b₀ := by rw [hz₀def]; push_cast; ring
    rw [e1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hb₀im, mul_zero]
    exact ⟨rfl, mul_pos (by linarith) hb₀re⟩
  refine ⟨hSU, ⟨z₀, hz₀, hev, hz₀real, ?_, ?_⟩, hrank⟩
  · rw [hz₀def, hscale']
    exact r4 p hp b₀ hb₀ hnb₀
  · intro z hz ⟨w, hw0, hw⟩
    have hzV : z ∈ V := hcV (ball_subset_closedBall hz)
    obtain ⟨h, hh0, hSh⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν)
      (P.Sr hν) P.ME (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z (hVΓ hzV))
      (HΓ.right z (hVΓ hzV)) (HΓ.left z (hVΓ hzV)) (HΦ.mem z (hVΦ hzV)) (HΦ.right z (hVΦ hzV))
      (hVΦ hzV)).mp ⟨w, hw0, hw⟩
    apply hnonunit z (ball_subset_closedBall hz)
    intro hu
    apply hh0
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    simp only [hSdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSh,
      sub_self, map_zero]


/-- **The scales of the constructed family**: for every `A` and `μ₀ > 0`, for all large `β` and all
`ν ∈ [1/2, 1]`, `a(β) ≥ A` and `0 < μ ≤ μ₀` (`a ≥ a_c - 1 ≥ log β`, `μ ≤ 410(a_c + 1)/β ≤
1230 log β/β ≤ 2460/√β`). -/
theorem family_a_mu_large {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (A : ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, A ≤ (mZero K K' β ν).2.2.2.1 ∧
      0 < mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
      mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ μ₀ := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_facts hF
  refine ⟨max (max βZ βI) (max (Real.exp A) ((2460 / μ₀) ^ 2 + 1)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβZ, hβI⟩, hβA, hβμ⟩ := hβ
  obtain ⟨hbox, -⟩ := hZ β hβZ ν hν
  have IF := hI β hβI ν hν
  have S := IF.S
  have hβ1 : 1 ≤ β := S.hβ
  have hb0 : 0 < β := by linarith
  obtain ⟨-, -, hz, ha, -⟩ := hbox
  have hacE : (matchData K K' β ν).ac = mAc K K' β ν := rfl
  have hc0E : (matchData K K' β ν).c₀ = innerC0 := rfl
  rw [hacE] at ha
  rw [hc0E] at hz
  have ha' : (mZero K K' β ν).2.2.2.1 ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) := by
    have := abs_le.mp ha
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hz' : (mZero K K' β ν).2.2.1 ∈ Icc (innerC0 - 1) (innerC0 + 1) := by
    have := abs_le.mp hz
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨hμpos, hμle⟩ := IF.hμ _ ha' _ hz'
  have hlogA : A ≤ Real.log β := by
    calc A = Real.log (Real.exp A) := (Real.log_exp A).symm
      _ ≤ Real.log β := Real.log_le_log (Real.exp_pos A) hβA
  refine ⟨?_, hμpos, hμle.trans ?_⟩
  · have := S.hac₁
    linarith [ha'.1]
  · have hac2 := S.hac₂
    have hlog : Real.log β ≤ β ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div hb0.le (by norm_num)
    have hsq : β ^ (1 / 2 : ℝ) = √β := by rw [Real.sqrt_eq_rpow]
    rw [hsq] at hlog
    have hs0 : 0 < √β := Real.sqrt_pos.mpr hb0
    have hss : √β * √β = β := Real.mul_self_sqrt hb0.le
    have hsμ : 2460 / μ₀ ≤ √β := by
      rw [show 2460 / μ₀ = √((2460 / μ₀) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hb0]
    have k1 : 410 * (mAc K K' β ν + 1) ≤ 1230 * Real.log β := by linarith
    have k2 : 1230 * Real.log β ≤ 2460 * √β := by linarith
    have k3 : 2460 ≤ μ₀ * √β := by
      have := mul_le_mul_of_nonneg_left hsμ hμ₀.le
      rwa [mul_div_cancel₀ _ hμ₀.ne'] at this
    have k4 : 2460 * √β ≤ μ₀ * √β * √β := mul_le_mul_of_nonneg_right k3 hs0.le
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **Corollary `lowv4:coupled-spectrum` for the constructed family**: for a cold family and fixed
`ν ∈ [1/2, 1)`, a frame region `Ω` (`Re b ≥ -1/32` on `Ω`, `0 ∉ closure Ω`) and uniform bounds
`M`, `N`, `T` for the threshold data, for all large `β` with `a = a(β) ≥ A`: the coupled profile
`P` of the family, the holomorphic resolvent families `Γ`, `Φ`, `R` of the thermal, fuel and
coupled operators exist, `0 < μ ≤ μ₀`, the scaled region `2aΩ` avoids the scalar spectra
(`frame_region_nonEig`), and if the actual Schur family `S_z = √rΓ_z(I - EΦ_z)√r` satisfies the reduction
estimate `lowv4:reduction` with error `≤ a⁻³`, then about `2ap` (`p = 1, 1/2`) the circle of
radius `a/8` lies in the resolvent set of `𝓛`, the disc contains exactly one eigenvalue `z_p`,
`|z_p/(2a) - p| ≤ K(a⁻¹ + μ)`, and the Riesz projection of `𝓛` there has rank one. -/
theorem lowv4_coupled_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩK : IsCompact (closure Ω)) (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0)
    (hΩs : ∀ b ∈ Ω, -(1 / 32) ≤ b.re) (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω)
    (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) {M N T : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N)
    (hT0 : 0 ≤ T) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        Continuous P.E ∧ Continuous P.F ∧
        (∀ x, P.F x ≤ 100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∀ b ∈ Ω, 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ∈ nonEig (ouGenLin ha)) ∧
        (∀ b ∈ Ω, 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ∈
          nonEig (commonLin ha hν1 hν2.le P.Vm)) ∧
        (∀ {e u v : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)} (_he : ⟪e, e⟫_ℂ = 1)
            {S₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)} (_hS₀e : S₀ e = e)
            (_hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (_huv : ⟪e, u⟫_ℂ * ⟪v, e⟫_ℂ = 3 / 2)
            (_hB₀ : IsUnit ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e))
            (_hM : ‖Ring.inverse ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)‖ ≤ M)
            (_hN : ‖u‖ * ‖v‖ ≤ N)
            (_hTb : ‖(1 : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - S₀‖ ≤ T) (ε : ℝ)
            (_hred : ∀ b ∈ Ω, ‖schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)) - S₀ -
              cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
                (innerSL ℂ v).smulRight u‖ ≤ ε)
            (_hε : ε ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3) (p : ℂ), p = 1 ∨ p = 1 / 2 →
            sphere (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8) ⊆
              nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith))) ∧
            (∃ z₀ ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
              (∃ w : (ouDomain ha).prod (ouDomain ha),
                (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                  (P.Rm (ν := ν) (by linarith)) w = z₀ • (w : Lp ℂ 2 (ouMeasure
                    (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
              (z₀.im = 0 ∧ 0 < z₀.re) ∧
              ‖z₀ / (2 * (mZero K K' β ν).2.2.2.1) - p‖ ≤
                Kc * (1 / (mZero K K' β ν).2.2.2.1 + P.μ) ∧
              ∀ z ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
                (∃ w : (ouDomain ha).prod (ouDomain ha),
                  (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                  coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                    (P.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure
                      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
                z = z₀) ∧
            Module.finrank ℂ (LinearMap.range (rieszP R (2 * (mZero K K' β ν).2.2.2.1 * p)
              ((mZero K K' β ν).2.2.2.1 / 8) :
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1) := by
  have hν : 0 < ν := by linarith
  have hΩre : ∀ b ∈ closure Ω, -1 < b.re := by
    have hsub : closure Ω ⊆ {b : ℂ | -(1 / 32) ≤ b.re} :=
      closure_minimal (fun b hb => hΩs b hb) (isClosed_le continuous_const Complex.continuous_re)
    intro b hb
    have := hsub hb
    simp only [mem_setOf_eq] at this
    linarith
  obtain ⟨A, Kc, hKc, hmain⟩ := lowv4_coupled_rank_one hν1 hν2 hμ₀.le hμ₀s hΩ hΩK hΩ0 hΩre h1 h2
    hM0 hN0 hT0
  obtain ⟨β₃, hfam3⟩ := family_a_mu_large hF A hμ₀
  obtain ⟨β₁, hfam1⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₂, hfam2⟩ := coupledProfile_family hF
  refine ⟨max (max β₁ β₂) β₃, Kc, hKc, fun β hβ => ?_⟩
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H, -, -, -⟩ :=
    hfam1 β (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ) ν hνI
  obtain ⟨P, hPE, -, hPμ, hPF, hPEc, hPFc, hPFb⟩ :=
    hfam2 β (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ) ν hνI
  obtain ⟨haA, hμpos, hμle⟩ := hfam3 β (le_trans (le_max_right _ _) hβ) ν hνI
  have hPμ0 : P.μ ∈ Icc 0 μ₀ := by rw [hPμ]; exact ⟨hμpos.le, hμle⟩
  obtain ⟨Γ, HΓ, hΓd, -, hΓc⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, hΦd, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  obtain ⟨R, HR, hRd, -, -⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν)
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le hΩs
    (fun b hb => hΩ0 b (subset_closure hb)) H P.Vm hVm
  refine ⟨ha, P, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, hΩΓ, hΩΦ, ?_⟩
  intro e u v he S₀ hS₀e hS₀l huv hB₀ hM hN hTb ε hred hε p hp
  exact hmain _ ha haA P hPμ0 he hS₀e hS₀l huv hB₀ hM hN hTb HΓ hΓd hΓc HΦ hΦd HR hRd hΩΓ hΩΦ ε
    hred hε p hp

end CoupledRank

end ThermoBlowup
