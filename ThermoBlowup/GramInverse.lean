import ThermoBlowup.InitialFuel

/-!
# The geometric central normalization: `pinmodesv4:gram`, `pinmodesv4:sigma`

The pinned columns `φⱼ - cⱼF_a` paired with the central rows give the rank-one perturbation
`G = I - bcᵀ` of the identity, `bᵢ = ψᵢF_a`, with determinant `δ = 1 - cᵀb`.

* `gram_pairing`: `ψᵢ(φⱼ - cⱼF_a) = δᵢⱼ - bᵢcⱼ` from `ψᵢφⱼ = δᵢⱼ` and `ψᵢF_a = bᵢ`.
* `gram_inverse`, `gram_inverse'`: `G⁻¹ = I + bcᵀ/δ` exactly (Sherman–Morrison), on both sides.
* `gram_delta_bounds`: if `|δ - 1| ≤ ε` and `|δ̇| ≤ ε` with `ε ≤ 1/4`, then `|δ| ≥ 1/2`,
  `|δ⁻¹ - 1| ≤ 2ε` and `|(δ⁻¹)˙| = |δ̇|/δ² ≤ 4ε`.
* `gram_inv_hasDerivAt`: `(δ⁻¹)˙ = -δ̇/δ²`.
* `sigma_hasDerivAt`, `sigma_norm_bound` (Corollary `pinmodesv4:sigma`): for
  `σ = Σᵢcᵢψᵢ`, `σ̇ = Σᵢ(cᵢψ̇ᵢ + ċᵢψᵢ)`, and `‖Σᵢcᵢψᵢ‖ ≤ #S·K·M` when `|cᵢ| ≤ K`, `‖ψᵢ‖ ≤ M`;
  applied to `σ`, `σD = Σcᵢψᵢ D` and `σ̇` this is `(pinmodesv4:sigmabound)`.

> **Corollary `pinmodesv4:sigma`.** For `σ = ℓΠ`, `‖σ‖ + ‖σD‖ + ‖σ̇_phys‖ ≤ N(a)/P`.
> *Proof.* `σ = Σᵢcᵢψᵢ`, `σ̇_phys = Σᵢ(ċᵢψᵢ + cᵢψ̇ᵢ,phys)`, `|cᵢ| + |ċᵢ| ≤ N(a)/P`, and the row
> norms are polynomial.

> **Corollary `pinmodesv4:gram`.** With `G = I - bcᵀ`, `δ = 1 - cᵀb`:
> `|δ - 1| + |δ̇| + ‖G - I‖ + ‖Ġ‖ ≤ N(a)μ`; in particular `|δ| ≥ 1/2`, `G⁻¹ = I + bcᵀ/δ`, and
> `‖G⁻¹ - I‖ + ‖(G⁻¹)˙‖ + |(δ⁻¹)˙| ≤ N(a)μ`.
> *Proof.* The exact pairing is `ψᵢ(φⱼ - cⱼF_a) = δᵢⱼ - bᵢcⱼ`; `‖b‖ + ‖ḃ‖ ≤ N(a)μP`,
> `‖c‖ + ‖ċ‖ ≤ N(a)/P`; the product rule; the rank-one inverse is an exact identity.
-/

namespace ThermoBlowup

open Matrix

/-- **Corollary `pinmodesv4:gram`, the pairing.** If `ψᵢφⱼ = δᵢⱼ` and `ψᵢF_a = bᵢ`, then
`ψᵢ(φⱼ - cⱼF_a) = (1 if i = j else 0) - bᵢcⱼ`. -/
theorem gram_pairing {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [DecidableEq ι]
    (ψ : ι → V →ₗ[ℝ] ℝ) (φ : ι → V) (Fa : V) (b c : ι → ℝ)
    (hdual : ∀ i j, ψ i (φ j) = if i = j then 1 else 0) (hb : ∀ i, ψ i Fa = b i) (i j : ι) :
    ψ i (φ j - c j • Fa) = (if i = j then 1 else 0) - b i * c j := by
  rw [map_sub, map_smul, hdual, hb, smul_eq_mul, mul_comm]

/-- **Corollary `pinmodesv4:gram`, the rank-one inverse.** If `δ = 1 - cᵀb ≠ 0`, then
`(I - bcᵀ)(I + bcᵀ/δ) = I`. -/
theorem gram_inverse {n : Type*} [Fintype n] [DecidableEq n] (b c : n → ℝ)
    (hδ : 1 - c ⬝ᵥ b ≠ 0) :
    (1 - vecMulVec b c) * (1 + (1 - c ⬝ᵥ b)⁻¹ • vecMulVec b c) = 1 := by
  have hX2 : vecMulVec b c * vecMulVec b c = (c ⬝ᵥ b) • vecMulVec b c := by
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  have ht : (1 - c ⬝ᵥ b)⁻¹ * (1 - c ⬝ᵥ b) = 1 := inv_mul_cancel₀ hδ
  have hcoef : (1 - c ⬝ᵥ b)⁻¹ - 1 - (1 - c ⬝ᵥ b)⁻¹ * (c ⬝ᵥ b) = 0 := by
    linear_combination ht
  calc (1 - vecMulVec b c) * (1 + (1 - c ⬝ᵥ b)⁻¹ • vecMulVec b c)
      = 1 + (1 - c ⬝ᵥ b)⁻¹ • vecMulVec b c - vecMulVec b c
          - (1 - c ⬝ᵥ b)⁻¹ • (vecMulVec b c * vecMulVec b c) := by
        simp only [sub_mul, mul_add, one_mul, mul_one, mul_smul_comm]
        module
    _ = 1 + ((1 - c ⬝ᵥ b)⁻¹ - 1 - (1 - c ⬝ᵥ b)⁻¹ * (c ⬝ᵥ b)) • vecMulVec b c := by
        rw [hX2, smul_smul]
        module
    _ = 1 := by rw [hcoef, zero_smul, add_zero]

/-- **Corollary `pinmodesv4:gram`, the inverse on the other side.** -/
theorem gram_inverse' {n : Type*} [Fintype n] [DecidableEq n] (b c : n → ℝ)
    (hδ : 1 - c ⬝ᵥ b ≠ 0) :
    (1 + (1 - c ⬝ᵥ b)⁻¹ • vecMulVec b c) * (1 - vecMulVec b c) = 1 := by
  have hX2 : vecMulVec b c * vecMulVec b c = (c ⬝ᵥ b) • vecMulVec b c := by
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  have ht : (1 - c ⬝ᵥ b)⁻¹ * (1 - c ⬝ᵥ b) = 1 := inv_mul_cancel₀ hδ
  have hcoef : (1 - c ⬝ᵥ b)⁻¹ - 1 - (1 - c ⬝ᵥ b)⁻¹ * (c ⬝ᵥ b) = 0 := by
    linear_combination ht
  calc (1 + (1 - c ⬝ᵥ b)⁻¹ • vecMulVec b c) * (1 - vecMulVec b c)
      = 1 + (1 - c ⬝ᵥ b)⁻¹ • vecMulVec b c - vecMulVec b c
          - (1 - c ⬝ᵥ b)⁻¹ • (vecMulVec b c * vecMulVec b c) := by
        simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc]
        module
    _ = 1 + ((1 - c ⬝ᵥ b)⁻¹ - 1 - (1 - c ⬝ᵥ b)⁻¹ * (c ⬝ᵥ b)) • vecMulVec b c := by
        rw [hX2, smul_smul]
        module
    _ = 1 := by rw [hcoef, zero_smul, add_zero]

/-- **Corollary `pinmodesv4:gram`, the determinant.** If `|δ - 1| ≤ ε`, `|δ̇| ≤ ε` and
`ε ≤ 1/4`, then `|δ| ≥ 1/2`, `|δ⁻¹ - 1| ≤ 2ε` and `|δ̇/δ²| ≤ 4ε`. -/
theorem gram_delta_bounds {δ δd ε : ℝ} (h1 : |δ - 1| ≤ ε) (h2 : |δd| ≤ ε) (hε : ε ≤ 1 / 4) :
    1 / 2 ≤ |δ| ∧ |δ⁻¹ - 1| ≤ 2 * ε ∧ |δd / δ ^ 2| ≤ 4 * ε := by
  have hδ : 3 / 4 ≤ δ := by have := (abs_le.mp h1).1; linarith
  have hδ0 : 0 < δ := by linarith
  refine ⟨by rw [abs_of_pos hδ0]; linarith, ?_, ?_⟩
  · have e : δ⁻¹ - 1 = (1 - δ) / δ := by field_simp
    rw [e, abs_div, abs_of_pos hδ0, abs_sub_comm, div_le_iff₀ hδ0]
    nlinarith [abs_nonneg (δ - 1)]
  · have hsq : 1 / 4 ≤ δ ^ 2 := by nlinarith
    have hsq0 : 0 < δ ^ 2 := by positivity
    rw [abs_div, abs_of_pos hsq0, div_le_iff₀ hsq0]
    nlinarith [abs_nonneg δd]

/-- **Corollary `pinmodesv4:gram`, the derivative of `δ⁻¹`.** If `δ(s) ≠ 0` and
`δ' = δ̇`, then `(δ⁻¹)' = -δ̇/δ²`. -/
theorem gram_inv_hasDerivAt {δ : ℝ → ℝ} {δd s : ℝ} (h : HasDerivAt δ δd s) (h0 : δ s ≠ 0) :
    HasDerivAt (fun t => (δ t)⁻¹) (-(δd / δ s ^ 2)) s := by
  convert h.inv h0 using 1
  ring

/-! ### `pinmodesv4:sigma` -/

/-- **Corollary `pinmodesv4:sigma`, the derivative.** For differentiable coefficients `cᵢ` and
rows `ψᵢ`, `(Σᵢcᵢψᵢ)˙ = Σᵢ(cᵢψ̇ᵢ + ċᵢψᵢ)`. -/
theorem sigma_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (S : Finset ι) {c : ι → ℝ → ℝ} {c' : ι → ℝ} {ψ : ι → ℝ → E →L[ℝ] ℝ} {ψ' : ι → E →L[ℝ] ℝ}
    {s : ℝ} (hc : ∀ i ∈ S, HasDerivAt (c i) (c' i) s)
    (hψ : ∀ i ∈ S, HasDerivAt (ψ i) (ψ' i) s) :
    HasDerivAt (fun t => ∑ i ∈ S, c i t • ψ i t) (∑ i ∈ S, (c i s • ψ' i + c' i • ψ i s)) s :=
  HasDerivAt.fun_sum fun i hi => (hc i hi).smul (hψ i hi)

/-- **Corollary `pinmodesv4:sigma`, the bound.** If `|cᵢ| ≤ K` and `‖ψᵢ‖ ≤ M` for `i ∈ S`, then
`‖Σᵢcᵢψᵢ‖ ≤ #S·K·M`. -/
theorem sigma_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (ψ : ι → E →L[ℝ] ℝ) {K M : ℝ} (hK : 0 ≤ K)
    (hc : ∀ i ∈ S, |c i| ≤ K) (hψ : ∀ i ∈ S, ‖ψ i‖ ≤ M) :
    ‖∑ i ∈ S, c i • ψ i‖ ≤ S.card * K * M := by
  calc ‖∑ i ∈ S, c i • ψ i‖ ≤ ∑ i ∈ S, ‖c i • ψ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, K * M := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hc i hi) (hψ i hi) (norm_nonneg _) hK
    _ = S.card * K * M := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end ThermoBlowup
