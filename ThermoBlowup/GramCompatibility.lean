import ThermoBlowup.HotSupersolution

/-!
# Exact Gram compatibility and the all-pair interface:
`filteredprepv6:compatibility`, `fimiv7:allpairinterface`

* `compat_gram`, `compat_rows`, `compat_delta`, `compat_b_bound`, `compat_filter`
  (Proposition `filteredprepv6:compatibility`): the constraint `b = k + σ(V + bF_a)` has the
  unique solution `b = (k + σV)/δ_G`, `δ_G = 1 - σF_a`, and then `qᵢ = ψᵢV + bdᵢ`; if
  `Σ|cᵢ||dᵢ| ≤ ε ≤ 1/2` then `|δ_G - 1| ≤ ε` and `|δ_G|⁻¹ ≤ 2`, so `|b| ≤ 2(|k| + |σV|)`; and
  with `W = V - Σqᵢχᵢ`, `R = W + kF_a`, `ℓχᵢ = 0`, `ℓF_a = 1`: `P(ℓR - k) = PℓV`, and the
  matched initial condition `k₀ = ℓR₀` is equivalent to `ℓV₀ = 0`.
* `allpair_A_bounds`, `allpair_split` (Corollary `fimiv7:allpairinterface`): with
  `Δ = M₀β^{1-p}`, `B⁻¹ = (ρK/β)^p` and `𝒜 = M₀²β^{2-2p} + (ρK₊)^pβ^{-p}`,
  `Δ² + B⁻¹ ≤ 𝒜 ≤ (2K₊/K₋)^p(Δ² + B⁻¹)` for `K ∈ [K₋/2, K₊]`; and the nonlinear split
  `𝒩_exp(V) + χℒ_h(V) = C_rh_χ - [χ𝒩_exp(Z) - 𝒩_exp(V)] - χ[ℒ_h(Z) - ℒ_h(V)]` for
  `C_rh_χ = χ(𝒩_exp(Z) + ℒ_h(Z))`.

> **Proposition `filteredprepv6:compatibility`.** With `dᵢ = ψᵢF_a`, `σ = Σcᵢψᵢ = ℓΠ`,
> `δ_G = 1 - σF_a = 1 - Σcᵢdᵢ`: `|δ_G - 1| ≤ N(a)μ` and `|δ_G|⁻¹ ≤ 2`; the unique solution of
> `b = k + σ(V + bF_a)` is `b = (k + σV)/δ_G`, `qᵢ = ψᵢV + bdᵢ`; … ; with the scalar filter,
> `k_s = P(ℓR - k) = PℓW = PℓV`, and `k₀ = ℓR₀` is equivalent to `ℓV₀ = 0`.

> **Corollary `fimiv7:allpairinterface`.** `𝒜(a) := M₀(a)²β(a)^{2-2p} + (ρK₊)^pβ(a)^{-p}` has
> bounded logarithmic derivative, `Δ² + B⁻¹ ≤ 𝒜(a)`, …, and
> `𝒩_exp(V) + χℒ_h(V) = C_rh_χ - [χ𝒩_exp(Z) - 𝒩_exp(V)] - χ[ℒ_h(Z) - ℒ_h(V)]`.
-/

namespace ThermoBlowup

section Compat

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Proposition `filteredprepv6:compatibility`, equation `filteredprepv6:Gram`.** If
`δ_G = 1 - σF_a ≠ 0`, then `b = k + σ(V + bF_a)` iff `b = (k + σV)/δ_G`. -/
theorem compat_gram (σ : V →ₗ[ℝ] ℝ) {V0 Fa : V} {b k : ℝ} (hδ : 1 - σ Fa ≠ 0) :
    b = k + σ (V0 + b • Fa) ↔ b = (k + σ V0) / (1 - σ Fa) := by
  rw [map_add, map_smul, smul_eq_mul, eq_div_iff hδ]
  constructor <;> intro h <;> linarith

/-- **Proposition `filteredprepv6:compatibility`, the rows.** `qᵢ = ψᵢ(V + bF_a) = ψᵢV + bdᵢ`. -/
theorem compat_rows (ψ : V →ₗ[ℝ] ℝ) (V0 Fa : V) (b : ℝ) :
    ψ (V0 + b • Fa) = ψ V0 + b * ψ Fa := by
  rw [map_add, map_smul, smul_eq_mul]

/-- **Proposition `filteredprepv6:compatibility`, the Gram denominator.** If
`Σ|cᵢ||dᵢ| ≤ ε ≤ 1/2`, then `|δ_G - 1| ≤ ε` and `|δ_G|⁻¹ ≤ 2` for `δ_G = 1 - Σcᵢdᵢ`. -/
theorem compat_delta {ι : Type*} (S : Finset ι) (c d : ι → ℝ) {ε : ℝ}
    (hε : ∑ i ∈ S, |c i| * |d i| ≤ ε) (hε2 : ε ≤ 1 / 2) :
    |(1 - ∑ i ∈ S, c i * d i) - 1| ≤ ε ∧ |1 - ∑ i ∈ S, c i * d i|⁻¹ ≤ 2 := by
  have h1 : |∑ i ∈ S, c i * d i| ≤ ε := by
    calc |∑ i ∈ S, c i * d i| ≤ ∑ i ∈ S, |c i * d i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, |c i| * |d i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ε := hε
  refine ⟨?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg]
    exact h1
  · have h2 : 1 / 2 ≤ |1 - ∑ i ∈ S, c i * d i| := by
      have h3 := abs_sub_abs_le_abs_sub 1 (∑ i ∈ S, c i * d i)
      rw [abs_one] at h3
      linarith
    have h4 : 0 < |1 - ∑ i ∈ S, c i * d i| := by linarith
    rw [inv_le_comm₀ h4 (by norm_num)]
    linarith

/-- **Proposition `filteredprepv6:compatibility`, the phase bound.** If `b = (k + σV)/δ_G` and
`|δ_G|⁻¹ ≤ 2`, then `|b| ≤ 2(|k| + |σV|)`. -/
theorem compat_b_bound {b k sV δ : ℝ} (hb : b = (k + sV) / δ) (hδ : |δ|⁻¹ ≤ 2) :
    |b| ≤ 2 * (|k| + |sV|) := by
  rw [hb, abs_div, div_eq_mul_inv]
  calc |k + sV| * |δ|⁻¹ ≤ (|k| + |sV|) * 2 :=
        mul_le_mul (abs_add_le _ _) hδ (inv_nonneg.mpr (abs_nonneg _))
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 2 * (|k| + |sV|) := by ring

/-- **Proposition `filteredprepv6:compatibility`, equation `filteredprepv6:filter`.** With
`W = V - Σqᵢχᵢ`, `R = W + kF_a`, `ℓχᵢ = 0` and `ℓF_a = 1`: `P(ℓR - k) = PℓV`, and
`k = ℓR` iff `ℓV = 0`. -/
theorem compat_filter {ι : Type*} (S : Finset ι) (ℓ : V →ₗ[ℝ] ℝ) (q : ι → ℝ) (χ : ι → V)
    {V0 Fa : V} {k P : ℝ} (hχ : ∀ i ∈ S, ℓ (χ i) = 0) (hF : ℓ Fa = 1) :
    P * (ℓ ((V0 - ∑ i ∈ S, q i • χ i) + k • Fa) - k) = P * ℓ V0 ∧
      (k = ℓ ((V0 - ∑ i ∈ S, q i • χ i) + k • Fa) ↔ ℓ V0 = 0) := by
  have hsum : ℓ (∑ i ∈ S, q i • χ i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [map_smul, hχ i hi, smul_zero]
  have h : ℓ ((V0 - ∑ i ∈ S, q i • χ i) + k • Fa) = ℓ V0 + k := by
    rw [map_add, map_sub, hsum, map_smul, hF, smul_eq_mul, mul_one, sub_zero]
  rw [h]
  refine ⟨by ring, ?_⟩
  constructor <;> intro h' <;> linarith

end Compat

/-! ### `fimiv7:allpairinterface` -/

/-- **Corollary `fimiv7:allpairinterface`, the majorant `𝒜`.** With `Δ = M₀β^{1-p}`,
`B⁻¹ = (ρK/β)^p` and `𝒜 = M₀²β^{2-2p} + (ρK₊)^pβ^{-p}`: if `K₋/2 ≤ K ≤ K₊` (all positive,
`p ≥ 0`), then `Δ² + B⁻¹ ≤ 𝒜 ≤ (2K₊/K₋)^p(Δ² + B⁻¹)`. -/
theorem allpair_A_bounds {M₀ β p ρ K Kp Km : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hKm0 : 0 < Km)
    (hKm : Km / 2 ≤ K) (hKp : K ≤ Kp) (hp : 0 ≤ p) :
    (M₀ * β ^ (1 - p)) ^ 2 + (ρ * K / β) ^ p ≤
        M₀ ^ 2 * β ^ (2 - 2 * p) + (ρ * Kp) ^ p * β ^ (-p) ∧
      M₀ ^ 2 * β ^ (2 - 2 * p) + (ρ * Kp) ^ p * β ^ (-p) ≤
        (2 * Kp / Km) ^ p * ((M₀ * β ^ (1 - p)) ^ 2 + (ρ * K / β) ^ p) := by
  have hK : 0 < K := by linarith
  have hKp0 : 0 < Kp := by linarith
  have hΔ : (M₀ * β ^ (1 - p)) ^ 2 = M₀ ^ 2 * β ^ (2 - 2 * p) := by
    rw [mul_pow, ← Real.rpow_natCast (β ^ (1 - p)) 2, ← Real.rpow_mul hβ.le]
    congr 2
    push_cast
    ring
  have hB : (ρ * K / β) ^ p = (ρ * K) ^ p * β ^ (-p) := by
    rw [Real.div_rpow (by positivity) hβ.le, Real.rpow_neg hβ.le, div_eq_mul_inv]
  have hmono : (ρ * K) ^ p ≤ (ρ * Kp) ^ p :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hKp hρ.le) hp
  have hβp : 0 < β ^ (-p) := Real.rpow_pos_of_pos hβ _
  have hc1 : 1 ≤ 2 * Kp / Km := by
    rw [le_div_iff₀ hKm0]
    linarith
  have hc : 1 ≤ (2 * Kp / Km) ^ p := Real.one_le_rpow hc1 hp
  have hrev : (ρ * Kp) ^ p ≤ (2 * Kp / Km) ^ p * (ρ * K) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hp
    have h1 : ρ * Kp * 1 ≤ ρ * Kp * (2 * K / Km) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ hKm0]
      linarith
    calc ρ * Kp = ρ * Kp * 1 := (mul_one _).symm
      _ ≤ ρ * Kp * (2 * K / Km) := h1
      _ = 2 * Kp / Km * (ρ * K) := by ring
  rw [hΔ, hB]
  have hD0 : 0 ≤ M₀ ^ 2 * β ^ (2 - 2 * p) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hβ.le _)
  refine ⟨by nlinarith, ?_⟩
  have h2 : M₀ ^ 2 * β ^ (2 - 2 * p) ≤ (2 * Kp / Km) ^ p * (M₀ ^ 2 * β ^ (2 - 2 * p)) := by
    nlinarith
  have h3 : (ρ * Kp) ^ p * β ^ (-p) ≤ (2 * Kp / Km) ^ p * ((ρ * K) ^ p * β ^ (-p)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrev hβp.le
  nlinarith

/-- **Corollary `fimiv7:allpairinterface`, equation `fimiv7:nonlinearsplit`.** With
`C_rh_χ = χ(𝒩_exp(Z) + ℒ_h(Z))`:
`𝒩_exp(V) + χℒ_h(V) = C_rh_χ - [χ𝒩_exp(Z) - 𝒩_exp(V)] - χ[ℒ_h(Z) - ℒ_h(V)]`. -/
theorem allpair_split {R : Type*} [CommRing R] (χ nZ nV lZ lV : R) :
    nV + χ * lV = χ * (nZ + lZ) - (χ * nZ - nV) - χ * (lZ - lV) := by
  ring

end ThermoBlowup
