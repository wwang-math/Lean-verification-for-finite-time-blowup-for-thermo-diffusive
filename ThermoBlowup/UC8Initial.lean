import ThermoBlowup.UC8Pairings

/-!
# The initial layer, the forward closure and the family in augmented coordinates:
`uc8:initial`, `uc8:ambient`, `uc8:familylemma`

* Lemma `uc8:initial`: `eigen_semigroup` (`e^{tB}(-F, 1) = e^{-Pt}(-F, 1)` as a solution of
  `y' = By`), `tail_exponential_moment` (equation `ct17:tail`), `t_exp_absorb`
  (`te^{-kt} ≤ 1/(ke)`), `pair_part_chain`.
* Theorem `uc8:ambient`: `A8_identity` (`(2a - 𝒜)QF_a = -2μQF₀`), `A8_j`
  (`j = -P(1 - Σcᵢdᵢ)`), `unstable_part_chain`, `ambient_closure_Y`, `ambient_closure_X`.
* Lemma `uc8:familylemma`: `pinned_ell_zero` (`ℓχᵢ = 0`), `family_decomposition`
  (`U₀ = Σαᵢφᵢ + u₀`), `ck_difference` (`cⱼ - kⱼ = cⱼλⱼ/(λⱼ + P)`), `row_select`
  (`ψᵢ(Σαⱼφⱼ + u) = αᵢ + ψᵢu`), `tail_power_absorb`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `uc8:initial` -/

/-- **Lemma `uc8:initial`, the pair part.** If `Bv = -Pv`, then `t ↦ e^{-Pt}v` solves `y' = By`. -/
theorem eigen_semigroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V)
    {v : V} {P : ℝ} (hv : B v = (-P) • v) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-P * t) • v) (B (Real.exp (-P * t) • v)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-P)).exp).smul_const v
  refine h.congr_deriv ?_
  rw [map_smul, hv, smul_smul]
  congr 1
  ring

/-- **Lemma `uc8:initial`, equation `ct17:tail`.** For `K ≥ 0`, `k ≥ 0`, `t ≥ 0`:
`∫_t^∞K ≤ e^{-kt}∫_0^∞e^{kτ}K(τ)dτ`. -/
theorem tail_exponential_moment {K : ℝ → ℝ} {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hK : ∀ τ, 0 ≤ K τ) (hKint : IntegrableOn K (Ioi t))
    (hint : IntegrableOn (fun τ => Real.exp (k * τ) * K τ) (Ioi 0)) :
    ∫ τ in Ioi t, K τ ≤ Real.exp (-(k * t)) * ∫ τ in Ioi 0, Real.exp (k * τ) * K τ := by
  have h1 : ∫ τ in Ioi t, K τ ≤
      ∫ τ in Ioi t, Real.exp (-(k * t)) * (Real.exp (k * τ) * K τ) := by
    apply setIntegral_mono_on hKint
      (Integrable.const_mul (hint.mono_set (Ioi_subset_Ioi ht)) _) measurableSet_Ioi
    intro τ hτ
    have h1 : 1 ≤ Real.exp (-(k * t)) * Real.exp (k * τ) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hτ)) hk
      linarith
    have := mul_le_mul_of_nonneg_right h1 (hK τ)
    linarith
  rw [integral_const_mul] at h1
  have h2 : ∫ τ in Ioi t, Real.exp (k * τ) * K τ ≤ ∫ τ in Ioi 0, Real.exp (k * τ) * K τ :=
    setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun τ => mul_nonneg (Real.exp_pos _).le (hK τ))
      (Filter.Eventually.of_forall fun x hx => Ioi_subset_Ioi ht hx)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

/-- **Lemma `uc8:initial`, absorbing the factor `t`.** For `k > 0`:
`te^{-kt} ≤ 1/(ke)`; so `δ ≤ Ne₀t` costs `e^{-ca₀t}` after spending half of the margin. -/
theorem t_exp_absorb {k t : ℝ} (hk : 0 < k) :
    t * Real.exp (-(k * t)) ≤ 1 / (k * Real.exp 1) := by
  have h1 := Real.add_one_le_exp (k * t - 1)
  have e1 : Real.exp (k * t - 1) * Real.exp 1 = Real.exp (k * t) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (k * t) * Real.exp (-(k * t)) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  have he1 := Real.exp_pos 1
  have hen := Real.exp_pos (-(k * t))
  have h2 : k * t * Real.exp 1 ≤ Real.exp (k * t) := by nlinarith
  nlinarith

/-- **Lemma `uc8:initial`, the pair part bound.** `‖j(λ_* + P)⁻¹e^{-Pt}(-F, 1)‖ ≤
|j|(λ_* + P)⁻¹e^{-Pt}(N P)` when `‖(-F, 1)‖ ≤ NP`. -/
theorem pair_part_chain {j lam P t nF N : ℝ} (hlam : 0 < lam + P) (hnF : nF ≤ N * P) :
    |j| * (lam + P)⁻¹ * Real.exp (-(P * t)) * nF ≤
      |j| * (lam + P)⁻¹ * Real.exp (-(P * t)) * (N * P) :=
  mul_le_mul_of_nonneg_left hnF (by positivity)

/-! ### Theorem `uc8:ambient` -/

section Ambient

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Theorem `uc8:ambient`, row A8.** If `Π` is a projection commuting with `𝓛`, `Q = I - Π`,
`𝒜 = 𝓛Q - aΠ` and `𝓛F = 2aF + 2μF₀`, then `(2a - 𝒜)QF = -2μQF₀`. -/
theorem A8_identity (L Pi : X →ₗ[ℝ] X) {F F0 : X} {a μ : ℝ}
    (hPP : ∀ x, Pi (Pi x) = Pi x) (hLP : ∀ x, L (Pi x) = Pi (L x))
    (hF : L F = (2 * a) • F + (2 * μ) • F0) :
    (2 * a) • (F - Pi F) - (L ((F - Pi F) - Pi (F - Pi F)) - a • Pi (F - Pi F)) =
      -((2 * μ) • (F0 - Pi F0)) := by
  have h0 : Pi (F - Pi F) = 0 := by rw [map_sub, hPP, sub_self]
  simp only [h0, sub_zero, smul_zero]
  rw [map_sub, hLP, hF, map_add, map_smul, map_smul]
  simp only [smul_sub]
  abel

/-- **Theorem `uc8:ambient`, the A8 scalar.** With `ℓF = 1`, `ΠF = Σdᵢφᵢ`, `ℓφᵢ = cᵢ`:
`j = -PℓQF = -P(1 - Σcᵢdᵢ)`. -/
theorem A8_j (ℓ : X →ₗ[ℝ] ℝ) (Pi : X →ₗ[ℝ] X) {ι : Type*} (s : Finset ι) (φ : ι → X)
    (c d : ι → ℝ) {F : X} (hℓF : ℓ F = 1) (hPi : Pi F = ∑ i ∈ s, d i • φ i)
    (hc : ∀ i, ℓ (φ i) = c i) (P : ℝ) :
    -(P * ℓ (F - Pi F)) = -(P * (1 - ∑ i ∈ s, c i * d i)) := by
  rw [map_sub, hℓF, hPi, map_sum]
  simp only [map_smul, hc, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (d i) (c i)]

end Ambient

/-- **Theorem `uc8:ambient`, the unstable part.** If `Nϖaε ≤ oP^ω`, `Δ_♭ ≤ P^{-ω}Δ`
(`P > 0`): `Nϖaε Δ_♭ + NPε_fΔ/P ≤ (o + Nε_f)Δ`. -/
theorem unstable_part_chain {N ϖ a ε o Pω Δb Δ P εf : ℝ} (hP : 0 < P) (hPω : 0 < Pω) (hΔ : 0 ≤ Δ)
    (hcoef : 0 ≤ N * ϖ * a * ε) (h1 : N * ϖ * a * ε ≤ o * Pω) (h2 : Δb ≤ Δ / Pω) :
    N * ϖ * a * ε * Δb + N * P * εf * Δ / P ≤ (o + N * εf) * Δ := by
  have e : N * P * εf * Δ / P = N * εf * Δ := by field_simp
  have h3 : N * ϖ * a * ε * Δb ≤ N * ϖ * a * ε * (Δ / Pω) := mul_le_mul_of_nonneg_left h2 hcoef
  have h4 : N * ϖ * a * ε * (Δ / Pω) ≤ o * Pω * (Δ / Pω) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have e2 : o * Pω * (Δ / Pω) = o * Δ := by field_simp
  rw [e]
  nlinarith

/-- **Theorem `uc8:ambient`, closing (T2), (T4).** `N_fε_f ≤ 1/4` and `ϑ𝔆 ≤ 1/4` turn
`≤ [N_fε_f + ϑ𝔆]Δ` into `≤ Δ/2`. -/
theorem ambient_closure_Y {Nf εf θC Δ val : ℝ} (hΔ : 0 ≤ Δ) (h1 : Nf * εf ≤ 1 / 4)
    (h2 : θC ≤ 1 / 4) (hval : val ≤ (Nf * εf + θC) * Δ) : val ≤ 1 / 2 * Δ := by
  have : (Nf * εf + θC) * Δ ≤ 1 / 2 * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ
  linarith

/-- **Theorem `uc8:ambient`, closing (T6).** With `X_* = 2N_X𝔆₀ + 1` and `ϑ𝔆 ≤ 1/4`:
`[N_X𝔆₀ + ϑ𝔆]𝒮 ≤ (3/4)X_*𝒮`. -/
theorem ambient_closure_X {NX C0 θC S val : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ NX * C0) (h2 : θC ≤ 1 / 4)
    (hval : val ≤ (NX * C0 + θC) * S) : val ≤ 3 / 4 * (2 * NX * C0 + 1) * S := by
  have : (NX * C0 + θC) * S ≤ 3 / 4 * (2 * NX * C0 + 1) * S :=
    mul_le_mul_of_nonneg_right (by nlinarith) hS
  linarith

/-! ### Lemma `uc8:familylemma` -/

section Family

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Lemma `uc8:familylemma`, `ℓV₀ = 0`.** If `χ = φ - cF`, `ℓφ = c` and `ℓF = 1`, then
`ℓχ = 0`. -/
theorem pinned_ell_zero (ℓ : X →ₗ[ℝ] ℝ) {φ F χ : X} {c : ℝ} (hχ : χ = φ - c • F) (hφ : ℓ φ = c)
    (hF : ℓ F = 1) : ℓ χ = 0 := by
  rw [hχ, map_sub, map_smul, hφ, hF, smul_eq_mul, mul_one, sub_self]

/-- **Lemma `uc8:familylemma`, the decomposition.** If `φᵢ = χᵢ + cᵢF_a` and `T` is linear,
then `V + Σαᵢ(Tχᵢ + cᵢF_a) = Σαᵢφᵢ + (V - (Σαᵢχᵢ - TΣαᵢχᵢ))`, i.e. `U₀ = Σαᵢφᵢ + u₀` with
`u₀ = V_base - (I - T)Σαᵢχᵢ`. -/
theorem family_decomposition (T : X →ₗ[ℝ] X) {ι : Type*} (s : Finset ι) (φ χ : ι → X)
    (α c : ι → ℝ) (F V : X) (hφ : ∀ i, φ i = χ i + c i • F) :
    V + ∑ i ∈ s, α i • (T (χ i) + c i • F) =
      ∑ i ∈ s, α i • φ i + (V - (∑ i ∈ s, α i • χ i - T (∑ i ∈ s, α i • χ i))) := by
  simp only [hφ, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
  abel

/-- **Lemma `uc8:familylemma`, `cⱼ - kⱼ = cⱼλⱼ/(λⱼ + P)`** for `kⱼ = Pcⱼ/(λⱼ + P)`. -/
theorem ck_difference {c lam P : ℝ} (h : lam + P ≠ 0) :
    c - P * c / (lam + P) = c * lam / (lam + P) := by
  field_simp
  ring

/-- **Lemma `uc8:familylemma`, the selected rows.** If `ψᵢφⱼ = δᵢⱼ` and `i ∈ s`, then
`ψᵢ(Σⱼαⱼφⱼ + u) = αᵢ + ψᵢu`. -/
theorem row_select {ι : Type*} [DecidableEq ι] (s : Finset ι) (ψ : ι → X →ₗ[ℝ] ℝ) (φ : ι → X)
    (α : ι → ℝ) (u : X) {i : ι} (hi : i ∈ s)
    (hδ : ∀ i j, ψ i (φ j) = if i = j then 1 else 0) :
    ψ i (∑ j ∈ s, α j • φ j + u) = α i + ψ i u := by
  rw [map_add, map_sum]
  simp [map_smul, hδ, Finset.sum_ite_eq, hi]

end Family

/-- **Lemma `uc8:familylemma`, the Gaussian tail.** For `P ≥ 1` and `X_c²/2 ≥ H₀ + H + 7`:
`P^{-X_c²/2} ≤ P^{-(H₀ + H + 7)}`. -/
theorem tail_power_absorb {P Xc H0 H : ℝ} (hP : 1 ≤ P) (h : H0 + H + 7 ≤ Xc ^ 2 / 2) :
    P ^ (-(Xc ^ 2 / 2)) ≤ P ^ (-(H0 + H + 7)) :=
  Real.rpow_le_rpow_of_exponent_le hP (neg_le_neg h)

end ThermoBlowup
