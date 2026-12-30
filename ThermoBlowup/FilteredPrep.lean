import ThermoBlowup.ReactBridge

/-!
# Prepared filtered dilations: `filteredprepv6:pinned`, `filteredprepv6:columns`,
`filteredprepv6:rawreserve`, `filteredprepv6:theorem`

* Lemma `filteredprepv6:pinned`: `pinned_equation` (`(𝓛 - λ)χ = c(λ - 2a)F_a - 2μcF₀` for
  `χ = φ - cF_a`), and the strip derivative bound via `inner_temp_interior`.
* Lemma `filteredprepv6:columns`: `pinned_value_chain` (`|cF_a| ≤ N²`).
* Lemma `filteredprepv6:rawreserve`: `integrate_weighted_derivative`
  (`|u(x)| ≤ |u(ζ)| + K∫_x^ζ m⁻¹` from `|u_x| ≤ K/m`), `modal_budget`.
* Theorem `filteredprepv6:theorem`: `filtered_dilation_identity` (`DW = DV - Σq_iDχ_i + dDF_a`),
  `filtered_scaling` (`dDF_a/(PΔ) = (Pd/Δ)(DF_a/P²)`), `transfer_norm_chain`
  (`‖DW/(PΔ)‖ ≤ N𝔅`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `filteredprepv6:pinned` -/

/-- **Lemma `filteredprepv6:pinned`, equation `filteredprepv6:pinnedequation`.** If
`𝓛φ = λφ`, `𝓛F_a = 2aF_a + 2μF₀` and `χ = φ - cF_a`, then
`𝓛χ - λχ = c(λ - 2a)F_a - 2μcF₀`. -/
theorem pinned_equation {X : Type*} [AddCommGroup X] [Module ℝ X] (L : X →ₗ[ℝ] X)
    {φ Fa F0 χ : X} {lam a μ c : ℝ} (hφ : L φ = lam • φ) (hF : L Fa = (2 * a) • Fa + (2 * μ) • F0)
    (hχ : χ = φ - c • Fa) :
    L χ - lam • χ = (c * (lam - 2 * a)) • Fa - (2 * μ * c) • F0 := by
  rw [hχ, map_sub, map_smul, hφ, hF, smul_add, smul_smul, smul_smul, smul_sub, smul_smul]
  have e1 : (c * (lam - 2 * a)) • Fa = (c * lam) • Fa - (c * (2 * a)) • Fa := by
    rw [← sub_smul]; ring_nf
  rw [e1, show 2 * μ * c = c * (2 * μ) by ring, show lam * c = c * lam by ring]
  abel

/-! ### Lemma `filteredprepv6:columns` -/

/-- **Lemma `filteredprepv6:columns`.** If `|c| ≤ N/P` and `|F_a| ≤ NP`, then `|cF_a| ≤ N²`. -/
theorem pinned_value_chain {c Fa N P : ℝ} (hP : 0 < P) (hc : |c| ≤ N / P) (hF : |Fa| ≤ N * P) :
    |c * Fa| ≤ N ^ 2 := by
  have hN : 0 ≤ N / P := le_trans (abs_nonneg _) hc
  rw [abs_mul]
  calc |c| * |Fa| ≤ N / P * (N * P) := mul_le_mul hc hF (abs_nonneg _) hN
    _ = N ^ 2 := by field_simp

/-! ### Lemma `filteredprepv6:rawreserve` -/

/-- **Lemma `filteredprepv6:rawreserve`, integrating the weighted derivative.** If
`|u'| ≤ K/m` on `[x, ζ]` (`m > 0` continuous), then `|u(x)| ≤ |u(ζ)| + K∫_x^ζm⁻¹`. -/
theorem integrate_weighted_derivative {u u' m : ℝ → ℝ} {x ζ K : ℝ} (hxζ : x ≤ ζ)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hc : Continuous u') (hm : Continuous m)
    (hm0 : ∀ t, 0 < m t) (hb : ∀ t ∈ Icc x ζ, |u' t| ≤ K / m t) :
    |u x| ≤ |u ζ| + K * ∫ t in x..ζ, (m t)⁻¹ := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t)
    (hc.intervalIntegrable x ζ)
  have hK : ∫ t in x..ζ, |u' t| ≤ ∫ t in x..ζ, K * (m t)⁻¹ :=
    intervalIntegral.integral_mono_on hxζ ((continuous_abs.comp hc).intervalIntegrable _ _)
      ((continuous_const.mul (hm.inv₀ fun t => (hm0 t).ne')).intervalIntegrable _ _)
      fun t ht => by rw [← div_eq_mul_inv]; exact hb t ht
  rw [intervalIntegral.integral_const_mul] at hK
  have habs : |∫ t in x..ζ, u' t| ≤ ∫ t in x..ζ, |u' t| :=
    intervalIntegral.abs_integral_le_integral_abs hxζ
  have : u x = u ζ - ∫ t in x..ζ, u' t := by linarith
  rw [this]
  calc |u ζ - ∫ t in x..ζ, u' t| ≤ |u ζ| + |∫ t in x..ζ, u' t| := abs_sub _ _
    _ ≤ |u ζ| + K * ∫ t in x..ζ, (m t)⁻¹ := by linarith

/-- **Lemma `filteredprepv6:rawreserve`, equation `filteredprepv6:modalbudget`.** If
`|q_i| ≤ N‖V‖ + NμP|b|` with `‖V‖ ≤ NPΔ`, `|b| ≤ NΔ` and `μ ≤ 1`, then
`|q_i| ≤ (N² + N²)PΔ`. -/
theorem modal_budget {q V b N μ P Δ : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (hq : |q| ≤ N * V + N * μ * P * |b|) (hV : V ≤ N * P * Δ) (hb : |b| ≤ N * Δ) :
    |q| ≤ (N ^ 2 + N ^ 2) * P * Δ := by
  have hΔ : 0 ≤ N * Δ := le_trans (abs_nonneg _) hb
  have h1 : N * V ≤ N * (N * P * Δ) := mul_le_mul_of_nonneg_left hV hN
  have h2 : N * μ * P * |b| ≤ N * μ * P * (N * Δ) := mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : N * μ * P * (N * Δ) ≤ N * 1 * P * (N * Δ) := by
    have : N * μ * P ≤ N * 1 * P := by
      have := mul_le_mul_of_nonneg_left hμ hN
      nlinarith
    exact mul_le_mul_of_nonneg_right this hΔ
  nlinarith

/-! ### Theorem `filteredprepv6:theorem` -/

/-- **Theorem `filteredprepv6:theorem`, the filtered dilation.** If `W = V - Σq_iχ_i + dF_a` with
time-only coefficients and `D` linear, then `DW = DV - Σq_iDχ_i + dDF_a`. -/
theorem filtered_dilation_identity {X : Type*} [AddCommGroup X] [Module ℝ X] (D : X →ₗ[ℝ] X)
    {ι : Type*} (s : Finset ι) {W V Fa : X} {χ : ι → X} {q : ι → ℝ} {d : ℝ}
    (hW : W = V - ∑ i ∈ s, q i • χ i + d • Fa) :
    D W = D V - ∑ i ∈ s, q i • D (χ i) + d • D Fa := by
  rw [hW, map_add, map_sub, map_sum, map_smul]
  simp only [map_smul]

/-- **Theorem `filteredprepv6:theorem`, the geometric term.** `dDF_a/(PΔ) = (Pd/Δ)(DF_a/P²)`. -/
theorem filtered_scaling {d DF P Δ : ℝ} (hP : P ≠ 0) (hΔ : Δ ≠ 0) :
    d * DF / (P * Δ) = P * d / Δ * (DF / P ^ 2) := by
  field_simp

/-- **Theorem `filteredprepv6:theorem`, equation `filteredprepv6:transfer`.** If
`‖DV/(PΔ)‖ ≤ N`, `‖Dχ_i‖ ≤ N`, `‖DF_a/P²‖ ≤ N`, then
`‖DW/(PΔ)‖ ≤ N(1 + Q/(PΔ) + P|d|/Δ) = N𝔅`. -/
theorem transfer_norm_chain {nV Q nχ nF d P Δ N : ℝ} (hP : 0 < P) (hΔ : 0 < Δ) (hQ : 0 ≤ Q)
    (hV : nV ≤ N) (hχ : nχ ≤ N) (hF : nF ≤ N) :
    nV + Q / (P * Δ) * nχ + P * |d| / Δ * nF ≤ N * (1 + Q / (P * Δ) + P * |d| / Δ) := by
  have h1 : Q / (P * Δ) * nχ ≤ Q / (P * Δ) * N := mul_le_mul_of_nonneg_left hχ (by positivity)
  have h2 : P * |d| / Δ * nF ≤ P * |d| / Δ * N := mul_le_mul_of_nonneg_left hF (by positivity)
  nlinarith

end ThermoBlowup
