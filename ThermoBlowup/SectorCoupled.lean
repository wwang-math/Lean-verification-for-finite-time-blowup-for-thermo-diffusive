import ThermoBlowup.AgmonFrame

/-!
# Native sector Green functions and the coupled sector reduction: `nativesectorv4:robin`,
`nativesectorv4:green`, `sectorcoupledv4:outer`, `sectorcoupledv4:reduction`

* Lemma `nativesectorv4:robin`: `robin_size` (`|θ_c| ≤ (C + 1)κ`, `κ = √R/P`, equation
  `nativesectorv4:robin-bound`).
* Theorem `nativesectorv4:green`: `b0_identity` (`a(ν⁻¹ - 1)/4 = a(1 - ν)/(4ν) = b₀`),
  `common_weight_ratio` (`e^{-ax²/(4ν)}/e^{-ax²/4} = e^{-b₀x²}`).
* Lemma `sectorcoupledv4:outer`: `root_size_lower` (`|Q|² ≥ 4|λ| - a²` for `Q² = a² + 4λ`).
* Theorem `sectorcoupledv4:reduction`: `omitted_mass_chain` (`P³√(P⁻²⁶) = P⁻¹⁰`), with
  `hs_tail_chain`, `nearby_invertible`, `perturbed_inverse_bound`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `nativesectorv4:robin` -/

/-- **Lemma `nativesectorv4:robin`, equation `nativesectorv4:robin-bound`.** If `|V_E(b)| ≤ C√R`,
`0 ≤ b ≤ 1`, `ν ≥ 1/2`, `a ≥ 0`, `a ≤ √R` and `P > 0`, then
`|θ_c| = |V_E(b) + ab/(2ν)|/P ≤ (C + 1)√R/P`. -/
theorem robin_size {V a b ν R P C : ℝ} (hP : 0 < P) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hν : 1 / 2 ≤ ν) (haR : a ≤ √R) (hV : |V| ≤ C * √R) :
    |V + a * b / (2 * ν)| / P ≤ (C + 1) * √R / P := by
  apply div_le_div_of_nonneg_right _ hP.le
  have hν0 : 0 < ν := by linarith
  have h1 : a * b / (2 * ν) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have : a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb1 ha
    nlinarith
  have h2 : 0 ≤ a * b / (2 * ν) := by positivity
  calc |V + a * b / (2 * ν)| ≤ |V| + |a * b / (2 * ν)| := abs_add_le _ _
    _ ≤ C * √R + a := by rw [abs_of_nonneg h2]; linarith
    _ ≤ (C + 1) * √R := by linarith

/-! ### Theorem `nativesectorv4:green` -/

/-- **Theorem `nativesectorv4:green`, the common weight.** `a(ν⁻¹ - 1)/4 = a(1 - ν)/(4ν)`. -/
theorem b0_identity {a ν : ℝ} (hν : ν ≠ 0) : a * (1 / ν - 1) / 4 = a * (1 - ν) / (4 * ν) := by
  field_simp

/-- **Theorem `nativesectorv4:green`.** `e^{-ax²/(4ν)}/e^{-ax²/4} = e^{-b₀x²}` with
`b₀ = a(1 - ν)/(4ν)`. -/
theorem common_weight_ratio {a ν x : ℝ} (hν : ν ≠ 0) :
    Real.exp (-(a * x ^ 2) / (4 * ν)) / Real.exp (-(a * x ^ 2) / 4) =
      Real.exp (-(a * (1 - ν) / (4 * ν) * x ^ 2)) := by
  rw [← Real.exp_sub]
  congr 1
  field_simp
  ring

/-! ### Lemma `sectorcoupledv4:outer` -/

/-- **Lemma `sectorcoupledv4:outer`, `|V₁ - U| ≥ c√R`.** For `Q² = a² + 4λ`:
`|Q|² ≥ 4|λ| - a²`; so `|Q| ≥ √(3R)` when `|λ| ≥ R ≥ a²`. -/
theorem root_size_lower {Q lam : ℂ} {a : ℝ} (hQ : Q ^ 2 = (a : ℂ) ^ 2 + 4 * lam) :
    4 * ‖lam‖ - a ^ 2 ≤ ‖Q‖ ^ 2 := by
  have h1 : ‖Q‖ ^ 2 = ‖(a : ℂ) ^ 2 + 4 * lam‖ := by rw [← hQ, norm_pow]
  have h2 : ‖(4 : ℂ) * lam‖ ≤ ‖(a : ℂ) ^ 2 + 4 * lam‖ + ‖(a : ℂ) ^ 2‖ := by
    have h := norm_sub_le ((a : ℂ) ^ 2 + 4 * lam) ((a : ℂ) ^ 2)
    rwa [show ((a : ℂ) ^ 2 + 4 * lam) - (a : ℂ) ^ 2 = 4 * lam by ring] at h
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at h2
  linarith

/-! ### Theorem `sectorcoupledv4:reduction` -/

/-- **Theorem `sectorcoupledv4:reduction`, the omitted reaction tail.** If the omitted mass is
`≤ P⁻²⁶` (`P > 0`), then `P³√(mass) ≤ P⁻¹⁰`. -/
theorem omitted_mass_chain {P mass : ℝ} (hP : 0 < P) (hm : mass ≤ 1 / P ^ 26) :
    P ^ 3 * √mass ≤ 1 / P ^ 10 := by
  have h1 : √mass ≤ 1 / P ^ 13 := by
    calc √mass ≤ √(1 / P ^ 26) := Real.sqrt_le_sqrt hm
      _ = 1 / P ^ 13 := by
          rw [show (1 : ℝ) / P ^ 26 = (1 / P ^ 13) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  calc P ^ 3 * √mass ≤ P ^ 3 * (1 / P ^ 13) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / P ^ 10 := by field_simp

end ThermoBlowup
