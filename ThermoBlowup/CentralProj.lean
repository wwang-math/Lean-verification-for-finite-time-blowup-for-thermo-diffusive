import ThermoBlowup.PocketCount

/-!
# Central projections and the large-parameter cold comparison: `centralprojv4:fuelcolumn`,
`centralprojv4:frame`, `centralprojv4:resolvent`, `largeinterv4:cold`, `largeinterv4:lower`

* Lemma `centralprojv4:fuelcolumn`: `local_green_chain` (`Φ̂ = 𝔑/(νP)`, `dx = dη/P` give
  `|Φ̂(x_c,y)| ≤ CZ/(νP)` and `∫|Φ̂|²dx ≤ CZ³/(ν²P³)`).
* Lemma `centralprojv4:frame`: `frame_double_pole` (`DP_f = -P_tEP_f`, equation
  `centralprojv4:doublepole`).
* Proposition `centralprojv4:resolvent`: `K_pole_split` (equation `centralprojv4:Ksplit`),
  `projection_circle_chain` (`r|z₀|·N/|z| ≤ rN/(1 - r)` on `|z - z₀| = r|z₀|`).
* Lemma `largeinterv4:cold`: `exp_chord_bound` (`e^y - 1 ≤ y(e - 1)` on `[0, 1]`),
  `cold_error_chain` (`(ε/K)(e^{KX} - 1) ≤ (e - 1)εX` for `KX ≤ 1`).
* Theorem `largeinterv4:lower`: `kappa_lower_bound` (`κ = √R/P ≤ a⁻⁶` for `R ≤ P²a⁻¹²`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `centralprojv4:fuelcolumn` -/

/-- **Lemma `centralprojv4:fuelcolumn`.** With `Φ̂ = 𝔑/(νP)`, `|𝔑(-Z,η')| ≤ CZ`,
`∫|𝔑|²dη ≤ CZ³` and `dx = dη/P`: `|Φ̂(x_c,y)| ≤ CZ/(νP)` and `(1/P)∫|Φ̂|² ≤ CZ³/(ν²P³)`. -/
theorem local_green_chain {𝔑0 I2 C Z ν P : ℝ} (hν : 0 < ν) (hP : 0 < P) (h0 : |𝔑0| ≤ C * Z)
    (h2 : I2 ≤ C * Z ^ 3) :
    |𝔑0 / (ν * P)| ≤ C * Z / (ν * P) ∧ (1 / (ν * P)) ^ 2 * (I2 / P) ≤ C * Z ^ 3 / (ν ^ 2 * P ^ 3) := by
  constructor
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ν * P)]
    exact div_le_div_of_nonneg_right h0 (by positivity)
  · have e : (1 / (ν * P)) ^ 2 * (I2 / P) = I2 / (ν ^ 2 * P ^ 3) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h2 (by positivity)

/-! ### Lemma `centralprojv4:frame` -/

/-- **Lemma `centralprojv4:frame`, equation `centralprojv4:doublepole`.** If `A₁ = A_ν + D_d`
(`D_d = (1 - ν)∂²`), `D = P_t(D_d - μ)`, `P_tA₁ = 0` and `(A_ν + μ)P_f = EP_f` (from `TP_f = 0`),
then `DP_f = -P_tEP_f`. -/
theorem frame_double_pole {R : Type*} [Ring R] {A1 Aν Dd D Pt Pf E m : R} (hA : A1 = Aν + Dd)
    (hD : D = Pt * (Dd - m)) (hPt : Pt * A1 = 0) (hPf : (Aν + m) * Pf = E * Pf) :
    D * Pf = -(Pt * E * Pf) := by
  have e : D * Pf = Pt * A1 * Pf - Pt * ((Aν + m) * Pf) := by
    rw [hD, hA]; noncomm_ring
  rw [e, hPt, hPf]
  noncomm_ring

/-! ### Proposition `centralprojv4:resolvent` -/

/-- **Proposition `centralprojv4:resolvent`, equation `centralprojv4:Ksplit`.** With
`B = B^{reg} + D/z` and `Φ = P_f/z + R_f`:
`𝒦 = BΦ = B^{reg}R_f + (B^{reg}P_f + DR_f)/z + DP_f/z²`. -/
theorem K_pole_split {A : Type*} [Ring A] [Algebra ℂ A] (Br D Pf Rf : A) (z : ℂ) :
    (Br + z⁻¹ • D) * (z⁻¹ • Pf + Rf) =
      Br * Rf + z⁻¹ • (Br * Pf + D * Rf) + (z⁻¹ * z⁻¹) • (D * Pf) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  abel

/-- **Proposition `centralprojv4:resolvent`, equation `centralprojv4:projections`.** On
`|z - z₀| = r|z₀|` (`0 < r < 1`), `|z| ≥ (1 - r)|z₀|`, so the Riesz integral is
`≤ r|z₀|·N/|z| ≤ rN/(1 - r)`. -/
theorem projection_circle_chain {z z0 : ℂ} {r N : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hN : 0 ≤ N)
    (hz0 : z0 ≠ 0) (hz : ‖z - z0‖ = r * ‖z0‖) :
    (1 - r) * ‖z0‖ ≤ ‖z‖ ∧ r * ‖z0‖ * (N / ‖z‖) ≤ r * N / (1 - r) := by
  have hn0 : 0 < ‖z0‖ := norm_pos_iff.mpr hz0
  have h1 : (1 - r) * ‖z0‖ ≤ ‖z‖ := by
    have h := norm_sub_norm_le z0 z
    rw [norm_sub_rev] at h
    linarith
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) h1
  refine ⟨h1, ?_⟩
  rw [mul_div_assoc', div_le_div_iff₀ hzpos (by linarith)]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ r * N)
  nlinarith

/-! ### Lemma `largeinterv4:cold` -/

/-- **Lemma `largeinterv4:cold`, the chord of `exp`.** For `0 ≤ y ≤ 1`: `e^y - 1 ≤ y(e - 1)`. -/
theorem exp_chord_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Real.exp y - 1 ≤ y * (Real.exp 1 - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (by linarith : 0 ≤ 1 - y) hy0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
  linarith

/-- **Lemma `largeinterv4:cold`, equation `largeinterv4:cold-error`.** If the error obeys the
variation-of-constants bound `≤ (ε/K)(e^{KX} - 1)` with `K > 0`, `0 ≤ KX ≤ 1`, `ε ≥ 0`, then it
is `≤ (e - 1)εX`, with no exponential loss. -/
theorem cold_error_chain {err ε K X : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hX : 0 ≤ X) (hKX : K * X ≤ 1)
    (h : err ≤ ε / K * (Real.exp (K * X) - 1)) : err ≤ (Real.exp 1 - 1) * ε * X := by
  have h1 := exp_chord_bound (by positivity : 0 ≤ K * X) hKX
  have h2 : ε / K * (Real.exp (K * X) - 1) ≤ ε / K * (K * X * (Real.exp 1 - 1)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : ε / K * (K * X * (Real.exp 1 - 1)) = (Real.exp 1 - 1) * ε * X := by
    field_simp
  linarith

/-! ### Theorem `largeinterv4:lower` -/

/-- **Theorem `largeinterv4:lower`.** On `R ≤ P²/a¹²` (`a, P > 0`, `R ≥ 0`):
`κ = √R/P ≤ 1/a⁶`. -/
theorem kappa_lower_bound {R P a : ℝ} (hP : 0 < P) (ha : 0 < a) (hR : R ≤ P ^ 2 / a ^ 12) :
    √R / P ≤ 1 / a ^ 6 := by
  have h1 : √R ≤ P / a ^ 6 := by
    calc √R ≤ √(P ^ 2 / a ^ 12) := Real.sqrt_le_sqrt hR
      _ = P / a ^ 6 := by
          rw [show P ^ 2 / a ^ 12 = (P / a ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [div_le_div_iff₀ hP (by positivity)]
  have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ a ^ 6)
  have e : P / a ^ 6 * a ^ 6 = 1 * P := by field_simp
  linarith

end ThermoBlowup
