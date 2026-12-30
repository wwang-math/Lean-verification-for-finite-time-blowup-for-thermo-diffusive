import ThermoBlowup.CentralProj

/-!
# The intermediate range and the shrinking inner annulus: `interresv4:theorem`,
`innerfinitev4:theorem`, `innerfinitev4:intermediate`, `innerfinitev4:contours`

* Theorem `interresv4:theorem`: `interres_chain` (column `≤ c₁a^{1/2}R^{-1/4}`, inverse
  `≤ c₂(1 + a²/R)²`, row `≤ c₃R^{-1/2}` give `≤ c₁c₂c₃a^{1/2}(1 + a²/R)²R^{-3/4}`),
  `interres_polynomial` (`(1 + a²/R)² ≤ (1 + a/M)²` for `R ≥ Ma`).
* Theorem `innerfinitev4:theorem`: `kappa_window` (`a⁻⁶ ≤ κ = √|Ω| ≤ √C_*`).
* Corollary `innerfinitev4:intermediate`: `c_infty_pos` (`c_∞ = (ν^{-1/2} - 1)/2 > 0`), with
  `perturbed_inverse_bound`.
* Corollary `innerfinitev4:contours`: `exterior_hs_bound`
  (`C(P/√|z| + P³/|z|^{3/2}) ≤ 1/2` for `|z| ≥ C_extP²`), with `neumann_bound`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Theorem `interresv4:theorem` -/

/-- **Theorem `interresv4:theorem`, equation `interresv4:bound`.** If the localized column is
`≤ c₁a^{1/2}R^{-1/4}`, the Birman–Schwinger inverse `≤ c₂(1 + a²/R)²` and the row `≤ c₃R^{-1/2}`,
their product is `≤ c₁c₂c₃a^{1/2}(1 + a²/R)²R^{-3/4}`. -/
theorem interres_chain {col inv row c1 c2 c3 a R : ℝ} (hR : 0 < R) (hc1 : 0 ≤ c1)
    (hc2 : 0 ≤ c2) (hinv0 : 0 ≤ inv) (hrow0 : 0 ≤ row)
    (hcol : col ≤ c1 * √a * R ^ (-((1 : ℝ) / 4))) (hinv : inv ≤ c2 * (1 + a ^ 2 / R) ^ 2)
    (hrow : row ≤ c3 * R ^ (-((1 : ℝ) / 2))) :
    col * inv * row ≤ c1 * c2 * c3 * √a * (1 + a ^ 2 / R) ^ 2 * R ^ (-((3 : ℝ) / 4)) := by
  have hr1 : 0 ≤ R ^ (-((1 : ℝ) / 4)) := (Real.rpow_pos_of_pos hR _).le
  have h1 : col * inv ≤ c1 * √a * R ^ (-((1 : ℝ) / 4)) * (c2 * (1 + a ^ 2 / R) ^ 2) :=
    mul_le_mul hcol hinv hinv0 (by positivity)
  have h2 : col * inv * row ≤
      c1 * √a * R ^ (-((1 : ℝ) / 4)) * (c2 * (1 + a ^ 2 / R) ^ 2) * (c3 * R ^ (-((1 : ℝ) / 2))) :=
    mul_le_mul h1 hrow hrow0 (by positivity)
  have e : R ^ (-((1 : ℝ) / 4)) * R ^ (-((1 : ℝ) / 2)) = R ^ (-((3 : ℝ) / 4)) := by
    rw [← Real.rpow_add hR]; norm_num
  calc col * inv * row ≤
        c1 * √a * R ^ (-((1 : ℝ) / 4)) * (c2 * (1 + a ^ 2 / R) ^ 2) * (c3 * R ^ (-((1 : ℝ) / 2))) := h2
    _ = c1 * c2 * c3 * √a * (1 + a ^ 2 / R) ^ 2 * (R ^ (-((1 : ℝ) / 4)) * R ^ (-((1 : ℝ) / 2))) := by
        ring
    _ = c1 * c2 * c3 * √a * (1 + a ^ 2 / R) ^ 2 * R ^ (-((3 : ℝ) / 4)) := by rw [e]

/-- **Theorem `interresv4:theorem`, no positive power of `P`.** For `R ≥ Ma` (`M, a > 0`):
`(1 + a²/R)² ≤ (1 + a/M)²`. -/
theorem interres_polynomial {a R M : ℝ} (ha : 0 < a) (hM : 0 < M) (hR : M * a ≤ R) :
    (1 + a ^ 2 / R) ^ 2 ≤ (1 + a / M) ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have h1 : a ^ 2 / R ≤ a / M := by
    rw [div_le_div_iff₀ hR0 hM]
    have := mul_le_mul_of_nonneg_left hR ha.le
    nlinarith
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-! ### Theorem `innerfinitev4:theorem` -/

/-- **Theorem `innerfinitev4:theorem`.** On `a⁻¹² ≤ |Ω| ≤ C_*` (`a > 0`):
`a⁻⁶ ≤ κ = √|Ω| ≤ √C_*`. -/
theorem kappa_window {w a Cs : ℝ} (ha : 0 < a) (h1 : 1 / a ^ 12 ≤ w) (h2 : w ≤ Cs) :
    1 / a ^ 6 ≤ √w ∧ √w ≤ √Cs := by
  refine ⟨?_, Real.sqrt_le_sqrt h2⟩
  calc 1 / a ^ 6 = √(1 / a ^ 12) := by
        rw [show (1 : ℝ) / a ^ 12 = (1 / a ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    _ ≤ √w := Real.sqrt_le_sqrt h1

/-! ### Corollary `innerfinitev4:intermediate` -/

/-- **Corollary `innerfinitev4:intermediate`.** For `0 < ν < 1`: `c_∞ = (ν^{-1/2} - 1)/2 > 0`. -/
theorem c_infty_pos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) : 0 < (1 / √ν - 1) / 2 := by
  have hs : √ν < 1 := by
    calc √ν < √1 := Real.sqrt_lt_sqrt hν0.le hν1
      _ = 1 := Real.sqrt_one
  have hs0 : 0 < √ν := Real.sqrt_pos.mpr hν0
  have : 1 < 1 / √ν := by rw [lt_div_iff₀ hs0]; linarith
  linarith

/-! ### Corollary `innerfinitev4:contours` -/

/-- **Corollary `innerfinitev4:contours`, the exterior bound.** With `s = √|z|/P ≥ 1` and
`s ≥ 4C` (`C ≥ 0`, `P > 0`): `C(P/√|z| + P³/(|z|√|z|)) ≤ 1/2`, so `‖(I - Š_z)⁻¹‖ ≤ 2` by
`neumann_bound`. -/
theorem exterior_hs_bound {C P z : ℝ} (hC : 0 ≤ C) (hP : 0 < P) (hz : 0 < z)
    (hs1 : 1 ≤ √z / P) (hs2 : 4 * C ≤ √z / P) :
    C * (P / √z + P ^ 3 / (z * √z)) ≤ 1 / 2 := by
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  set s := √z / P with hs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hzs : z = (s * P) ^ 2 := by
    rw [hs, div_mul_cancel₀ _ hP.ne', Real.sq_sqrt hz.le]
  have hsq : √z = s * P := by rw [hs, div_mul_cancel₀ _ hP.ne']
  have e1 : P / √z = 1 / s := by rw [hsq]; field_simp
  have e2 : P ^ 3 / (z * √z) = 1 / s ^ 3 := by
    rw [hsq, hzs]
    field_simp
  rw [e1, e2]
  have h3 : 1 / s ^ 3 ≤ 1 / s := by
    apply one_div_le_one_div_of_le hs0
    nlinarith [mul_nonneg (mul_nonneg hs0.le (sub_nonneg.mpr hs1)) (by linarith : (0 : ℝ) ≤ s + 1)]
  have h4 : C * (1 / s + 1 / s ^ 3) ≤ C * (2 / s) := by
    have e : 2 / s = 1 / s + 1 / s := by ring
    apply mul_le_mul_of_nonneg_left _ hC; linarith
  have h5 : C * (2 / s) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hs0 (by norm_num)]
    linarith
  linarith

end ThermoBlowup
