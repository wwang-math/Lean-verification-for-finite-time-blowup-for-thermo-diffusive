import ThermoBlowup.CentralCount

/-!
# The central pocket: `pocketv4:kernels`, `pocketv4:outer`, `pocketv4:reduction`, `pocketv4:two`

* Lemma `pocketv4:kernels`: `sobolev_point_from_derivative` (`|u(x)| ≤ √(2C)a^{1/4}` from
  `u(x)² ≤ 2‖u‖‖u'‖`, `‖u‖ = 1`, `‖u'‖ ≤ C√a`), `rank_one_point` (`|φ(x)ψ(y)| ≤ K²√a`),
  `pole_split_bound` (`|P_f/z| + |R_f| ≤ Ca^{1/2}/|z| + Ca^{-1/2}`).
* Lemma `pocketv4:outer`: `re_pos_of_near_one` (`|w - 1| < 1/2 ⟹ Re w > 1/2`), `pocket_root`
  (`1 + c_*(1 + bℰ) = 0 ⟺ z = -(2a/ℰ)(1 + c_*⁻¹)`), `cout_nonzero_of_near`.
* Theorem `pocketv4:reduction`: `quotient_derivative_bound` (`|(N/D)'| ≤ (K/c + K²/c²)a`).
* Theorem `pocketv4:two`: `stable_eigenvalue_negative`, `amp_eigenvalue_scale`,
  `distinct_by_separation`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `pocketv4:kernels` -/

/-- **Lemma `pocketv4:kernels`, point values of the zero eigenvectors.** If `u(x)² ≤ 2‖u‖‖u'‖`,
`‖u‖ = 1` and `‖u'‖ ≤ C√a`, then `|u(x)| ≤ √(2C)·√(√a) = √(2C)a^{1/4}`. -/
theorem sobolev_point_from_derivative {ux nu' C a : ℝ} (hC : 0 ≤ C)
    (h : ux ^ 2 ≤ 2 * 1 * nu') (hd : nu' ≤ C * √a) : |ux| ≤ √(2 * C) * √(√a) := by
  have h1 : ux ^ 2 ≤ 2 * C * √a := by nlinarith
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Lemma `pocketv4:kernels`, the rank-one kernel.** `|φ(x)|, |ψ(y)| ≤ Ka^{1/4}` give
`|φ(x)ψ(y)| ≤ K²√a`. -/
theorem rank_one_point {φx ψy K a : ℝ} (hK : 0 ≤ K) (hφ : |φx| ≤ K * √(√a))
    (hψ : |ψy| ≤ K * √(√a)) : |φx * ψy| ≤ K ^ 2 * √a := by
  rw [abs_mul]
  have h := mul_le_mul hφ hψ (abs_nonneg _) (by positivity)
  have e : K * √(√a) * (K * √(√a)) = K ^ 2 * √a := by
    rw [show K * √(√a) * (K * √(√a)) = K ^ 2 * (√(√a) * √(√a)) by ring,
      Real.mul_self_sqrt (Real.sqrt_nonneg a)]
  linarith

/-- **Lemma `pocketv4:kernels`, equation `pocketv4:globalpoint`.** `Φ_z = P_f/z + R_f(z)` with
`|P_f(x,y)| ≤ C√a` and `|R_f(x,y)| ≤ C/√a` gives `|Φ̂_z(x,y)| ≤ C(a^{-1/2} + a^{1/2}/|z|)`. -/
theorem pole_split_bound {Pf Rf z C a : ℝ} (hz : 0 < |z|) (hP : |Pf| ≤ C * √a)
    (hR : |Rf| ≤ C / √a) : |Pf / z + Rf| ≤ C * (1 / √a + √a / |z|) := by
  calc |Pf / z + Rf| ≤ |Pf / z| + |Rf| := abs_add_le _ _
    _ = |Pf| / |z| + |Rf| := by rw [abs_div]
    _ ≤ C * √a / |z| + C / √a := by gcongr
    _ = C * (1 / √a + √a / |z|) := by ring

/-! ### Lemma `pocketv4:outer` -/

/-- **Lemma `pocketv4:outer`, equation `pocketv4:centralcircle`.** If `|w - 1| < 1/2`, then
`Re w > 1/2`; so the loop `w = c_out(z)bℰ` stays in a half plane and has winding number zero,
whence `wind c_out = -wind(bℰ) = -1`. -/
theorem re_pos_of_near_one {w : ℂ} (h : ‖w - 1‖ < 1 / 2) : 1 / 2 < w.re := by
  have h1 : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
  have h2 : (w - 1).re = w.re - 1 := by simp
  rw [h2] at h1
  have := (abs_le.mp (h1.trans h.le)).1
  have h3 : -(1 / 2) < w.re - 1 := by
    have := neg_abs_le (w.re - 1)
    linarith [abs_lt.mp (lt_of_le_of_lt h1 h)]
  linarith

/-- **Lemma `pocketv4:outer`, the weak root.** With `b = z/(2a)`:
`1 + c_*(1 + bℰ) = 0 ⟺ z = -(2a/ℰ)(1 + c_*⁻¹)`. -/
theorem pocket_root {z a E c : ℂ} (ha : a ≠ 0) (hE : E ≠ 0) (hc : c ≠ 0) :
    1 + c * (1 + z / (2 * a) * E) = 0 ↔ z = -(2 * a / E) * (1 + 1 / c) := by
  have key : -(2 * a / E) * (1 + 1 / c) = -(2 * a) * (1 + c) / (c * E) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [key, eq_div_iff (mul_ne_zero hc hE)]
  constructor
  · intro h
    have h1 := h
    field_simp at h1
    linear_combination h1
  · intro h
    have hz : z = -(2 * a) * (1 + c) / (c * E) := by rw [eq_div_iff (mul_ne_zero hc hE)]; exact h
    rw [hz]
    first | (field_simp; done) | (field_simp; ring)

/-- **Lemma `pocketv4:outer`.** If `|c_out·bℰ - 1| < 1/2`, then `c_out ≠ 0`. -/
theorem cout_nonzero_of_near {c bE : ℂ} (h : ‖c * bE - 1‖ < 1 / 2) : c ≠ 0 := by
  intro h0
  rw [h0, zero_mul, zero_sub, norm_neg, norm_one] at h
  linarith

/-! ### Theorem `pocketv4:reduction` -/

/-- **Theorem `pocketv4:reduction`, replacing `x_c` by `1`.** If `|N'| ≤ Ka²`, `|N| ≤ K`,
`|D| ≥ ca`, `|D'| ≤ Ka²` (`a ≥ 1`, `c > 0`), then `|N'D - ND'|/D² ≤ (K/c + K²/c²)a`. -/
theorem quotient_derivative_bound {N N' D D' K c a : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (hK : 0 ≤ K)
    (hN' : |N'| ≤ K * a ^ 2) (hN : |N| ≤ K) (hD : c * a ≤ |D|) (hD' : |D'| ≤ K * a ^ 2) :
    |N' * D - N * D'| / D ^ 2 ≤ (K / c + K ^ 2 / c ^ 2) * a := by
  have ha0 : 0 < a := by linarith
  have hDpos : 0 < |D| := lt_of_lt_of_le (by positivity) hD
  have hD2 : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
  rw [hD2, div_le_iff₀ (by positivity)]
  have t1 : |N' * D - N * D'| ≤ |N'| * |D| + |N| * |D'| := by
    calc |N' * D - N * D'| ≤ |N' * D| + |N * D'| := abs_sub _ _
      _ = |N'| * |D| + |N| * |D'| := by rw [abs_mul, abs_mul]
  have t2 : |N'| * |D| ≤ K / c * a * |D| ^ 2 := by
    have h1 : |N'| ≤ K / c * a * |D| := by
      calc |N'| ≤ K * a ^ 2 := hN'
        _ = K / c * a * (c * a) := by field_simp
        _ ≤ K / c * a * |D| := mul_le_mul_of_nonneg_left hD (by positivity)
    have := mul_le_mul_of_nonneg_right h1 hDpos.le
    nlinarith
  have t3 : |N| * |D'| ≤ K ^ 2 / c ^ 2 * |D| ^ 2 := by
    have h1 : |N| * |D'| ≤ K * (K * a ^ 2) := mul_le_mul hN hD' (abs_nonneg _) hK
    have h2 : K * (K * a ^ 2) = K ^ 2 / c ^ 2 * (c * a) ^ 2 := by field_simp
    have h3 : (c * a) ^ 2 ≤ |D| ^ 2 := pow_le_pow_left₀ (by positivity) hD 2
    have h4 : K ^ 2 / c ^ 2 * (c * a) ^ 2 ≤ K ^ 2 / c ^ 2 * |D| ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have t4 : K ^ 2 / c ^ 2 * |D| ^ 2 ≤ K ^ 2 / c ^ 2 * a * |D| ^ 2 := by
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ K ^ 2 / c ^ 2 * |D| ^ 2)
    nlinarith
  nlinarith

/-! ### Theorem `pocketv4:two` -/

/-- **Theorem `pocketv4:two`, the sign of `λ_s`.** If `λ_s = -(a⁴/((1 - ν)P))(1 + ε)` with
`|ε| < 1`, `ν < 1`, `a ≠ 0`, `P > 0`, then `λ_s < 0`. -/
theorem stable_eigenvalue_negative {lam a ν P ε : ℝ} (ha : a ≠ 0) (hν : ν < 1) (hP : 0 < P)
    (hε : |ε| < 1) (h : lam = -(a ^ 4 / ((1 - ν) * P)) * (1 + ε)) : lam < 0 := by
  have h1 : 0 < a ^ 4 / ((1 - ν) * P) := by
    have : 0 < 1 - ν := by linarith
    positivity
  have h2 : 0 < 1 + ε := by linarith [neg_abs_le ε]
  rw [h]
  nlinarith

/-- **Theorem `pocketv4:two`, the amplitude scale.** If `ℰ ≥ (2N₀/C)P/a` (`a, C, N₀, P > 0`), then
`2aN₀/ℰ ≤ Ca²/P`. -/
theorem amp_eigenvalue_scale {a N0 E C P : ℝ} (ha : 0 < a) (hN0 : 0 < N0) (hC : 0 < C)
    (hP : 0 < P) (hE : 2 * N0 / C * P / a ≤ E) : 2 * a * N0 / E ≤ C * a ^ 2 / P := by
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  rw [div_le_div_iff₀ hE0 hP]
  have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ C * a ^ 2)
  have e : C * a ^ 2 * (2 * N0 / C * P / a) = 2 * a * N0 * P := by field_simp
  nlinarith

/-- **Theorem `pocketv4:two`, distinctness.** Eigenvalues inside the disjoint regions
`|λ| < ρ` and `|λ'| ≥ ρ` are distinct. -/
theorem distinct_by_separation {l1 l2 ρ : ℝ} (h1 : |l1| < ρ) (h2 : ρ ≤ |l2|) : l1 ≠ l2 := by
  intro h
  rw [h] at h1
  linarith

end ThermoBlowup
