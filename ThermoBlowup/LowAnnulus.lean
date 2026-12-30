import ThermoBlowup.TransOut
import Mathlib.Analysis.ODE.Gronwall

/-!
# The low annulus: `lowv4:kernels`, `lowv4:outer`, `lowv4:theorem`, `lowv4:coupled-spectrum`

* Lemma `lowv4:kernels`: `second_resolvent` (`R_z = R_τ - R_τ(z - τ)R_z`, the kernel form of
  the resolvent identity), `annulus_point_chain` (`(D + B)a(Ca^{-3/4})² = C²(D + B)a^{-1/2}`),
  `annulus_form_chain` (`Q_d[u] ≤ Ca⁻¹‖h‖²`).
* Lemma `lowv4:outer`: `cout_leading` (equation `lowv4:cexp`: `a²N/D = m + O(1/a)` from
  `N = m/a + O(a⁻²)`, `D = a + O(1)`).
* Theorem `lowv4:theorem`: `variation_of_constants_bound` (Gronwall, for
  `sup|H_E - H_ν| ≤ e^{C_Ba}sup E`), `frame_quadratic_roots` (`(1 - b)(1 - 2b) = 0 ⟺ b ∈ {1, 1/2}`),
  `frame_roots_simple`.
* Corollary `lowv4:coupled-spectrum`: `coupled_reconstruction` (the exact reconstruction of
  `(u, v)` from `h = (I - S_z)⁻¹√r(Γ_zg_v + LΓ_zEΦ_zg_u)`), `coupled_eigenvector_nonzero`.
-/

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### Lemma `lowv4:kernels` -/

/-- **Lemma `lowv4:kernels`, the resolvent identity.** In any ring: if `R_τ(τ - 𝓛) = 1` and
`(z - 𝓛)R_z = 1`, then `R_z = R_τ - R_τ((z - 𝓛) - (τ - 𝓛))R_z`, i.e.
`R_z = R_τ + (τ - z)R_τR_z`. -/
theorem second_resolvent {A : Type*} [Ring A] {Rτ Rz tL zL : A} (hl : Rτ * tL = 1)
    (hr : zL * Rz = 1) : Rz = Rτ - Rτ * (zL - tL) * Rz := by
  have h1 : Rτ * zL * Rz = Rτ := by rw [mul_assoc, hr, mul_one]
  have h2 : Rτ * tL * Rz = Rz := by rw [hl, one_mul]
  rw [mul_sub, sub_mul, h1, h2]
  abel

/-- **Lemma `lowv4:kernels`, the second term.** `|τ - z| ≤ (D + B)a` and rows `≤ Ca^{-3/4}` give
`(D + B)a(Ca^{-3/4})² = C²(D + B)a^{-1/2}`. -/
theorem annulus_point_chain {a D B C : ℝ} (ha : 0 < a) :
    (D + B) * a * (C * a ^ (-((3 : ℝ) / 4))) ^ 2 = C ^ 2 * (D + B) * a ^ (-((1 : ℝ) / 2)) := by
  rw [mul_pow, rpow_three_quarters_sq ha]
  have h : a * a ^ (-((3 : ℝ) / 2)) = a ^ (-((1 : ℝ) / 2)) := by
    rw [show (-((1 : ℝ) / 2)) = 1 + (-((3 : ℝ) / 2)) by norm_num, Real.rpow_add ha, Real.rpow_one]
  rw [← h]
  ring

/-- **Lemma `lowv4:kernels`, the form estimate.** From `Q ≤ ‖h‖‖u‖ + (a/2 + μ - Re z)‖u‖²`,
`‖u‖ ≤ (C/a)‖h‖`, `|Re z| ≤ Ba`, `0 ≤ μ ≤ 1`, `a ≥ 1`: `Q ≤ (C + C²(3/2 + B))‖h‖²/a`. -/
theorem annulus_form_chain {Q h u a μ re B C : ℝ} (ha : 1 ≤ a) (hh : 0 ≤ h) (hu0 : 0 ≤ u)
    (hB : 0 ≤ B) (hμ : μ ≤ 1) (hre : |re| ≤ B * a)
    (hQ : Q ≤ h * u + (a / 2 + μ - re) * u ^ 2) (hu : u ≤ C / a * h) :
    Q ≤ (C + C ^ 2 * (3 / 2 + B)) * h ^ 2 / a := by
  have ha0 : 0 < a := by linarith
  have hcoef : a / 2 + μ - re ≤ a * (3 / 2 + B) := by
    have := neg_abs_le re
    nlinarith
  have hu2 : u ^ 2 ≤ (C / a * h) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have t1 : h * u ≤ C * h ^ 2 / a := by
    have := mul_le_mul_of_nonneg_left hu hh
    have e : h * (C / a * h) = C * h ^ 2 / a := by field_simp
    linarith
  have t2 : (a / 2 + μ - re) * u ^ 2 ≤ C ^ 2 * (3 / 2 + B) * h ^ 2 / a := by
    have s1 : (a / 2 + μ - re) * u ^ 2 ≤ a * (3 / 2 + B) * u ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
    have s2 : a * (3 / 2 + B) * u ^ 2 ≤ a * (3 / 2 + B) * (C / a * h) ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have e : a * (3 / 2 + B) * (C / a * h) ^ 2 = C ^ 2 * (3 / 2 + B) * h ^ 2 / a := by
      field_simp
    linarith
  have e : (C + C ^ 2 * (3 / 2 + B)) * h ^ 2 / a = C * h ^ 2 / a + C ^ 2 * (3 / 2 + B) * h ^ 2 / a := by
    ring
  linarith

/-! ### Lemma `lowv4:outer` -/

/-- **Lemma `lowv4:outer`, equation `lowv4:cexp`.** If `‖N - m/a‖ ≤ C₁/a²`, `‖D - a‖ ≤ C₂` and
`C₂ ≤ a/2` (`a > 0`), then `‖a²N/D - m‖ ≤ 2(C₁ + ‖m‖C₂)/a`; with `m = 2(1 - ν)(1 - b)(1 - 2b)`
this is `a²c_out(2ab) = 2(1 - ν)(1 - b)(1 - 2b) + O(a⁻¹)`. -/
theorem cout_leading {N D m : ℂ} {a C1 C2 : ℝ} (ha : 0 < a) (hN : ‖N - m / a‖ ≤ C1 / a ^ 2)
    (hD : ‖D - a‖ ≤ C2) (hC2 : C2 ≤ a / 2) :
    ‖(a : ℂ) ^ 2 * N / D - m‖ ≤ 2 * (C1 + ‖m‖ * C2) / a := by
  have hDn : a / 2 ≤ ‖D‖ := by
    have h := norm_sub_norm_le (a : ℂ) D
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_sub_rev] at h
    linarith
  have hDpos : 0 < ‖D‖ := by linarith
  have hD0 : D ≠ 0 := norm_pos_iff.mp hDpos
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : (a : ℂ) ^ 2 * N / D - m = ((a : ℂ) ^ 2 * (N - m / a) - m * (D - a)) / D := by
    field_simp
    ring
  rw [e, norm_div]
  have h1 : ‖(a : ℂ) ^ 2 * (N - m / a) - m * (D - a)‖ ≤ C1 + ‖m‖ * C2 := by
    calc ‖(a : ℂ) ^ 2 * (N - m / a) - m * (D - a)‖ ≤
          ‖(a : ℂ) ^ 2 * (N - m / a)‖ + ‖m * (D - a)‖ := norm_sub_le _ _
      _ = a ^ 2 * ‖N - m / a‖ + ‖m‖ * ‖D - a‖ := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      _ ≤ a ^ 2 * (C1 / a ^ 2) + ‖m‖ * C2 := by gcongr
      _ = C1 + ‖m‖ * C2 := by field_simp
  have hC : 0 ≤ C1 + ‖m‖ * C2 := le_trans (norm_nonneg _) h1
  rw [div_le_div_iff₀ hDpos ha]
  have s1 := mul_le_mul_of_nonneg_right h1 ha.le
  have s2 := mul_le_mul_of_nonneg_left (by linarith : a ≤ 2 * ‖D‖) hC
  nlinarith

/-! ### Theorem `lowv4:theorem` -/

/-- **Theorem `lowv4:theorem`, variation of constants.** If `f(0) = 0` and
`‖f'‖ ≤ K‖f‖ + ε` on `[0, X)` (`K > 0`), then `‖f(x)‖ ≤ (ε/K)(e^{Kx} - 1)` on `[0, X]`; for
`f = (H_E - H_ν, H_E' - H_ν')` with `ε = C sup E` this is `sup|H_E - H_ν| ≤ e^{C_Ba}sup E`. -/
theorem variation_of_constants_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {K ε X : ℝ} (hK : 0 < K) (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hb : ∀ x ∈ Ico 0 X, ‖f' x‖ ≤ K * ‖f x‖ + ε) :
    ∀ x ∈ Icc 0 X, ‖f x‖ ≤ ε / K * (Real.exp (K * x) - 1) := by
  intro x hx
  have hc : ContinuousOn f (Icc 0 X) := fun y _ => (hd y).continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := ε) hc
    (fun y _ => (hd y).hasDerivWithinAt) (by rw [h0, norm_zero]) hb x hx
  rw [gronwallBound_of_K_ne_0 hK.ne', sub_zero] at h
  simpa using h

/-- **Theorem `lowv4:theorem`, the two frame roots.** `(1 - b)(1 - 2b) = 0 ⟺ b = 1 ∨ b = 1/2`,
i.e. `z = 2ab ∈ {2a, a}`. -/
theorem frame_quadratic_roots (b : ℂ) : (1 - b) * (1 - 2 * b) = 0 ↔ b = 1 ∨ b = 1 / 2 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left; linear_combination -h1
    · right; linear_combination -h2 / 2
  · rintro (rfl | rfl) <;> ring

/-- **Theorem `lowv4:theorem`, simplicity.** `∂_b[(1 - b)(1 - 2b)] = 4b - 3`, equal to `1` at
`b = 1` and `-1` at `b = 1/2`. -/
theorem frame_roots_simple (b : ℂ) :
    HasDerivAt (fun b : ℂ => (1 - b) * (1 - 2 * b)) (4 * b - 3) b ∧
      (4 * (1 : ℂ) - 3 ≠ 0) ∧ (4 * (1 / 2 : ℂ) - 3 ≠ 0) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h := ((hasDerivAt_id b).const_sub 1).mul (((hasDerivAt_id b).const_mul 2).const_sub 1)
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-! ### Corollary `lowv4:coupled-spectrum` -/

section Coupled

variable {𝕜 M : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- **Corollary `lowv4:coupled-spectrum`, the exact reconstruction.** Let `√r√r = L·Ef`
(`Lν = 1`), `K = Γ(I - EΦ)`, `S = √rK√r`. If `(I - S)h = √r(Γg_v + LΓEΦg_u)`,
`u = Φg_u - νΦ√rh` and `v = Γg_v + LΓEΦg_u + K√rh`, then `h = √rv`,
`u = Φ(g_u - Efv)` (the fuel equation) and `v = Γ(g_v + LEu + LEfv)` (the thermal equation). -/
theorem coupled_reconstruction (Φ Γ E F sr : M →ₗ[𝕜] M) {L ν : 𝕜} (hLν : L * ν = 1)
    (hsr : ∀ x, sr (sr x) = L • E (F x)) {gu gv h u v : M}
    (hh : h - sr (Γ (sr h - E (Φ (sr h)))) = sr (Γ gv + L • Γ (E (Φ gu))))
    (hu : u = Φ gu - ν • Φ (sr h))
    (hv : v = Γ gv + L • Γ (E (Φ gu)) + Γ (sr h - E (Φ (sr h)))) :
    h = sr v ∧ u = Φ (gu - E (F v)) ∧ v = Γ (gv + L • E u + L • E (F v)) := by
  have hh' := eq_add_of_sub_eq hh
  have h1 : sr v = h := by rw [hv, map_add]; exact hh'.symm
  refine ⟨h1.symm, ?_, ?_⟩
  · rw [hu, map_sub, ← h1, hsr, map_smul, smul_smul, mul_comm ν L, hLν, one_smul]
  · have e1 : L • E (F v) = sr h := by rw [← hsr, h1]
    rw [e1, hu]
    conv_lhs => rw [hv]
    simp only [map_add, map_sub, map_smul, smul_sub, smul_smul, hLν, one_smul]
    abel

/-- **Corollary `lowv4:coupled-spectrum`, the converse.** A nonzero `h` with `h = √rv` gives a
nonzero `v`. -/
theorem coupled_eigenvector_nonzero (sr : M →ₗ[𝕜] M) {h v : M} (hv : h = sr v) (hne : h ≠ 0) :
    v ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hv
  exact hne hv

end Coupled

end ThermoBlowup
