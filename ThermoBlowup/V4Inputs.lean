import ThermoBlowup.V3Assembly

/-!
# Spectral moment inputs, extended cuts, the scalar fuel pole and the frame multiplier:
`momv4:theorem`, `extcutv4:relative`, `extcutv4:tails`, `fuelv4:theorem`, `framev4:lemma`

* Proposition `momv4:theorem`: `ratio_to_difference` (`|q_β/q₀ - 1| ≤ δ ⟹ |q_β - q₀| ≤ δq₀`),
  `sqrt_tail_sum` (equation `momv4:cold-tail`).
* Lemma `extcutv4:relative`: `sqrt_ratio_bound` (`|√x - 1| ≤ |x - 1|`, equation `extcutv4:sqrt`),
  `log_derivative_difference` (`|q_β' - q'| ≤ (C + 2)δq`), `ideal_first_integral`
  (`ϑ'² - (1 - (1 + ϑ)e^{-ϑ})` is constant along `ϑ'' = (1/2)e^{-ϑ}ϑ`).
* Lemma `extcutv4:tails`: `cold_exponential_tail` (`∫_{-∞}^{-K log P}e^η = P^{-K}`),
  `hot_exponential_tail` (`∫_{K log P}^∞e^{-η/√2} = √2P^{-K/√2}`), with `cold_E_small`.
* Theorem `fuelv4:theorem`: `rank_one_idempotent` (equation `fuelv4:residue`), `no_pole_gap`
  (`λ_n ≤ -2an + μ ⟹ |λ_n| ≥ 2a - μ`), `regular_part_distance` (`|z - λ_n| ≥ a` for
  `|z| ≤ a/2`, `μ ≤ a/2`, equation `fuelv4:natural-resolvent`).
* Lemma `framev4:lemma`: `frame_multiplier_identity`
  (`B_z = νI + ((1 - ν)z - μ)Γ_z + (1 - ν)aΓ_zx∂_x`), `hermite_diag_bound`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Proposition `momv4:theorem` -/

/-- **Proposition `momv4:theorem`, equation `momv4:cold`.** If `q₀ > 0` and `|q/q₀ - 1| ≤ δ`,
then `|q - q₀| ≤ δq₀`. -/
theorem ratio_to_difference {q q0 δ : ℝ} (hq0 : 0 < q0) (h : |q / q0 - 1| ≤ δ) : |q - q0| ≤ δ * q0 := by
  have e : q - q0 = q0 * (q / q0 - 1) := by field_simp
  rw [e, abs_mul, abs_of_pos hq0]
  nlinarith [abs_nonneg (q / q0 - 1)]

/-- **Proposition `momv4:theorem`, equation `momv4:cold-tail`.** If `0 ≤ e^w, Le^wf ≤ T²/4`
(`T ≥ 0`), then `√(e^w) + √(Le^wf) ≤ T`. -/
theorem sqrt_tail_sum {x y T : ℝ} (hT : 0 ≤ T) (hx : x ≤ T ^ 2 / 4) (hy : y ≤ T ^ 2 / 4) :
    √x + √y ≤ T := by
  have h : √(T ^ 2 / 4) = T / 2 := by
    rw [show T ^ 2 / 4 = (T / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h1 : √x ≤ T / 2 := h ▸ Real.sqrt_le_sqrt hx
  have h2 : √y ≤ T / 2 := h ▸ Real.sqrt_le_sqrt hy
  linarith

/-! ### Lemma `extcutv4:relative` -/

/-- **Lemma `extcutv4:relative`, equation `extcutv4:sqrt`.** For `x ≥ 0`: `|√x - 1| ≤ |x - 1|`. -/
theorem sqrt_ratio_bound {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have hs : 0 ≤ √x := Real.sqrt_nonneg x
  have e : x - 1 = (√x - 1) * (√x + 1) := by
    have := Real.sq_sqrt hx
    nlinarith
  rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < √x + 1)]
  have := abs_nonneg (√x - 1)
  nlinarith

/-- **Lemma `extcutv4:relative`, equation `extcutv4:sqrt` for `q'`.** If `q_β' = q_βL_β`,
`q' = qL₀`, `L_β = L₀ + D`, `|q_β - q| ≤ δq`, `q_β ≤ (1 + δ)q`, `|L₀| ≤ C`, `|D| ≤ δ`,
`q ≥ 0`, `0 ≤ δ ≤ 1`, then `|q_β' - q'| ≤ (C + 2)δq`. -/
theorem log_derivative_difference {qb q Lb L0 Dr qb' q' C δ : ℝ} (hq : 0 ≤ q) (hqb0 : 0 ≤ qb)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hqb' : qb' = qb * Lb) (hq' : q' = q * L0) (hL : Lb = L0 + Dr)
    (h1 : |qb - q| ≤ δ * q) (h2 : qb ≤ (1 + δ) * q) (hL0 : |L0| ≤ C) (hD : |Dr| ≤ δ) :
    |qb' - q'| ≤ (C + 2) * δ * q := by
  rw [hqb', hq', hL]
  have e : qb * (L0 + Dr) - q * L0 = (qb - q) * L0 + qb * Dr := by ring
  rw [e]
  have t1 : |(qb - q) * L0| ≤ δ * q * C := by
    rw [abs_mul]; exact mul_le_mul h1 hL0 (abs_nonneg _) (by positivity)
  have t2 : |qb * Dr| ≤ (1 + δ) * q * δ := by
    rw [abs_mul, abs_of_nonneg hqb0]; exact mul_le_mul h2 hD (abs_nonneg _) (by positivity)
  have t3 : (1 + δ) * q * δ ≤ 2 * δ * q := by
    nlinarith [mul_nonneg (mul_nonneg hδ0 hq) (by linarith : (0 : ℝ) ≤ 1 - δ)]
  calc |(qb - q) * L0 + qb * Dr| ≤ |(qb - q) * L0| + |qb * Dr| := abs_add_le _ _
    _ ≤ (C + 2) * δ * q := by nlinarith

/-- **Lemma `extcutv4:relative`, the ideal profile.** Along `ϑ'' = (1/2)e^{-ϑ}ϑ`, the quantity
`ϑ'² - (1 - (1 + ϑ)e^{-ϑ})` has zero derivative; with the decay at `+∞` this gives
`ϑ' = -√(1 - (1 + ϑ)e^{-ϑ})`. -/
theorem ideal_first_integral {th th' : ℝ → ℝ} {η : ℝ} (h1 : ∀ s, HasDerivAt th (th' s) s)
    (h2 : HasDerivAt th' (1 / 2 * Real.exp (-th η) * th η) η) :
    HasDerivAt (fun s => th' s ^ 2 - (1 - (1 + th s) * Real.exp (-th s))) 0 η := by
  have hp : HasDerivAt (fun s => th' s ^ 2) (2 * th' η * (1 / 2 * Real.exp (-th η) * th η)) η := by
    refine (h2.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have he : HasDerivAt (fun s => Real.exp (-th s)) (Real.exp (-th η) * (-th' η)) η := by
    have h := (h1 η).neg.exp
    simpa using h
  have hq : HasDerivAt (fun s => (1 + th s) * Real.exp (-th s))
      (th' η * Real.exp (-th η) + (1 + th η) * (Real.exp (-th η) * (-th' η))) η :=
    ((h1 η).const_add 1).mul he
  refine (hp.sub (hq.const_sub 1)).congr_deriv ?_
  ring

/-! ### Lemma `extcutv4:tails` -/

/-- **Lemma `extcutv4:tails`, equation `extcutv4:explicit-tails`, the cold side.** For `P > 0`:
`∫_{-∞}^{-K log P}e^η dη = P^{-K}`. -/
theorem cold_exponential_tail {K P : ℝ} (hP : 0 < P) :
    ∫ η in Iic (-(K * Real.log P)), Real.exp η = P ^ (-K) := by
  have h := integral_exp_mul_Iic one_pos (-(K * Real.log P))
  simp only [one_mul, div_one] at h
  rw [h, Real.rpow_def_of_pos hP]
  congr 1
  ring

/-- **Lemma `extcutv4:tails`, the hot side.** For `P > 0`:
`∫_{K log P}^∞e^{-η/√2}dη = √2P^{-K/√2}`. -/
theorem hot_exponential_tail {K P : ℝ} (hP : 0 < P) :
    ∫ η in Ioi (K * Real.log P), Real.exp (-(1 / √2) * η) = √2 * P ^ (-(K / √2)) := by
  have hs : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h := integral_exp_mul_Ioi (by
    have : 0 < 1 / √2 := by positivity
    linarith : -(1 / √2) < 0) (K * Real.log P)
  rw [h, Real.rpow_def_of_pos hP]
  have e : -(1 / √2) * (K * Real.log P) = Real.log P * -(K / √2) := by ring
  rw [e]
  field_simp

/-! ### Theorem `fuelv4:theorem` -/

section Residue

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Theorem `fuelv4:theorem`, equation `fuelv4:residue`.** For a linear functional
`φ(g) = ∫gfm_ν` with `φ(f) ≠ 0`, the rank-one map `P_fg = (φ(g)/φ(f))f` is idempotent. -/
theorem rank_one_idempotent (φ : X →ₗ[ℝ] ℝ) {f : X} (hf : φ f ≠ 0) (g : X) :
    (φ ((φ g / φ f) • f) / φ f) • f = (φ g / φ f) • f := by
  rw [map_smul, smul_eq_mul]
  congr 1
  field_simp

end Residue

/-- **Theorem `fuelv4:theorem`, the gap.** If `λ_n ≤ -2an + μ` with `n ≥ 1`, `a ≥ 0`, then
`|λ_n| ≥ 2a - μ`: there is no pole other than zero in `|z| < 2a - μ`. -/
theorem no_pole_gap {lam a μ n : ℝ} (ha : 0 ≤ a) (hn : 1 ≤ n) (h : lam ≤ -(2 * a * n) + μ) :
    2 * a - μ ≤ |lam| := by
  have h1 : 2 * a ≤ 2 * a * n := le_mul_of_one_le_right (by linarith) hn
  have := neg_abs_le lam
  linarith

/-- **Theorem `fuelv4:theorem`, equation `fuelv4:natural-resolvent`.** If `λ ≤ -2a + μ`,
`|z| ≤ a/2` and `μ ≤ a/2`, then `|z - λ| ≥ a`; so the regular part has norm `≤ a⁻¹`. -/
theorem regular_part_distance {z : ℂ} {lam a μ : ℝ} (hlam : lam ≤ -(2 * a) + μ)
    (hz : ‖z‖ ≤ a / 2) (hμ : μ ≤ a / 2) : a ≤ ‖z - lam‖ := by
  have h1 : |(z - lam).re| ≤ ‖z - lam‖ := Complex.abs_re_le_norm _
  have h2 : (z - (lam : ℂ)).re = z.re - lam := by simp
  rw [h2] at h1
  have h3 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm _
  have h4 := neg_abs_le z.re
  have h5 := le_abs_self (z.re - lam)
  linarith

/-! ### Lemma `framev4:lemma` -/

/-- **Lemma `framev4:lemma`, the frame multiplier.** If `𝒜_ν = ν𝒜₁ - (1 - ν)a·x∂_x` and
`Γ_z(z - 𝒜₁) = I`, then
`B_z = Γ_z(z - 𝒜_ν - μ) = νI + ((1 - ν)z - μ)Γ_z + (1 - ν)aΓ_zx∂_x`. -/
theorem frame_multiplier_identity {A : Type*} [Ring A] [Algebra ℂ A] {A1 Aν D Γ : A}
    {ν z μ a : ℂ} (hA : Aν = ν • A1 - ((1 - ν) * a) • D) (hΓ : Γ * (z • 1 - A1) = 1) :
    Γ * (z • 1 - Aν - μ • 1) = ν • 1 + ((1 - ν) * z - μ) • Γ + ((1 - ν) * a) • (Γ * D) := by
  have h1 : Γ * A1 = z • Γ - 1 := by
    rw [eq_sub_iff_add_eq, ← hΓ, mul_sub, mul_smul_comm, mul_one]
    abel
  rw [hA, mul_sub, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    mul_one, h1]
  module

/-- **Lemma `framev4:lemma`, the Hermite coefficients.** If `|ζ + 2n| ≥ c(|ζ| + 2n)` (`c > 0`),
then the diagonal coefficient `2n/|ζ + 2n|` is at most `1/c`. -/
theorem hermite_diag_bound {w : ℂ} {c s n : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hw : c * (s + 2 * n) ≤ ‖w‖) : 2 * n ≤ ‖w‖ / c := by
  rw [le_div_iff₀ hc]
  nlinarith

end ThermoBlowup
