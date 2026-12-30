import ThermoBlowup.ColdDepth

/-!
# The reaction bridge and the prepared raw dilation: `reactbridgev5:near`,
`reactbridgev5:convolution`, `rawprepv5:theorem`

* Theorem `reactbridgev5:near`: `lipschitz_of_deriv_bound`
  (`|w(b₁) - w(b₂)| ≤ M|b₁ - b₂|` from `|∂_bw| ≤ M`), `time_exponential`
  (`E_r/√(E_sE_t) ≤ e^{Mδ}` for `E = e^w`, equation `reactbridgev5:timeexp`), and the
  parameter representation `reaction_ftc` (`MixedReact.lean`).
* Corollary `reactbridgev5:convolution`: `exp_factor_absorb`
  (`e^{NP^{1-p}T}e^{-ηaT} ≤ e^{-(η/2)aT}` once `NP^{1-p} ≤ ηa/2`).
* Theorem `rawprepv5:theorem`: `strip_norm_chain` (`∫_strip m|DU|² ≤ (N/P)(N/P)(NPΔ)²`),
  `strip_natural_chain`, `prepared_norm_assembly`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Theorem `reactbridgev5:near` -/

/-- **Theorem `reactbridgev5:near`, Lipschitz bound in the parameter.** If `|∂_bw| ≤ M`
everywhere, then `|w(b₁) - w(b₂)| ≤ M|b₁ - b₂|`. -/
theorem lipschitz_of_deriv_bound {w w' : ℝ → ℝ} {M b₁ b₂ : ℝ} (hd : ∀ b, HasDerivAt w (w' b) b)
    (hM : ∀ b, |w' b| ≤ M) : |w b₁ - w b₂| ≤ M * |b₁ - b₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w) (f' := w')
    (s := Set.univ) (fun b _ => (hd b).hasDerivWithinAt)
    (fun b _ => by rw [Real.norm_eq_abs]; exact hM b) convex_univ (Set.mem_univ b₂)
    (Set.mem_univ b₁)
  simpa [Real.norm_eq_abs] using h

/-- **Theorem `reactbridgev5:near`, equation `reactbridgev5:timeexp`.** For `E = e^w` with
`|w_r - w_s|, |w_r - w_t| ≤ Mδ`: `E_r/√(E_sE_t) ≤ e^{Mδ}`. -/
theorem time_exponential {wr ws wt M δ : ℝ} (h1 : |wr - ws| ≤ M * δ) (h2 : |wr - wt| ≤ M * δ) :
    Real.exp wr / √(Real.exp ws * Real.exp wt) ≤ Real.exp (M * δ) := by
  have hs : √(Real.exp ws * Real.exp wt) = Real.exp ((ws + wt) / 2) := by
    rw [← Real.exp_add, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
    congr 1; ring
  rw [hs, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have := (abs_le.mp h1).2
  have := (abs_le.mp h2).2
  linarith

/-! ### Corollary `reactbridgev5:convolution` -/

/-- **Corollary `reactbridgev5:convolution`, spending the exponential margin.** If
`NP^{1-p} ≤ ηa/2` and `T ≥ 0`, then `e^{NP^{1-p}T}e^{-ηaT} ≤ e^{-(η/2)aT}`. -/
theorem exp_factor_absorb {N Pp η a T : ℝ} (hT : 0 ≤ T) (h : N * Pp ≤ η * a / 2) :
    Real.exp (N * Pp * T) * Real.exp (-(η * a * T)) ≤ Real.exp (-(η / 2 * a * T)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right h hT
  nlinarith

/-! ### Theorem `rawprepv5:theorem` -/

/-- **Theorem `rawprepv5:theorem`, the strip norm.** On a strip of length `≤ N/P` with
`m ≤ N/P` and `|DU| ≤ NPΔ`, `∫_strip m|DU|² ≤ N⁴Δ²`. -/
theorem strip_norm_chain {len m DU N P Δ : ℝ} (hP : 0 < P) (hN : 0 ≤ N)
    (hlen : len ≤ N / P) (hm0 : 0 ≤ m) (hm : m ≤ N / P) (hDU : |DU| ≤ N * P * Δ) :
    len * (m * DU ^ 2) ≤ N ^ 4 * Δ ^ 2 := by
  have hDU2 : DU ^ 2 ≤ (N * P * Δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDU 2
  have h1 : m * DU ^ 2 ≤ N / P * (N * P * Δ) ^ 2 :=
    mul_le_mul hm hDU2 (sq_nonneg _) (by positivity)
  have h2 : len * (m * DU ^ 2) ≤ N / P * (N / P * (N * P * Δ) ^ 2) :=
    mul_le_mul hlen h1 (mul_nonneg hm0 (sq_nonneg _)) (by positivity)
  calc len * (m * DU ^ 2) ≤ N / P * (N / P * (N * P * Δ) ^ 2) := h2
    _ = N ^ 4 * Δ ^ 2 := by field_simp

/-- **Theorem `rawprepv5:theorem`, the natural fuel integral on the strip.** With length
`≤ N/P`, `m_ν ≤ Nμ/P` (from `m_ν ≤ NP^{-L}`, `μ ≍ P^{-L}`) and `|DU| ≤ NPΔ`:
`∫_strip m_ν|DU| ≤ N³μΔ/P ≤ N³μPΔ`. -/
theorem strip_natural_chain {len mν DU N P Δ μ : ℝ} (hP : 1 ≤ P) (hN : 0 ≤ N) (hμ : 0 ≤ μ)
    (hΔ : 0 ≤ Δ) (hlen : len ≤ N / P) (hm0 : 0 ≤ mν) (hm : mν ≤ N * μ / P)
    (hDU : |DU| ≤ N * P * Δ) : len * (mν * |DU|) ≤ N ^ 3 * μ * P * Δ := by
  have hP0 : 0 < P := by linarith
  have h1 : mν * |DU| ≤ N * μ / P * (N * P * Δ) := mul_le_mul hm hDU (abs_nonneg _) (by positivity)
  have h2 : len * (mν * |DU|) ≤ N / P * (N * μ / P * (N * P * Δ)) :=
    mul_le_mul hlen h1 (mul_nonneg hm0 (abs_nonneg _)) (by positivity)
  have e : N / P * (N * μ / P * (N * P * Δ)) = N ^ 3 * μ * Δ / P := by field_simp
  have h3 : N ^ 3 * μ * Δ / P ≤ N ^ 3 * μ * P * Δ := by
    rw [div_le_iff₀ hP0]
    have h4 : 0 ≤ N ^ 3 * μ * Δ := by positivity
    have hP2 : 1 ≤ P * P := by nlinarith
    have := mul_le_mul_of_nonneg_left hP2 h4
    nlinarith
  linarith

/-- **Theorem `rawprepv5:theorem`, equation `rawprepv5:prepared`.** The prepared norm
`√P‖g‖ + sup_{[0,3]}|g| + P^H sup(1+x)^{-J}|g_u|` of `g = DU^χ/(PΔ)` is `≤ 3N` once
`‖DU^χ‖ ≤ N√PΔ·(1/P)⁻¹/√P…`: with `‖g‖ ≤ N/√P`, `sup|g| ≤ N` and the tail `≤ N`. -/
theorem prepared_norm_assembly {gX gsup gtail N sP : ℝ} (hsP : 0 < sP) (h1 : gX ≤ N / sP)
    (h2 : gsup ≤ N) (h3 : gtail ≤ N) : sP * gX + gsup + gtail ≤ 3 * N := by
  have : sP * gX ≤ N := by
    have := mul_le_mul_of_nonneg_left h1 hsP.le
    rwa [mul_div_cancel₀ _ hsP.ne'] at this
  linarith

end ThermoBlowup
