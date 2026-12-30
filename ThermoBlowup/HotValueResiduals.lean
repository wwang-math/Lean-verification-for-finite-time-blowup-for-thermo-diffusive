/-
Copyright (c) 2026. All rights reserved.

# The lower barrier and the boundary data of the hot value comparison (`hottempv5:theorem`)

With `θ = (b_h/x)^{1/2}`, `ψ = θ⁻¹ = (x/b_h)^{1/2}`, `V₋ = -C₋δψ` and
`𝓛 = ∂_s - ∂_x² + a_effx∂_x - ε`:

* the derivatives `θ_s = θ(b_h)_s/(2b_h)`, `θ_x = -θ/(2x)`, `θ_xx = (3/4)θ/x²` and
  `ψ_s = -ψ(b_h)_s/(2b_h)`, `ψ_x = ψ/(2x)`, `ψ_xx = -ψ/(4x²)` (`theta_derivs`, `psi_derivs`);
* the exact residual `(hottempv5:minusres)`
  `𝓛V₋ = -C₋δψ{½(a_eff - (b_h)_s/b_h) + 1/(4x²) + δ_s/δ - ε}` (`minus_residual`,
  `minus_residual_fun`) and `𝓛V₋ ≤ -(1/3)C₋aδψ` (`minus_residual_upper`);
* the inner boundary data `V₋(b_h) = -C₋δ ≤ v ≤ δ = V₊(b_h)` from `|v(s, b_h)| ≤ N_bdΔ`,
  `δ = MΔ`, `M ≥ N_bd`, `C₋ ≥ 1` (`hot_inner_boundary`);
* the automatic outer lower inequality: physical positivity gives `v ≥ -ρB - y_h`, and
  `δ(4Ξ/b_h)^{1/2} ≥ e^{B/4 - K} ≥ C_ρB` for large `B` (`hot_outer_lower`).
-/
import ThermoBlowup.HotFlat
import ThermoBlowup.HotInitial

open Real Set Filter Topology

namespace ThermoBlowup

/-- `y ↦ (c/y)^{1/2}` has derivative `-(c/y)^{1/2}/(2y)` at `y > 0`. -/
lemma hasDerivAt_sqrt_div_left {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun y => (c / y) ^ (1 / 2 : ℝ)) (-((c / y) ^ (1 / 2 : ℝ) / (2 * y))) y := by
  have h1 : HasDerivAt (fun y => c / y) (-(c / y ^ 2)) y := by
    have := (hasDerivAt_inv hy.ne').const_mul c
    convert this using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp
  have hcy : 0 < c / y := div_pos hc hy
  have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hcy.ne')
  convert h2 using 1
  rw [Real.rpow_sub_one hcy.ne']
  field_simp

/-- `y ↦ (y/c)^{1/2}` has derivative `(y/c)^{1/2}/(2y)` at `y > 0`. -/
lemma hasDerivAt_sqrt_div_right {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun y => (y / c) ^ (1 / 2 : ℝ)) ((y / c) ^ (1 / 2 : ℝ) / (2 * y)) y := by
  have h1 : HasDerivAt (fun y => y / c) (1 / c) y := (hasDerivAt_id' y).div_const c
  have hyc : 0 < y / c := div_pos hy hc
  have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hyc.ne')
  convert h2 using 1
  rw [Real.rpow_sub_one hyc.ne']
  field_simp

/-- **The derivatives of `θ = (b_h/x)^{1/2}`.** -/
theorem theta_derivs {bh : ℝ → ℝ} {s x bhs : ℝ} (hb : 0 < bh s) (hx : 0 < x)
    (hbh : HasDerivAt bh bhs s) :
    HasDerivAt (fun σ => (bh σ / x) ^ (1 / 2 : ℝ)) ((bh s / x) ^ (1 / 2 : ℝ) * bhs / (2 * bh s)) s ∧
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => (bh s / y) ^ (1 / 2 : ℝ))
      (-((bh s / y) ^ (1 / 2 : ℝ) / (2 * y))) y) ∧
    HasDerivAt (fun y => -((bh s / y) ^ (1 / 2 : ℝ) / (2 * y)))
      (3 / 4 * (bh s / x) ^ (1 / 2 : ℝ) / x ^ 2) x := by
  refine ⟨?_, ?_, ?_⟩
  · have hbx : 0 < bh s / x := div_pos hb hx
    have h2 := (hbh.div_const x).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hbx.ne')
    convert h2 using 1
    rw [Real.rpow_sub_one hbx.ne']
    field_simp
  · filter_upwards [lt_mem_nhds hx] with y hy
    exact hasDerivAt_sqrt_div_left hb hy
  · have h1 := hasDerivAt_sqrt_div_left hb hx
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have h3 := (h1.div h2 (by positivity)).neg
    convert h3 using 1
    field_simp
    ring

/-- **The derivatives of `ψ = (x/b_h)^{1/2}`.** -/
theorem psi_derivs {bh : ℝ → ℝ} {s x bhs : ℝ} (hb : 0 < bh s) (hx : 0 < x)
    (hbh : HasDerivAt bh bhs s) :
    HasDerivAt (fun σ => (x / bh σ) ^ (1 / 2 : ℝ))
      (-((x / bh s) ^ (1 / 2 : ℝ) * bhs / (2 * bh s))) s ∧
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => (y / bh s) ^ (1 / 2 : ℝ))
      ((y / bh s) ^ (1 / 2 : ℝ) / (2 * y)) y) ∧
    HasDerivAt (fun y => (y / bh s) ^ (1 / 2 : ℝ) / (2 * y))
      (-((x / bh s) ^ (1 / 2 : ℝ) / (4 * x ^ 2))) x := by
  refine ⟨?_, ?_, ?_⟩
  · have hxb : 0 < x / bh s := div_pos hx hb
    have h1 : HasDerivAt (fun σ => x / bh σ) (-(x * bhs) / bh s ^ 2) s := by
      have := (hasDerivAt_const s x).div hbh hb.ne'
      convert this using 1; ring
    have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hxb.ne')
    convert h2 using 1
    rw [Real.rpow_sub_one hxb.ne']
    field_simp
  · filter_upwards [lt_mem_nhds hx] with y hy
    exact hasDerivAt_sqrt_div_right hb hy
  · have h1 := hasDerivAt_sqrt_div_right hb hx
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have h3 := h1.div h2 (by positivity)
    convert h3 using 1
    field_simp
    ring

/-- **Equation `hottempv5:minusres`** (algebraic form). With `∂_sV₋ = -C₋(δ_sψ + δψ_s)`,
`∂_xV₋ = -C₋δψ_x`, `∂_x²V₋ = -C₋δψ_xx`. -/
theorem minus_residual {δ δs ψ ψs ψx ψxx bh bhs x aeff ε Cm : ℝ} (hx : x ≠ 0) (hbh : bh ≠ 0)
    (hδ : δ ≠ 0) (hψs : ψs = -(ψ * bhs / (2 * bh))) (hψx : ψx = ψ / (2 * x))
    (hψxx : ψxx = -(ψ / (4 * x ^ 2))) :
    -(Cm * (δs * ψ + δ * ψs)) - -(Cm * δ * ψxx) + aeff * x * -(Cm * δ * ψx) -
        ε * -(Cm * δ * ψ) =
      -(Cm * δ * ψ * (1 / 2 * (aeff - bhs / bh) + 1 / (4 * x ^ 2) + δs / δ - ε)) := by
  rw [hψs, hψx, hψxx]
  field_simp
  ring

/-- **Equation `hottempv5:minusres`** for the actual function `V₋(σ, y) = -C₋δ(σ)(y/b_h(σ))^{1/2}`:
its time derivative, first and second spatial derivatives at `(s, x)`, and the residual. -/
theorem minus_residual_fun {δ bh : ℝ → ℝ} {s x δs bhs aeff ε Cm : ℝ} (hb : 0 < bh s)
    (hx : 0 < x) (hδ0 : δ s ≠ 0) (hδ : HasDerivAt δ δs s) (hbh : HasDerivAt bh bhs s) :
    HasDerivAt (fun σ => -(Cm * δ σ * (x / bh σ) ^ (1 / 2 : ℝ)))
      (-(Cm * (δs * (x / bh s) ^ (1 / 2 : ℝ) +
        δ s * -((x / bh s) ^ (1 / 2 : ℝ) * bhs / (2 * bh s))))) s ∧
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => -(Cm * δ s * (y / bh s) ^ (1 / 2 : ℝ)))
      (-(Cm * δ s * ((y / bh s) ^ (1 / 2 : ℝ) / (2 * y)))) y) ∧
    HasDerivAt (fun y => -(Cm * δ s * ((y / bh s) ^ (1 / 2 : ℝ) / (2 * y))))
      (-(Cm * δ s * -((x / bh s) ^ (1 / 2 : ℝ) / (4 * x ^ 2)))) x ∧
    (-(Cm * (δs * (x / bh s) ^ (1 / 2 : ℝ) + δ s * -((x / bh s) ^ (1 / 2 : ℝ) * bhs / (2 * bh s)))))
      - -(Cm * δ s * -((x / bh s) ^ (1 / 2 : ℝ) / (4 * x ^ 2)))
      + aeff * x * -(Cm * δ s * ((x / bh s) ^ (1 / 2 : ℝ) / (2 * x)))
      - ε * -(Cm * δ s * (x / bh s) ^ (1 / 2 : ℝ)) =
      -(Cm * δ s * (x / bh s) ^ (1 / 2 : ℝ) *
        (1 / 2 * (aeff - bhs / bh s) + 1 / (4 * x ^ 2) + δs / δ s - ε)) := by
  obtain ⟨h1, h2, h3⟩ := psi_derivs (x := x) hb hx hbh
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ((hδ.const_mul Cm).mul h1).neg
    convert this using 1
    ring
  · filter_upwards [h2] with y hy
    exact (hy.const_mul (Cm * δ s)).neg
  · exact (h3.const_mul (Cm * δ s)).neg
  · exact minus_residual hx.ne' hb.ne' hδ0 rfl rfl rfl

/-- **The lower barrier is a subsolution**: if `½(a_eff - (b_h)_s/b_h) + δ_s/δ - ε ≥ a/3`, then
`𝓛V₋ ≤ -(1/3)C₋aδψ`. -/
theorem minus_residual_upper {δ ψ Cm a aeffb x δs ε : ℝ} (hδ : 0 ≤ δ) (hψ : 0 ≤ ψ)
    (hCm : 0 ≤ Cm) (hbrace : a / 3 ≤ 1 / 2 * aeffb + δs / δ - ε) :
    -(Cm * δ * ψ * (1 / 2 * aeffb + 1 / (4 * x ^ 2) + δs / δ - ε)) ≤
      -(1 / 3 * Cm * a * δ * ψ) := by
  have h0 : 0 ≤ Cm * δ * ψ := by positivity
  have hx2 : 0 ≤ 1 / (4 * x ^ 2) := by positivity
  have h1 : a / 3 ≤ 1 / 2 * aeffb + 1 / (4 * x ^ 2) + δs / δ - ε := by linarith
  have := mul_le_mul_of_nonneg_left h1 h0
  nlinarith

/-- **The inner boundary data of `hottempv5:theorem`**: at `x = b_h` (`θ = ψ = 1`), if
`|v| ≤ N_bdΔ`, `δ = MΔ` with `M ≥ N_bd`, `Δ ≥ 0` and `C₋ ≥ 1`, then
`V₋ = -C₋δ ≤ v ≤ δ = V₊`. -/
theorem hot_inner_boundary {v δ Nbd Δ M Cm : ℝ} (hv : |v| ≤ Nbd * Δ) (hM : Nbd ≤ M)
    (hΔ : 0 ≤ Δ) (hδ : δ = M * Δ) (hCm : 1 ≤ Cm) :
    -(Cm * δ * (1 : ℝ)) ≤ v ∧ v ≤ δ * (2 - (1 : ℝ)) := by
  have h1 : Nbd * Δ ≤ M * Δ := mul_le_mul_of_nonneg_right hM hΔ
  have h2 : |v| ≤ δ := by rw [hδ]; linarith
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg v) h2
  have h3 : δ ≤ Cm * δ := by nlinarith
  constructor
  · have := neg_abs_le v
    nlinarith
  · have := le_abs_self v
    nlinarith

/-- **The automatic outer lower inequality.** Physical positivity `T = Θ + (y_h + v)/q ≥ 0` with
`qΘ = ρB` gives `v ≥ -ρB - y_h`; if `y_h ≤ K₁`, and `δ(4Ξ/b_h)^{1/2} ≥ e^{B/4 - K}` with
`B ≥ 32(ρB + K₁)e^K/B`-type largeness `B² ≥ 32e^K(ρB + K₁)`, then
`V₋ = -C₋δ(4Ξ/b_h)^{1/2} ≤ v` for `C₋ ≥ 1`. -/
theorem hot_outer_lower {v yh Θ q ρ B K K₁ Cm Y : ℝ} (hq : 0 < q) (hT : 0 ≤ Θ + (yh + v) / q)
    (hqΘ : q * Θ = ρ * B) (hyh : yh ≤ K₁) (hCm : 1 ≤ Cm) (hY : Real.exp (B / 4 - K) ≤ Y)
    (hB : 0 ≤ B) (hlarge : 32 * Real.exp K * (ρ * B + K₁) ≤ B ^ 2) :
    -(Cm * Y) ≤ v := by
  have hv : -(ρ * B) - yh ≤ v := by
    have h1 : 0 ≤ q * (Θ + (yh + v) / q) := mul_nonneg hq.le hT
    have h2 : q * (Θ + (yh + v) / q) = ρ * B + yh + v := by
      field_simp; linarith
    linarith
  have hexp : B ^ 2 / 32 ≤ Real.exp (B / 4) := by
    have := Real.pow_div_factorial_le_exp (x := B / 4) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith
  have hsplit : Real.exp (B / 4 - K) = Real.exp (B / 4) / Real.exp K := by
    rw [Real.exp_sub]
  have hK : 0 < Real.exp K := Real.exp_pos K
  have hY' : ρ * B + K₁ ≤ Y := by
    have h1 : ρ * B + K₁ ≤ B ^ 2 / 32 / Real.exp K := by
      rw [le_div_iff₀ hK]
      nlinarith
    have h2 : B ^ 2 / 32 / Real.exp K ≤ Real.exp (B / 4) / Real.exp K :=
      div_le_div_of_nonneg_right hexp hK.le
    rw [← hsplit] at h2
    linarith
  have hY0 : 0 ≤ Y := le_trans (Real.exp_pos _).le hY
  have : Y ≤ Cm * Y := by nlinarith
  linarith

end ThermoBlowup
