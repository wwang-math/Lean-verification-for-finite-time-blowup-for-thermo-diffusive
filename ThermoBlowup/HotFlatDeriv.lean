/-
Copyright (c) 2026. All rights reserved.

# The derivatives of the flattened exterior barrier (`hotflatv5:theorem`)

For the barrier `T̄(τ(s), X) = Θ + (y_h(s, z) + V(s, z))/q`, `z = ℓ(X)/λ`,
`V = δ(2 - (b_h/z)^k)`, `y_h = w₀ - 𝒲 - 2h`:

* the exact time derivative `(hotflatv5:timederivative)`:
  `q∂_sT̄ = Err + δ_s(2 - θ) + kδθ(a_eff - (b_h)_s/b_h) - ε(y_h + V)` with
  `Err = eẇ₀ + a_eff(zw₀' + 2)`, `θ = (b_h/z)^k`, from `z_s = a_effz`, `qΘ_s = B_s` and the chart
  rate `-2a_eff = 𝒲_s - B_s + 2h_s` (`hotflat_time_derivative`);
* the exact curvature `∂_X²T̄ = q⁻¹[(w₀'' + V_zz)(ℓ'/λ)² + (w₀' + V_z)ℓ''/λ]`, a second-order chain
  rule (`second_chain_rule`);
* the positivity of the time derivative from the `o(a)` reference bounds and `B_s = pBε`
  (`hotflat_time_lower`), and the strict supersolution inequality `(hotflatv5:super)` from
  `T̄ ≤ σΘ`, `λ² = e^{𝒲_h - B}` and the two vanishing ratios (`hotflat_supersolution`).
-/
import ThermoBlowup.ColdRaw

open Real Set Filter Topology

namespace ThermoBlowup

/-- **Equation `hotflatv5:timederivative`.** -/
theorem hotflat_time_derivative {Θ q W h B lam δ bh : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ}
    {s ℓX ε aeff Θs Ws hs Bs δs bhs e w0dot w0x k : ℝ}
    (hlam0 : 0 < lam s) (hℓ : 0 < ℓX) (hq0 : q s ≠ 0) (hbh0 : 0 < bh s)
    (hlam : HasDerivAt lam (-(aeff * lam s)) s) (hq : HasDerivAt q (ε * q s) s)
    (hΘ : HasDerivAt Θ Θs s) (hqΘ : q s * Θs = Bs)
    (hW : HasDerivAt W Ws s) (hh : HasDerivAt h hs s) (hB : HasDerivAt B Bs s)
    (hchart : ∀ᶠ σ in 𝓝 s, lam σ ^ 2 = Real.exp (W σ - B σ + 2 * h σ))
    (hδ : HasDerivAt δ δs s) (hbh : HasDerivAt bh bhs s)
    (hw0 : HasFDerivAt (fun p : ℝ × ℝ => w₀ p.1 p.2)
      ((e * w0dot) • ContinuousLinearMap.fst ℝ ℝ ℝ + w0x • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, ℓX / lam s)) :
    HasDerivAt (fun σ => Θ σ + ((w₀ σ (ℓX / lam σ) - W σ - 2 * h σ) +
        δ σ * (2 - (bh σ / (ℓX / lam σ)) ^ k)) / q σ)
      ((e * w0dot + aeff * (ℓX / lam s * w0x + 2) + δs * (2 - (bh s / (ℓX / lam s)) ^ k) +
          k * δ s * (bh s / (ℓX / lam s)) ^ k * (aeff - bhs / bh s) -
          ε * ((w₀ s (ℓX / lam s) - W s - 2 * h s) + δ s * (2 - (bh s / (ℓX / lam s)) ^ k))) /
        q s) s := by
  have hrate := chart_rate hlam0.ne' hlam hW hB hh hchart
  set z := ℓX / lam s with hz
  have hz0 : 0 < z := div_pos hℓ hlam0
  -- `z_s = a_eff z`
  have hzd : HasDerivAt (fun σ => ℓX / lam σ) (aeff * z) s := by
    have := (hasDerivAt_const s ℓX).div hlam hlam0.ne'
    convert this using 1
    rw [hz]; field_simp; ring
  -- the profile along the moving point
  have hw0c : HasDerivAt (fun σ => w₀ σ (ℓX / lam σ)) (e * w0dot + w0x * (aeff * z)) s := by
    have hp : HasDerivAt (fun σ => (σ, ℓX / lam σ)) ((1 : ℝ), aeff * z) s :=
      (hasDerivAt_id' s).prodMk hzd
    have h := hw0.comp_hasDerivAt s hp
    have e' : ((e * w0dot) • ContinuousLinearMap.fst ℝ ℝ ℝ + w0x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), aeff * z) = e * w0dot + w0x * (aeff * z) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    rw [e'] at h
    exact h
  -- the ratio `r = b_h/z = b_hλ/ℓ` and its power
  set r := bh s / z with hr
  have hr0 : 0 < r := div_pos hbh0 hz0
  have hrfun : (fun σ => bh σ / (ℓX / lam σ)) = fun σ => bh σ * lam σ / ℓX := by
    funext σ; rw [div_div_eq_mul_div]
  have hrd : HasDerivAt (fun σ => bh σ / (ℓX / lam σ)) (r * (bhs / bh s - aeff)) s := by
    rw [hrfun]
    have := (hbh.mul hlam).div_const ℓX
    convert this using 1
    rw [hr, hz]; field_simp; ring
  have hrpow : HasDerivAt (fun σ => (bh σ / (ℓX / lam σ)) ^ k)
      (k * r ^ k * (bhs / bh s - aeff)) s := by
    have := hrd.rpow_const (p := k) (Or.inl hr0.ne')
    convert this using 1
    rw [Real.rpow_sub_one hr0.ne']
    field_simp
  -- the numerator `N = y_h + V`
  have hN : HasDerivAt (fun σ => (w₀ σ (ℓX / lam σ) - W σ - 2 * h σ) +
      δ σ * (2 - (bh σ / (ℓX / lam σ)) ^ k))
      ((e * w0dot + w0x * (aeff * z) - Ws - 2 * hs) +
        (δs * (2 - r ^ k) + δ s * (-(k * r ^ k * (bhs / bh s - aeff))))) s :=
    ((hw0c.sub hW).sub (hh.const_mul 2)).add (hδ.mul (hrpow.const_sub 2))
  have hfull := hΘ.add (hN.div hq hq0)
  convert hfull using 1
  have hΘs : Θs = Bs / q s := by field_simp; linarith
  rw [hΘs]
  simp only [hr, hz]
  generalize (bh s / (ℓX / lam s)) ^ k = R
  field_simp
  linear_combination (-(lam s * bh s)) * hrate

/-- **The second-order chain rule** (the curvature of the flattened barrier): if `g` has
derivative `g'` near `u(X₀)`, `g'` has derivative `g''` at `u(X₀)`, and `u` has derivative `u'`
near `X₀` with `u'` differentiable at `X₀`, then `(g ∘ u)' = g'(u)u'` near `X₀` and its
derivative at `X₀` is `g''(u)u'² + g'(u)u''`. -/
theorem second_chain_rule {g g' u u' : ℝ → ℝ} {X₀ g'' u'' : ℝ}
    (hg : ∀ᶠ y in 𝓝 (u X₀), HasDerivAt g (g' y) y) (hg' : HasDerivAt g' g'' (u X₀))
    (hu : ∀ᶠ X in 𝓝 X₀, HasDerivAt u (u' X) X) (hu' : HasDerivAt u' u'' X₀) :
    (∀ᶠ X in 𝓝 X₀, HasDerivAt (fun X => g (u X)) (g' (u X) * u' X) X) ∧
    HasDerivAt (fun X => g' (u X) * u' X) (g'' * u' X₀ ^ 2 + g' (u X₀) * u'') X₀ := by
  have hcont : ContinuousAt u X₀ := (hu.self_of_nhds).continuousAt
  have hev : ∀ᶠ X in 𝓝 X₀, HasDerivAt g (g' (u X)) (u X) := hcont.eventually hg
  refine ⟨?_, ?_⟩
  · filter_upwards [hev, hu] with X h1 h2
    exact HasDerivAt.comp X (h := u) h1 h2
  · have h1 : HasDerivAt (fun X => g' (u X)) (g'' * u' X₀) X₀ :=
      HasDerivAt.comp X₀ (h := u) hg' hu.self_of_nhds
    have := h1.mul hu'
    convert this using 1; ring

/-- **The positive time derivative** of the flattened barrier: if the reference error, the two
`δ` terms are at least `-ηa` and `-ε(y_h + V) ≥ (2/p - η)a`, then `q∂_sT̄ ≥ (2/p - 4η)a`, and
`∂_τT̄ = ∂_sT̄/λ² ≥ (2/p - 4η)a/(qλ²)`. -/
theorem hotflat_time_lower {Err D1 D2 S η a p q lam2 Ts : ℝ} (hq : 0 < q) (hlam : 0 < lam2)
    (hErr : -(η * a) ≤ Err) (hD1 : -(η * a) ≤ D1) (hD2 : -(η * a) ≤ D2)
    (hS : (2 / p - η) * a ≤ S) (hTs : q * Ts = Err + D1 + D2 + S) :
    (2 / p - 4 * η) * a / (q * lam2) ≤ Ts / lam2 := by
  have h1 : (2 / p - 4 * η) * a ≤ q * Ts := by rw [hTs]; nlinarith
  rw [div_le_div_iff₀ (mul_pos hq hlam) hlam]
  have := mul_le_mul_of_nonneg_right h1 hlam.le
  nlinarith

/-- **The strict supersolution inequality `(hotflatv5:super)`**: if `∂_τT̄ ≥ D > 0`,
`|T̄_XX| ≤ C/(qR²)` with `Cλ²/(aR²) ≤ c/3` (`D = ca/(qλ²)`), `0 ≤ T̄ ≤ σΘ`, `Θ^ρ = B`,
`λ² = e^{𝒲_h - B}` and `(F_*q/(ca))e^{𝒲_h - (1 - σ^ρ)B} < 1/3`, then
`∂_τT̄ - ∂_X²T̄ - F_*e^{T̄^ρ} > 0`. -/
theorem hotflat_supersolution {Tτ TXX Tb Θ ρ σ B Wh F q lam2 a c C R : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hF : 0 ≤ F) (hρ : 0 < ρ)
    (hσ : 0 ≤ σ) (hΘ : 0 < Θ) (hTb0 : 0 ≤ Tb) (hTb : Tb ≤ σ * Θ) (hB : Θ ^ ρ = B)
    (hlam : lam2 = Real.exp (Wh - B))
    (hTτ : c * a / (q * lam2) ≤ Tτ) (hTXX : |TXX| ≤ C / (q * R ^ 2))
    (hsmall1 : C * lam2 / (a * R ^ 2) ≤ c / 3)
    (hsmall2 : F * q / (c * a) * Real.exp (Wh - (1 - σ ^ ρ) * B) < 1 / 3) :
    0 < Tτ - TXX - F * Real.exp (Tb ^ ρ) := by
  have hlam0 : 0 < lam2 := by rw [hlam]; exact Real.exp_pos _
  set D := c * a / (q * lam2) with hD
  have hD0 : 0 < D := by positivity
  -- the curvature is at most `D/3`
  have hcurv : |TXX| ≤ D / 3 := by
    have h1 : C / (q * R ^ 2) ≤ D / 3 := by
      rw [hD]
      have hC : C * lam2 ≤ c / 3 * (a * R ^ 2) := by
        rwa [div_le_iff₀ (by positivity)] at hsmall1
      rw [div_le_iff₀ (by positivity)]
      have : c * a / (q * lam2) / 3 * (q * R ^ 2) = c * a * R ^ 2 / (3 * lam2) := by
        field_simp
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  -- the reaction is less than `D/3`
  have hTbρ : Tb ^ ρ ≤ σ ^ ρ * B := by
    rw [← hB, ← Real.mul_rpow hσ hΘ.le]
    exact Real.rpow_le_rpow hTb0 hTb hρ.le
  have hreact : F * Real.exp (Tb ^ ρ) < D / 3 := by
    have h1 : F * Real.exp (Tb ^ ρ) ≤ F * Real.exp (σ ^ ρ * B) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTbρ) hF
    have h2 : F * Real.exp (σ ^ ρ * B) =
        D * (F * q / (c * a) * Real.exp (Wh - (1 - σ ^ ρ) * B)) := by
      rw [hD, hlam]
      have hsplit : Real.exp (Wh - (1 - σ ^ ρ) * B) = Real.exp (Wh - B) * Real.exp (σ ^ ρ * B) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsplit]
      field_simp
    have h3 : D * (F * q / (c * a) * Real.exp (Wh - (1 - σ ^ ρ) * B)) < D * (1 / 3) :=
      mul_lt_mul_of_pos_left hsmall2 hD0
    linarith
  have := neg_abs_le TXX
  linarith [le_abs_self TXX]

end ThermoBlowup
