/-
Copyright (c) 2026. All rights reserved.

# The exact material identity of the hot fuel barrier (`hotfuelv5:material`)

With `𝓜 = ∂_s + a_effx∂_x` (the derivative at fixed physical position `X = λx`),
`log E₀ = 𝒲_h + B(H^ρ - 1)`, `H = 1 + y_h/(ρB)`, `y_h = w₀ - 𝒲_h` and the chart
`λ² = e^{𝒲_h - B}`, `-λ_s/λ = a_eff`:

* `𝓜y_h = -B_s + ℰ_h` with `ℰ_h = eẇ₀ + a_eff(xw₀' + 2)`, and
  `𝓜 log E₀ = (𝒲_h)_s + B_s{(ρ - 1)(1 - H)H^{ρ-1} - 1} + H^{ρ-1}ℰ_h`
  (equation `hotfuelv5:materialidentity`, `hot_material_identity`);
* for the barrier `F̄ = Π(s)E₀⁻¹(b_h/x)^{k_f}` (`Π = C_*aδ²P_b^{-J}`),
  `𝓜 log F̄ = (log Π)_s + k_f(b_h)_s/b_h - 𝓜 log E₀ - k_fa_eff` (`hot_barrier_material`), the
  identity used by `material_barrier_log`.
-/
import ThermoBlowup.ColdRaw
import ThermoBlowup.HotSupersolution

open Real Set Filter Topology

namespace ThermoBlowup

/-- The characteristic `σ ↦ λ(s)x/λ(σ)` through `(s, x)` has velocity `a_effx` at `s`. -/
lemma characteristic_hasDerivAt {lam : ℝ → ℝ} {s x aeff : ℝ} (hlam0 : 0 < lam s)
    (hlam : HasDerivAt lam (-(aeff * lam s)) s) :
    HasDerivAt (fun σ => lam s * x / lam σ) (aeff * x) s := by
  have := (hasDerivAt_const s (lam s * x)).div hlam hlam0.ne'
  convert this using 1
  field_simp
  ring

/-- **Equation `hotfuelv5:materialidentity`.** -/
theorem hot_material_identity {Wh B lam : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ}
    {s x ρ aeff Whs Bs e w0dot w0x : ℝ}
    (hρ : 1 < ρ) (hlam0 : 0 < lam s) (hB0 : 0 < B s)
    (hlam : HasDerivAt lam (-(aeff * lam s)) s) (hWh : HasDerivAt Wh Whs s)
    (hB : HasDerivAt B Bs s)
    (hchart : ∀ᶠ σ in 𝓝 s, lam σ ^ 2 = Real.exp (Wh σ - B σ))
    (hw0 : HasFDerivAt (fun p : ℝ × ℝ => w₀ p.1 p.2)
      ((e * w0dot) • ContinuousLinearMap.fst ℝ ℝ ℝ + w0x • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, x))
    (hH : 0 < 1 + (w₀ s x - Wh s) / (ρ * B s)) :
    HasDerivAt
      (fun σ => Wh σ + B σ * ((1 + (w₀ σ (lam s * x / lam σ) - Wh σ) / (ρ * B σ)) ^ ρ - 1))
      (Whs + Bs * ((ρ - 1) * (1 - (1 + (w₀ s x - Wh s) / (ρ * B s))) *
          (1 + (w₀ s x - Wh s) / (ρ * B s)) ^ (ρ - 1) - 1) +
        (1 + (w₀ s x - Wh s) / (ρ * B s)) ^ (ρ - 1) * (e * w0dot + aeff * (x * w0x + 2))) s := by
  have hρ0 : 0 < ρ := by linarith
  -- the chart rate `-2a_eff = (𝒲_h)_s - B_s`
  have hrate : -2 * aeff = Whs - Bs + 2 * 0 :=
    chart_rate (W := Wh) (B := B) (h := fun _ => 0) hlam0.ne' hlam hWh hB (hasDerivAt_const s 0)
      (by filter_upwards [hchart] with σ hσ; rw [hσ]; ring_nf)
  have hxs : lam s * x / lam s = x := by field_simp
  -- the profile along the characteristic
  have hpath : HasDerivAt (fun σ => (σ, lam s * x / lam σ)) ((1 : ℝ), aeff * x) s :=
    (hasDerivAt_id' s).prodMk (characteristic_hasDerivAt hlam0 hlam)
  have hw0' : HasFDerivAt (fun p : ℝ × ℝ => w₀ p.1 p.2)
      ((e * w0dot) • ContinuousLinearMap.fst ℝ ℝ ℝ + w0x • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, lam s * x / lam s) := by rw [hxs]; exact hw0
  have hM : HasDerivAt (fun σ => w₀ σ (lam s * x / lam σ)) (e * w0dot + w0x * (aeff * x)) s := by
    have h := hw0'.comp_hasDerivAt s hpath
    have e' : ((e * w0dot) • ContinuousLinearMap.fst ℝ ℝ ℝ + w0x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), aeff * x) = e * w0dot + w0x * (aeff * x) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    rw [e'] at h
    exact h
  -- the ratio `H`
  have hden : HasDerivAt (fun σ => ρ * B σ) (ρ * Bs) s := hB.const_mul ρ
  have hHd : HasDerivAt (fun σ => 1 + (w₀ σ (lam s * x / lam σ) - Wh σ) / (ρ * B σ))
      (((e * w0dot + w0x * (aeff * x) - Whs) * (ρ * B s) -
        (w₀ s (lam s * x / lam s) - Wh s) * (ρ * Bs)) / (ρ * B s) ^ 2) s :=
    ((hM.sub hWh).div hden (by positivity)).const_add 1
  rw [hxs] at hHd
  have hHpow := hHd.rpow_const (p := ρ) (Or.inr hρ.le)
  have hfull := hWh.add (hB.mul (hHpow.sub_const 1))
  simp only [hxs] at hfull
  convert hfull using 1
  -- algebra
  set H := 1 + (w₀ s x - Wh s) / (ρ * B s) with hHdef
  have hHρ : H ^ ρ = H * H ^ (ρ - 1) := by
    rw [Real.rpow_sub_one hH.ne']; field_simp
  have hy : w₀ s x - Wh s = ρ * B s * (H - 1) := by rw [hHdef]; field_simp; ring
  rw [hHρ, hy]
  generalize H ^ (ρ - 1) = Q
  field_simp
  linear_combination (-Q) * hrate

/-- **The material derivative of the hot fuel barrier.** For
`log F̄(σ, y) = log Π(σ) - L(σ, y) + k_f(log b_h(σ) - log y)`, along the characteristic
through `(s, x)` (`x > 0`): `𝓜 log F̄ = Π_s/Π + k_f(b_h)_s/b_h - 𝓜L - k_fa_eff`. -/
theorem hot_barrier_material {Pi bh lam : ℝ → ℝ} {L : ℝ → ℝ} {s x aeff Pis bhs ML kf : ℝ}
    (hx : 0 < x) (hlam0 : 0 < lam s) (hPi0 : 0 < Pi s) (hbh0 : 0 < bh s)
    (hlam : HasDerivAt lam (-(aeff * lam s)) s) (hPi : HasDerivAt Pi Pis s)
    (hbh : HasDerivAt bh bhs s) (hL : HasDerivAt L ML s) :
    HasDerivAt (fun σ => Real.log (Pi σ) - L σ +
        kf * (Real.log (bh σ) - Real.log (lam s * x / lam σ)))
      (Pis / Pi s + kf * (bhs / bh s) - ML - kf * aeff) s := by
  have hxs : lam s * x / lam s = x := by field_simp
  have hc := characteristic_hasDerivAt (x := x) hlam0 hlam
  have hcpos : lam s * x / lam s ≠ 0 := by rw [hxs]; exact hx.ne'
  have hlogc := hc.log hcpos
  have h := ((hPi.log hPi0.ne').sub hL).add (((hbh.log hbh0.ne').sub hlogc).const_mul kf)
  convert h using 1
  rw [hxs]
  field_simp
  ring

end ThermoBlowup
