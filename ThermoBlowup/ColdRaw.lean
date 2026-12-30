/-
Copyright (c) 2026. All rights reserved.

# The exact raw cold equations from the physical system (`coldtrajv5:raw`)

From the physical equations `F_τ = νF_XX - Fe^{T^ρ}`, `T_τ = T_XX + Fe^{T^ρ}` and the chart
`τ_s = λ²`, `-λ_s/λ = a_eff`, `q_s/q = ε`, `qΘ_s = B_s`, `λ² = e^{𝒲 - B + 2h}`, the rescaled
variables `f + u = (q/L)F(τ, λx)` and `v = q(T(τ, λx) - Θ) - y_h` (`y_h = w₀ - 𝒲 - 2h`) satisfy

* the rescaling chain rule `∂_s = λ²∂_τ - a_effX∂_X` (`rescale_chain_rule`);
* equation `coldtrajv5:fullfuel`, `(f + u)_s = A_{ν,a_eff}(f + u) + [ε - λ²e^{T^ρ}](f + u)`
  (`rescaled_fuel_equation`);
* equation `coldtrajv5:u`, using the steady fuel equation `A_{ν,a}f = (E - μ)f`, `f_s = eḟ` and
  `ε - μ = e + 2bμ` (`rescaled_u_equation`);
* equation `coldtrajv5:v`, using the steady temperature equation `w₀'' - axw₀' = 2a - LEf` and
  `-2a_eff = 𝒲_s - B_s + 2h_s` (differentiated from the chart, `chart_rate`)
  (`rescaled_v_equation`).

Here `𝔑 = K(f + u) - Ef` with `K = λ²e^{T^ρ}`; by `reaction_exponent_identity`,
`K = Ee^{v + Q_B(y_h + v)}`, so `𝔑 = E{(f + u)e^{v + Q_B(y_h + v)} - f}` (`reaction_remainder_eq`).
-/
import ThermoBlowup.ColdTraj

open Real Set Filter Topology

namespace ThermoBlowup

/-- **The rescaling chain rule** `∂_s = λ²∂_τ - a_effX∂_X` at fixed rescaled position. -/
theorem rescale_chain_rule {G : ℝ → ℝ → ℝ} {τ lam : ℝ → ℝ} {s x aeff Gτ GX : ℝ}
    (hτ : HasDerivAt τ (lam s ^ 2) s) (hlam : HasDerivAt lam (-(aeff * lam s)) s)
    (hG : HasFDerivAt (fun p : ℝ × ℝ => G p.1 p.2)
      (Gτ • ContinuousLinearMap.fst ℝ ℝ ℝ + GX • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (τ s, lam s * x)) :
    HasDerivAt (fun σ => G (τ σ) (lam σ * x)) (lam s ^ 2 * Gτ - aeff * (lam s * x) * GX) s := by
  have hp : HasDerivAt (fun σ => (τ σ, lam σ * x)) (lam s ^ 2, -(aeff * lam s) * x) s :=
    hτ.prodMk (hlam.mul_const x)
  have h := hG.comp_hasDerivAt s hp
  have e : (Gτ • ContinuousLinearMap.fst ℝ ℝ ℝ + GX • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (lam s ^ 2, -(aeff * lam s) * x) = lam s ^ 2 * Gτ - aeff * (lam s * x) * GX := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [e] at h
  exact h

/-- The spatial derivative of a rescaled field `y ↦ g(λy)`. -/
lemma rescale_space_deriv {g : ℝ → ℝ} {lam x gX : ℝ} (hg : HasDerivAt g gX (lam * x)) :
    HasDerivAt (fun y => g (lam * y)) (lam * gX) x := by
  have hl : HasDerivAt (fun y : ℝ => lam * y) (lam * 1) x := (hasDerivAt_id' x).const_mul lam
  have := HasDerivAt.comp x (h := fun y : ℝ => lam * y) hg hl
  rw [show gX * (lam * 1) = lam * gX by ring] at this
  exact this

/-- **Equation `coldtrajv5:fullfuel`**: the rescaled fuel `Φ = (q/L)F(τ, λx)` satisfies
`Φ_s = νΦ_xx - a_effxΦ_x + (ε - λ²R)Φ` where `R = e^{T^ρ}` is the physical reaction factor;
the spatial derivatives are `Φ_x = (q/L)λF_X`, `Φ_xx = (q/L)λ²F_XX`. -/
theorem rescaled_fuel_equation {F FX : ℝ → ℝ → ℝ} {τ lam q : ℝ → ℝ}
    {s x aeff ε L ν Fτ FXX R : ℝ}
    (hτ : HasDerivAt τ (lam s ^ 2) s) (hlam : HasDerivAt lam (-(aeff * lam s)) s)
    (hq : HasDerivAt q (ε * q s) s)
    (hF : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
      (Fτ • ContinuousLinearMap.fst ℝ ℝ ℝ + FX (τ s) (lam s * x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (τ s, lam s * x))
    (hFX : ∀ᶠ X in 𝓝 (lam s * x), HasDerivAt (F (τ s)) (FX (τ s) X) X)
    (hFXX : HasDerivAt (FX (τ s)) FXX (lam s * x))
    (hpde : Fτ = ν * FXX - F (τ s) (lam s * x) * R) :
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => q s / L * F (τ s) (lam s * y))
        (q s / L * lam s * FX (τ s) (lam s * y)) y) ∧
    HasDerivAt (fun y => q s / L * lam s * FX (τ s) (lam s * y)) (q s / L * lam s ^ 2 * FXX) x ∧
    HasDerivAt (fun σ => q σ / L * F (τ σ) (lam σ * x))
      (ν * (q s / L * lam s ^ 2 * FXX) - aeff * x * (q s / L * lam s * FX (τ s) (lam s * x)) +
        (ε - lam s ^ 2 * R) * (q s / L * F (τ s) (lam s * x))) s := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : Tendsto (fun y => lam s * y) (𝓝 x) (𝓝 (lam s * x)) :=
      (continuous_const.mul continuous_id).tendsto x
    filter_upwards [hc.eventually hFX] with y hy
    have := (rescale_space_deriv (g := F (τ s)) (lam := lam s) (x := y) hy).const_mul (q s / L)
    convert this using 1; ring
  · have := (rescale_space_deriv (g := FX (τ s)) (lam := lam s) (x := x) hFXX).const_mul
      (q s / L * lam s)
    convert this using 1; ring
  · have h1 := rescale_chain_rule (G := F) hτ hlam hF
    have h2 := (hq.div_const L).mul h1
    convert h2 using 1
    rw [hpde]
    ring

/-- **Equation `coldtrajv5:u`**: subtracting the reference `f` (with `f_s = eḟ`,
`νf'' - axf' = (E - μ)f`, `ε - μ = e + 2bμ`, `c = a_eff - a`) from `Φ = f + u` gives
`u_s = (A_{ν,a_eff} + ε)u + e(f - ḟ) + 2μbf + cDf - 𝔑` with `𝔑 = KΦ - Ef`. -/
theorem rescaled_u_equation {Φ f : ℝ → ℝ → ℝ}
    {s x Φs Φx Φxx fx fxx ν aeff a ε e fdot μ b c E K : ℝ}
    (hΦs : HasDerivAt (fun σ => Φ σ x) Φs s)
    (hfs : HasDerivAt (fun σ => f σ x) (e * fdot) s)
    (hfull : Φs = ν * Φxx - aeff * x * Φx + (ε - K) * Φ s x)
    (hprof : ν * fxx - a * x * fx = (E - μ) * f s x)
    (hchart : ε - μ = e + 2 * b * μ) (hc : c = aeff - a) :
    HasDerivAt (fun σ => Φ σ x - f σ x)
      (ν * (Φxx - fxx) - aeff * x * (Φx - fx) + ε * (Φ s x - f s x) + e * (f s x - fdot) +
        2 * μ * b * f s x + c * (-(x * fx)) - (K * Φ s x - E * f s x)) s := by
  have h := hΦs.sub hfs
  convert h using 1
  rw [hfull, hc]
  linear_combination (-1 : ℝ) * hprof - f s x * hchart

/-- **The chart rate**: differentiating `λ² = e^{𝒲 - B + 2h}` with `-λ_s/λ = a_eff` gives
`-2a_eff = 𝒲_s - B_s + 2h_s`. -/
theorem chart_rate {lam W B h : ℝ → ℝ} {s aeff Ws Bs hs : ℝ} (hlam0 : lam s ≠ 0)
    (hlam : HasDerivAt lam (-(aeff * lam s)) s) (hW : HasDerivAt W Ws s)
    (hB : HasDerivAt B Bs s) (hh : HasDerivAt h hs s)
    (hchart : ∀ᶠ σ in 𝓝 s, lam σ ^ 2 = Real.exp (W σ - B σ + 2 * h σ)) :
    -2 * aeff = Ws - Bs + 2 * hs := by
  have h1 : HasDerivAt (fun σ => lam σ ^ 2) (2 * lam s * (-(aeff * lam s))) s := by
    have := hlam.pow 2
    convert this using 1; simp
  have h2 : HasDerivAt (fun σ => Real.exp (W σ - B σ + 2 * h σ))
      (Real.exp (W s - B s + 2 * h s) * (Ws - Bs + 2 * hs)) s :=
    ((hW.sub hB).add (hh.const_mul 2)).exp
  have h2' : HasDerivAt (fun σ => lam σ ^ 2)
      (Real.exp (W s - B s + 2 * h s) * (Ws - Bs + 2 * hs)) s :=
    h2.congr_of_eventuallyEq hchart
  have heq := h1.unique h2'
  rw [← hchart.self_of_nhds] at heq
  have hl2 : lam s ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
  have : lam s ^ 2 * (-2 * aeff) = lam s ^ 2 * (Ws - Bs + 2 * hs) := by linear_combination heq
  exact mul_left_cancel₀ hl2 this

/-- **Equation `coldtrajv5:v`**: the rescaled temperature `v = q(T(τ, λx) - Θ) - (w₀ - 𝒲 - 2h)`
satisfies `v_s = (A_{1,a_eff} + ε)v + cF_{a,v} + εy_h - eẇ₀ + L𝔑` with `F_{a,v} = -xw₀' - 2`,
`c = a_eff - a`, `𝔑 = KΦ - Ef`; the spatial derivatives are `v_x = qλT_X - w₀'`,
`v_xx = qλ²T_XX - w₀''`. -/
theorem rescaled_v_equation {T TX w₀ : ℝ → ℝ → ℝ} {τ lam q Θ W h B w₀' : ℝ → ℝ}
    {s x aeff a ε L Tτ TXX Rr Fval Φ fval E K e w0dot w0xx Θs Ws hs Bs c : ℝ}
    (hlam0 : lam s ≠ 0)
    (hτ : HasDerivAt τ (lam s ^ 2) s) (hlam : HasDerivAt lam (-(aeff * lam s)) s)
    (hq : HasDerivAt q (ε * q s) s) (hΘ : HasDerivAt Θ Θs s) (hW : HasDerivAt W Ws s)
    (hh : HasDerivAt h hs s) (hB : HasDerivAt B Bs s) (hqΘ : q s * Θs = Bs)
    (hchart : ∀ᶠ σ in 𝓝 s, lam σ ^ 2 = Real.exp (W σ - B σ + 2 * h σ))
    (hT : HasFDerivAt (fun p : ℝ × ℝ => T p.1 p.2)
      (Tτ • ContinuousLinearMap.fst ℝ ℝ ℝ + TX (τ s) (lam s * x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (τ s, lam s * x))
    (hTX : ∀ᶠ X in 𝓝 (lam s * x), HasDerivAt (T (τ s)) (TX (τ s) X) X)
    (hTXX : HasDerivAt (TX (τ s)) TXX (lam s * x))
    (hpde : Tτ = TXX + Fval * Rr) (hFq : q s * Fval = L * Φ) (hK : lam s ^ 2 * Rr = K)
    (hw0s : HasDerivAt (fun σ => w₀ σ x) (e * w0dot) s)
    (hw0x : ∀ᶠ y in 𝓝 x, HasDerivAt (w₀ s) (w₀' y) y) (hw0xx : HasDerivAt w₀' w0xx x)
    (hprof : w0xx - a * x * w₀' x = 2 * a - L * E * fval) (hc : c = aeff - a) :
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => q s * (T (τ s) (lam s * y) - Θ s) - w₀ s y + W s + 2 * h s)
        (q s * lam s * TX (τ s) (lam s * y) - w₀' y) y) ∧
    HasDerivAt (fun y => q s * lam s * TX (τ s) (lam s * y) - w₀' y)
        (q s * lam s ^ 2 * TXX - w0xx) x ∧
    HasDerivAt (fun σ => q σ * (T (τ σ) (lam σ * x) - Θ σ) - w₀ σ x + W σ + 2 * h σ)
      ((q s * lam s ^ 2 * TXX - w0xx) - aeff * x * (q s * lam s * TX (τ s) (lam s * x) - w₀' x) +
        ε * (q s * (T (τ s) (lam s * x) - Θ s) - w₀ s x + W s + 2 * h s) +
        c * (-(x * w₀' x) - 2) + ε * (w₀ s x - W s - 2 * h s) - e * w0dot +
        L * (K * Φ - E * fval)) s := by
  have hrate := chart_rate hlam0 hlam hW hB hh hchart
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Tendsto (fun y => lam s * y) (𝓝 x) (𝓝 (lam s * x)) :=
      (continuous_const.mul continuous_id).tendsto x
    filter_upwards [hcont.eventually hTX, hw0x] with y hy hy'
    have h1 := ((rescale_space_deriv (g := T (τ s)) (lam := lam s) (x := y) hy).sub_const
      (Θ s)).const_mul (q s)
    have h2 := ((h1.sub hy').add_const (W s)).add_const (2 * h s)
    convert h2 using 1; ring
  · have h1 := (rescale_space_deriv (g := TX (τ s)) (lam := lam s) (x := x) hTXX).const_mul
      (q s * lam s)
    have h2 := h1.sub hw0xx
    convert h2 using 1; ring
  · have h1 := rescale_chain_rule (G := T) hτ hlam hT
    have h2 := hq.mul (h1.sub hΘ)
    have h3 := ((h2.sub hw0s).add hW).add (hh.const_mul 2)
    convert h3 using 1
    simp only [Pi.sub_apply]
    rw [hpde, hc]
    have hTX2 : q s * (lam s ^ 2 * (TXX + Fval * Rr)) = q s * lam s ^ 2 * TXX + L * Φ * K := by
      rw [← hK, ← hFq]; ring
    linear_combination (-1 : ℝ) * hTX2 + hqΘ - hprof + hrate

/-- The reaction remainder in the paper's form: with `K = λ²e^{T^ρ}` and the reaction exponent
identity `λ²e^{T^ρ} = Ee^{v + Q_B(y_h + v)}`, `KΦ - Ef = E{Φe^{v + Q_B(y_h + v)} - f}`. -/
theorem reaction_remainder_eq {Θ ρ B q T y v W h w₀ lam2 Φ f : ℝ} (hΘ : 0 < Θ) (hρ : 0 < ρ)
    (hB : B = Θ ^ ρ) (hq : q * Θ = ρ * B) (hT : T = Θ + (y + v) / q) (hT0 : 0 ≤ T)
    (hlam : lam2 = Real.exp (W - B + 2 * h)) (hy : y = w₀ - W - 2 * h) :
    lam2 * Real.exp (T ^ ρ) * Φ - Real.exp w₀ * f =
      Real.exp w₀ * (Φ * Real.exp (v + (B * ((1 + (y + v) / (ρ * B)) ^ ρ - 1) - (y + v))) - f) := by
  rw [reaction_exponent_identity hΘ hρ hB hq hT hT0 hlam hy]
  ring

end ThermoBlowup
