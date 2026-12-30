/-
# The hot half-line along curves of parameters, III: remainders

Steps 4 and 5 of the proof of Lemma `hotv3:construction` differentiate the fuel and temperature
equations in the fixed coordinate `y`:

> `(ρ_j)' = kρ_j + g_j`, `ρ_j(x) = -∫_x^∞ e^{-∫_x^t k} g_j`, `k = 2ρ + h`, `g_j = h_jρ - V_j`;
> differentiating the temperature fixed-point equation and using `‖D_ω𝒯‖ ≤ 1/2` gives
> `‖ω_j‖_* ≤ CZb_*`.

Here the derivative candidates `(ρ̇, τ̇)` (`τ = ω'`) are given as bounded solutions of the
linearized equations (`HotCand`), and the remainders `e^ρ = ρ₁ - ρ₀ - δρ̇`,
`e^τ = τ₁ - τ₀ - δτ̇` of two solutions (at `t` and `t₀`, `δ = t - t₀`) are estimated by the same
kernel inequality: `e^ρ` solves `e' = (ρ₁ + ρ₀ + h₁ + δρ̇)e + [δ²ρ̇² + δΔhρ̇ + (Δh - δḣ)ρ₀ -
(ΔV - δV̇)]`, and `e^τ` solves `e' = a₁x₁e + [δΔ(ax)τ̇ + (Δ(ax) - δ(ax)˙)τ₀ - (Δr - δṙ)]`, with
`|r₀(e^D - 1 - D)| ≤ max(r₀, r₁)D²/2` (`abs_exp_sub_one_sub_le_max`). The result (`HotTwo.rem`)
bounds the remainders by the remainders of the explicit data and by squares of the first
differences (`HotTwo.lip`), which is what makes them `o(δ)` along a curve.
-/
import ThermoBlowup.HotC1Lip

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Derivative candidates** at `t₀`: bounded solutions `(ρ̇, τ̇) = (ρD, τD)` of the linearized
equations, with `ω̇ = ∫_0^y τD`, `Ė = E₀(WD + ω̇)`, `ṙ = r₀(WD + ω̇ + lD - ∫_0^y ρD)`
(`aD, RD, μD, lD` are the derivatives of `a, R, μ, log A`). -/
structure HotCand (ν L a₀ R₀ μ₀ l₀ aD RD μD lD : ℝ) (W₀ WD ρ₀ τ₀ ρD τD : ℝ → ℝ) : Prop where
  hWD : ContinuousOn WD (Ici 0)
  hρD : ∀ y ≥ (0 : ℝ), HasDerivAt ρD ((2 * ρ₀ y + a₀ * (R₀ + y) / ν) * ρD y +
    ((aD * (R₀ + y) + a₀ * RD) / ν * ρ₀ y -
      (exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * (WD y + ∫ u in (0 : ℝ)..y, τD u) - μD) / ν)) y
  hτD : ∀ y ≥ (0 : ℝ), HasDerivAt τD (a₀ * (R₀ + y) * τD y +
    ((aD * (R₀ + y) + a₀ * RD) * τ₀ y -
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (WD y + (∫ u in (0 : ℝ)..y, τD u) + lD - ∫ u in (0 : ℝ)..y, ρD u))) y

/-- `(ρ₁ - ρ₀ - δρD)' = (ρ₁ + ρ₀ + h₁ + δρD)(ρ₁ - ρ₀ - δρD) + [δ²ρD² + δ(h₁ - h₀)ρD +
(h₁ - h₀ - δhD)ρ₀ - (V₁ - V₀ - δVD)]`. -/
lemma hasDerivAt_riccati_rem {ρ₁ ρ₀ ρD : ℝ → ℝ} {h₁ h₀ hD V₁ V₀ VD δ y : ℝ}
    (h1 : HasDerivAt ρ₁ (ρ₁ y ^ 2 + h₁ * ρ₁ y - V₁) y)
    (h0 : HasDerivAt ρ₀ (ρ₀ y ^ 2 + h₀ * ρ₀ y - V₀) y)
    (hd : HasDerivAt ρD ((2 * ρ₀ y + h₀) * ρD y + (hD * ρ₀ y - VD)) y) :
    HasDerivAt (fun y => ρ₁ y - ρ₀ y - δ * ρD y)
      ((ρ₁ y + ρ₀ y + h₁ + δ * ρD y) * (ρ₁ y - ρ₀ y - δ * ρD y) +
        (δ ^ 2 * ρD y ^ 2 + δ * (h₁ - h₀) * ρD y + (h₁ - h₀ - δ * hD) * ρ₀ y -
          (V₁ - V₀ - δ * VD))) y :=
  ((h1.sub h0).sub (hd.const_mul δ)).congr_deriv (by ring)

/-- `(τ₁ - τ₀ - δτD)' = k₁(τ₁ - τ₀ - δτD) + [δ(k₁ - k₀)τD + (k₁ - k₀ - δkD)τ₀ - (r₁ - r₀ - δrD)]`. -/
lemma hasDerivAt_linear_rem {τ₁ τ₀ τD : ℝ → ℝ} {k₁ k₀ kD r₁ r₀ rD δ y : ℝ}
    (h1 : HasDerivAt τ₁ (k₁ * τ₁ y - r₁) y) (h0 : HasDerivAt τ₀ (k₀ * τ₀ y - r₀) y)
    (hd : HasDerivAt τD (k₀ * τD y + (kD * τ₀ y - rD)) y) :
    HasDerivAt (fun y => τ₁ y - τ₀ y - δ * τD y)
      (k₁ * (τ₁ y - τ₀ y - δ * τD y) +
        (δ * (k₁ - k₀) * τD y + (k₁ - k₀ - δ * kD) * τ₀ y - (r₁ - r₀ - δ * rD))) y :=
  ((h1.sub h0).sub (hd.const_mul δ)).congr_deriv (by ring)

/-- `|(a₁x₁ - a₀x₀) - δ(aDx₀ + a₀RD)| ≤ εa x₀ + a₀εR + ΔaΔR` (`x₁ - x₀ = R₁ - R₀`). -/
lemma abs_ax_rem {a₁ a₀ R₁ R₀ aD RD δ εa εR Δa ΔR y : ℝ} (ha₀ : 0 < a₀) (hx : 0 ≤ R₀ + y)
    (hra : |a₁ - a₀ - δ * aD| ≤ εa) (hrR : |R₁ - R₀ - δ * RD| ≤ εR) (hda : |a₁ - a₀| ≤ Δa)
    (hdR : |R₁ - R₀| ≤ ΔR) :
    |a₁ * (R₁ + y) - a₀ * (R₀ + y) - δ * (aD * (R₀ + y) + a₀ * RD)| ≤
      εa * (R₀ + y) + a₀ * εR + Δa * ΔR := by
  have e : a₁ * (R₁ + y) - a₀ * (R₀ + y) - δ * (aD * (R₀ + y) + a₀ * RD) =
      (a₁ - a₀ - δ * aD) * (R₀ + y) + a₀ * (R₁ - R₀ - δ * RD) + (a₁ - a₀) * (R₁ - R₀) := by ring
  rw [e]
  have h1 := abs_add_le ((a₁ - a₀ - δ * aD) * (R₀ + y) + a₀ * (R₁ - R₀ - δ * RD))
    ((a₁ - a₀) * (R₁ - R₀))
  have h2 := abs_add_le ((a₁ - a₀ - δ * aD) * (R₀ + y)) (a₀ * (R₁ - R₀ - δ * RD))
  have e1 : |(a₁ - a₀ - δ * aD) * (R₀ + y)| = |a₁ - a₀ - δ * aD| * (R₀ + y) := by
    rw [abs_mul, abs_of_nonneg hx]
  have e2 : |a₀ * (R₁ - R₀ - δ * RD)| = a₀ * |R₁ - R₀ - δ * RD| := by
    rw [abs_mul, abs_of_pos ha₀]
  have e3 : |(a₁ - a₀) * (R₁ - R₀)| = |a₁ - a₀| * |R₁ - R₀| := abs_mul _ _
  have h3 : |a₁ - a₀ - δ * aD| * (R₀ + y) ≤ εa * (R₀ + y) := mul_le_mul_of_nonneg_right hra hx
  have h4 : a₀ * |R₁ - R₀ - δ * RD| ≤ a₀ * εR := mul_le_mul_of_nonneg_left hrR ha₀.le
  have h5 : |a₁ - a₀| * |R₁ - R₀| ≤ Δa * ΔR :=
    mul_le_mul hda hdR (abs_nonneg _) (le_trans (abs_nonneg _) hda)
  linarith

/-- The constant `G_r⁰` of the fuel remainder. -/
noncomputable def hotGr0 (ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW : ℝ) : ℝ :=
  2 * δ ^ 2 * Cρd ^ 2 / k₁ + 2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂) +
    2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂) +
    2 * CE * ((ΔW + NL) ^ 2 / 2 + εW) / (ν * k₁) + 2 * εμ / (ν * k₂)

/-- The constant `A_r⁰` of the temperature remainder. -/
noncomputable def hotAr0 (a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW ML Gr0 : ℝ) : ℝ :=
  2 / a₁ * (|δ| * (2 * Δa + a₀ * ΔR) * Cτd + (εa + a₀ * εR + Δa * ΔR) * δτ +
    Cr₂ * ML ^ 2 / 2 + Cr * (εW + εl + Gr0 / Λ))

namespace HotTwo

variable {ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ : ℝ} {W₁ W₀ ρ₁ ρ₀ τ₁ τ₀ : ℝ → ℝ}
variable {aD RD μD lD : ℝ} {WD ρD τD : ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **One step of the remainder estimate.** -/
lemma rem_step (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀)
    (hC : HotCand ν L a₀ R₀ μ₀ l₀ aD RD μD lD W₀ WD ρ₀ τ₀ ρD τD)
    {k₁ k₂ Cρ δτ CE Cr Cr₂ Λ Cρd Cτd δ Δa ΔR Δl ΔW NL Gρl εa εR εμ εl εW N : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hΛ : 0 < Λ) (hCE : 0 ≤ CE) (hCr : 0 ≤ Cr) (hCr₂ : 0 ≤ Cr₂)
    (hδτ : 0 ≤ δτ) (hCρ : 0 ≤ Cρ) (hCρd : 0 ≤ Cρd) (hCτd : 0 ≤ Cτd)
    (hK : ∀ y ≥ (0 : ℝ), k₁ / (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν ∧
      k₂ * (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν)
    (hρb : ∀ y ≥ (0 : ℝ), |ρ₀ y| ≤ Cρ / (R₀ + y))
    (hτb : ∀ y ≥ (0 : ℝ), |τ₀ y| ≤ δτ / (R₀ + y) ^ 2)
    (hEb : ∀ y ≥ (0 : ℝ), exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) ≤ CE / (R₀ + y) ^ 2 ∧
      exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) ≤ CE / (R₀ + y) ^ 2)
    (hrb : ∀ y ≥ (0 : ℝ),
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y))
    (hrb2 : ∀ y ≥ (0 : ℝ),
      L * exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 ≤ Cr₂ / (R₀ + y) ∧
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 ≤ Cr₂ / (R₀ + y))
    (hda : |a₁ - a₀| ≤ Δa) (hdR : |R₁ - R₀| ≤ ΔR) (hdR2 : ΔR ≤ 1 / 2)
    (hdl : |l₁ - l₀| ≤ Δl) (hdW : ∀ y ≥ (0 : ℝ), |W₁ y - W₀ y| ≤ ΔW)
    (hNL : ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤ NL)
    (hGρl : ∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y| ≤ Gρl)
    (hra : |a₁ - a₀ - δ * aD| ≤ εa) (hrR : |R₁ - R₀ - δ * RD| ≤ εR)
    (hrμ : |μ₁ - μ₀ - δ * μD| ≤ εμ) (hrl : |l₁ - l₀ - δ * lD| ≤ εl)
    (hrW : ∀ y ≥ (0 : ℝ), |W₁ y - W₀ y - δ * WD y| ≤ εW)
    (hρd : ∀ y ≥ (0 : ℝ), |ρD y| ≤ Cρd / (R₀ + y))
    (hτd : ∀ y ≥ (0 : ℝ), |τD y| ≤ Cτd / (R₀ + y) ^ 2)
    (hδk₁ : |δ| * Cρd ≤ k₁ / 2) (hδk₂ : |δ| * Cρd ≤ k₂ / 2)
    (hN : ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y - δ * τD y| ≤ N) :
    (∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y - δ * ρD y| ≤
      hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW + 2 * CE * N / (ν * k₁)) ∧
    ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y - δ * τD y| ≤
      hotAr0 a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW (ΔW + NL + Δl + Gρl / Λ)
        (hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW) +
        2 * Cr / a₁ * (1 + 2 * CE / (ν * k₁ * Λ)) * N := by
  have hν := hT.hν
  have hL := hT.hL
  have ha₀ := hT.ha₀
  have ha₁ := hT.ha₁
  have hR₀ := hT.hR₀
  have hR₁ := hT.hR₁
  have hR₀0 : 0 < R₀ := by linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) (hN 0 le_rfl)
  have hNL0 : 0 ≤ NL := le_trans (by positivity) (hNL 0 le_rfl)
  have hGρl0 : 0 ≤ Gρl := by
    have hx : (0 : ℝ) < R₀ + 0 := by linarith
    exact le_trans (by positivity) (hGρl 0 le_rfl)
  have hΔa : 0 ≤ Δa := le_trans (abs_nonneg _) hda
  have hΔR : 0 ≤ ΔR := le_trans (abs_nonneg _) hdR
  have hΔl : 0 ≤ Δl := le_trans (abs_nonneg _) hdl
  have hΔW : 0 ≤ ΔW := le_trans (abs_nonneg _) (hdW 0 le_rfl)
  have hεa : 0 ≤ εa := le_trans (abs_nonneg _) hra
  have hεR : 0 ≤ εR := le_trans (abs_nonneg _) hrR
  have hεμ : 0 ≤ εμ := le_trans (abs_nonneg _) hrμ
  have hεl : 0 ≤ εl := le_trans (abs_nonneg _) hrl
  have hεW : 0 ≤ εW := le_trans (abs_nonneg _) (hrW 0 le_rfl)
  have hcρD : ContinuousOn ρD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hρD
  have hcτD : ContinuousOn τD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hτD
  set X₁ : ℝ → ℝ := fun y => W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u with hX₁
  set X₀ : ℝ → ℝ := fun y => W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u with hX₀
  have hcX₁ : ContinuousOn X₁ (Ici 0) := cEx hT.hW₁ hT.cτ₁
  have hcX₀ : ContinuousOn X₀ (Ici 0) := cEx hT.hW₀ hT.cτ₀
  have hcI₁ := continuousOn_primitive_Ici hT.cρ₁
  have hcI₀ := continuousOn_primitive_Ici hT.cρ₀
  have hcID := continuousOn_primitive_Ici hcρD
  have hcJD := continuousOn_primitive_Ici hcτD
  -- integrals of differences
  have hint3 : ∀ {g₁ g₀ gD : ℝ → ℝ}, ContinuousOn g₁ (Ici 0) → ContinuousOn g₀ (Ici 0) →
      ContinuousOn gD (Ici 0) → ∀ y ≥ (0 : ℝ),
      (∫ u in (0 : ℝ)..y, g₁ u) - (∫ u in (0 : ℝ)..y, g₀ u) - δ * (∫ u in (0 : ℝ)..y, gD u) =
        ∫ u in (0 : ℝ)..y, (g₁ u - g₀ u - δ * gD u) := by
    intro g₁ g₀ gD h1 h0 hd y hy
    rw [intervalIntegral.integral_sub ((intervalIntegrable_of_Ici h1 hy).sub
      (intervalIntegrable_of_Ici h0 hy)) ((intervalIntegrable_of_Ici hd hy).const_mul δ),
      intervalIntegral.integral_sub (intervalIntegrable_of_Ici h1 hy)
        (intervalIntegrable_of_Ici h0 hy), intervalIntegral.integral_const_mul]
  have hint2 : ∀ {g₁ g₀ : ℝ → ℝ}, ContinuousOn g₁ (Ici 0) → ContinuousOn g₀ (Ici 0) →
      ∀ y ≥ (0 : ℝ), (∫ u in (0 : ℝ)..y, g₁ u) - (∫ u in (0 : ℝ)..y, g₀ u) =
        ∫ u in (0 : ℝ)..y, (g₁ u - g₀ u) := by
    intro g₁ g₀ h1 h0 y hy
    rw [intervalIntegral.integral_sub (intervalIntegrable_of_Ici h1 hy)
      (intervalIntegrable_of_Ici h0 hy)]
  -- (i) `|e^ω| ≤ N`, `|Δω| ≤ NL`, `|ΔX| ≤ ΔW + NL`
  have hω : ∀ y ≥ (0 : ℝ), |(∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) -
      δ * (∫ u in (0 : ℝ)..y, τD u)| ≤ N := by
    intro y hy
    rw [hint3 hT.cτ₁ hT.cτ₀ hcτD y hy]
    refine (abs_integral_le_inv_sq_shift hR₀0 hy hN0 (fun u hu => ?_)).trans (div_le_self hN0 hR₀)
    have h1 := hN u hu.1
    rw [le_div_iff₀ (by have : 0 < R₀ + u := by linarith [hu.1]
                        positivity)]
    linarith [mul_comm ((R₀ + u) ^ 2) |τ₁ u - τ₀ u - δ * τD u|]
  have hX : ∀ y ≥ (0 : ℝ), |X₁ y - X₀ y| ≤ ΔW + NL := by
    intro y hy
    have h1 : |(∫ u in (0 : ℝ)..y, τ₁ u) - ∫ u in (0 : ℝ)..y, τ₀ u| ≤ NL := by
      rw [hint2 hT.cτ₁ hT.cτ₀ y hy]
      refine (abs_integral_le_inv_sq_shift hR₀0 hy hNL0 (fun u hu => ?_)).trans
        (div_le_self hNL0 hR₀)
      have h1 := hNL u hu.1
      rw [le_div_iff₀ (by have : 0 < R₀ + u := by linarith [hu.1]
                          positivity)]
      linarith [mul_comm ((R₀ + u) ^ 2) |τ₁ u - τ₀ u|]
    have e : X₁ y - X₀ y = (W₁ y - W₀ y) + ((∫ u in (0 : ℝ)..y, τ₁ u) - ∫ u in (0 : ℝ)..y, τ₀ u) := by
      simp only [hX₁, hX₀]; ring
    rw [e]
    have := abs_add_le (W₁ y - W₀ y) ((∫ u in (0 : ℝ)..y, τ₁ u) - ∫ u in (0 : ℝ)..y, τ₀ u)
    linarith [hdW y hy]
  -- (ii) the remainder of `E`
  have hEr : ∀ y ≥ (0 : ℝ), |exp (X₁ y) - exp (X₀ y) -
      δ * (exp (X₀ y) * (WD y + ∫ u in (0 : ℝ)..y, τD u))| ≤
      CE / (R₀ + y) ^ 2 * ((ΔW + NL) ^ 2 / 2 + εW + N) := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    set D := X₁ y - X₀ y with hD
    have e1 : exp (X₁ y) = exp (X₀ y) * exp D := by rw [← exp_add]; congr 1; rw [hD]; ring
    have e : exp (X₁ y) - exp (X₀ y) - δ * (exp (X₀ y) * (WD y + ∫ u in (0 : ℝ)..y, τD u)) =
        exp (X₀ y) * (exp D - 1 - D) + exp (X₀ y) * ((W₁ y - W₀ y - δ * WD y) +
          ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u))) := by
      rw [e1, hD]; simp only [hX₁, hX₀]; ring
    rw [e]
    have h1 : |exp (X₀ y) * (exp D - 1 - D)| ≤ CE / (R₀ + y) ^ 2 * ((ΔW + NL) ^ 2 / 2) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have h2 := abs_exp_sub_one_sub_le_max D
      have h3 : exp (X₀ y) * max 1 (exp D) ≤ CE / (R₀ + y) ^ 2 := by
        rcases le_total 1 (exp D) with h | h
        · rw [max_eq_right h, ← e1]; exact (hEb y hy).1
        · rw [max_eq_left h, mul_one]; exact (hEb y hy).2
      have h4 : D ^ 2 ≤ (ΔW + NL) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX y hy) 2
      calc exp (X₀ y) * |exp D - 1 - D| ≤ exp (X₀ y) * (max 1 (exp D) * D ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = exp (X₀ y) * max 1 (exp D) * (D ^ 2 / 2) := by ring
        _ ≤ CE / (R₀ + y) ^ 2 * ((ΔW + NL) ^ 2 / 2) :=
            mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    have h5 : |exp (X₀ y) * ((W₁ y - W₀ y - δ * WD y) +
        ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u)))| ≤
        CE / (R₀ + y) ^ 2 * (εW + N) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have h6 := abs_add_le (W₁ y - W₀ y - δ * WD y)
        ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u))
      exact mul_le_mul (hEb y hy).2 (by linarith [hrW y hy, hω y hy]) (abs_nonneg _)
        (by positivity)
    have := abs_add_le (exp (X₀ y) * (exp D - 1 - D)) (exp (X₀ y) * ((W₁ y - W₀ y - δ * WD y) +
      ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u))))
    have e2 : CE / (R₀ + y) ^ 2 * ((ΔW + NL) ^ 2 / 2 + εW + N) =
        CE / (R₀ + y) ^ 2 * ((ΔW + NL) ^ 2 / 2) + CE / (R₀ + y) ^ 2 * (εW + N) := by ring
    linarith
  -- (iii) the fuel remainder
  set Gr := hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW + 2 * CE * N / (ν * k₁)
    with hGr
  have hGr0 : 0 ≤ Gr := by rw [hGr]; unfold hotGr0; positivity
  have hρ : ∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y - δ * ρD y| ≤ Gr := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    have hkc : ContinuousOn (fun t => ρ₁ t + ρ₀ t + a₁ * (R₁ + t) / ν + δ * ρD t) (Ici y) :=
      (((hT.cρ₁.add hT.cρ₀).add
        (by fun_prop : Continuous fun t => a₁ * (R₁ + t) / ν).continuousOn).add
          (continuousOn_const.mul hcρD)).mono (Ici_subset_Ici.mpr hy)
    have hFc : ContinuousOn (fun t => δ ^ 2 * ρD t ^ 2 +
        δ * (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρD t +
        (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν - δ * ((aD * (R₀ + t) + a₀ * RD) / ν)) * ρ₀ t -
        ((exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν -
          δ * ((exp (X₀ t) * (WD t + ∫ u in (0 : ℝ)..t, τD u) - μD) / ν))) (Ici y) := by
      refine ContinuousOn.mono ?_ (Ici_subset_Ici.mpr hy)
      have c1 : Continuous fun t : ℝ => δ * (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) := by
        fun_prop
      have c2 : Continuous fun t : ℝ => a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν -
          δ * ((aD * (R₀ + t) + a₀ * RD) / ν) := by fun_prop
      refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_
      · exact continuousOn_const.mul (hcρD.pow 2)
      · exact c1.continuousOn.mul hcρD
      · exact c2.continuousOn.mul hT.cρ₀
      · exact (((hcX₁.rexp.sub continuousOn_const).div_const ν).sub
          ((hcX₀.rexp.sub continuousOn_const).div_const ν)).sub
          (continuousOn_const.mul (((hcX₀.rexp.mul (hC.hWD.add hcJD)).sub
            continuousOn_const).div_const ν))
    have hb := bdd_sol_le' (k := fun t => ρ₁ t + ρ₀ t + a₁ * (R₁ + t) / ν + δ * ρD t)
      (e := fun t => ρ₁ t - ρ₀ t - δ * ρD t) (y := y) (c := k₂ / 2) (B := Gρl + |δ| * Cρd)
      (G := Gr / (R₀ + y)) hkc (by positivity)
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have h1 := (hK t ht0).2
        have h2 : |δ * ρD t| ≤ k₂ / 2 := by
          rw [abs_mul]
          have h3 := hρd t ht0
          have h4 : Cρd / (R₀ + t) ≤ Cρd := div_le_self hCρd (by linarith)
          nlinarith [abs_nonneg δ]
        have h5 : k₂ ≤ k₂ * (R₀ + t) := le_mul_of_one_le_right hk₂.le (by linarith)
        have := neg_abs_le (δ * ρD t)
        linarith)
      hFc
      (fun t ht => hasDerivAt_riccati_rem (hT.hρ₁ t (hy.trans ht)) (hT.hρ₀ t (hy.trans ht))
        (hC.hρD t (hy.trans ht)))
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have hxt : 1 ≤ R₀ + t := by linarith
        have h1 := hGρl t ht0
        have h2 : |ρ₁ t - ρ₀ t| ≤ Gρl := by
          have : |ρ₁ t - ρ₀ t| ≤ (R₀ + t) * |ρ₁ t - ρ₀ t| :=
            le_mul_of_one_le_left (abs_nonneg _) hxt
          linarith
        have h3 : |δ * ρD t| ≤ |δ| * Cρd := by
          rw [abs_mul]
          have h4 := hρd t ht0
          have h5 : Cρd / (R₀ + t) ≤ Cρd := div_le_self hCρd hxt
          exact mul_le_mul_of_nonneg_left (h4.trans h5) (abs_nonneg _)
        have := abs_sub (ρ₁ t - ρ₀ t) (δ * ρD t)
        linarith)
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have hxt : 0 < R₀ + t := by linarith
        have hxt1 : 1 ≤ R₀ + t := by linarith
        have hxy : R₀ + y ≤ R₀ + t := by linarith
        obtain ⟨hK1, hK2⟩ := hK t ht0
        set k := ρ₁ t + ρ₀ t + a₁ * (R₁ + t) / ν + δ * ρD t with hk
        have hρDt := hρd t ht0
        have hδρ : |δ * ρD t| ≤ |δ| * Cρd / (R₀ + t) := by
          rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hρDt (abs_nonneg _)
        have hδρ1 : |δ| * Cρd / (R₀ + t) ≤ k₁ / 2 / (R₀ + t) :=
          div_le_div_of_nonneg_right hδk₁ hxt.le
        have hkA : k₁ / 2 / (R₀ + t) ≤ k := by
          have := neg_abs_le (δ * ρD t)
          have e : k₁ / (R₀ + t) = k₁ / 2 / (R₀ + t) + k₁ / 2 / (R₀ + t) := by ring
          linarith
        have hkB : k₂ / 2 * (R₀ + t) ≤ k := by
          have := neg_abs_le (δ * ρD t)
          have h1 : |δ| * Cρd / (R₀ + t) ≤ |δ| * Cρd := div_le_self (by positivity) hxt1
          have h2 : k₂ / 2 ≤ k₂ / 2 * (R₀ + t) := le_mul_of_one_le_right (by positivity) hxt1
          nlinarith
        have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkA
        have hkx1 : k₁ / (2 * (R₀ + t) ^ 2) ≤ k / (R₀ + t) := by
          have e : k₁ / (2 * (R₀ + t) ^ 2) = k₁ / 2 / (R₀ + t) / (R₀ + t) := by field_simp
          rw [e]; exact div_le_div_of_nonneg_right hkA hxt.le
        have hkx2 : k₂ / 2 ≤ k / (R₀ + t) := by rw [le_div_iff₀ hxt]; linarith
        -- the four terms
        have hR1t : R₁ + t ≤ 2 * (R₀ + t) := by have := (abs_le.mp hdR).2; linarith
        have hdh : |a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν| ≤ (2 * Δa + a₀ * ΔR) * (R₀ + t) / ν := by
          have e : a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν =
              ((a₁ - a₀) * (R₁ + t) + a₀ * (R₁ - R₀)) / ν := by ring
          rw [e, abs_div, abs_of_pos hν, div_le_div_iff_of_pos_right hν]
          have h1 := abs_add_le ((a₁ - a₀) * (R₁ + t)) (a₀ * (R₁ - R₀))
          rw [abs_mul, abs_mul, abs_of_pos ha₀, abs_of_pos (by linarith : (0 : ℝ) < R₁ + t)] at h1
          have h2 : |a₁ - a₀| * (R₁ + t) ≤ Δa * (2 * (R₀ + t)) :=
            mul_le_mul hda hR1t (by linarith) hΔa
          have h3 : a₀ * |R₁ - R₀| ≤ a₀ * ΔR * (R₀ + t) := by
            have := mul_le_mul_of_nonneg_left hdR ha₀.le
            nlinarith [mul_nonneg ha₀.le hΔR]
          nlinarith
        have tA : |δ ^ 2 * ρD t ^ 2| ≤ 2 * δ ^ 2 * Cρd ^ 2 / k₁ * (k / (R₀ + t)) := by
          rw [abs_of_nonneg (by positivity)]
          have h1 : ρD t ^ 2 ≤ (Cρd / (R₀ + t)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρDt 2
          have h2 : δ ^ 2 * ρD t ^ 2 ≤ δ ^ 2 * Cρd ^ 2 / (R₀ + t) ^ 2 := by
            rw [div_pow] at h1; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 := mul_le_mul_of_nonneg_left hkx1 (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2 * Cρd ^ 2 / k₁)
          have e : 2 * δ ^ 2 * Cρd ^ 2 / k₁ * (k₁ / (2 * (R₀ + t) ^ 2)) = δ ^ 2 * Cρd ^ 2 / (R₀ + t) ^ 2 := by
            field_simp
          linarith
        have tB : |δ * (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρD t| ≤
            2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂) * (k / (R₀ + t)) := by
          rw [abs_mul, abs_mul]
          have h1 : |δ| * |a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν| * |ρD t| ≤
              |δ| * ((2 * Δa + a₀ * ΔR) * (R₀ + t) / ν) * (Cρd / (R₀ + t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdh (abs_nonneg _)) hρDt (abs_nonneg _)
              (by positivity)
          have e1 : |δ| * ((2 * Δa + a₀ * ΔR) * (R₀ + t) / ν) * (Cρd / (R₀ + t)) =
              |δ| * (2 * Δa + a₀ * ΔR) * Cρd / ν := by field_simp
          have h2 := mul_le_mul_of_nonneg_left hkx2
            (by positivity : (0 : ℝ) ≤ 2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂))
          have e2 : 2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂) * (k₂ / 2) =
              |δ| * (2 * Δa + a₀ * ΔR) * Cρd / ν := by field_simp
          linarith
        have tC : |(a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν -
            δ * ((aD * (R₀ + t) + a₀ * RD) / ν)) * ρ₀ t| ≤
            2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂) * (k / (R₀ + t)) := by
          have e : a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν - δ * ((aD * (R₀ + t) + a₀ * RD) / ν) =
              (a₁ * (R₁ + t) - a₀ * (R₀ + t) - δ * (aD * (R₀ + t) + a₀ * RD)) / ν := by ring
          rw [e, abs_mul, abs_div, abs_of_pos hν]
          have h1 := abs_ax_rem (y := t) ha₀ hxt.le hra hrR hda hdR
          have h2 : |a₁ * (R₁ + t) - a₀ * (R₀ + t) - δ * (aD * (R₀ + t) + a₀ * RD)| / ν * |ρ₀ t| ≤
              (εa * (R₀ + t) + a₀ * εR + Δa * ΔR) / ν * (Cρ / (R₀ + t)) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 hν.le) (hρb t ht0) (abs_nonneg _)
              (by positivity)
          have h3 : (εa * (R₀ + t) + a₀ * εR + Δa * ΔR) / ν * (Cρ / (R₀ + t)) ≤
              (εa + a₀ * εR + Δa * ΔR) * Cρ / ν := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hν]
            have h4 : (a₀ * εR + Δa * ΔR) * Cρ ≤ (a₀ * εR + Δa * ΔR) * Cρ * (R₀ + t) :=
              le_mul_of_one_le_right (by positivity) hxt1
            nlinarith
          have h5 := mul_le_mul_of_nonneg_left hkx2
            (by positivity : (0 : ℝ) ≤ 2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂))
          have e2 : 2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂) * (k₂ / 2) =
              (εa + a₀ * εR + Δa * ΔR) * Cρ / ν := by field_simp
          linarith
        have tD : |(exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν -
            δ * ((exp (X₀ t) * (WD t + ∫ u in (0 : ℝ)..t, τD u) - μD) / ν)| ≤
            (2 * CE * ((ΔW + NL) ^ 2 / 2 + εW) / (ν * k₁) + 2 * εμ / (ν * k₂) +
              2 * CE * N / (ν * k₁)) * (k / (R₀ + t)) := by
          have e : (exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν -
              δ * ((exp (X₀ t) * (WD t + ∫ u in (0 : ℝ)..t, τD u) - μD) / ν) =
              (exp (X₁ t) - exp (X₀ t) - δ * (exp (X₀ t) * (WD t + ∫ u in (0 : ℝ)..t, τD u))) / ν -
                (μ₁ - μ₀ - δ * μD) / ν := by ring
          rw [e]
          have h1 := abs_sub ((exp (X₁ t) - exp (X₀ t) -
            δ * (exp (X₀ t) * (WD t + ∫ u in (0 : ℝ)..t, τD u))) / ν) ((μ₁ - μ₀ - δ * μD) / ν)
          rw [abs_div, abs_div, abs_of_pos hν] at h1
          have h2 := div_le_div_of_nonneg_right (hEr t ht0) hν.le
          have h3 := div_le_div_of_nonneg_right hrμ hν.le
          have h4 := mul_le_mul_of_nonneg_left hkx1
            (by positivity : (0 : ℝ) ≤ 2 * CE * ((ΔW + NL) ^ 2 / 2 + εW + N) / (ν * k₁))
          have e4 : 2 * CE * ((ΔW + NL) ^ 2 / 2 + εW + N) / (ν * k₁) * (k₁ / (2 * (R₀ + t) ^ 2)) =
              CE / (R₀ + t) ^ 2 * ((ΔW + NL) ^ 2 / 2 + εW + N) / ν := by field_simp
          have h5 := mul_le_mul_of_nonneg_left hkx2 (by positivity : (0 : ℝ) ≤ 2 * εμ / (ν * k₂))
          have e5 : 2 * εμ / (ν * k₂) * (k₂ / 2) = εμ / ν := by field_simp
          have e6 : (2 * CE * ((ΔW + NL) ^ 2 / 2 + εW) / (ν * k₁) + 2 * εμ / (ν * k₂) +
              2 * CE * N / (ν * k₁)) * (k / (R₀ + t)) =
              2 * CE * ((ΔW + NL) ^ 2 / 2 + εW + N) / (ν * k₁) * (k / (R₀ + t)) +
                2 * εμ / (ν * k₂) * (k / (R₀ + t)) := by ring
          linarith
        have hsum : (2 * δ ^ 2 * Cρd ^ 2 / k₁ + 2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂) +
            2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂) +
            (2 * CE * ((ΔW + NL) ^ 2 / 2 + εW) / (ν * k₁) + 2 * εμ / (ν * k₂) +
              2 * CE * N / (ν * k₁))) = Gr := by
          rw [hGr]; unfold hotGr0; ring
        have h6 : Gr * (k / (R₀ + t)) ≤ Gr / (R₀ + y) * k := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hxt hx]
          exact mul_le_mul_of_nonneg_left hxy (mul_nonneg hGr0 hk0.le)
        have h7 := abs_sub (δ ^ 2 * ρD t ^ 2 + δ * (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρD t +
          (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν - δ * ((aD * (R₀ + t) + a₀ * RD) / ν)) * ρ₀ t)
          ((exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν -
            δ * ((exp (X₀ t) * (WD t + ∫ u in (0 : ℝ)..t, τD u) - μD) / ν))
        have h8 := abs_add_le (δ ^ 2 * ρD t ^ 2 + δ * (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρD t)
          ((a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν - δ * ((aD * (R₀ + t) + a₀ * RD) / ν)) * ρ₀ t)
        have h9 := abs_add_le (δ ^ 2 * ρD t ^ 2) (δ * (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρD t)
        have e10 : Gr * (k / (R₀ + t)) = 2 * δ ^ 2 * Cρd ^ 2 / k₁ * (k / (R₀ + t)) +
            2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂) * (k / (R₀ + t)) +
            2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂) * (k / (R₀ + t)) +
            (2 * CE * ((ΔW + NL) ^ 2 / 2 + εW) / (ν * k₁) + 2 * εμ / (ν * k₂) +
              2 * CE * N / (ν * k₁)) * (k / (R₀ + t)) := by rw [← hsum]; ring
        linarith)
    rw [mul_comm, ← le_div_iff₀ hx]
    exact hb
  refine ⟨hρ, ?_⟩
  -- (iv) the reaction remainder
  set ML := ΔW + NL + Δl + Gρl / Λ with hML
  have hML0 : 0 ≤ ML := by rw [hML]; positivity
  have e1 : ∀ (X l I : ℝ), L * exp X * exp (l - I) = L * exp (X + (l - I)) := by
    intro X l I; rw [exp_add]; ring
  have hr : ∀ y ≥ (0 : ℝ),
      |L * exp (X₁ y) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) -
        L * exp (X₀ y) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) -
        δ * (L * exp (X₀ y) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
          (WD y + (∫ u in (0 : ℝ)..y, τD u) + lD - ∫ u in (0 : ℝ)..y, ρD u))| ≤
      (Cr₂ * ML ^ 2 / 2 + Cr * (εW + N + εl + Gr / Λ)) / (R₀ + y) := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    have hlog : 0 ≤ log ((R₀ + y) / R₀) := log_nonneg (by rw [le_div_iff₀ hR₀0]; linarith)
    have hΛl : 1 ≤ 1 + Λ * log ((R₀ + y) / R₀) := by nlinarith [mul_nonneg hΛ.le hlog]
    set Λ₁ := X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) with hΛ₁
    set Λ₀ := X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) with hΛ₀
    set Λd := WD y + (∫ u in (0 : ℝ)..y, τD u) + lD - ∫ u in (0 : ℝ)..y, ρD u with hΛd
    set D := Λ₁ - Λ₀ with hD
    have er : L * exp Λ₁ = L * exp Λ₀ * exp D := by
      rw [mul_assoc, ← exp_add]; congr 2; rw [hD]; ring
    rw [e1, e1]
    -- `|D| ≤ ML(1 + Λ log(x₀/R₀))`
    have hI : |(∫ u in (0 : ℝ)..y, ρ₁ u) - ∫ u in (0 : ℝ)..y, ρ₀ u| ≤
        Gρl * log ((R₀ + y) / R₀) := by
      rw [hint2 hT.cρ₁ hT.cρ₀ y hy]
      refine abs_integral_le_inv_shift hR₀0 hy (fun u hu => ?_)
      have h1 := hGρl u hu.1
      rw [le_div_iff₀ (by have : 0 < R₀ + u := by linarith [hu.1]
                          positivity)]
      linarith [mul_comm (R₀ + u) |ρ₁ u - ρ₀ u|]
    have hDb : |D| ≤ ML * (1 + Λ * log ((R₀ + y) / R₀)) := by
      have e : D = (X₁ y - X₀ y) + (l₁ - l₀) -
          ((∫ u in (0 : ℝ)..y, ρ₁ u) - ∫ u in (0 : ℝ)..y, ρ₀ u) := by
        rw [hD, hΛ₁, hΛ₀]; ring
      rw [e]
      have h1 := abs_sub ((X₁ y - X₀ y) + (l₁ - l₀))
        ((∫ u in (0 : ℝ)..y, ρ₁ u) - ∫ u in (0 : ℝ)..y, ρ₀ u)
      have h2 := abs_add_le (X₁ y - X₀ y) (l₁ - l₀)
      have h3 := hX y hy
      have h4 : ΔW + NL + Δl ≤ (ΔW + NL + Δl) * (1 + Λ * log ((R₀ + y) / R₀)) :=
        le_mul_of_one_le_right (by positivity) hΛl
      have h5 : Gρl * log ((R₀ + y) / R₀) ≤ Gρl / Λ * (1 + Λ * log ((R₀ + y) / R₀)) := by
        have e2 : Gρl / Λ * (1 + Λ * log ((R₀ + y) / R₀)) =
            Gρl / Λ + Gρl * log ((R₀ + y) / R₀) := by field_simp
        rw [e2]; linarith [div_nonneg hGρl0 hΛ.le]
      have e3 : ML * (1 + Λ * log ((R₀ + y) / R₀)) =
          (ΔW + NL + Δl) * (1 + Λ * log ((R₀ + y) / R₀)) +
            Gρl / Λ * (1 + Λ * log ((R₀ + y) / R₀)) := by rw [hML]; ring
      linarith
    -- the quadratic term
    have hq : |L * exp Λ₀ * (exp D - 1 - D)| ≤ Cr₂ * ML ^ 2 / 2 / (R₀ + y) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < L * exp Λ₀)]
      have h1 := abs_exp_sub_one_sub_le_max D
      have h2 : L * exp Λ₀ * max 1 (exp D) * (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 ≤
          Cr₂ / (R₀ + y) := by
        obtain ⟨hr1, hr0⟩ := hrb2 y hy
        rw [e1] at hr1 hr0
        rcases le_total 1 (exp D) with h | h
        · rw [max_eq_right h, ← er]; exact hr1
        · rw [max_eq_left h, mul_one]; exact hr0
      have h3 : D ^ 2 ≤ ML ^ 2 * (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDb 2
      have h4 : max 1 (exp D) * D ^ 2 / 2 ≤
          max 1 (exp D) * (ML ^ 2 * (1 + Λ * log ((R₀ + y) / R₀)) ^ 2) / 2 := by
        have := mul_le_mul_of_nonneg_left h3 (le_trans zero_le_one (le_max_left 1 (exp D)))
        linarith
      calc L * exp Λ₀ * |exp D - 1 - D| ≤ L * exp Λ₀ * (max 1 (exp D) * D ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ L * exp Λ₀ * (max 1 (exp D) * (ML ^ 2 * (1 + Λ * log ((R₀ + y) / R₀)) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = L * exp Λ₀ * max 1 (exp D) * (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 * (ML ^ 2 / 2) := by
            ring
        _ ≤ Cr₂ / (R₀ + y) * (ML ^ 2 / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = Cr₂ * ML ^ 2 / 2 / (R₀ + y) := by ring
    -- the linear term
    have hIr : |(∫ u in (0 : ℝ)..y, ρ₁ u) - (∫ u in (0 : ℝ)..y, ρ₀ u) -
        δ * (∫ u in (0 : ℝ)..y, ρD u)| ≤ Gr * log ((R₀ + y) / R₀) := by
      rw [hint3 hT.cρ₁ hT.cρ₀ hcρD y hy]
      refine abs_integral_le_inv_shift hR₀0 hy (fun u hu => ?_)
      have h1 := hρ u hu.1
      rw [le_div_iff₀ (by have : 0 < R₀ + u := by linarith [hu.1]
                          positivity)]
      linarith [mul_comm (R₀ + u) |ρ₁ u - ρ₀ u - δ * ρD u|]
    have hlin : |L * exp Λ₀ * (D - δ * Λd)| ≤ Cr * (εW + N + εl + Gr / Λ) / (R₀ + y) := by
      have e : D - δ * Λd = (W₁ y - W₀ y - δ * WD y) +
          ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u)) +
          (l₁ - l₀ - δ * lD) - ((∫ u in (0 : ℝ)..y, ρ₁ u) - (∫ u in (0 : ℝ)..y, ρ₀ u) -
            δ * (∫ u in (0 : ℝ)..y, ρD u)) := by
        rw [hD, hΛ₁, hΛ₀, hΛd]; simp only [hX₁, hX₀]; ring
      have h1 : |D - δ * Λd| ≤ (εW + N + εl + Gr / Λ) * (1 + Λ * log ((R₀ + y) / R₀)) := by
        rw [e]
        have h2 := abs_sub ((W₁ y - W₀ y - δ * WD y) +
          ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u)) +
          (l₁ - l₀ - δ * lD)) ((∫ u in (0 : ℝ)..y, ρ₁ u) - (∫ u in (0 : ℝ)..y, ρ₀ u) -
            δ * (∫ u in (0 : ℝ)..y, ρD u))
        have h3 := abs_add_le ((W₁ y - W₀ y - δ * WD y) +
          ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u)))
          (l₁ - l₀ - δ * lD)
        have h4 := abs_add_le (W₁ y - W₀ y - δ * WD y)
          ((∫ u in (0 : ℝ)..y, τ₁ u) - (∫ u in (0 : ℝ)..y, τ₀ u) - δ * (∫ u in (0 : ℝ)..y, τD u))
        have h5 : εW + N + εl ≤ (εW + N + εl) * (1 + Λ * log ((R₀ + y) / R₀)) :=
          le_mul_of_one_le_right (by positivity) hΛl
        have h6 : Gr * log ((R₀ + y) / R₀) ≤ Gr / Λ * (1 + Λ * log ((R₀ + y) / R₀)) := by
          have e2 : Gr / Λ * (1 + Λ * log ((R₀ + y) / R₀)) =
              Gr / Λ + Gr * log ((R₀ + y) / R₀) := by field_simp
          rw [e2]; linarith [div_nonneg hGr0 hΛ.le]
        have e3 : (εW + N + εl + Gr / Λ) * (1 + Λ * log ((R₀ + y) / R₀)) =
            (εW + N + εl) * (1 + Λ * log ((R₀ + y) / R₀)) +
              Gr / Λ * (1 + Λ * log ((R₀ + y) / R₀)) := by ring
        linarith [hrW y hy, hω y hy, hIr]
      have h7 := hrb y hy
      rw [e1] at h7
      rw [abs_mul, abs_of_pos (by positivity : 0 < L * exp Λ₀)]
      calc L * exp Λ₀ * |D - δ * Λd| ≤
            L * exp Λ₀ * ((εW + N + εl + Gr / Λ) * (1 + Λ * log ((R₀ + y) / R₀))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L * exp Λ₀ * (1 + Λ * log ((R₀ + y) / R₀)) * (εW + N + εl + Gr / Λ) := by ring
        _ ≤ Cr / (R₀ + y) * (εW + N + εl + Gr / Λ) :=
            mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = Cr * (εW + N + εl + Gr / Λ) / (R₀ + y) := by ring
    have e : L * exp Λ₁ - L * exp Λ₀ - δ * (L * exp Λ₀ * Λd) =
        L * exp Λ₀ * (exp D - 1 - D) + L * exp Λ₀ * (D - δ * Λd) := by rw [er]; ring
    rw [e]
    have := abs_add_le (L * exp Λ₀ * (exp D - 1 - D)) (L * exp Λ₀ * (D - δ * Λd))
    have e2 : (Cr₂ * ML ^ 2 / 2 + Cr * (εW + N + εl + Gr / Λ)) / (R₀ + y) =
        Cr₂ * ML ^ 2 / 2 / (R₀ + y) + Cr * (εW + N + εl + Gr / Λ) / (R₀ + y) := by ring
    linarith
  -- (v) the temperature remainder
  intro y hy
  have hx : 0 < R₀ + y := by linarith
  set B := |δ| * (2 * Δa + a₀ * ΔR) * Cτd + (εa + a₀ * εR + Δa * ΔR) * δτ +
    (Cr₂ * ML ^ 2 / 2 + Cr * (εW + N + εl + Gr / Λ)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hτc0 : ContinuousOn (fun t => a₁ * (R₁ + t)) (Ici y) :=
    (by fun_prop : Continuous fun t => a₁ * (R₁ + t)).continuousOn
  have hFc : ContinuousOn (fun t => δ * (a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τD t +
      (a₁ * (R₁ + t) - a₀ * (R₀ + t) - δ * (aD * (R₀ + t) + a₀ * RD)) * τ₀ t -
      (L * exp (X₁ t) * exp (l₁ - ∫ u in (0 : ℝ)..t, ρ₁ u) -
        L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) -
        δ * (L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
          (WD t + (∫ u in (0 : ℝ)..t, τD u) + lD - ∫ u in (0 : ℝ)..t, ρD u)))) (Ici y) := by
    refine ContinuousOn.mono ?_ (Ici_subset_Ici.mpr hy)
    have c1 : Continuous fun t : ℝ => δ * (a₁ * (R₁ + t) - a₀ * (R₀ + t)) := by fun_prop
    have c2 : Continuous fun t : ℝ => a₁ * (R₁ + t) - a₀ * (R₀ + t) -
        δ * (aD * (R₀ + t) + a₀ * RD) := by fun_prop
    have r1 : ContinuousOn (fun t => L * exp (X₁ t) * exp (l₁ - ∫ u in (0 : ℝ)..t, ρ₁ u)) (Ici 0) :=
      (continuousOn_const.mul hcX₁.rexp).mul (continuousOn_const.sub hcI₁).rexp
    have r0 : ContinuousOn (fun t => L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u)) (Ici 0) :=
      (continuousOn_const.mul hcX₀.rexp).mul (continuousOn_const.sub hcI₀).rexp
    exact ((c1.continuousOn.mul hcτD).add (c2.continuousOn.mul hT.cτ₀)).sub
      ((r1.sub r0).sub (continuousOn_const.mul (r0.mul
        (((hC.hWD.add hcJD).add continuousOn_const).sub hcID))))
  have hb := bdd_sol_le' (k := fun t => a₁ * (R₁ + t)) (e := fun t => τ₁ t - τ₀ t - δ * τD t)
    (y := y) (c := a₁) (B := NL + |δ| * Cτd) (G := 2 * B / (a₁ * (R₀ + y) ^ 2)) hτc0 ha₁
    (fun t ht => le_mul_of_one_le_right ha₁.le (by linarith [hy.trans ht]))
    hFc
    (fun t ht => hasDerivAt_linear_rem (hT.hτ₁ t (hy.trans ht)) (hT.hτ₀ t (hy.trans ht))
      (hC.hτD t (hy.trans ht)))
    (fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := hy.trans ht
      have hxt1 : 1 ≤ R₀ + t := by linarith
      have h1 := hNL t ht0
      have h2 : |τ₁ t - τ₀ t| ≤ NL := by
        have h3 : 1 ≤ (R₀ + t) ^ 2 := by nlinarith
        nlinarith [abs_nonneg (τ₁ t - τ₀ t)]
      have h3 : |δ * τD t| ≤ |δ| * Cτd := by
        rw [abs_mul]
        have h4 := hτd t ht0
        have h5 : Cτd / (R₀ + t) ^ 2 ≤ Cτd := div_le_self hCτd (by nlinarith)
        exact mul_le_mul_of_nonneg_left (h4.trans h5) (abs_nonneg _)
      have := abs_sub (τ₁ t - τ₀ t) (δ * τD t)
      linarith)
    (fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := hy.trans ht
      have hxt : 0 < R₀ + t := by linarith
      have hxt1 : 1 ≤ R₀ + t := by linarith
      have hR1t : R₁ + t ≤ 2 * (R₀ + t) := by have := (abs_le.mp hdR).2; linarith
      have hdk : |a₁ * (R₁ + t) - a₀ * (R₀ + t)| ≤ 2 * Δa * (R₀ + t) + a₀ * ΔR := by
        have e : a₁ * (R₁ + t) - a₀ * (R₀ + t) = (a₁ - a₀) * (R₁ + t) + a₀ * (R₁ - R₀) := by ring
        rw [e]
        have h1 := abs_add_le ((a₁ - a₀) * (R₁ + t)) (a₀ * (R₁ - R₀))
        rw [abs_mul, abs_mul, abs_of_pos ha₀, abs_of_pos (by linarith : (0 : ℝ) < R₁ + t)] at h1
        have h2 : |a₁ - a₀| * (R₁ + t) ≤ Δa * (2 * (R₀ + t)) :=
          mul_le_mul hda hR1t (by linarith) hΔa
        have h3 : a₀ * |R₁ - R₀| ≤ a₀ * ΔR := mul_le_mul_of_nonneg_left hdR ha₀.le
        linarith
      have tA : |δ * (a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τD t| ≤
          |δ| * (2 * Δa + a₀ * ΔR) * Cτd / (R₀ + t) := by
        rw [abs_mul, abs_mul]
        have h1 := hτd t ht0
        calc |δ| * |a₁ * (R₁ + t) - a₀ * (R₀ + t)| * |τD t| ≤
              |δ| * (2 * Δa * (R₀ + t) + a₀ * ΔR) * (Cτd / (R₀ + t) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdk (abs_nonneg _)) h1 (abs_nonneg _)
                (by positivity)
          _ ≤ |δ| * (2 * Δa + a₀ * ΔR) * Cτd / (R₀ + t) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxt]
              have h3 : |δ| * (a₀ * ΔR) * Cτd ≤ |δ| * (a₀ * ΔR) * Cτd * (R₀ + t) :=
                le_mul_of_one_le_right (by positivity) hxt1
              have e : (R₀ + t) ^ 2 = (R₀ + t) * (R₀ + t) := by ring
              rw [e]
              nlinarith [mul_nonneg (mul_nonneg (abs_nonneg δ) (mul_nonneg ha₀.le hΔR)) hCτd,
                mul_nonneg (mul_nonneg (abs_nonneg δ) hΔa) hCτd]
      have tB : |(a₁ * (R₁ + t) - a₀ * (R₀ + t) - δ * (aD * (R₀ + t) + a₀ * RD)) * τ₀ t| ≤
          (εa + a₀ * εR + Δa * ΔR) * δτ / (R₀ + t) := by
        rw [abs_mul]
        have h1 := abs_ax_rem (y := t) ha₀ hxt.le hra hrR hda hdR
        calc _ ≤ (εa * (R₀ + t) + a₀ * εR + Δa * ΔR) * (δτ / (R₀ + t) ^ 2) :=
              mul_le_mul h1 (hτb t ht0) (abs_nonneg _) (by positivity)
          _ ≤ (εa + a₀ * εR + Δa * ΔR) * δτ / (R₀ + t) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxt]
              have h3 : (a₀ * εR + Δa * ΔR) * δτ ≤ (a₀ * εR + Δa * ΔR) * δτ * (R₀ + t) :=
                le_mul_of_one_le_right (by positivity) hxt1
              have e : (R₀ + t) ^ 2 = (R₀ + t) * (R₀ + t) := by ring
              rw [e]
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a₀ * εR + Δa * ΔR) hδτ,
                mul_nonneg hεa hδτ]
      have tC := hr t ht0
      have h4 := abs_sub (δ * (a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τD t +
        (a₁ * (R₁ + t) - a₀ * (R₀ + t) - δ * (aD * (R₀ + t) + a₀ * RD)) * τ₀ t)
        (L * exp (X₁ t) * exp (l₁ - ∫ u in (0 : ℝ)..t, ρ₁ u) -
          L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) -
          δ * (L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u) *
            (WD t + (∫ u in (0 : ℝ)..t, τD u) + lD - ∫ u in (0 : ℝ)..t, ρD u)))
      have h5 := abs_add_le (δ * (a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τD t)
        ((a₁ * (R₁ + t) - a₀ * (R₀ + t) - δ * (aD * (R₀ + t) + a₀ * RD)) * τ₀ t)
      have h6 : |δ| * (2 * Δa + a₀ * ΔR) * Cτd / (R₀ + t) +
          (εa + a₀ * εR + Δa * ΔR) * δτ / (R₀ + t) +
          (Cr₂ * ML ^ 2 / 2 + Cr * (εW + N + εl + Gr / Λ)) / (R₀ + t) = B / (R₀ + t) := by
        rw [hB]; ring
      have h7 : B / (R₀ + t) ≤ 2 * B / (a₁ * (R₀ + y) ^ 2) * (a₁ * (R₁ + t)) := by
        have hxy : R₀ + y ≤ R₀ + t := by linarith
        have e : 2 * B / (a₁ * (R₀ + y) ^ 2) * (a₁ * (R₁ + t)) =
            2 * B * (R₁ + t) / (R₀ + y) ^ 2 := by field_simp
        rw [e, div_le_div_iff₀ hxt (by positivity)]
        have h8 : (R₀ + y) ^ 2 ≤ (R₀ + t) * (R₀ + y) := by nlinarith
        have h9 : (R₀ + t) * (R₀ + y) ≤ (R₀ + t) * (2 * (R₁ + t)) := by
          apply mul_le_mul_of_nonneg_left _ hxt.le
          have := (abs_le.mp hdR).1; linarith
        nlinarith [mul_nonneg hB0 (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)]
      linarith)
  have h1 : (R₀ + y) ^ 2 * |τ₁ y - τ₀ y - δ * τD y| ≤ 2 * B / a₁ := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
    have e : (R₀ + y) ^ 2 * (2 * B / (a₁ * (R₀ + y) ^ 2)) = 2 * B / a₁ := by field_simp
    linarith
  have e2 : 2 * B / a₁ = hotAr0 a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW ML
      (hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW) +
      2 * Cr / a₁ * (1 + 2 * CE / (ν * k₁ * Λ)) * N := by
    rw [hB, hGr]; unfold hotAr0; field_simp; ring
  linarith

/-- **The remainder estimate** (`HotTwo.rem`): the remainders `e^τ = τ₁ - τ₀ - δτD` and
`e^ρ = ρ₁ - ρ₀ - δρD` are bounded by the remainders of the data and squares of first differences:
`x₀²|e^τ| ≤ 2A_r`, `x₀|e^ρ| ≤ G_r + 4C_E A_r/(νk₁)`, when `(2C_r/a₁)(1 + 2C_E/(νk₁Λ)) ≤ 1/2`. -/
theorem rem (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀)
    (hC : HotCand ν L a₀ R₀ μ₀ l₀ aD RD μD lD W₀ WD ρ₀ τ₀ ρD τD)
    {k₁ k₂ Cρ δτ CE Cr Cr₂ Λ Cρd Cτd δ Δa ΔR Δl ΔW NL Gρl εa εR εμ εl εW : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hΛ : 0 < Λ) (hCE : 0 ≤ CE) (hCr : 0 ≤ Cr) (hCr₂ : 0 ≤ Cr₂)
    (hδτ : 0 ≤ δτ) (hCρ : 0 ≤ Cρ) (hCρd : 0 ≤ Cρd) (hCτd : 0 ≤ Cτd)
    (hK : ∀ y ≥ (0 : ℝ), k₁ / (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν ∧
      k₂ * (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν)
    (hρb : ∀ y ≥ (0 : ℝ), |ρ₀ y| ≤ Cρ / (R₀ + y))
    (hτb : ∀ y ≥ (0 : ℝ), |τ₀ y| ≤ δτ / (R₀ + y) ^ 2)
    (hEb : ∀ y ≥ (0 : ℝ), exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) ≤ CE / (R₀ + y) ^ 2 ∧
      exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) ≤ CE / (R₀ + y) ^ 2)
    (hrb : ∀ y ≥ (0 : ℝ),
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y))
    (hrb2 : ∀ y ≥ (0 : ℝ),
      L * exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 ≤ Cr₂ / (R₀ + y) ∧
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ^ 2 ≤ Cr₂ / (R₀ + y))
    (hda : |a₁ - a₀| ≤ Δa) (hdR : |R₁ - R₀| ≤ ΔR) (hdR2 : ΔR ≤ 1 / 2)
    (hdl : |l₁ - l₀| ≤ Δl) (hdW : ∀ y ≥ (0 : ℝ), |W₁ y - W₀ y| ≤ ΔW)
    (hNL : ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤ NL)
    (hGρl : ∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y| ≤ Gρl)
    (hra : |a₁ - a₀ - δ * aD| ≤ εa) (hrR : |R₁ - R₀ - δ * RD| ≤ εR)
    (hrμ : |μ₁ - μ₀ - δ * μD| ≤ εμ) (hrl : |l₁ - l₀ - δ * lD| ≤ εl)
    (hrW : ∀ y ≥ (0 : ℝ), |W₁ y - W₀ y - δ * WD y| ≤ εW)
    (hρd : ∀ y ≥ (0 : ℝ), |ρD y| ≤ Cρd / (R₀ + y))
    (hτd : ∀ y ≥ (0 : ℝ), |τD y| ≤ Cτd / (R₀ + y) ^ 2)
    (hδk₁ : |δ| * Cρd ≤ k₁ / 2) (hδk₂ : |δ| * Cρd ≤ k₂ / 2)
    (hκr : 2 * Cr / a₁ * (1 + 2 * CE / (ν * k₁ * Λ)) ≤ 1 / 2) :
    (∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y - δ * τD y| ≤
      2 * hotAr0 a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW (ΔW + NL + Δl + Gρl / Λ)
        (hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW)) ∧
    ∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y - δ * ρD y| ≤
      hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW +
        2 * CE * (2 * hotAr0 a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW (ΔW + NL + Δl + Gρl / Λ)
          (hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW)) / (ν * k₁) := by
  have hν := hT.hν
  have ha₁ := hT.ha₁
  have ha₀ := hT.ha₀
  have hR₀ := hT.hR₀
  have hΔa : 0 ≤ Δa := le_trans (abs_nonneg _) hda
  have hΔR : 0 ≤ ΔR := le_trans (abs_nonneg _) hdR
  have hεa : 0 ≤ εa := le_trans (abs_nonneg _) hra
  have hεR : 0 ≤ εR := le_trans (abs_nonneg _) hrR
  have hεμ : 0 ≤ εμ := le_trans (abs_nonneg _) hrμ
  have hεl : 0 ≤ εl := le_trans (abs_nonneg _) hrl
  have hεW : 0 ≤ εW := le_trans (abs_nonneg _) (hrW 0 le_rfl)
  set Gr0 := hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW with hGr0
  set Ar := hotAr0 a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW (ΔW + NL + Δl + Gρl / Λ) Gr0
    with hAr
  have hGr00 : 0 ≤ Gr0 := by rw [hGr0]; unfold hotGr0; positivity
  have hAr0 : 0 ≤ Ar := by rw [hAr]; unfold hotAr0; positivity
  set κ := 2 * Cr / a₁ * (1 + 2 * CE / (ν * k₁ * Λ)) with hκdef
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  set P : ℝ → Prop := fun N => ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y - δ * τD y| ≤ N
    with hP
  have hmono : ∀ N N', N ≤ N' → P N → P N' := fun N N' h hN y hy => (hN y hy).trans h
  have h0 : P (NL + |δ| * Cτd) := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    have h1 := hNL y hy
    have h2 : (R₀ + y) ^ 2 * |δ * τD y| ≤ |δ| * Cτd := by
      rw [abs_mul]
      have h3 := mul_le_mul_of_nonneg_left (hτd y hy) (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
      have e : (R₀ + y) ^ 2 * (Cτd / (R₀ + y) ^ 2) = Cτd := by field_simp
      rw [e] at h3
      nlinarith [abs_nonneg δ]
    have h3 := abs_sub (τ₁ y - τ₀ y) (δ * τD y)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
    nlinarith
  have hstep : ∀ N, P N → P (Ar + κ * N) := fun N hN =>
    (hT.rem_step hC hk₁ hk₂ hΛ hCE hCr hCr₂ hδτ hCρ hCρd hCτd hK hρb hτb hEb hrb hrb2 hda hdR
      hdR2 hdl hdW hNL hGρl hra hrR hrμ hrl hrW hρd hτd hδk₁ hδk₂ hN).2
  have hall : ∀ ε > 0, P (Ar / (1 - κ) + ε) := fun ε hε =>
    absorb hmono h0 hstep hκ0 (by linarith) hε
  have hfin : P (2 * Ar) := by
    intro y hy
    have h1 : Ar / (1 - κ) ≤ 2 * Ar := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hall ε hε y hy
    linarith
  exact ⟨hfin, (hT.rem_step hC hk₁ hk₂ hΛ hCE hCr hCr₂ hδτ hCρ hCρd hCτd hK hρb hτb hEb hrb hrb2
    hda hdR hdR2 hdl hdW hNL hGρl hra hrR hrμ hrl hrW hρd hτd hδk₁ hδk₂ hfin).1⟩

end HotTwo

end ThermoBlowup
