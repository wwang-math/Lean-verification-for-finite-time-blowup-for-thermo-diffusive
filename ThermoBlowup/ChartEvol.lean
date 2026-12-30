import ThermoBlowup.DynCutIdentity
import ThermoBlowup.DynStmtR3
import ThermoBlowup.TermHot

/-!
# The localized equation at a chart state

`aug_dir`: at any chart state `z = (β, K, h, k, τ)` with a field `(F, T)` that satisfies the physical equations at the
time `τ` (also at `τ = 0`), the derivative of `U = χ(λx)Z + bF_a` in the direction `(Φ_β, Φ_K, η, κ, Φ_τ)` of the chart
variables is `(𝓛_β + ε)U + 𝒢`, where the source `𝒢` contains the phase velocity `η` only through `c = 2ab − η` and
`2bηF_a`. No trajectory is needed; this is the derivative along the chart vector field of `rc9:local`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.DynCold

/-- The curve with constant velocity through a chart state. -/
def lineT (z : ChartState) (dβ dK dh dk dτ : ℝ) : ChartTraj :=
  ⟨fun t => z.β + t * dβ, fun t => z.K + t * dK, fun t => z.h + t * dh, fun t => z.k + t * dk, fun t => z.τ + t * dτ⟩

lemma lineT_zero (z : ChartState) (dβ dK dh dk dτ : ℝ) : (lineT z dβ dK dh dk dτ).state 0 = z := by
  unfold lineT ChartTraj.state
  simp only [zero_mul, add_zero]

section Defs

variable (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (z : ChartState)

/-- The part of the source that contains neither `c` nor `F_a`: `𝒩_exp(V) + χℒ_h(V) + e(F₀ − Ṡ) − μV_u + ℐ⁰_cut`, fuel. -/
noncomputable def brU (x : ℝ) : ℝ :=
  nonlinExpOnlyU ν z.β (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x +
    χ (z.lam ρ * x) * lawRemLhU ν ρ z (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x +
    z.speedE ν ρ * (refF0U ν z.β x - refSdotU ν z.β x) - z.mu ν * z.cutVu ν ρ χ F x +
    (-(ν * (z.lam ρ ^ 2 * deriv (deriv χ) (z.lam ρ * x) * z.rawZu ν ρ F x +
        2 * z.lam ρ * deriv χ (z.lam ρ * x) * deriv (z.rawZu ν ρ F) x)) +
      (χ (z.lam ρ * x) * nonlinExpOnlyU ν z.β (z.rawZu ν ρ F) (z.rawZv ν ρ T) x -
        nonlinExpOnlyU ν z.β (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x) +
      χ (z.lam ρ * x) * (lawRemLhU ν ρ z (z.rawZu ν ρ F) (z.rawZv ν ρ T) x -
        lawRemLhU ν ρ z (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x) -
      (1 - χ (z.lam ρ * x)) * (2 * z.mu ν * z.b * refF0U ν z.β x +
        z.speedE ν ρ * (refF0U ν z.β x - refSdotU ν z.β x)))

/-- The same for the temperature. -/
noncomputable def brV (x : ℝ) : ℝ :=
  nonlinExpOnlyV ν z.β (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x +
    χ (z.lam ρ * x) * lawRemLhV ν ρ z (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x +
    z.eps ν ρ * z.yh ν x - z.speedE ν ρ * refSdotV ν z.β x +
    (-(z.lam ρ ^ 2 * deriv (deriv χ) (z.lam ρ * x) * z.rawZv ν ρ T x +
        2 * z.lam ρ * deriv χ (z.lam ρ * x) * deriv (z.rawZv ν ρ T) x) +
      (χ (z.lam ρ * x) * nonlinExpOnlyV ν z.β (z.rawZu ν ρ F) (z.rawZv ν ρ T) x -
        nonlinExpOnlyV ν z.β (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x) +
      χ (z.lam ρ * x) * (lawRemLhV ν ρ z (z.rawZu ν ρ F) (z.rawZv ν ρ T) x -
        lawRemLhV ν ρ z (z.cutVu ν ρ χ F) (z.cutVv ν ρ χ T) x) -
      (1 - χ (z.lam ρ * x)) * (z.eps ν ρ * z.yh ν x - z.speedE ν ρ * refSdotV ν z.β x))

/-- The source at a chart state for the phase velocity `η`, fuel (`c = 2ab − η`). -/
noncomputable def srcU (η x : ℝ) : ℝ :=
  (2 * refA ν z.β * z.b - η) * Dyn.dilOp (z.cutVu ν ρ χ F) x + brU ν ρ χ F T z x +
    z.b * z.speedE ν ρ * refFaDotU ν z.β x + z.b * (2 * η - z.eps ν ρ) * refFaU ν z.β x -
    (2 * refA ν z.β * z.b - η) * ((1 - χ (z.lam ρ * x)) * refFaU ν z.β x)

/-- The source at a chart state for the phase velocity `η`, temperature. -/
noncomputable def srcV (η x : ℝ) : ℝ :=
  (2 * refA ν z.β * z.b - η) * Dyn.dilOp (z.cutVv ν ρ χ T) x + brV ν ρ χ F T z x +
    z.b * z.speedE ν ρ * refFaDotV ν z.β x + z.b * (2 * η - z.eps ν ρ) * refFaV ν z.β x -
    (2 * refA ν z.β * z.b - η) * ((1 - χ (z.lam ρ * x)) * refFaV ν z.β x)

end Defs

/-! ### Algebra -/

/-- The raw fuel equation at a point. -/
lemma raw_algebra_u {ν a μ e ε b c A lam x q F Ft FX FXX R f f' f2 fdot E X : ℝ}
    (hA : A = 1 + 2 * b) (hε : ε = e + A * μ) (hPDE : Ft = ν * FXX - F * R) (hEX : lam ^ 2 * R = E * X)
    (hode : ν * f2 = a * x * f' - (μ - E) * f) :
    ε * q * ν * F + q * ν * (Ft * lam ^ 2 + FX * (-((a + c) * lam) * x)) - e * fdot =
      ν * (q * ν * lam ^ 2 * FXX - f2) - (a + c) * x * (q * ν * lam * FX - f') + ε * (q * ν * F - f) +
        e * (f - fdot) + 2 * μ * b * f + c * -(x * f') - E * ((f + (q * ν * F - f)) * X - f) := by
  subst hA hε hPDE
  linear_combination (-(q * ν * F)) * hEX + hode

/-- The raw temperature equation at a point. -/
lemma raw_algebra_v {ν νi a e ε c lam x q T Tt TX TXX F R w' w2 wdot E X f w Wh Θ Θs Ws η : ℝ}
    (hν : νi * ν = 1) (hPDE : Tt = TXX + F * R) (hEX : lam ^ 2 * R = E * X)
    (hode : w2 = a * x * w' - νi * E * f + 2 * a) (hWΘ : Ws + 2 * η - q * Θs = -2 * (a + c)) :
    ε * q * (T - Θ) + q * (Tt * lam ^ 2 + TX * (-((a + c) * lam) * x) - Θs) - e * wdot + (Ws + 2 * η) =
      (q * lam ^ 2 * TXX - w2) - (a + c) * x * (q * lam * TX - w') + ε * (q * (T - Θ) - w + Wh) +
        c * (-(x * w') - 2) + ε * (w - Wh) - e * wdot +
        νi * (E * ((f + (q * ν * F - f)) * X - f)) := by
  subst hPDE
  linear_combination (q * F) * hEX + hode + hWΘ - (q * F * E * X) * hν

set_option maxHeartbeats 1600000 in
/-- **The localized equation at a chart state.** -/
theorem aug_dir {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
      ∀ {F T : ℝ → ℝ → ℝ} {Ft FXX Tt TXX : ℝ} {FX TX : ℝ → ℝ} (z : ChartState) (η κ x : ℝ), 0 ≤ x →
      β₁ ≤ z.β → 0 < z.K → 2 * calWdot z.β ≤ pExp ρ * chartB ρ z.β z.K →
      HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2) (Ft • ContinuousLinearMap.fst ℝ ℝ ℝ +
        FX (z.lam ρ * x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z.τ, z.lam ρ * x) →
      (∀ Y, HasDerivAt (F z.τ) (FX Y) Y) → HasDerivAt FX FXX (z.lam ρ * x) →
      Ft = ν * FXX - F z.τ (z.lam ρ * x) * expPow ρ (T z.τ (z.lam ρ * x)) →
      HasFDerivAt (fun q : ℝ × ℝ => T q.1 q.2) (Tt • ContinuousLinearMap.fst ℝ ℝ ℝ +
        TX (z.lam ρ * x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z.τ, z.lam ρ * x) →
      (∀ Y, HasDerivAt (T z.τ) (TX Y) Y) → HasDerivAt TX TXX (z.lam ρ * x) →
      Tt = TXX + F z.τ (z.lam ρ * x) * expPow ρ (T z.τ (z.lam ρ * x)) →
      HasDerivAt (fun t => ((lineT z (z.phiBeta ν ρ) (z.phiK ν) η κ (z.phiTau ρ)).state t).augUu ν ρ χ F x)
          (linOpPtU ν z.β (z.augUu ν ρ χ F) (z.augUv ν ρ χ T) x + z.eps ν ρ * z.augUu ν ρ χ F x +
            srcU ν ρ χ F T z η x) 0 ∧
        HasDerivAt (fun t => ((lineT z (z.phiBeta ν ρ) (z.phiK ν) η κ (z.phiTau ρ)).state t).augUv ν ρ χ T x)
          (linOpPtV ν z.β (z.augUu ν ρ χ F) (z.augUv ν ρ χ T) x + z.eps ν ρ * z.augUv ν ρ χ T x +
            srcV ν ρ χ F T z η x) 0 := by
  obtain ⟨βp, hprof⟩ := profile_derivs
  obtain ⟨βd, hdiff⟩ := refFa_param_differentiable
  obtain ⟨βf, -, hfv⟩ := fuel_value_param canonColdFamily
  obtain ⟨βw, -, hwv⟩ := thermal_value_param canonColdFamily
  refine ⟨max (max βp βd) (max (max βf βw) 2), lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro ν hν χ hχ F T Ft FXX Tt TXX FX TX z η κ x hx hβ hK hBW hFd hFX hFXX hpF hTd hTX hTXX hpT
  simp only [max_le_iff] at hβ
  obtain ⟨⟨bp, bd⟩, ⟨bf, bw⟩, b2⟩ := hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβ1 : 1 < z.β := by linarith
  have hβ0 : 0 < z.β := by linarith
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨y, hy⟩ : ∃ y, y = lineT z (z.phiBeta ν ρ) (z.phiK ν) η κ (z.phiTau ρ) := ⟨_, rfl⟩
  have hz : y.state 0 = z := by rw [hy]; exact lineT_zero z _ _ _ _ _
  have e0β : y.β 0 = z.β := by rw [← hz]; rfl
  have e0K : y.K 0 = z.K := by rw [← hz]; rfl
  have e0h : y.h 0 = z.h := by rw [← hz]; rfl
  have e0τ : y.τ 0 = z.τ := by rw [← hz]; rfl
  have lin : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have dβ : HasDerivAt y.β (z.phiBeta ν ρ) 0 := by rw [hy]; exact lin _ _
  have dK : HasDerivAt y.K (z.phiK ν) 0 := by rw [hy]; exact lin _ _
  have dh : HasDerivAt y.h η 0 := by rw [hy]; exact lin _ _
  have dτ : HasDerivAt y.τ (z.lam ρ ^ 2) 0 := by rw [hy]; exact lin _ _
  rw [← hy]
  -- the chart scalars
  obtain ⟨hq, hlam, ⟨Θs, hΘ⟩, ⟨Ws, hW⟩⟩ := chart_derivs (ν := ν) hρ y (s := 0) (hs := η) (by rw [e0β]; exact hβ1)
    (by rw [e0K]; exact hK) (by rw [e0β, e0K]; exact hBW) (by rw [hz]; exact dβ) (by rw [hz]; exact dK) dh
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * refA ν z.β * z.b - η := ⟨_, rfl⟩
  have dq : HasDerivAt (fun t => (y.state t).q) (z.eps ν ρ * z.q) 0 := by
    have h := hq; rw [hz, e0β, e0K] at h; exact h
  have dl : HasDerivAt (fun t => (y.state t).lam ρ) (-((refA ν z.β + c) * z.lam ρ)) 0 := by
    have h := hlam; rw [hz, e0β, e0K, e0h] at h; rw [hc]; exact h
  have dΘ : HasDerivAt (fun t => (y.state t).Theta ρ) Θs 0 := hΘ
  have dW : HasDerivAt (fun t => (y.state t).Wh) (Ws + 2 * η) 0 := hW.add (dh.const_mul 2)
  have db : HasDerivAt (fun t => (y.state t).b) (Real.exp (2 * z.h) * η) 0 := by
    have h1 := (dh.const_mul 2).exp
    have h2 := (h1.sub_const 1).div_const 2
    rw [e0h] at h2
    exact h2.congr_deriv (by ring)
  have hA : Real.exp (2 * z.h) = 1 + 2 * z.b := by unfold ChartState.b; ring
  have hsE : √(profEvalE ν z.β x) * √(profEvalE ν z.β x) = profEvalE ν z.β x :=
    Real.mul_self_sqrt (Real.exp_pos _).le
  -- `𝒲' + 2η − qΘ' = −2(a + c)`
  obtain ⟨hΘ0, hqΘ', hΘB'⟩ := theta_facts hρ hβ0 hK
  have hΘ0' : 0 < z.Theta ρ := hΘ0
  have hq0 : 0 < z.q := div_pos hβ0 hK
  have hΘB : z.Theta ρ ^ ρ = z.B ρ := by
    have h : z.Theta ρ ^ (ρ : ℝ) = z.B ρ := hΘB'
    rwa [Real.rpow_natCast] at h
  have hqΘ : z.q * z.Theta ρ = ρ * z.B ρ := by
    have h1 : z.q = (ρ : ℝ) * z.Theta ρ ^ ((ρ : ℝ) - 1) := hqΘ'
    have h2 : z.B ρ = z.Theta ρ ^ (ρ : ℝ) := hΘB'.symm
    rw [h1, h2, mul_assoc, ← Real.rpow_add_one hΘ0'.ne']; congr 2; ring
  have hWΘ : Ws + 2 * η - z.q * Θs = -2 * (refA ν z.β + c) := by
    -- both sides are the logarithmic derivative of `λ²`
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < y.β t ∧ 0 < y.K t :=
      (dβ.continuousAt.eventually (lt_mem_nhds (by rw [e0β]; exact hβ0))).and
        (dK.continuousAt.eventually (lt_mem_nhds (by rw [e0K]; exact hK)))
    have h1 : HasDerivAt (fun t => (y.state t).Theta ρ ^ (ρ : ℝ)) (Θs * ρ * z.Theta ρ ^ ((ρ : ℝ) - 1)) 0 := by
      have e1 : (y.state 0).Theta ρ = z.Theta ρ := by rw [hz]
      have h := dΘ.rpow_const (p := (ρ : ℝ)) (Or.inl (by rw [e1]; exact hΘ0'.ne'))
      rwa [e1] at h
    have h2 : HasDerivAt (fun t => ((y.state t).Wh - (y.state t).Theta ρ ^ (ρ : ℝ)) / 2)
        ((Ws + 2 * η - Θs * ρ * z.Theta ρ ^ ((ρ : ℝ) - 1)) / 2) 0 := (dW.fun_sub h1).div_const 2
    have h3 : (fun t => (y.state t).lam ρ) =ᶠ[𝓝 0]
        fun t => Real.exp (((y.state t).Wh - (y.state t).Theta ρ ^ (ρ : ℝ)) / 2) := by
      filter_upwards [hev] with t ht
      have h4 : (y.state t).Theta ρ ^ (ρ : ℝ) = chartB ρ (y.β t) (y.K t) := (theta_facts hρ ht.1 ht.2).2.2
      rw [h4]
      unfold ChartState.lam ChartState.Wh
      congr 1
      show (calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t = _
      show _ = (calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2
      ring
    have h5 := (h2.exp.congr_of_eventuallyEq h3).unique dl
    have h6 : Real.exp (((y.state 0).Wh - (y.state 0).Theta ρ ^ (ρ : ℝ)) / 2) = z.lam ρ := by
      have h := h3.self_of_nhds
      dsimp only at h
      rw [← h, hz]
    rw [h6] at h5
    have hl0 : 0 < z.lam ρ := Real.exp_pos _
    have h7 : z.q = (ρ : ℝ) * z.Theta ρ ^ ((ρ : ℝ) - 1) := hqΘ'
    have h8 : (Ws + 2 * η - Θs * ρ * z.Theta ρ ^ ((ρ : ℝ) - 1)) / 2 = -(refA ν z.β + c) := by
      have : z.lam ρ * ((Ws + 2 * η - Θs * ρ * z.Theta ρ ^ ((ρ : ℝ) - 1)) / 2) = z.lam ρ * -(refA ν z.β + c) := by
        rw [h5]; ring
      exact mul_left_cancel₀ hl0.ne' this
    rw [h7]; linarith
  -- the reaction factor
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = z.lam ρ * x := ⟨_, rfl⟩
  obtain ⟨Xe, hXe⟩ : ∃ Xe, Xe = Real.exp (z.rawZv ν ρ T x + lawQB ρ (z.B ρ) (z.yh ν x + z.rawZv ν ρ T x)) := ⟨_, rfl⟩
  have hEX : z.lam ρ ^ 2 * expPow ρ (T z.τ (z.lam ρ * x)) = profEvalE ν z.β x * Xe := by
    have h1 := Terminal.law_identity (z := z.yh ν x + z.rawZv ν ρ T x) hΘ0' hΘB hqΘ hq0
    have h2 : z.Theta ρ + (z.yh ν x + z.rawZv ν ρ T x) / z.q = T z.τ (z.lam ρ * x) := by
      unfold ChartState.yh ChartState.rawZv
      field_simp
      ring
    rw [h2] at h1
    have h3 : z.lam ρ ^ 2 = Real.exp (z.Wh - z.B ρ) := by
      unfold ChartState.lam ChartState.Wh
      rw [← Real.exp_nat_mul]; congr 1
      show ((2 : ℕ) : ℝ) * ((calW z.β - chartB ρ z.β z.K) / 2 + z.h) = calW z.β + 2 * z.h - chartB ρ z.β z.K
      push_cast; ring
    unfold expPow profEvalE
    rw [h3, hXe, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h4 : profW ν z.β x = z.yh ν x + z.Wh := by unfold ChartState.yh; ring
    rw [h4]
    linarith
  -- the profile
  have hpr := hprof z.β bp ν hν
  obtain ⟨pf, pf', pw, pw'⟩ := hpr x
  have hode_f : ν * SteadyProfile.f2 (refA ν z.β) (refMu ν z.β) ν (Dyn.profF ν z.β) (Dyn.profF' ν z.β)
      (Dyn.profW ν z.β) x = refA ν z.β * x * Dyn.profF' ν z.β x -
        (refMu ν z.β - profEvalE ν z.β x) * Dyn.profF ν z.β x := by
    unfold SteadyProfile.f2 profEvalE; field_simp
  have hode_w : SteadyProfile.w2 (refA ν z.β) ν (Dyn.profF ν z.β) (Dyn.profW ν z.β) (Dyn.profW' ν z.β) x =
      refA ν z.β * x * Dyn.profW' ν z.β x - ν⁻¹ * profEvalE ν z.β x * Dyn.profF ν z.β x + 2 * refA ν z.β := by
    unfold SteadyProfile.w2 profEvalE; rw [one_div]
  -- parameter derivatives of the profile
  have dβ' : HasDerivAt y.β (z.β * z.speedE ν ρ) 0 := dβ
  have df : HasDerivAt (fun t => Dyn.profF ν (y.β t) x) (z.speedE ν ρ * refSdotU ν z.β x) 0 := by
    have h1 : DifferentiableAt ℝ (fun β' => Dyn.profF ν β' x) (y.β 0) := by
      rw [e0β]
      have h := (hfv z.β bf ν hν x hx).differentiableAt
      have e : (fun β' => Dyn.profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold Dyn.profF; rw [abs_of_nonneg hx]
      rw [e]; exact h
    refine (HasDerivAt.comp (h₂ := fun β' => Dyn.profF ν β' x) 0 h1.hasDerivAt dβ').congr_deriv ?_
    rw [e0β]; unfold refSdotU refDot; ring
  have dw : HasDerivAt (fun t => Dyn.profW ν (y.β t) x) (z.speedE ν ρ * refSdotV ν z.β x) 0 := by
    have h1 : DifferentiableAt ℝ (fun β' => Dyn.profW ν β' x) (y.β 0) := by
      rw [e0β]
      have h := (hwv z.β bw ν hν x hx).differentiableAt
      have e : (fun β' => Dyn.profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold Dyn.profW; rw [abs_of_nonneg hx]
      rw [e]; exact h
    refine (HasDerivAt.comp (h₂ := fun β' => Dyn.profW ν β' x) 0 h1.hasDerivAt dβ').congr_deriv ?_
    rw [e0β]; unfold refSdotV refDot; ring
  obtain ⟨hdU, hdV⟩ := hdiff z.β bd ν hν x
  have dFaU : HasDerivAt (fun t => refFaU ν (y.β t) x)
      (deriv (fun β' => refFaU ν β' x) z.β * (z.β * z.speedE ν ρ)) 0 := by
    have h1 : HasDerivAt (fun β' => refFaU ν β' x) (deriv (fun β' => refFaU ν β' x) z.β) (y.β 0) := by
      rw [e0β]; exact hdU.hasDerivAt
    exact HasDerivAt.comp (h₂ := fun β' => refFaU ν β' x) 0 h1 dβ'
  have dFaV : HasDerivAt (fun t => refFaV ν (y.β t) x)
      (deriv (fun β' => refFaV ν β' x) z.β * (z.β * z.speedE ν ρ)) 0 := by
    have h1 : HasDerivAt (fun β' => refFaV ν β' x) (deriv (fun β' => refFaV ν β' x) z.β) (y.β 0) := by
      rw [e0β]; exact hdV.hasDerivAt
    exact HasDerivAt.comp (h₂ := fun β' => refFaV ν β' x) 0 h1 dβ'
  -- the physical fields along the curve
  have hpt : (y.τ 0, (y.state 0).lam ρ * x) = (z.τ, z.lam ρ * x) := by rw [e0τ, hz]
  have dF : HasDerivAt (fun t => F (y.τ t) ((y.state t).lam ρ * x))
      (Ft * z.lam ρ ^ 2 + FX (z.lam ρ * x) * (-((refA ν z.β + c) * z.lam ρ) * x)) 0 := by
    have h1 : HasDerivAt (fun t => (y.τ t, (y.state t).lam ρ * x))
        (z.lam ρ ^ 2, -((refA ν z.β + c) * z.lam ρ) * x) 0 := dτ.prodMk (dl.mul_const x)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t => (y.τ t, (y.state t).lam ρ * x)) (0 : ℝ)
      (by rw [hpt]; exact hFd) h1
    exact h2.congr_deriv (by simp)
  have dT : HasDerivAt (fun t => T (y.τ t) ((y.state t).lam ρ * x))
      (Tt * z.lam ρ ^ 2 + TX (z.lam ρ * x) * (-((refA ν z.β + c) * z.lam ρ) * x)) 0 := by
    have h1 : HasDerivAt (fun t => (y.τ t, (y.state t).lam ρ * x))
        (z.lam ρ ^ 2, -((refA ν z.β + c) * z.lam ρ) * x) 0 := dτ.prodMk (dl.mul_const x)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t => (y.τ t, (y.state t).lam ρ * x)) (0 : ℝ)
      (by rw [hpt]; exact hTd) h1
    exact h2.congr_deriv (by simp)
  have hε : z.eps ν ρ = z.speedE ν ρ + (1 + 2 * z.b) * refMu ν z.β := by
    unfold ChartState.eps ChartState.A ChartState.mu; rw [hA]
  -- space derivatives of the raw fields
  have hlinx : ∀ w : ℝ, HasDerivAt (fun w : ℝ => z.lam ρ * w) (z.lam ρ) w := fun w => by
    simpa using (hasDerivAt_id w).const_mul (z.lam ρ)
  have hux : ∀ w, HasDerivAt (z.rawZu ν ρ F) (z.q * ν * z.lam ρ * FX (z.lam ρ * w) - Dyn.profF' ν z.β w) w := by
    intro w
    have h1 := ((hFX (z.lam ρ * w)).comp w (hlinx w)).const_mul (z.q * ν)
    exact (h1.sub (hpr w).1).congr_deriv (by ring)
  have huxx : HasDerivAt (fun w => z.q * ν * z.lam ρ * FX (z.lam ρ * w) - Dyn.profF' ν z.β w)
      (z.q * ν * z.lam ρ ^ 2 * FXX - SteadyProfile.f2 (refA ν z.β) (refMu ν z.β) ν (Dyn.profF ν z.β)
        (Dyn.profF' ν z.β) (Dyn.profW ν z.β) x) x := by
    have h1 := (hFXX.comp x (hlinx x)).const_mul (z.q * ν * z.lam ρ)
    exact (h1.sub pf').congr_deriv (by ring)
  have hvx : ∀ w, HasDerivAt (z.rawZv ν ρ T) (z.q * z.lam ρ * TX (z.lam ρ * w) - Dyn.profW' ν z.β w) w := by
    intro w
    have h1 := (((hTX (z.lam ρ * w)).comp w (hlinx w)).sub_const (z.Theta ρ)).const_mul z.q
    exact ((h1.sub (hpr w).2.2.1).add_const z.Wh).congr_deriv (by ring)
  have hvxx : HasDerivAt (fun w => z.q * z.lam ρ * TX (z.lam ρ * w) - Dyn.profW' ν z.β w)
      (z.q * z.lam ρ ^ 2 * TXX - SteadyProfile.w2 (refA ν z.β) ν (Dyn.profF ν z.β) (Dyn.profW ν z.β)
        (Dyn.profW' ν z.β) x) x := by
    have h1 := (hTXX.comp x (hlinx x)).const_mul (z.q * z.lam ρ)
    exact (h1.sub pw').congr_deriv (by ring)
  obtain ⟨hFaU, hFaU', hFaV, hFaV'⟩ := dilation_column_derivs hpr x
  -- the raw equations
  have hus : HasDerivAt (fun t => (y.state t).rawZu ν ρ F x) (ν * (z.q * ν * z.lam ρ ^ 2 * FXX -
      SteadyProfile.f2 (refA ν z.β) (refMu ν z.β) ν (Dyn.profF ν z.β) (Dyn.profF' ν z.β) (Dyn.profW ν z.β) x) -
      (refA ν z.β + c) * x * (z.q * ν * z.lam ρ * FX (z.lam ρ * x) - Dyn.profF' ν z.β x) +
      z.eps ν ρ * z.rawZu ν ρ F x + z.speedE ν ρ * (Dyn.profF ν z.β x - refSdotU ν z.β x) +
      2 * refMu ν z.β * z.b * Dyn.profF ν z.β x + c * -(x * Dyn.profF' ν z.β x) -
      profEvalE ν z.β x * ((Dyn.profF ν z.β x + z.rawZu ν ρ F x) * Xe - Dyn.profF ν z.β x)) 0 := by
    have h1 : HasDerivAt (fun t => (y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - Dyn.profF ν (y.β t) x)
        (z.eps ν ρ * z.q * ν * F z.τ (z.lam ρ * x) + z.q * ν * (Ft * z.lam ρ ^ 2 +
          FX (z.lam ρ * x) * (-((refA ν z.β + c) * z.lam ρ) * x)) - z.speedE ν ρ * refSdotU ν z.β x) 0 := by
      have h2 := ((dq.mul_const ν).mul dF).sub df
      rw [hz, e0τ] at h2
      exact h2
    refine h1.congr_deriv ?_
    exact raw_algebra_u (A := 1 + 2 * z.b) (f2 := SteadyProfile.f2 (refA ν z.β) (refMu ν z.β) ν (Dyn.profF ν z.β)
      (Dyn.profF' ν z.β) (Dyn.profW ν z.β) x) rfl hε hpF hEX hode_f
  have hvs : HasDerivAt (fun t => (y.state t).rawZv ν ρ T x) ((z.q * z.lam ρ ^ 2 * TXX -
      SteadyProfile.w2 (refA ν z.β) ν (Dyn.profF ν z.β) (Dyn.profW ν z.β) (Dyn.profW' ν z.β) x) -
      (refA ν z.β + c) * x * (z.q * z.lam ρ * TX (z.lam ρ * x) - Dyn.profW' ν z.β x) +
      z.eps ν ρ * z.rawZv ν ρ T x + c * (-(x * Dyn.profW' ν z.β x) - 2) + z.eps ν ρ * z.yh ν x -
      z.speedE ν ρ * refSdotV ν z.β x + ν⁻¹ * (profEvalE ν z.β x *
        ((Dyn.profF ν z.β x + z.rawZu ν ρ F x) * Xe - Dyn.profF ν z.β x))) 0 := by
    have h1 : HasDerivAt (fun t => (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) -
          Dyn.profW ν (y.β t) x + (y.state t).Wh)
        (z.eps ν ρ * z.q * (T z.τ (z.lam ρ * x) - z.Theta ρ) + z.q * (Tt * z.lam ρ ^ 2 +
          TX (z.lam ρ * x) * (-((refA ν z.β + c) * z.lam ρ) * x) - Θs) - z.speedE ν ρ * refSdotV ν z.β x +
          (Ws + 2 * η)) 0 := by
      have h2 := ((dq.mul (dT.sub dΘ)).sub dw).add dW
      simp only [Pi.sub_apply] at h2
      rw [hz, e0τ] at h2
      exact h2
    refine h1.congr_deriv ?_
    exact raw_algebra_v (w := Dyn.profW ν z.β x) (Wh := z.Wh) (w2 := SteadyProfile.w2 (refA ν z.β) ν (Dyn.profF ν z.β)
      (Dyn.profW ν z.β) (Dyn.profW' ν z.β) x) (inv_mul_cancel₀ hν0.ne') hpT hEX hode_w hWΘ
  constructor
  · obtain ⟨hd1u, hd1V, hd1U, hd2U⟩ := aug_space_derivs (lam := z.lam ρ) (b := z.b) hχ
      (Eventually.of_forall hux) huxx hFaU hFaU'
    have hd1u' : deriv (z.rawZu ν ρ F) x = _ := hd1u
    have hd1V' : deriv (z.cutVu ν ρ χ F) x = _ := hd1V
    have hd1U' : deriv (z.augUu ν ρ χ F) x = _ := hd1U
    have hd2U' : deriv (deriv (z.augUu ν ρ χ F)) x = _ := hd2U
    have hUt := aug_time_deriv (χ := χ) (lamt := fun t => (y.state t).lam ρ)
        (ut := fun t => (y.state t).rawZu ν ρ F x) (bt := fun t => (y.state t).b)
        (gt := fun t => refFaU ν (y.β t) x) (x := x) hχ dl hus db dFaU
    refine HasDerivAt.congr_deriv hUt ?_
    rw [hz, e0β]
    have hnl := nonlinExpOnlyU_add_lawRemLhU ν ρ z (z.rawZu ν ρ F) (z.rawZv ν ρ T) x
    rw [← hXe] at hnl
    have key := cut_algebra_u (ν := ν) (μ := refMu ν z.β) (e := z.speedE ν ρ) (ε := z.eps ν ρ) (lam := z.lam ρ) (x := x)
      (χ0 := χ (z.lam ρ * x)) (χ1 := deriv χ (z.lam ρ * x)) (χ2 := deriv (deriv χ) (z.lam ρ * x))
      (u := z.rawZu ν ρ F x) (ux := z.q * ν * z.lam ρ * FX (z.lam ρ * x) - Dyn.profF' ν z.β x)
      (uxx := z.q * ν * z.lam ρ ^ 2 * FXX - SteadyProfile.f2 (refA ν z.β) (refMu ν z.β) ν (Dyn.profF ν z.β)
        (Dyn.profF' ν z.β) (Dyn.profW ν z.β) x) (v := z.rawZv ν ρ T x) (X := Xe) (fdot := refSdotU ν z.β x)
      (dFa := deriv (fun β' => refFaU ν β' x) z.β) (β := z.β) hA hc hsE
      (SteadyProfile.dilation_u (a := refA ν z.β) (μ := refMu ν z.β)
        (f := Dyn.profF ν z.β) (f' := Dyn.profF' ν z.β) (w := Dyn.profW ν z.β)
        (w' := Dyn.profW' ν z.β) hν0.ne' x)
    refine key.trans ?_
    simp only [linOpPtU, srcU, brU, Dyn.dilOp]
    rw [hd2U', hd1U', hd1V', hd1u', ← hc]
    have hnl' : nonlinExpOnlyU ν z.β (z.rawZu ν ρ F) (z.rawZv ν ρ T) x =
        -(profEvalE ν z.β x * ((Dyn.profF ν z.β x + z.rawZu ν ρ F x) * Xe - Dyn.profF ν z.β x - z.rawZu ν ρ F x -
          Dyn.profF ν z.β x * z.rawZv ν ρ T x)) - lawRemLhU ν ρ z (z.rawZu ν ρ F) (z.rawZv ν ρ T) x := by linarith
    rw [hnl']
    unfold ChartState.augUu ChartState.augUv ChartState.cutVu ChartState.cutVv ChartState.mu refF0U refFaDotU refDot
      refFaU refFaV
    linear_combination (-(χ (z.lam ρ * x) * ((Dyn.profF ν z.β x + z.rawZu ν ρ F x) * Xe - Dyn.profF ν z.β x -
      z.rawZu ν ρ F x - Dyn.profF ν z.β x * z.rawZv ν ρ T x))) * hsE
  · obtain ⟨hd1v, hd1V, hd1U, hd2U⟩ := aug_space_derivs (lam := z.lam ρ) (b := z.b) hχ
      (Eventually.of_forall hvx) hvxx hFaV hFaV'
    have hd1v' : deriv (z.rawZv ν ρ T) x = _ := hd1v
    have hd1V' : deriv (z.cutVv ν ρ χ T) x = _ := hd1V
    have hd1U' : deriv (z.augUv ν ρ χ T) x = _ := hd1U
    have hd2U' : deriv (deriv (z.augUv ν ρ χ T)) x = _ := hd2U
    have hUt := aug_time_deriv (χ := χ) (lamt := fun t => (y.state t).lam ρ)
        (ut := fun t => (y.state t).rawZv ν ρ T x) (bt := fun t => (y.state t).b)
        (gt := fun t => refFaV ν (y.β t) x) (x := x) hχ dl hvs db dFaV
    refine HasDerivAt.congr_deriv hUt ?_
    rw [hz, e0β]
    have hnl := nonlinExpOnlyV_add_lawRemLhV ν ρ z (z.rawZu ν ρ F) (z.rawZv ν ρ T) x
    rw [← hXe] at hnl
    have key := cut_algebra_v (νi := ν⁻¹) (e := z.speedE ν ρ) (ε := z.eps ν ρ) (lam := z.lam ρ) (x := x)
      (χ0 := χ (z.lam ρ * x)) (χ1 := deriv χ (z.lam ρ * x)) (χ2 := deriv (deriv χ) (z.lam ρ * x))
      (u := z.rawZu ν ρ F x) (v := z.rawZv ν ρ T x)
      (vx := z.q * z.lam ρ * TX (z.lam ρ * x) - Dyn.profW' ν z.β x)
      (vxx := z.q * z.lam ρ ^ 2 * TXX - SteadyProfile.w2 (refA ν z.β) ν (Dyn.profF ν z.β) (Dyn.profW ν z.β)
        (Dyn.profW' ν z.β) x) (X := Xe) (wdot := refSdotV ν z.β x)
      (dFa := deriv (fun β' => refFaV ν β' x) z.β) (β := z.β) (yh := z.yh ν x) hA hc hsE
      (SteadyProfile.dilation_v (a := refA ν z.β)
        (f := Dyn.profF ν z.β) (f' := Dyn.profF' ν z.β) (w := Dyn.profW ν z.β)
        (w' := Dyn.profW' ν z.β) hν0.ne' x)
    refine key.trans ?_
    simp only [linOpPtV, srcV, brV, Dyn.dilOp]
    rw [hd2U', hd1U', hd1V', hd1v', ← hc]
    have hnl' : nonlinExpOnlyV ν z.β (z.rawZu ν ρ F) (z.rawZv ν ρ T) x =
        ν⁻¹ * profEvalE ν z.β x * ((Dyn.profF ν z.β x + z.rawZu ν ρ F x) * Xe - Dyn.profF ν z.β x - z.rawZu ν ρ F x -
          Dyn.profF ν z.β x * z.rawZv ν ρ T x) - lawRemLhV ν ρ z (z.rawZu ν ρ F) (z.rawZv ν ρ T) x := by linarith
    rw [hnl']
    unfold ChartState.augUu ChartState.augUv ChartState.cutVu ChartState.cutVv refFaDotV refDot refFaU refFaV
    linear_combination (ν⁻¹ * χ (z.lam ρ * x) * ((Dyn.profF ν z.β x + z.rawZu ν ρ F x) * Xe - Dyn.profF ν z.β x -
      z.rawZu ν ρ F x - Dyn.profF ν z.β x * z.rawZv ν ρ T x)) * hsE

end ThermoBlowup.ChartC1
