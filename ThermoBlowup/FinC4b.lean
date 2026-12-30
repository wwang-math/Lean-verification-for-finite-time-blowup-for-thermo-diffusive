/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 4b): Dynamic Hot Temperature Barriers `(R6)` & `(R7)`

Self-contained chart-trajectory proofs of the two dynamic hot temperature comparisons on `[s₀, s₁]`
(handling both `s₀ = s₁` and `s₀ < s₁` without requiring two-sided `HasDerivAt` at `s₀` or `s₁ = s_ext`):
1. `hot_upper_barrier_chart` (`(R6)` / Theorem `hottempv5:theorem` upper + `hotflatv5:comparison`):
   `T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q` for all `X ≥ ys.lam ρ * bh`
   (`z = flatEll C.R X / ys.lam ρ`), hence `rawZv ≤ δ * (2 - √(bh / x)) ≤ 2 * δ` on `[bh, 4 Ξ]`.
2. `hot_lower_barrier_chart` (`(R7)` / Theorem `hottempv5:theorem` lower):
   `-(Cminus * δ * √(x / bh)) ≤ rawZv` on `[bh, 4 Ξ]`.
-/
import ThermoBlowup.FinC4a

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. Elementary clamping and `flatBar` chart-identification helpers -/

private noncomputable def clampIcc' (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampIcc'_continuous (a b : ℝ) : Continuous (clampIcc' a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc'_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc' a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc'_eq_self {a b t : ℝ} (ht : t ∈ Icc a b) : clampIcc' a b t = t := by
  unfold clampIcc'; rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Exact identification of `HotFlatTheorem.flatBar` with the chart upper barrier formula. -/
private lemma flatBar_eq_chart {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ}
    {y : ChartTraj} {δ bh : ℝ → ℝ} {s X : ℝ}
    (hβ0 : 0 < y.β s) (hK0 : 0 < y.K s) :
    flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h
        (fun t => (y.state t).lam ρ) δ bh (fun t z => profW ν (y.β t) z) s X =
      (y.state s).Theta ρ +
        ((y.state s).yh ν (flatEll R X / (y.state s).lam ρ) +
          δ s * (2 - √(bh s / (flatEll R X / (y.state s).lam ρ)))) / (y.state s).q := by
  unfold flatBar
  obtain ⟨_, hq_eq, _⟩ := DynCold.theta_facts hρ hβ0 hK0
  have hq : (ρ : ℝ) * (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) = (y.state s).q := hq_eq.symm
  have hyh : profW ν (y.β s) (flatEll R X / (y.state s).lam ρ) - calW (y.β s) - 2 * y.h s =
      (y.state s).yh ν (flatEll R X / (y.state s).lam ρ) := by
    unfold ChartState.yh ChartState.Wh; dsimp only [ChartTraj.state]; ring
  rw [hq, hyh, ← Real.sqrt_eq_rpow]

/-- Exact chart identity `q * (T_s - λ² (T_XX + F e^{T^ρ}))` for the unflattened barrier on
`λ b_h < X < 4 R` (where `flatEll R =ᶠ[𝓝 X] id`). -/
private lemma flatBar_inner_pde_id {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ} (hR : 0 < R)
    {y : ChartTraj} {F : ℝ → ℝ → ℝ} {δ bh : ℝ → ℝ} {s X δs bhs : ℝ}
    (hν0 : 0 < ν) (hβ1 : 1 < y.β s) (hK0 : 0 < y.K s)
    (hBW : 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s))
    (hdβ : HasDerivAt y.β ((y.state s).phiBeta ν ρ) s)
    (hdK : HasDerivAt y.K ((y.state s).phiK ν) s)
    (hdh : DifferentiableAt ℝ y.h s)
    (hδd : HasDerivAt δ δs s) (hbhd : HasDerivAt bh bhs s)
    (hbh0 : 0 < bh s) (hX_gt : (y.state s).lam ρ * bh s < X) (hX_lt : X < 4 * R)
    (hode : ∀ z, 0 < z → PhysODE (refA ν (y.β s)) (refMu ν (y.β s)) ν
      (profF ν (y.β s)) (profF' ν (y.β s)) (profW ν (y.β s)) (profW' ν (y.β s)) z)
    (hwf : HasFDerivAt (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2)
      (((y.state s).speedE ν ρ * refSdotV ν (y.β s) (X / (y.state s).lam ρ)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        profW' ν (y.β s) (X / (y.state s).lam ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, X / (y.state s).lam ρ)) :
    let Tb := flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h
      (fun t => (y.state t).lam ρ) δ bh (fun t z => profW ν (y.β t) z)
    let x := X / (y.state s).lam ρ
    let θ := √(bh s / x)
    let a := (y.state s).a ν
    let aeff := y.aEff ν s
    let c := y.cVel ν s
    let ε := (y.state s).eps ν ρ
    let e := (y.state s).speedE ν ρ
    let yh := (y.state s).yh ν x
    let Vp := δ s * (2 - θ)
    DifferentiableAt ℝ (fun σ => Tb σ X) s ∧
    DifferentiableAt ℝ (Tb s) X ∧
    DifferentiableAt ℝ (deriv (Tb s)) X ∧
    (y.state s).q * (deriv (fun σ => Tb σ X) s -
      (y.state s).lam ρ ^ 2 * (deriv (deriv (Tb s)) X + F (y.τ s) X * expPow ρ (Tb s X))) =
      (1 / 2 * δ s * (aeff - bhs / bh s) * θ + 3 / 4 * δ s * θ / x ^ 2 + (δs - ε * δ s) * (2 - θ)) -
        (-((1 / ν) * profEvalE ν (y.β s) x * profF ν (y.β s) x) -
          e * refSdotV ν (y.β s) x + ε * yh + c * (-(x * profW' ν (y.β s) x) - 2)) -
        ν⁻¹ * (profEvalE ν (y.β s) x * Real.exp (Vp + lawQB ρ ((y.state s).B ρ) (yh + Vp)) *
          (y.state s).fullFuel ν ρ F x) := by
  intro Tb x θ a aeff c ε e yh Vp
  have hβ0 : 0 < y.β s := by linarith only [hβ1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hX0 : 0 < X := lt_of_le_of_lt (mul_nonneg hlam0.le hbh0.le) hX_gt
  have hx0 : 0 < x := div_pos hX0 hlam0
  have hq0 : 0 < (y.state s).q := div_pos hβ0 hK0
  obtain ⟨hΘ0, hq_eq, hΘpow⟩ := DynCold.theta_facts hρ hβ0 hK0
  have hq_def : ∀ σ, 0 < y.β σ → 0 < y.K σ →
      (ρ : ℝ) * (y.state σ).Theta ρ ^ ((ρ : ℝ) - 1) = (y.state σ).q := fun σ hβσ hKσ =>
    (DynCold.theta_facts hρ hβσ hKσ).2.1.symm
  -- Chart derivatives at `s`
  obtain ⟨hWh_d, hB_d⟩ := DynCold.clock_derivs hρ y hβ1 hK0 hBW hdβ hdK hdh
  obtain ⟨-, hlam_d, -, -⟩ := DynCold.chart_derivs hρ y hβ1 hK0 hBW hdβ hdK hdh.hasDerivAt
  have hW_d : HasDerivAt (fun t => calW (y.β t)) (calWdot (y.β s) * e) s := by
    have h := hasDerivAt_calW (show HasDerivAt y.β (y.β s * e) s from hdβ) hβ1
    exact h.congr_deriv (by field_simp [hβ0.ne'])
  have hq_d : HasDerivAt (fun t => (y.state t).q) (ε * (y.state s).q) s := by
    have h := hdβ.div hdK hK0.ne'
    refine h.congr_deriv ?_
    show (y.β s * e * y.K s - y.β s * -((y.state s).A * (y.state s).mu ν * y.K s)) / y.K s ^ 2 =
      (e + (y.state s).A * (y.state s).mu ν) * (y.β s / y.K s)
    field_simp [hK0.ne']; ring
  have hB0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 hK0)) _
  set Bs := calWdot (y.β s) * e + 2 * deriv y.h s + 2 * aeff
  have hΘ_d : HasDerivAt (fun t => (y.state t).Theta ρ) (Bs / (y.state s).q) s := by
    have hΘeq : ∀ᶠ σ in 𝓝 s, (y.state σ).Theta ρ = ((y.state σ).B ρ) ^ (1 / (ρ : ℝ)) := by
      filter_upwards [hdβ.continuousAt.eventually (Ioi_mem_nhds hβ0), hdK.continuousAt.eventually (Ioi_mem_nhds hK0)] with σ hβσ hKσ
      show (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) =
        ((y.β σ / ((ρ : ℝ) * y.K σ)) ^ pExp ρ) ^ (1 / (ρ : ℝ))
      rw [← Real.rpow_mul (div_pos hβσ (mul_pos hρ0 hKσ)).le]
      congr 1; unfold pExp; field_simp [hρ0.ne', (by linarith only [hρ2] : (ρ : ℝ) - 1 ≠ 0)]
    have h1 := hB_d.rpow_const (p := 1 / (ρ : ℝ)) (Or.inl hB0.ne')
    refine (h1.congr_of_eventuallyEq hΘeq).congr_deriv ?_
    have hΘ0' : 0 < (y.state s).Theta ρ := hΘ0
    have hΘpow' : (y.state s).Theta ρ ^ (ρ : ℝ) = (y.state s).B ρ := hΘpow
    have hBr : ((y.state s).B ρ) ^ (1 / (ρ : ℝ) - 1) = ((y.state s).Theta ρ) ^ (1 - (ρ : ℝ)) := by
      rw [← hΘpow', ← Real.rpow_mul hΘ0'.le]; congr 1; field_simp [hρ0.ne']
    have hinv : ((y.state s).Theta ρ) ^ (1 - (ρ : ℝ)) = (((y.state s).Theta ρ) ^ ((ρ : ℝ) - 1))⁻¹ := by
      rw [show (1 : ℝ) - (ρ : ℝ) = -((ρ : ℝ) - 1) by ring, Real.rpow_neg hΘ0'.le]
    rw [hBr, hinv]
    have hq' : (y.state s).q = (ρ : ℝ) * (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) := hq_eq
    have hΘne : (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hΘ0' _).ne'
    rw [hq']; field_simp [hρ0.ne', hΘne]; rfl
  have hchart : ∀ᶠ σ in 𝓝 s, (y.state σ).lam ρ ^ 2 = Real.exp (calW (y.β σ) - (y.state σ).B ρ + 2 * y.h σ) :=
    Filter.Eventually.of_forall fun σ => by
      show Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ) ^ 2 = _
      rw [sq, ← Real.exp_add]; congr 1; unfold ChartState.B; dsimp only [ChartTraj.state]; ring
  have hflatX : flatEll R X = X := flatEll_of_le hR hX_lt.le
  -- Time derivative `Tb_s` via `hotflat_time_derivative`
  have hTbs_ev : (fun σ => Tb σ X) =ᶠ[𝓝 s] fun σ =>
      (y.state σ).Theta ρ + ((profW ν (y.β σ) (X / (y.state σ).lam ρ) - calW (y.β σ) - 2 * y.h σ) +
        δ σ * (2 - (bh σ / (X / (y.state σ).lam ρ)) ^ (1 / 2 : ℝ))) / (y.state σ).q := by
    filter_upwards [hdβ.continuousAt.eventually (Ioi_mem_nhds hβ0), hdK.continuousAt.eventually (Ioi_mem_nhds hK0)] with σ hβσ hKσ
    simp only [Tb, flatBar, hflatX, hq_def σ hβσ hKσ]
  have hTbs_raw := hotflat_time_derivative (Θ := fun t => (y.state t).Theta ρ) (q := fun t => (y.state t).q)
    (W := fun t => calW (y.β t)) (h := y.h) (B := fun t => (y.state t).B ρ) (lam := fun t => (y.state t).lam ρ)
    (δ := δ) (bh := bh) (w₀ := fun t z => profW ν (y.β t) z) (k := 1 / 2)
    hlam0 hX0 hq0.ne' hbh0 hlam_d hq_d hΘ_d
    (by dsimp only [Bs, e, aeff, ChartTraj.aEff]; field_simp [hq0.ne']) hW_d hdh.hasDerivAt hB_d
    hchart hδd hbhd hwf
  have hTbs : HasDerivAt (fun σ => Tb σ X)
      ((e * refSdotV ν (y.β s) x + aeff * (x * profW' ν (y.β s) x + 2) +
        δs * (2 - θ) + (1 / 2) * δ s * θ * (aeff - bhs / bh s) -
        ε * (yh + Vp)) / (y.state s).q) s := by
    refine (hTbs_raw.congr_of_eventuallyEq hTbs_ev).congr_deriv ?_
    have hθeq : (bh s / (X / (y.state s).lam ρ)) ^ (1 / 2 : ℝ) = θ := (Real.sqrt_eq_rpow _).symm
    have hyheq : profW ν (y.β s) (X / (y.state s).lam ρ) - calW (y.β s) - 2 * y.h s = yh := by
      show profW ν (y.β s) (X / (y.state s).lam ρ) - calW (y.β s) - 2 * y.h s =
        profW ν (y.β s) (X / (y.state s).lam ρ) - (calW (y.β s) + 2 * y.h s)
      ring
    rw [hθeq, hyheq]; rfl
  -- Spatial derivatives `Tb_X`, `Tb_XX` on `Ioo (λ bh) (4 R)`
  have hθ_sp := (theta_derivs (bh := fun _ => bh s) (s := s) (bhs := 0) hbh0 hx0 (hasDerivAt_const s (bh s))).2
  have hg1 : ∀ᶠ z in 𝓝 x, HasDerivAt (fun z => profW ν (y.β s) z + δ s * (2 - (bh s / z) ^ (1 / 2 : ℝ)))
      (profW' ν (y.β s) z + δ s * (bh s / z) ^ (1 / 2 : ℝ) / (2 * z)) z := by
    filter_upwards [Ioi_mem_nhds hx0, hθ_sp.1] with z hz hθz
    have h1 := (hode z hz).2.2.1
    have h2 := (hθz.const_sub 2).const_mul (δ s)
    exact (h1.add h2).congr_deriv (by ring)
  have hg2 : HasDerivAt (fun z => profW' ν (y.β s) z + δ s * (bh s / z) ^ (1 / 2 : ℝ) / (2 * z))
      ((a * x * profW' ν (y.β s) x + 2 * a - (1 / ν) * profEvalE ν (y.β s) x * profF ν (y.β s) x) -
        δ s * (3 / 4 * θ / x ^ 2)) x := by
    have h1 := (hode x hx0).2.2.2
    have h1' : HasDerivAt (profW' ν (y.β s))
        (a * x * profW' ν (y.β s) x + 2 * a - (1 / ν) * profEvalE ν (y.β s) x * profF ν (y.β s) x) x := by
      refine h1.congr_deriv ?_
      unfold a ChartState.a profEvalE; dsimp only [ChartTraj.state]; ring
    have h2 := (hθ_sp.2.neg).const_mul (δ s)
    have h2' : HasDerivAt (fun z => δ s * (bh s / z) ^ (1 / 2 : ℝ) / (2 * z))
        (-(δ s * (3 / 4 * θ / x ^ 2))) x := by
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
        dsimp only [Pi.neg_apply]; ring)).congr_deriv ?_
      rw [← Real.sqrt_eq_rpow]; ring
    exact (h1'.add h2').congr_deriv (by ring)
  have hu1 : ∀ᶠ Y in 𝓝 X, HasDerivAt (fun Y => Y / (y.state s).lam ρ) (1 / (y.state s).lam ρ) Y :=
    Filter.Eventually.of_forall fun Y => (hasDerivAt_id' Y).div_const _
  have hu2 : HasDerivAt (fun _ : ℝ => 1 / (y.state s).lam ρ) 0 X := hasDerivAt_const X _
  obtain ⟨hch1, hch2⟩ := second_chain_rule (u := fun Y => Y / (y.state s).lam ρ) (X₀ := X) hg1 hg2 hu1 hu2
  have hTb_sp_ev : Tb s =ᶠ[𝓝 X] fun Y =>
      (y.state s).Theta ρ +
        ((profW ν (y.β s) (Y / (y.state s).lam ρ) + δ s * (2 - (bh s / (Y / (y.state s).lam ρ)) ^ (1 / 2 : ℝ))) -
          (calW (y.β s) + 2 * y.h s)) / (y.state s).q := by
    filter_upwards [Iio_mem_nhds hX_lt] with Y hY
    simp only [Tb, flatBar, flatEll_of_le hR hY.le, hq_def s hβ0 hK0]; ring
  have hTb_d1 : ∀ᶠ Y in 𝓝 X, HasDerivAt (Tb s)
      ((profW' ν (y.β s) (Y / (y.state s).lam ρ) +
        δ s * (bh s / (Y / (y.state s).lam ρ)) ^ (1 / 2 : ℝ) / (2 * (Y / (y.state s).lam ρ))) *
        (1 / (y.state s).lam ρ) / (y.state s).q) Y := by
    filter_upwards [hch1, Iio_mem_nhds hX_lt] with Y hY hYlt
    have hloc : Tb s =ᶠ[𝓝 Y] fun Z =>
        (y.state s).Theta ρ +
          ((profW ν (y.β s) (Z / (y.state s).lam ρ) + δ s * (2 - (bh s / (Z / (y.state s).lam ρ)) ^ (1 / 2 : ℝ))) -
            (calW (y.β s) + 2 * y.h s)) / (y.state s).q := by
      filter_upwards [Iio_mem_nhds hYlt] with Z hZ
      simp only [Tb, flatBar, flatEll_of_le hR hZ.le, hq_def s hβ0 hK0]; ring
    exact (((hY.sub_const _).div_const _).const_add _).congr_of_eventuallyEq hloc
  have hTb_d2 : HasDerivAt (deriv (Tb s))
      (((a * x * profW' ν (y.β s) x + 2 * a - (1 / ν) * profEvalE ν (y.β s) x * profF ν (y.β s) x) -
        δ s * (3 / 4 * θ / x ^ 2)) * (1 / (y.state s).lam ρ) ^ 2 / (y.state s).q) X := by
    have h := (hch2.div_const (y.state s).q).congr_of_eventuallyEq (hTb_d1.mono fun Y hY => hY.deriv)
    exact h.congr_deriv (by ring)
  -- Reaction identity: `q * λ² * F * exp(Tb ^ ρ) = ν⁻¹ * E * exp(Vp + lawQB ρ B (yh + Vp)) * fullFuel`
  have hreact_id : (y.state s).q * ((y.state s).lam ρ ^ 2 * (F (y.τ s) X * expPow ρ (Tb s X))) =
      ν⁻¹ * (profEvalE ν (y.β s) x * Real.exp (Vp + lawQB ρ ((y.state s).B ρ) (yh + Vp)) *
        (y.state s).fullFuel ν ρ F x) := by
    have hΘ0' : 0 < (y.state s).Theta ρ := hΘ0
    have hΘpow' : (y.state s).Theta ρ ^ (ρ : ℝ) = (y.state s).B ρ := hΘpow
    have hTb_val : Tb s X = (y.state s).Theta ρ * (1 + (yh + Vp) / ((ρ : ℝ) * (y.state s).B ρ)) := by
      rw [show Tb s X = (y.state s).Theta ρ + (yh + Vp) / (y.state s).q by
        dsimp only [Tb]; rw [flatBar_eq_chart hρ hβ0 hK0, hflatX]]
      have hqΘ : (y.state s).q * (y.state s).Theta ρ = (ρ : ℝ) * (y.state s).B ρ := by
        have hq' : (y.state s).q = (ρ : ℝ) * (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) := hq_eq
        rw [hq', mul_assoc, ← Real.rpow_add_one hΘ0'.ne', sub_add_cancel, hΘpow']
      field_simp [hq0.ne', (mul_pos hρ0 hB0).ne']
      linear_combination -(yh + Vp) * hqΘ
    have hlam2_exp : (y.state s).lam ρ ^ 2 * expPow ρ (Tb s X) =
        profEvalE ν (y.β s) x * Real.exp (Vp + lawQB ρ ((y.state s).B ρ) (yh + Vp)) := by
      unfold expPow profEvalE
      rw [hchart.self_of_nhds, ← Real.exp_add, ← Real.exp_add, hTb_val, mul_pow]
      have hΘp : (y.state s).Theta ρ ^ ρ = (y.state s).B ρ := by
        rw [← Real.rpow_natCast, hΘpow']
      rw [hΘp]
      congr 1
      unfold lawQB yh ChartState.yh ChartState.Wh; dsimp only [ChartTraj.state]; ring
    have hFF : (y.state s).fullFuel ν ρ F x = (y.state s).q * ν * F (y.τ s) X := by
      show (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * (X / (y.state s).lam ρ)) = _
      rw [mul_div_cancel₀ _ hlam0.ne']
    rw [hFF]
    calc (y.state s).q * ((y.state s).lam ρ ^ 2 * (F (y.τ s) X * expPow ρ (Tb s X)))
        = (y.state s).q * F (y.τ s) X * ((y.state s).lam ρ ^ 2 * expPow ρ (Tb s X)) := by ring
      _ = (y.state s).q * F (y.τ s) X *
          (profEvalE ν (y.β s) x * Real.exp (Vp + lawQB ρ ((y.state s).B ρ) (yh + Vp))) := by rw [hlam2_exp]
      _ = ν⁻¹ * (profEvalE ν (y.β s) x * Real.exp (Vp + lawQB ρ ((y.state s).B ρ) (yh + Vp)) *
          ((y.state s).q * ν * F (y.τ s) X)) := by field_simp [hν0.ne']
  -- Combine time, diffusion, and reaction
  refine ⟨hTbs.differentiableAt, hTb_d1.self_of_nhds.differentiableAt, hTb_d2.differentiableAt, ?_⟩
  rw [hTbs.deriv, hTb_d2.deriv]
  have haeff_eq : aeff = a + c := rfl
  have h1 : (y.state s).q *
      (((e * refSdotV ν (y.β s) x + aeff * (x * profW' ν (y.β s) x + 2) +
        δs * (2 - θ) + (1 / 2) * δ s * θ * (aeff - bhs / bh s) -
        ε * (yh + Vp)) / (y.state s).q) -
      (y.state s).lam ρ ^ 2 *
        (((a * x * profW' ν (y.β s) x + 2 * a - (1 / ν) * profEvalE ν (y.β s) x * profF ν (y.β s) x) -
          δ s * (3 / 4 * θ / x ^ 2)) * (1 / (y.state s).lam ρ) ^ 2 / (y.state s).q)) =
      (1 / 2 * δ s * (aeff - bhs / bh s) * θ + 3 / 4 * δ s * θ / x ^ 2 + (δs - ε * δ s) * (2 - θ)) -
        (-((1 / ν) * profEvalE ν (y.β s) x * profF ν (y.β s) x) -
          e * refSdotV ν (y.β s) x + ε * yh + c * (-(x * profW' ν (y.β s) x) - 2)) := by
    field_simp [hq0.ne', hlam0.ne']
    rw [haeff_eq]; unfold Vp; ring
  have h2 : (y.state s).q * (deriv (fun σ => Tb σ X) s -
      (y.state s).lam ρ ^ 2 * (deriv (deriv (Tb s)) X + F (y.τ s) X * expPow ρ (Tb s X))) =
      (y.state s).q * (deriv (fun σ => Tb σ X) s - (y.state s).lam ρ ^ 2 * deriv (deriv (Tb s)) X) -
      (y.state s).q * ((y.state s).lam ρ ^ 2 * (F (y.τ s) X * expPow ρ (Tb s X))) := by ring
  rw [hTbs.deriv, hTb_d2.deriv] at h2
  linarith only [h1, h2, hreact_id]

/-! ### 2. Dynamic `(R6)` — Hot upper temperature barrier (`hot_upper_barrier_chart`) -/

set_option maxHeartbeats 4000000 in
/-- **Dynamic `(R6)` (Theorem `hottempv5:theorem` upper + Corollary `hotflatv5:comparison`)**:
on `[s₀, s₁]` (handling both `s₀ = s₁` and `s₀ < s₁`), under `Nδ ≥ Ng + 4`, the `(R5)` crossing
reaction bound on `[bh, 4 Ξ]`, the fuel cap `0 ≤ F ≤ Cbd`, inner boundary `|rawZv s (bh s)| ≤ 4 Δ`,
and initial domination `T (y.τ s₀) X ≤ flatBar ... s₀ X` on `X ≥ λ₀ bh₀`, proves:
1. `T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q` for all `X ≥ λ bh`
   (`z = flatEll C.R X / λ`), and
2. `rawZv s x ≤ δ * (2 - √(bh / x)) ≤ 2 * δ` for all `x ∈ Icc bh (4 Ξ)`. -/
theorem hot_upper_barrier_chart {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (M₀ Ng Nδ : PosPoly) (hNδ_ge : ∀ a ≥ 0, Ng.eval a + 4 ≤ Nδ.eval a)
    {Cstar Cbd : ℝ} (hCstar : 0 < Cstar) (hCbd : 0 < Cbd) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        s₀ ≤ s₁ → s₁ ≤ s_ext → y.τ s₀ = 0 → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
          ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            ∀ v : ℝ, v ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + v) / ((ρ : ℝ) * B) →
              profEvalE ν (y.β s) x * Real.exp (v + lawQB ρ B (ys.yh ν x + v)) * ys.fullFuel ν ρ F x ≤
                Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x)) →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
          |ys.rawZv ν ρ T bh| ≤ 4 * Δ) →
        (∀ X ≥ (y.state s₀).lam ρ * cutPoint C.Kh ((y.state s₀).P ν),
          let ys₀ := y.state s₀; let a₀ := ys₀.a ν; let P₀ := ys₀.P ν
          let δ₀ := Nδ.eval a₀ * deltaScale M₀ ρ a₀ (y.β s₀)
          let bh₀ := cutPoint C.Kh P₀; let z := flatEll C.R X / ys₀.lam ρ
          T (y.τ s₀) X ≤ ys₀.Theta ρ + (ys₀.yh ν z + δ₀ * (2 - √(bh₀ / z))) / ys₀.q) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
          (∀ X ≥ ys.lam ρ * bh,
            let z := flatEll C.R X / ys.lam ρ
            T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) ∧
          (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x)) ∧ ys.rawZv ν ρ T x ≤ 2 * δ) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  set NδM : PosPoly := Nδ.mul M₀
  set cδ : ℝ := Nδ.coeff 0 * M₀.coeff 0
  have hcδ0 : 0 < cδ := mul_pos Nδ.pos_zero M₀.pos_zero
  -- Reference estimates on the annulus `4 R / λ ≤ z ≤ 6 R / λ`
  obtain ⟨Cflat, Nflat, βref0, hCflat0, _, href_chart⟩ := DynCold.hotflatv5_reference_chart
    hν1 hν2 hρ C.hKminus_pos C.hKmp M₀ Ng NδM C.hR_pos hKh_pos
  -- Flattened barrier theorem `hot_flat_theorem` for `Cd = Cw = Cflat`, `Fs = Cbd`
  obtain ⟨η, _, hη0, _, _, _, _, _, _, hflat⟩ := hot_flat_theorem (ρ := (ρ : ℝ)) (R := C.R)
    (Fs := Cbd) (Cd := Cflat) (Cw := Cflat) hρ2 C.hR_pos hCbd.le hCflat0.le
  -- Choose `ε_ref` tiny enough for BOTH `FlatHyp` AND `plus_residual_lower`
  set Cprime : ℝ := Cflat + 1
  have hCprime0 : 0 < Cprime := by linarith only [hCflat0]
  set ε_ref : ℝ := min (min (η / 8) (1 / 12)) (min (1 / (2 * Cprime + 1)) (1 / (9 * ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) + 1)))
  have hεref0 : 0 < ε_ref := by positivity
  obtain ⟨βref, _, href_pt⟩ := href_chart ε_ref hεref0
  -- Forcing bounds `hot_forcing_family` (`Astar = 1`)
  obtain ⟨βfrc, C₀, hC₀0, hfrc⟩ := hot_forcing_family canonColdFamily (Astar := 1) le_rfl
  set Xstar : ℝ := Real.exp ((2 * C₀ + 1) / 2)
  have hXstar_pos : 0 < Xstar := Real.exp_pos _
  set θstar : ℝ := √(1 / Xstar)
  have hθstar_pos : 0 < θstar := Real.sqrt_pos.mpr (div_pos one_pos hXstar_pos)
  -- Supporting static / dynamic facts
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := C.Kh) le_rfl (by linarith only [hKh, hJf0, hp0])
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βj, _, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βfd, _, hfd_chart⟩ := hasFDerivAt_profW_chart
  obtain ⟨_, βsc, _, hsc_main, _⟩ := Dyn.V.coldtrajv5_scalarcut_of ν ρ (C.Kminus / 2) C.Kplus
    hν1 hν2 hρ hpL (by linarith only [C.hKminus_pos]) (by linarith only [C.hKminus_pos, C.hKmp])
    M₀ Ng C.R 4 C.hR_pos (by norm_num)
  -- Asymptotic smallness thresholds
  have hηmin : 0 < min (η / 2) (1 / 6) := lt_min (half_pos hη0) (by norm_num)
  obtain ⟨βsm_e1, _, hsm_e1⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 Cflat hCflat0.le
    (κ := pExp ρ) (η := η / 2) hp0 (half_pos hη0)
  obtain ⟨βsm_e2, _, hsm_e2⟩ := DynCold.posPoly_prod_small Ng Nflat 0 1 zero_le_one
    (κ := pExp ρ) (η := min (η / 2) (1 / 6)) hp0 hηmin
  -- Smallness of `2 * (Cprime + C₀) * ε` against `(1 / 9) * a * δ * θstar`:
  -- `e ≤ Ng(a) β^{-p}` and `A μ ≤ 32 e^7 a^3 β^{-ν⁻¹}` (since `P ≥ β`, `A ≤ 2`),
  -- while `a δ ≥ cδ a β^{1 - p}`, so `e / (a δ) ≤ Ng(a)/cδ * β^{-1}` and `A μ / (a δ) ≤ 32 e^7 a^3 / cδ * β^{p - 1 - ν⁻¹}`
  have hκ_e : 0 < (1 : ℝ) := one_pos
  have hκ_mu : 0 < ν⁻¹ - pExp ρ + 1 := by linarith only [hpL]
  set η_eps : ℝ := cδ * θstar / (36 * (Cprime + C₀ + 1))
  have hηeps0 : 0 < η_eps := by positivity
  obtain ⟨βsm_eps1, _, hsm_eps1⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 zero_le_one
    (κ := 1) (η := η_eps) hκ_e hηeps0
  obtain ⟨βsm_eps2, _, hsm_eps2⟩ := DynCold.posPoly_prod_small (PosPoly.const 1 one_pos) (PosPoly.const 1 one_pos) 3
    (32 * Real.exp 7) (by positivity) (κ := ν⁻¹ - pExp ρ + 1) (η := η_eps) hκ_mu hηeps0
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 8) (by linarith only [hp1]) (by norm_num)
  -- Thresholds for `FlatHyp.hlarge`, `FlatHyp.hlam2`, `FlatHyp.hexp`, `lam * bh ≤ 2 R`
  set σρ : ℝ := 1 - 1 / (2 * (ρ : ℝ))
  have hσρ_lt1 : σρ < 1 := by
    dsimp only [σρ]
    have h1 : 0 < 1 / (2 * (ρ : ℝ)) := by positivity
    linarith only [h1]
  have hσρ_nn : 0 ≤ σρ := by
    dsimp only [σρ]; rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hρ2]
  have hcρ_pos : 0 < 1 - σρ ^ (ρ : ℝ) := by
    rw [Real.rpow_natCast]
    have hlt : σρ ^ ρ < 1 := pow_lt_one₀ hσρ_nn hσρ_lt1 (by omega)
    linarith only [hlt]
  set cB1 : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB1_pos : 0 < cB1 := Real.rpow_pos_of_pos (by positivity) _
  set K_B : ℝ := max (max ((2 + 2 * |Real.log C.R| + 6 + Cflat) / η) (2 * (6 + |Real.log (η * C.R ^ 2)| + |Real.log C.R| + 10)))
    (2 * (6 + 4) / (1 - σρ ^ (ρ : ℝ)))
  obtain ⟨β_Bbig, hBbig_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((K_B + 10) / cB1) 1 hp0)
  obtain ⟨β_expB, hExpB_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (2 / ((1 - σρ ^ (ρ : ℝ)) * cB1)) 0 (by linarith only [hp1] : 0 < pExp ρ - 1))
  obtain ⟨β_expq, hExpq_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (2 / (C.Kminus * η) + 1) 1 1 one_pos)
  set A_small : ℝ := max (18 * C₀ + 18) 25
  set β_misc : ℝ := max (max (Real.exp A_small) (max (8 * (ρ : ℝ) * C.Kplus) (max β_Bbig β_expB)))
    (max β_expq (max βj (max βode (βfd + 1))))
  set βstar : ℝ := max (max (max (max βref βfrc) (max βcut βcf)) (max (max βB7 βsc) (max βsm_e1 βsm_e2)))
    (max (max βsm_eps1 βsm_eps2) (max βsm_g β_misc))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : Real.exp 25 ≤ Real.exp A_small := Real.exp_le_exp.mpr (le_max_right _ _)
    have h2 : Real.exp A_small ≤ β_misc := le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : β_misc ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h4 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 hβs₀ hH1 hFcap hcross hbdry0 hinit => ?_⟩
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Helper: extract chart inequality `rawZv ≤ δ (2 - √(bh/x)) ≤ 2 δ` from physical `T ≤ flatBar`
  have hphys_to_chart : ∀ s ∈ Icc s₀ s₁,
      (∀ X ≥ (y.state s).lam ρ * cutPoint C.Kh ((y.state s).P ν),
        let ys := y.state s; let a := ys.a ν; let P := ys.P ν
        let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
        let z := flatEll C.R X / ys.lam ρ
        T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) →
      ∀ x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ C.R),
        let ys := y.state s; let a := ys.a ν; let P := ys.P ν
        let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
        ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x)) ∧ ys.rawZv ν ρ T x ≤ 2 * δ := by
    intro s hs hTbar x hx ys a P δ bh
    have hβs := hβge s hs
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβstar2.trans hβs)
    have hK0 := hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    have hq0 : 0 < ys.q := div_pos hβ0 hK0
    have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
    have hFc := hcf (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβs) ν hνI
    have ha50 : (50000 : ℝ) ≤ a := hFc.ha
    have ha0 : 0 < a := by linarith only [ha50]
    have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha0.le) (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
    have hX_ge : ys.lam ρ * bh ≤ ys.lam ρ * x := mul_le_mul_of_nonneg_left hx.1 hlam0.le
    have hX_le : ys.lam ρ * x ≤ 4 * C.R := by
      have h1 : x ≤ 4 * (C.R / ys.lam ρ) := hx.2
      have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
      rw [show ys.lam ρ * (4 * (C.R / ys.lam ρ)) = 4 * C.R by field_simp [hlam0.ne']] at h2
      exact h2
    have hT := hTbar (ys.lam ρ * x) hX_ge
    dsimp only at hT
    rw [flatEll_of_le C.hR_pos hX_le, mul_div_cancel_left₀ _ hlam0.ne'] at hT
    have h1 : ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) ≤ ys.yh ν x + δ * (2 - √(bh / x)) := by
      have h2 := mul_le_mul_of_nonneg_left (show T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ ≤
        (ys.yh ν x + δ * (2 - √(bh / x))) / ys.q by linarith only [hT]) hq0.le
      rwa [mul_div_cancel₀ _ hq0.ne'] at h2
    have hvdef : ys.rawZv ν ρ T x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - ys.yh ν x := by
      show ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - profW ν ys.β x + ys.Wh =
        ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) - (profW ν ys.β x - ys.Wh)
      ring
    have hv1 : ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x)) := by linarith only [hvdef, h1]
    exact ⟨hv1, hv1.trans (by nlinarith only [hδ0, Real.sqrt_nonneg (bh / x)])⟩
  -- Handle `s₀ = s₁` directly from `hinit`!
  rcases hs01.eq_or_lt with hs01_eq | hlt
  · intro s hs
    have hs_eq : s = s₀ := le_antisymm (hs.2.trans hs01_eq.ge) hs.1
    rw [hs_eq]
    exact ⟨hinit, hphys_to_chart s₀ (left_mem_Icc.mpr hs01) hinit⟩
  -- For `s₀ < s₁`: apply `chart_temperature_comparison_actual` on `[s₀, s_end]` for every `s_end ∈ Ioo s₀ s₁`
  have hsub_bar : ∀ s_end ∈ Ioo s₀ s₁, ∀ s ∈ Icc s₀ s_end,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      ∀ X ≥ ys.lam ρ * bh,
        let z := flatEll C.R X / ys.lam ρ
        T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q := by
    intro s_end hs_end
    have hsub1 : Icc s₀ s_end ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs_end.2.le
    have hsubE : Icc s₀ s_end ⊆ Icc s₀ s_ext := Icc_subset_Icc_right (hs_end.2.le.trans hs1e)
    have hIoc_sub : Ioc s₀ s_end ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs_end.2⟩
    have hIoc_ext : Ioc s₀ s_end ⊆ Ioo s₀ s_ext := fun t ht => ⟨ht.1, lt_of_lt_of_le (lt_of_le_of_lt ht.2 hs_end.2) hs1e⟩
    have hβ0_on : ∀ t ∈ Icc s₀ s_end, 0 < y.β t := fun t ht =>
      lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t (hsub1 ht)))
    have hCF_on : ∀ t ∈ Icc s₀ s_end, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
      hcf (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t (hsub1 ht))) ν hνI
    have hmisc_on : ∀ t ∈ Icc s₀ s_end, β_misc ≤ y.β t := fun t ht =>
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge t (hsub1 ht))
    have hcut_on : ∀ t ∈ Icc s₀ s_end,
        1 ≤ cutPoint C.Kh ((y.state t).P ν) ∧ cutPoint C.Kh ((y.state t).P ν) ≤ 2 ∧
        aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * (1 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤
          cutPoint C.Kh ((y.state t).P ν) := fun t ht =>
      hcut (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t (hsub1 ht))) ν hνI
    -- Define scalar barrier profiles
    let Θf : ℝ → ℝ := fun t => (y.state t).Theta ρ
    let Wf : ℝ → ℝ := fun t => calW (y.β t)
    let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
    let δf : ℝ → ℝ := fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
    let bhf : ℝ → ℝ := fun t => cutPoint C.Kh ((y.state t).P ν)
    let Tb : ℝ → ℝ → ℝ := flatBar C.R (ρ : ℝ) Θf Wf y.h lamf δf bhf (fun t z => profW ν (y.β t) z)
    have hδ_eq : ∀ t, δf t = NδM.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ) := fun t => by
      dsimp only [δf, NδM, ChartState.a, ChartTraj.state]; unfold deltaScale; rw [PosPoly.eval_mul]; ring
    -- Continuity on `Icc s₀ s_end`
    have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hda, _, _⟩ := (hCF_on t ht).hda
      exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
    have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_on t ht).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
    have hW_c : ContinuousOn Wf (Icc s₀ s_end) := by
      unfold Wf calW
      have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_on t ht).ne')
      exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
        (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
    have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s_end) := by
      unfold ChartState.B chartB
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_on t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hΘ_c : ContinuousOn Θf (Icc s₀ s_end) := by
      unfold Θf ChartState.Theta
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_on t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hlam_c : ContinuousOn lamf (Icc s₀ s_end) :=
      Real.continuous_exp.comp_continuousOn (((hW_c.sub hB_c).div_const 2).add (hctx.cont_h.mono hsubE))
    have hbh_c : ContinuousOn bhf (Icc s₀ s_end) :=
      continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_on t ht).hPb).ne')).sub continuousOn_const).div
        hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_on t ht).hPb).ne')
    have hδ_c : ContinuousOn δf (Icc s₀ s_end) :=
      (((NδM.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _).mul
        ((hctx.cont_β.mono hsubE).rpow_const fun t ht => Or.inl (hβ0_on t ht).ne')).congr fun t _ => hδ_eq t
    -- Global continuous moving endpoint `ℓ(t) := (lam * bh)(clampIcc' s₀ s_end t)`
    let ℓ : ℝ → ℝ := fun t => lamf (clampIcc' s₀ s_end t) * bhf (clampIcc' s₀ s_end t)
    have hℓ_cont : Continuous ℓ :=
      (hlam_c.mul hbh_c).comp_continuous (clampIcc'_continuous s₀ s_end) (clampIcc'_mem hs_end.1.le)
    have hℓ_eq : ∀ t ∈ Icc s₀ s_end, ℓ t = lamf t * bhf t := fun t ht => by
      dsimp only [ℓ]; rw [clampIcc'_eq_self ht]
    -- Key asymptotic bounds on `Icc s₀ s_end` (especially `lam * bh ≤ 2 R` and `B` largeness)
    have hasym_on : ∀ t ∈ Icc s₀ s_end,
        let a := (y.state t).a ν; let B := (y.state t).B ρ
        A_small ≤ a ∧ K_B * a ≤ B ∧ |y.h t| ≤ 1 / 8 ∧ |(y.state t).Wh| ≤ 6 * a ∧
        lamf t ≤ C.R ∧ lamf t * bhf t ≤ 2 * C.R ∧ lamf t ^ 2 ≤ η * a * C.R ^ 2 ∧
        2 * |Real.log ((y.state t).P ν)| + 2 * |Real.log C.R| + 4 + Cflat + 2 ≤ η * B ∧
        (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) * Real.exp ((y.state t).Wh - (1 - σρ ^ (ρ : ℝ)) * B) ≤ η * a := by
      intro t ht a B
      have ht1 := hsub1 ht
      have hFc := hCF_on t ht
      have hβt := hβge t ht1
      have hH := hH1 t ht1
      have hK0 := hctx.K_pos t (hsubE ht)
      have ha50 : (50000 : ℝ) ≤ a := hFc.ha
      have ha1 : 1 ≤ a := by linarith only [ha50]
      have ha0 : 0 < a := by linarith only [ha1]
      have hloga : Real.log (y.β t) ≤ a := hFc.hloga
      have hlogβ : A_small ≤ Real.log (y.β t) := by
        have h1 : Real.exp A_small ≤ y.β t := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_on t ht)
        have hl := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at hl
      have ha_small : A_small ≤ a := hlogβ.trans hloga
      have hBlow : cB1 * (y.β t) ^ pExp ρ ≤ B := by
        unfold B ChartState.B chartB cB1
        rw [← Real.mul_rpow (by positivity) (hβ0_on t ht).le]
        apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_on t ht).le) _ hp0.le
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (hβ0_on t ht).le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hH.2.1 hρ0.le)
      have hBbig : (K_B + 10) * a ≤ B := by
        have h1 : β_Bbig ≤ y.β t :=
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))).trans
            (hmisc_on t ht)
        have h2 := hBbig_ev (y.β t) h1 a ha0.le hFc.halog
        rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcB1_pos] at h2
        exact h2.trans (by rw [mul_comm]; exact hBlow)
      have hKB_B : K_B * a ≤ B := by linarith only [hBbig, ha0]
      have hh1 : |y.h t| ≤ 1 / 8 := by
        have h1 := hsm_g (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβt)
          a ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval a * M₀.eval a * (y.β t) ^ (-(pExp ρ - 1)) = Ng.eval a * deltaScale M₀ ρ a (y.β t) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1
        have h2 := hH.2.2.2.2.trans h1
        linarith only [h2, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
      have hWh6 : |(y.state t).Wh| ≤ 6 * a := by
        have hlog25 : 25 ≤ Real.log (y.β t) := (le_max_right _ _).trans hlogβ
        have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
          linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog25] : 0 < Real.log (y.β t))]
        have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlog25])
        rw [abs_le]; constructor <;> unfold ChartState.Wh calW <;> dsimp only [ChartTraj.state] <;>
          linarith only [hlog25, hll, hll0, hloga, (abs_le.mp hh1).1, (abs_le.mp hh1).2, ha1]
      have hKB2 : 2 * (6 + |Real.log (η * C.R ^ 2)| + |Real.log C.R| + 10) ≤ K_B :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hlam_exp : lamf t ^ 2 = Real.exp ((y.state t).Wh - B) := by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) ^ 2 = _
        rw [sq, ← Real.exp_add]; congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
      have hlam_R : lamf t ≤ C.R := by
        have h1 : ((y.state t).Wh - B) / 2 ≤ Real.log C.R := by
          nlinarith only [hKB_B, hKB2, (abs_le.mp hWh6).2, neg_abs_le (Real.log C.R), abs_nonneg (Real.log (η * C.R ^ 2)), abs_nonneg (Real.log C.R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log C.hR_pos] at h2
        refine le_of_eq_of_le ?_ h2
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
        congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
      have hlb : lamf t * bhf t ≤ 2 * C.R := by
        have hbh2 := (hcut_on t ht).2.1
        have h1 := mul_le_mul hlam_R hbh2 (by linarith only [(hcut_on t ht).1]) C.hR_pos.le
        linarith only [h1]
      have hlam2 : lamf t ^ 2 ≤ η * a * C.R ^ 2 := by
        rw [hlam_exp]
        have h1 : (y.state t).Wh - B ≤ Real.log (η * C.R ^ 2) := by
          nlinarith only [hKB_B, hKB2, (abs_le.mp hWh6).2, neg_abs_le (Real.log (η * C.R ^ 2)),
            abs_nonneg (Real.log (η * C.R ^ 2)), abs_nonneg (Real.log C.R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (mul_pos hη0 (pow_pos C.hR_pos 2))] at h2
        have hR2 : 0 ≤ C.R ^ 2 := sq_nonneg C.R
        nlinarith only [h2, ha1, hη0, hR2, mul_nonneg hη0.le hR2]
      have hlarge : 2 * |Real.log ((y.state t).P ν)| + 2 * |Real.log C.R| + 4 + Cflat + 2 ≤ η * B := by
        have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := hFc.hPb
        have hlogP0 : 0 ≤ Real.log ((y.state t).P ν) := Real.log_nonneg (le_trans (by norm_num) hP8)
        have hlogP_le : |Real.log ((y.state t).P ν)| ≤ a := by rw [abs_of_nonneg hlogP0]; exact hFc.hlogP
        have hKB1 : (2 + 2 * |Real.log C.R| + 6 + Cflat) / η ≤ K_B :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have h1 := mul_le_mul_of_nonneg_left hKB1 hη0.le
        rw [mul_div_cancel₀ _ hη0.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left hKB_B hη0.le
        nlinarith only [h1, h2, hlogP_le, ha1, abs_nonneg (Real.log C.R), hCflat0]
      have hexp : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) * Real.exp ((y.state t).Wh - (1 - σρ ^ (ρ : ℝ)) * B) ≤ η * a := by
        have hqeq : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) = y.β t / y.K t := (DynCold.theta_facts hρ (hβ0_on t ht) hK0).2.1.symm
        rw [hqeq]
        have hq_hi : y.β t / y.K t ≤ 2 * y.β t / C.Kminus := by
          have hKm2 : 0 < C.Kminus / 2 := by linarith only [C.hKminus_pos]
          have h1 : y.β t / y.K t ≤ y.β t / (C.Kminus / 2) := div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
          linarith only [h1, show y.β t / (C.Kminus / 2) = 2 * y.β t / C.Kminus by ring]
        have hKB3 : 2 * (6 + 4) / (1 - σρ ^ (ρ : ℝ)) ≤ K_B := le_max_right _ _
        have hWh_half : (y.state t).Wh ≤ (1 - σρ ^ (ρ : ℝ)) / 2 * B := by
          have h1 := mul_le_mul_of_nonneg_left hKB3 hcρ_pos.le
          rw [mul_div_cancel₀ _ hcρ_pos.ne'] at h1
          have h2 := mul_le_mul_of_nonneg_left hKB_B hcρ_pos.le
          nlinarith only [h1, h2, (abs_le.mp hWh6).2, ha0]
        have hB_ge_2β : 2 * y.β t / (1 - σρ ^ (ρ : ℝ)) ≤ B := by
          have h1 : β_expB ≤ y.β t :=
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))).trans
              (hmisc_on t ht)
          have h2 := hExpB_ev (y.β t) h1 a ha0.le hFc.halog
          simp only [pow_zero, mul_one] at h2
          have h3 : 2 / ((1 - σρ ^ (ρ : ℝ)) * cB1) * y.β t ≤ (y.β t) ^ pExp ρ := by
            have hmul := mul_le_mul_of_nonneg_right h2 (hβ0_on t ht).le
            have hpow : (y.β t) ^ (pExp ρ - 1) * y.β t = (y.β t) ^ pExp ρ := by
              rw [Real.rpow_sub (hβ0_on t ht), Real.rpow_one, div_mul_cancel₀ _ (hβ0_on t ht).ne']
            linarith only [hmul, hpow]
          have h4 := mul_le_mul_of_nonneg_left h3 hcB1_pos.le
          have h5 : cB1 * (2 / ((1 - σρ ^ (ρ : ℝ)) * cB1) * y.β t) = 2 * y.β t / (1 - σρ ^ (ρ : ℝ)) := by
            field_simp [hcB1_pos.ne', hcρ_pos.ne']
          linarith only [h4, h5, hBlow]
        have hexpo_le : (y.state t).Wh - (1 - σρ ^ (ρ : ℝ)) * B ≤ -(y.β t) := by
          have h1 := mul_le_mul_of_nonneg_left hB_ge_2β hcρ_pos.le
          rw [mul_div_cancel₀ _ hcρ_pos.ne'] at h1
          linarith only [hWh_half, h1]
        have hqexp : 2 * y.β t / C.Kminus * Real.exp (-(y.β t)) ≤ η := by
          have h1 : β_expq ≤ y.β t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_on t ht)
          have h2 := hExpq_ev (y.β t) h1
          rw [one_mul, pow_one] at h2
          have h3 : 2 / (C.Kminus * η) * y.β t ≤ Real.exp (y.β t) := by
            have hKη : 0 < 2 / (C.Kminus * η) := div_pos two_pos (mul_pos C.hKminus_pos hη0)
            exact (by nlinarith only [hβ0_on t ht, hKη] :
              2 / (C.Kminus * η) * y.β t ≤ (2 / (C.Kminus * η) + 1) * (y.β t + 1)).trans h2
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have h4 := mul_le_mul_of_nonneg_left h3 hη0.le
          have h5 : η * (2 / (C.Kminus * η) * y.β t) = 2 * y.β t / C.Kminus := by
            field_simp [hη0.ne', C.hKminus_pos.ne']
          linarith only [h4, h5]
        have hmul := mul_le_mul hq_hi (Real.exp_le_exp.mpr hexpo_le) (Real.exp_pos _).le
          (div_nonneg (mul_nonneg zero_le_two (hβ0_on t ht).le) C.hKminus_pos.le)
        exact hmul.trans (hqexp.trans (le_mul_of_one_le_right hη0.le ha1))
      exact ⟨ha_small, hKB_B, hh1, hWh6, hlam_R, hlb, hlam2, hlarge, hexp⟩
    -- Continuity and boundedness of `Tb` on `D := {p | p.1 ∈ Icc s₀ s_end ∧ ℓ p.1 ≤ p.2}`
    set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ ℓ p.1 ≤ p.2}
    have hU_c : ContinuousOn (fun t => 6 * C.R / lamf t) (Icc s₀ s_end) :=
      continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
    obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
    set Xmax : ℝ := max M_z 1
    have hz_range : ∀ p ∈ D, flatEll C.R p.2 / lamf p.1 ∈ Icc (1 : ℝ) Xmax ∧
        bhf p.1 ≤ flatEll C.R p.2 / lamf p.1 := by
      intro p hp
      have hlam0 : 0 < lamf p.1 := Real.exp_pos _
      have hlb : lamf p.1 * bhf p.1 ≤ 2 * C.R := (hasym_on p.1 hp.1).2.2.2.2.2.1
      have hℓp : lamf p.1 * bhf p.1 ≤ p.2 := by rw [← hℓ_eq p.1 hp.1]; exact hp.2
      have hfe_lo : lamf p.1 * bhf p.1 ≤ flatEll C.R p.2 := by
        have h1 := flatEll_monotone C.hR_pos hℓp
        rwa [flatEll_of_le C.hR_pos (by linarith only [hlb, C.hR_pos])] at h1
      have hfe_hi : flatEll C.R p.2 ≤ 6 * C.R := by
        have h1 := flatEll_monotone C.hR_pos (le_max_left p.2 (8 * C.R))
        rwa [flatEll_of_ge C.hR_pos (le_max_right _ _)] at h1
      have hz_bh : bhf p.1 ≤ flatEll C.R p.2 / lamf p.1 := by
        rw [le_div_iff₀ hlam0]; linarith only [hfe_lo]
      have hz_hi : flatEll C.R p.2 / lamf p.1 ≤ Xmax := by
        have h1 : flatEll C.R p.2 / lamf p.1 ≤ 6 * C.R / lamf p.1 :=
          div_le_div_of_nonneg_right hfe_hi hlam0.le
        have h2 : 6 * C.R / lamf p.1 ≤ M_z :=
          (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_z p.1 hp.1)
        exact h1.trans (h2.trans (le_max_left _ _))
      exact ⟨⟨(hcut_on p.1 hp.1).1.trans hz_bh, hz_hi⟩, hz_bh⟩
    have hTb_cont : ContinuousOn (Function.uncurry Tb) D := by
      have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
      have hz_c : ContinuousOn (fun p : ℝ × ℝ => flatEll C.R p.2 / lamf p.1) D :=
        ((flatEll_contDiff.continuous.continuousOn).comp continuousOn_snd fun _ _ => mem_univ _).div
          (hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1) fun _ _ => (Real.exp_pos _).ne'
      have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) (flatEll C.R p.2 / lamf p.1)) D := by
        have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2)
          (f := fun p : ℝ × ℝ => (y.β p.1, flatEll C.R p.2 / lamf p.1))
          hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk hz_c)
          fun p hp => ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hmisc_on p.1 hp.1),
            ⟨by linarith only [(hz_range p hp).1.1], (hz_range p hp).1.2⟩⟩
        exact h1
      have hθ_c : ContinuousOn (fun p : ℝ × ℝ => (bhf p.1 / (flatEll C.R p.2 / lamf p.1)) ^ (1 / 2 : ℝ)) D :=
        ((hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).div hz_c fun p hp =>
          (by linarith only [(hz_range p hp).1.1] : (0 : ℝ) < flatEll C.R p.2 / lamf p.1).ne').rpow_const
          fun _ _ => Or.inr (by norm_num)
      have hq_c : ContinuousOn (fun p : ℝ × ℝ => (ρ : ℝ) * Θf p.1 ^ ((ρ : ℝ) - 1)) D :=
        continuousOn_const.mul ((hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).rpow_const
          fun p hp => Or.inl (DynCold.theta_facts hρ (hβ0_on p.1 hp.1) (hctx.K_pos p.1 (hsubE hp.1))).1.ne')
      have hnum_c : ContinuousOn (fun p : ℝ × ℝ =>
          (profW ν (y.β p.1) (flatEll C.R p.2 / lamf p.1) - Wf p.1 - 2 * y.h p.1) +
            δf p.1 * (2 - (bhf p.1 / (flatEll C.R p.2 / lamf p.1)) ^ (1 / 2 : ℝ))) D :=
        ((hw_c.sub (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).sub
          (continuousOn_const.mul ((hctx.cont_h.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1))).add
          ((hδ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul (continuousOn_const.sub hθ_c))
      exact (hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).add
        (hnum_c.div hq_c fun p hp =>
          (mul_pos hρ0 (Real.rpow_pos_of_pos (DynCold.theta_facts hρ (hβ0_on p.1 hp.1)
            (hctx.K_pos p.1 (hsubE hp.1))).1 _)).ne')
    have hTb_bdd : ∃ M, ∀ t ∈ Icc s₀ s_end, ∀ X, ℓ t ≤ X → |Tb t X| ≤ M := by
      -- Since `flatEll C.R X / lamf t ∈ [1, Xmax]`, `Tb t X` factors through a continuous function on the compact rectangle `Icc s₀ s_end ×ˢ Icc 1 Xmax`!
      set K_rec : Set (ℝ × ℝ) := Icc s₀ s_end ×ˢ Icc (1 : ℝ) Xmax
      have hK_comp : IsCompact K_rec := isCompact_Icc.prod isCompact_Icc
      let G : ℝ × ℝ → ℝ := fun q =>
        Θf q.1 + ((profW ν (y.β q.1) q.2 - Wf q.1 - 2 * y.h q.1) +
          δf q.1 * (2 - (bhf q.1 / q.2) ^ (1 / 2 : ℝ))) / ((ρ : ℝ) * Θf q.1 ^ ((ρ : ℝ) - 1))
      have hG_c : ContinuousOn G K_rec := by
        have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
        have hw_c : ContinuousOn (fun q : ℝ × ℝ => profW ν (y.β q.1) q.2) K_rec := by
          have h1 := ContinuousOn.comp (g := fun p : ℝ × ℝ => profW ν p.1 p.2)
            (f := fun q : ℝ × ℝ => (y.β q.1, q.2))
            hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1).prodMk continuousOn_snd)
            fun q hq => ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hmisc_on q.1 hq.1),
              ⟨by linarith only [hq.2.1], hq.2.2⟩⟩
          exact h1
        have hθ_c : ContinuousOn (fun q : ℝ × ℝ => (bhf q.1 / q.2) ^ (1 / 2 : ℝ)) K_rec :=
          ((hbh_c.comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1).div continuousOn_snd fun q hq =>
            (by linarith only [hq.2.1] : (0 : ℝ) < q.2).ne').rpow_const fun _ _ => Or.inr (by norm_num)
        have hq_c : ContinuousOn (fun q : ℝ × ℝ => (ρ : ℝ) * Θf q.1 ^ ((ρ : ℝ) - 1)) K_rec :=
          continuousOn_const.mul ((hΘ_c.comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1).rpow_const
            fun q hq => Or.inl (DynCold.theta_facts hρ (hβ0_on q.1 hq.1) (hctx.K_pos q.1 (hsubE hq.1))).1.ne')
        exact (hΘ_c.comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1).add
          ((((hw_c.sub (hW_c.comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1)).sub
            (continuousOn_const.mul ((hctx.cont_h.mono hsubE).comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1))).add
            ((hδ_c.comp (continuousOn_fst (s := K_rec)) fun _ hq => hq.1).mul (continuousOn_const.sub hθ_c))).div
            hq_c fun q hq => (mul_pos hρ0 (Real.rpow_pos_of_pos (DynCold.theta_facts hρ (hβ0_on q.1 hq.1)
              (hctx.K_pos q.1 (hsubE hq.1))).1 _)).ne')
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_c
      exact ⟨M, fun t ht X hX => by
        have hq : (t, flatEll C.R X / lamf t) ∈ K_rec := ⟨ht, (hz_range (t, X) ⟨ht, hX⟩).1⟩
        simpa [G, Tb, flatBar, Real.norm_eq_abs] using hM (t, flatEll C.R X / lamf t) hq⟩
    -- Supersolution property of `Tb` on `Ioc s₀ s_end × {X > ℓ t}` (split at `X < 4 R` vs `X ≥ 4 R`)
    have hsuper_all : ∀ t ∈ Ioc s₀ s_end, ∀ X, ℓ t < X →
        DifferentiableAt ℝ (fun σ => Tb σ X) t ∧
        DifferentiableAt ℝ (Tb t) X ∧
        DifferentiableAt ℝ (deriv (Tb t)) X ∧
        lamf t ^ 2 * (deriv (deriv (Tb t)) X + F (y.τ t) X * expPow ρ (Tb t X)) ≤
          deriv (fun σ => Tb σ X) t := by
      intro t ht X hX
      have htI := Ioc_subset_Icc_self ht
      have ht1 := hsub1 htI
      have hts := hIoc_sub ht
      have hte := hIoc_ext ht
      have hFc := hCF_on t htI
      have hβt := hβge t ht1
      have hH := hH1 t ht1
      have hK0 := hctx.K_pos t (hsubE htI)
      have hβ0 := hβ0_on t htI
      have hlam0 : 0 < lamf t := Real.exp_pos _
      have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
      have ha1 : 1 ≤ (y.state t).a ν := by linarith only [ha50]
      have ha0 : 0 < (y.state t).a ν := by linarith only [ha1]
      have hbh1 : 1 ≤ bhf t := (hcut_on t htI).1
      have hbh2 : bhf t ≤ 2 := (hcut_on t htI).2.1
      have hbh0 : 0 < bhf t := by linarith only [hbh1]
      have hX_gt : lamf t * bhf t < X := by rwa [hℓ_eq t htI] at hX
      have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
        (hctx.deriv_β t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
        (hctx.deriv_K t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdh : DifferentiableAt ℝ y.h t :=
        (hctx.contDiff_h.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hte)).differentiableAt
          (Icc_mem_nhds hte.1 hte.2)
      have hc_eq := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t hts
      -- Apply `hotflatv5_reference_chart` at `t`!
      have hH_ref : |(y.state t).b| + |y.h t| + |y.cVel ν t| ≤
          Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) := by
        rw [← hc_eq]; exact hH.2.2.2.2
      have hβref_le : βref ≤ y.β t :=
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβt
      obtain ⟨hann, haeff_r, hWh_r, _, hδ_r, hδs_r, hbhs_r, ⟨hWh_diff, hB_diff, hδ_diff, hbh_diff⟩, _⟩ :=
        href_pt y t hβref_le hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 hH_ref hdβ hdK hdh
      have hδ_eq_fun : δf = fun σ => NδM.eval (refA ν (y.β σ)) * (y.β σ) ^ (1 - pExp ρ) := funext hδ_eq
      have hδd : HasDerivAt δf (deriv δf t) t := by rw [hδ_eq_fun]; exact hδ_diff.hasDerivAt
      have hbhd : HasDerivAt bhf (deriv bhf t) t := hbh_diff.hasDerivAt
      have hδ_le_εref : δf t ≤ ε_ref := by rw [hδ_eq]; exact hδ_r
      have hδs_le : |deriv δf t| ≤ Cflat * (y.state t).speedE ν ρ * δf t := by
        rw [hδ_eq_fun]; exact hδs_r
      have hδ0 : 0 ≤ δf t := mul_nonneg (Nδ.eval_nonneg ha0.le)
        (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
      have hδ1 : δf t ≤ 1 := hδ_le_εref.trans ((le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)))
      have hBW : 2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) := by
        have h8 : 8 * (ρ : ℝ) * C.Kplus ≤ y.β t :=
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hmisc_on t htI)
        have he1 : Real.exp 1 ≤ y.β t :=
          (Real.exp_le_exp.mpr (le_trans (by norm_num : (1 : ℝ) ≤ 25) (le_max_right _ _))).trans
            ((le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_on t htI))
        exact DynCold.two_calWdot_le hρ he1 hK0 hH.2.1 h8
      have he_le_sm1 : Cflat * (y.state t).speedE ν ρ ≤ η / 2 := by
        have h1 := hsm_e1 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν) ha1 hFc.halog
        simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
        have h2 := mul_le_mul_of_nonneg_left hH.2.2.2.1 hCflat0.le
        have h3 : Cflat * (Ng.eval ((y.state t).a ν) * (y.β t) ^ (-pExp ρ)) =
            Ng.eval ((y.state t).a ν) * Cflat * (y.β t) ^ (-pExp ρ) := by ring
        linarith only [h1, h2, h3]
      have he_le_sm2 : Nflat.eval ((y.state t).a ν) * (y.state t).speedE ν ρ ≤ min (η / 2) (1 / 6) := by
        have h1 := hsm_e2 (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have h2 := mul_le_mul_of_nonneg_left hH.2.2.2.1 (Nflat.eval_nonneg ha0.le)
        have h3 : Nflat.eval ((y.state t).a ν) * (Ng.eval ((y.state t).a ν) * (y.β t) ^ (-pExp ρ)) =
            Ng.eval ((y.state t).a ν) * Nflat.eval ((y.state t).a ν) * (y.β t) ^ (-pExp ρ) := by ring
        linarith only [h1, h2, h3]
      have haeff_abs : |y.aEff ν t - (y.state t).a ν| ≤ ε_ref * (y.state t).a ν := by
        have ha0' : 0 < refA ν (y.β t) := ha0
        have h1 : y.aEff ν t / refA ν (y.β t) - 1 = (y.aEff ν t - refA ν (y.β t)) / refA ν (y.β t) := by
          field_simp [ha0'.ne']
        rw [h1, abs_div, abs_of_pos ha0', div_le_iff₀ ha0'] at haeff_r; exact haeff_r
      have hode_t : ∀ z, 0 < z → PhysODE (refA ν (y.β t)) (refMu ν (y.β t)) ν
          (profF ν (y.β t)) (profF' ν (y.β t)) (profW ν (y.β t)) (profW' ν (y.β t)) z := fun z _ =>
        (hode_all ν hνI (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans (hmisc_on t htI))).1 z
      -- Split at `X < 4 * C.R` vs `4 * C.R ≤ X`!
      rcases lt_or_ge X (4 * C.R) with hX_lt | hX_ge
      · -- Inner hot region `λ bh < X < 4 R`: exact chart PDE identity + `plus_residual_lower` + `hot_forcing_family` + `(R5)`!
        set x : ℝ := X / lamf t
        have hx_gt : bhf t < x := by rw [lt_div_iff₀ hlam0]; linarith only [hX_gt]
        have hx_lt : x < 4 * (y.state t).Xi ρ C.R := by
          show X / lamf t < 4 * (C.R / lamf t); rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hX_lt hlam0
        have hx1 : 1 ≤ x := hbh1.trans hx_gt.le
        have hx0 : 0 < x := by linarith only [hx1]
        have hβfd_lt : βfd < y.β t := by
          have h1 : βfd + 1 ≤ y.β t := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))).trans (hmisc_on t htI)
          linarith only [h1]
        have hdβ_e : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t :=
          hdβ.congr_deriv (mul_comm _ _)
        have hwf := hfd_chart ν hνI hβfd_lt hx0 hdβ_e
        obtain ⟨hd_t, hd_x, hd_xx, hid⟩ := flatBar_inner_pde_id hρ C.hR_pos hν0
          (hctx.β_gt_one t (hsubE htI)) hK0 hBW hdβ hdK hdh hδd hbhd hbh0 hX_gt hX_lt hode_t hwf
        refine ⟨hd_t, hd_x, hd_xx, ?_⟩
        -- Prove the RHS of `hid` is `≥ 0`!
        set θ : ℝ := √(bhf t / x)
        have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
        have hθ1 : θ ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hx0).mpr hx_gt.le)
        set a := (y.state t).a ν
        set P := (y.state t).P ν
        set B := (y.state t).B ρ
        set ε := (y.state t).eps ν ρ
        set e := (y.state t).speedE ν ρ
        set c := y.cVel ν t
        set yh := (y.state t).yh ν x
        set Vp := δf t * (2 - θ)
        have he0 : 0 ≤ e := hH.2.2.1
        have hμ0 : 0 < refMu ν (y.β t) := hFc.hmu
        have he_le_ε : e ≤ ε := by
          show e ≤ e + Real.exp (2 * y.h t) * refMu ν (y.β t)
          linarith only [mul_nonneg (Real.exp_pos (2 * y.h t)).le hμ0.le]
        have hε0 : 0 ≤ ε := he0.trans he_le_ε
        -- (a) Lower bound on `𝓛 V₊` via `plus_residual_lower`
        have haeff_sub : 2 / 3 * a ≤ y.aEff ν t - deriv bhf t / bhf t := by
          have h1 : ε_ref ≤ 1 / 12 := (min_le_left _ _).trans (min_le_right _ _)
          have h2 : |y.aEff ν t - a| ≤ (1 / 12) * a := haeff_abs.trans (mul_le_mul_of_nonneg_right h1 ha0.le)
          have h3 : |deriv bhf t / bhf t| ≤ 1 / 6 := hbhs_r.trans (he_le_sm2.trans (min_le_right _ _))
          linarith only [(abs_le.mp h2).1, (abs_le.mp h3).2, ha1]
        have hδε_bd : |deriv δf t - ε * δf t| ≤ Cprime * ε * δf t := by
          have h1 : |deriv δf t| ≤ Cflat * ε * δf t :=
            hδs_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le_ε hCflat0.le) hδ0)
          have h2 := abs_sub (deriv δf t) (ε * δf t)
          rw [abs_of_nonneg (mul_nonneg hε0 hδ0)] at h2
          dsimp only [Cprime]; linarith only [h1, h2]
        have hL_low : 1 / 3 * a * δf t * θ - 2 * (Cprime * ε * δf t) ≤
            1 / 2 * δf t * (y.aEff ν t - deriv bhf t / bhf t) * θ + 3 / 4 * δf t * θ / x ^ 2 +
              (deriv δf t - ε * δf t) * (2 - θ) :=
          plus_residual_lower hδ0 hθ0 (by linarith only [hθ1]) haeff_sub hδε_bd
        -- (b) Upper bound on forcing `g` via `hot_forcing_family`
        have hβfrc_le : βfrc ≤ y.β t :=
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβt
        have hfrc_x := hfrc (y.β t) hβfrc_le ν hνI (y.h t) e ε c
          (by linarith only [(hasym_on t htI).2.2.1]) he0 he_le_ε x ((hcut_on t htI).2.2.trans hx_gt.le)
        have hg_eq : -((1 / ν) * profEvalE ν (y.β t) x * profF ν (y.β t) x) -
            e * refSdotV ν (y.β t) x + ε * yh + c * (-(x * profW' ν (y.β t) x) - 2) =
            -profR canonK canonK' ν (y.β t) x - e * (y.β t * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) (y.β t)) +
              ε * (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x - calW (y.β t) - 2 * y.h t) +
              c * (-(x * asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) - 2) := by
          have hw_eq : ∀ b, profW ν b x = asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
            show asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x| = _; rw [abs_of_pos hx0]
          have hf_eq : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
            show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _; rw [abs_of_pos hx0]
          have hw'_eq : profW' ν (y.β t) x = asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x :=
            ite_eq_left hx0.le
          have hsdot_eq : refSdotV ν (y.β t) x =
              y.β t * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) (y.β t) := by
            unfold refSdotV refDot; congr 2; exact funext hw_eq
          unfold profR profEvalE yh ChartState.yh ChartState.Wh
          dsimp only [ChartTraj.state]
          rw [hw_eq, hf_eq, hw'_eq, hsdot_eq]; ring
        have hg_up : -((1 / ν) * profEvalE ν (y.β t) x * profF ν (y.β t) x) -
            e * refSdotV ν (y.β t) x + ε * yh + c * (-(x * profW' ν (y.β t) x) - 2) ≤
            ε * (2 * C₀ - 2 * Real.log x) + |c| * (2 * C₀ / (a * x ^ 2) + P ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ))) := by
          rw [hg_eq]; exact hfrc_x.2.1
        -- (c) Bound `|c| * (...) ≤ (1 / 9) * a * δ * θ`
        have hc_le_δ : |c| ≤ δf t := by
          have h1 : |c| ≤ Ng.eval a * deltaScale M₀ ρ a (y.β t) := by
            rw [← hc_eq]; linarith only [hH.2.2.2.2, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
          have h2 : Ng.eval a ≤ Nδ.eval a := by linarith only [hNδ_ge a ha0.le]
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)))
        have hx_inv_θ : 1 / x ^ 2 ≤ θ ∧ x ^ (-(7 / 4 : ℝ)) ≤ θ := by
          have h1x : 1 / x ≤ bhf t / x := div_le_div_of_nonneg_right hbh1 hx0.le
          have hsq : x ^ (-(1 / 2 : ℝ)) ≤ θ := by
            rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← one_div]
            exact Real.sqrt_le_sqrt h1x
          constructor
          · have h2 : 1 / x ^ 2 = x ^ (-2 : ℝ) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
            rw [h2]; exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hsq
          · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hsq
        have hP0 : 0 < P := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hc_term : |c| * (2 * C₀ / (a * x ^ 2) + P ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ))) ≤
            (1 / 9) * a * δf t * θ := by
          have ha_big : 18 * C₀ + 18 ≤ a := (le_max_left _ _).trans (hasym_on t htI).1
          have hP1 : 1 ≤ P := le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 8) hFc.hPb
          have hPinv : P ^ (-1 : ℝ) ≤ 1 := by rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hP1
          have hbr : 2 * C₀ / (a * x ^ 2) + P ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ (2 * C₀ / a + 1) * θ := by
            have h1 : 2 * C₀ / (a * x ^ 2) = (2 * C₀ / a) * (1 / x ^ 2) := by ring
            have h2 : (2 * C₀ / a) * (1 / x ^ 2) ≤ (2 * C₀ / a) * θ :=
              mul_le_mul_of_nonneg_left hx_inv_θ.1 (by positivity)
            have h3 : P ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ 1 * θ :=
              mul_le_mul hPinv hx_inv_θ.2 (Real.rpow_nonneg hx0.le _) zero_le_one
            linarith only [h1, h2, h3]
          have hcoef : 2 * C₀ / a + 1 ≤ (1 / 9) * a := by
            have h1 : 2 * C₀ / a ≤ 2 * C₀ := div_le_self (by positivity) ha1
            linarith only [h1, ha_big]
          calc |c| * (2 * C₀ / (a * x ^ 2) + P ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)))
              ≤ δf t * ((2 * C₀ / a + 1) * θ) :=
                mul_le_mul hc_le_δ hbr (by positivity) hδ0
            _ ≤ δf t * (((1 / 9) * a) * θ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hθ0) hδ0
            _ = (1 / 9) * a * δf t * θ := by ring
        -- (d) Bound crossing reaction term `≤ (1 / 9) * a * δ * θ` from `(R5)` `hcross`
        have hcross_term : ν⁻¹ * (profEvalE ν (y.β t) x * Real.exp (Vp + lawQB ρ B (yh + Vp)) *
            (y.state t).fullFuel ν ρ F x) ≤ (1 / 9) * a * δf t * θ := by
          have hVp_le : Vp ≤ 2 * δf t := by unfold Vp; nlinarith only [hδ0, hθ0]
          have hVp_nn : 0 ≤ Vp := mul_nonneg hδ0 (by linarith only [hθ1])
          have hsc := hsc_main (y.state t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) hH.1 hH.2.1
            (le_trans (by linarith only [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)] :
              |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t|) hH.2.2.2.2)
          have hyh_lo : -B ≤ yh := hsc.1 x ⟨hx0.le, hx_lt.le⟩
          have hB0 : 0 < B := Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 hK0)) _
          have hphys : 0 ≤ 1 + (yh + Vp) / ((ρ : ℝ) * B) := by
            have h1 : (-1 : ℝ) / 2 ≤ (yh + Vp) / ((ρ : ℝ) * B) := by
              rw [div_le_div_iff₀ two_pos (mul_pos hρ0 hB0)]; nlinarith only [hyh_lo, hVp_nn, hρ2, hB0]
            linarith only [h1]
          have hcr := hcross t ht1 x ⟨hx_gt.le, hx_lt.le⟩ Vp hVp_le hphys
          have hPjf : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 8) hFc.hPb) (by linarith only [hJf0])
          have hδ_tiny : ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * δf t ≤ 1 / 9 := by
            have h1 : δf t ≤ 1 / (9 * ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) + 1) :=
              hδ_le_εref.trans ((min_le_right _ _).trans (min_le_right _ _))
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)))
            have hden : 0 < 9 * ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) + 1 := by positivity
            have h3 : ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * (1 / (9 * ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) + 1)) ≤ 1 / 9 := by
              rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 9)]
              linarith only [show (0 : ℝ) < 1 from one_pos]
            exact h2.trans h3
          have hmul := mul_le_mul_of_nonneg_left hcr (inv_nonneg.mpr hν0.le)
          calc ν⁻¹ * (profEvalE ν (y.β t) x * Real.exp (Vp + lawQB ρ B (yh + Vp)) * (y.state t).fullFuel ν ρ F x)
              ≤ ν⁻¹ * (Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * a * δf t ^ 2 * P ^ (-C.Jf) * θ) := hmul
            _ = (ν⁻¹ * Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * δf t) * P ^ (-C.Jf) * (a * δf t * θ) := by ring
            _ ≤ (1 / 9) * 1 * (a * δf t * θ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hδ_tiny hPjf (Real.rpow_nonneg hP0.le _) (by norm_num))
                  (by positivity)
            _ = (1 / 9) * a * δf t * θ := by ring
        -- (e) Bound `2 * Cprime * ε * δ + ε * (2 C₀ - 2 log x) ≤ (1 / 9) * a * δ * θ` by splitting at `Xstar`!
        have hε_term : 2 * (Cprime * ε * δf t) + ε * (2 * C₀ - 2 * Real.log x) ≤ (1 / 9) * a * δf t * θ := by
          rcases le_or_gt Xstar x with hx_big | hx_sm
          · -- `x ≥ Xstar`: `ε * (2 C₀ - 2 log x) ≤ -ε` and `2 Cprime δ ≤ 1` ⇒ LHS ≤ 0 ≤ RHS!
            have h1 : ε * (2 * C₀ - 2 * Real.log x) ≤ -ε := hfrc_x.2.2.2 hx_big
            have hδ_sm : 2 * Cprime * δf t ≤ 1 := by
              have h2 : δf t ≤ 1 / (2 * Cprime + 1) := hδ_le_εref.trans ((min_le_right _ _).trans (min_le_left _ _))
              have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Cprime)
              have h4 : 2 * Cprime * (1 / (2 * Cprime + 1)) ≤ 1 := by
                rw [mul_one_div, div_le_one (by positivity)]; linarith only [show (0 : ℝ) < 1 from one_pos]
              exact h3.trans h4
            have hnonpos : 2 * (Cprime * ε * δf t) + ε * (2 * C₀ - 2 * Real.log x) ≤ 0 := by
              nlinarith only [h1, hδ_sm, hε0]
            exact hnonpos.trans (by positivity)
          · -- `bh < x < Xstar`: `θ ≥ θstar` and `2 (Cprime + C₀) ε ≤ (1/9) a δ θstar`!
            have hθ_ge : θstar ≤ θ := by
              apply Real.sqrt_le_sqrt
              exact (div_le_div_of_nonneg_left zero_le_one hx0 hx_sm.le).trans (div_le_div_of_nonneg_right hbh1 hx0.le)
            have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
            have hδ_lo : cδ * (y.β t) ^ (1 - pExp ρ) ≤ δf t := by
              unfold δf deltaScale cδ; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (Nδ.eval_ge_const ha0.le) (M₀.eval_ge_const ha0.le)
                M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)) (Real.rpow_pos_of_pos hβ0 _).le
            have he_small : e ≤ η_eps * (y.β t) ^ (1 - pExp ρ) := by
              have h1 := hsm_eps1 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
                a ha1 hFc.halog
              simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
              have hpow : (y.β t) ^ (-1 : ℝ) * (y.β t) ^ (1 - pExp ρ) = (y.β t) ^ (-pExp ρ) := by
                rw [← Real.rpow_add hβ0]; congr 1; ring
              have h3 : Ng.eval a * (y.β t) ^ (-pExp ρ) ≤ η_eps * (y.β t) ^ (1 - pExp ρ) := by
                rw [mul_assoc, hpow] at h2; exact h2
              exact hH.2.2.2.1.trans h3
            have hAμ_small : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ η_eps * (y.β t) ^ (1 - pExp ρ) := by
              have hexp2 : Real.exp (2 * y.h t) ≤ 2 :=
                (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hasym_on t htI).2.2.1).2] : 2 * y.h t ≤ 1 / 2)).trans exp_half_lt_two.le
              have hmu_bd : refMu ν (y.β t) ≤ 16 * Real.exp 7 * a ^ 3 * (y.β t) ^ (-ν⁻¹) := by
                have h1 : refMu ν (y.β t) * P ≤ 16 * Real.exp 7 * a ^ 3 * (y.β t) ^ (1 - 1 / ν) := hFc.hmuP
                have hPβ : y.β t ≤ P := hFc.hPβ
                have h2 : refMu ν (y.β t) * y.β t ≤ 16 * Real.exp 7 * a ^ 3 * (y.β t) ^ (1 - 1 / ν) :=
                  (mul_le_mul_of_nonneg_left hPβ hμ0.le).trans h1
                rw [← le_div_iff₀ hβ0, mul_div_assoc] at h2
                refine h2.trans_eq ?_
                congr 1; rw [← Real.rpow_sub_one hβ0.ne', show (1 : ℝ) - 1 / ν - 1 = -ν⁻¹ by rw [one_div]; ring]
              have hAμ1 : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 32 * Real.exp 7 * a ^ 3 * (y.β t) ^ (-ν⁻¹) := by
                have := mul_le_mul hexp2 hmu_bd hμ0.le zero_le_two; linarith only [this]
              have h1 := hsm_eps2 (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
                a ha1 hFc.halog
              simp only [PosPoly.eval_const, one_mul] at h1
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
              have hpow : (y.β t) ^ (-(ν⁻¹ - pExp ρ + 1)) * (y.β t) ^ (1 - pExp ρ) = (y.β t) ^ (-ν⁻¹) := by
                rw [← Real.rpow_add hβ0]; congr 1; ring
              rw [mul_assoc, hpow] at h2
              exact hAμ1.trans h2
            have hε_bd : ε ≤ 2 * η_eps * (y.β t) ^ (1 - pExp ρ) := by
              show e + Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ _; linarith only [he_small, hAμ_small]
            have hε_δ : 2 * (Cprime + C₀) * ε ≤ (1 / 9) * δf t * θstar := by
              have h1 : 2 * (Cprime + C₀) * (2 * η_eps) ≤ (1 / 9) * cδ * θstar := by
                dsimp only [η_eps]
                have hden : 0 < 36 * (Cprime + C₀ + 1) := by positivity
                rw [show 2 * (Cprime + C₀) * (2 * (cδ * θstar / (36 * (Cprime + C₀ + 1)))) =
                    (Cprime + C₀) / (Cprime + C₀ + 1) * ((1 / 9) * cδ * θstar) by field_simp [hden.ne']; ring]
                exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith only [show (0 : ℝ) < 1 from one_pos]))
              calc 2 * (Cprime + C₀) * ε
                  ≤ 2 * (Cprime + C₀) * (2 * η_eps * (y.β t) ^ (1 - pExp ρ)) :=
                    mul_le_mul_of_nonneg_left hε_bd (by positivity)
                _ = (2 * (Cprime + C₀) * (2 * η_eps)) * (y.β t) ^ (1 - pExp ρ) := by ring
                _ ≤ ((1 / 9) * cδ * θstar) * (y.β t) ^ (1 - pExp ρ) :=
                    mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 _).le
                _ = (1 / 9) * (cδ * (y.β t) ^ (1 - pExp ρ)) * θstar := by ring
                _ ≤ (1 / 9) * δf t * θstar :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_lo (by norm_num)) hθstar_pos.le
            have hLHS : 2 * (Cprime * ε * δf t) + ε * (2 * C₀ - 2 * Real.log x) ≤ 2 * (Cprime + C₀) * ε := by
              have hCε : 0 ≤ Cprime * ε := mul_nonneg hCprime0.le hε0
              have h1 : 2 * (Cprime * ε * δf t) ≤ 2 * Cprime * ε := by nlinarith only [hδ1, hCε]
              have h2 : ε * (2 * C₀ - 2 * Real.log x) ≤ 2 * C₀ * ε := by nlinarith only [hε0, hlog0]
              linarith only [h1, h2]
            have hRHS : (1 / 9) * δf t * θstar ≤ (1 / 9) * a * δf t * θ := by
              have h1 : (1 / 9) * δf t * θstar ≤ (1 / 9) * δf t * θ :=
                mul_le_mul_of_nonneg_left hθ_ge (by positivity)
              have h2 : (1 / 9) * δf t * θ ≤ a * ((1 / 9) * δf t * θ) :=
                le_mul_of_one_le_left (by positivity) ha1
              linarith only [h1, h2]
            exact hLHS.trans (hε_δ.trans hRHS)
        -- Combine (a)–(e) with `hid`!
        have hpos_q : 0 ≤ (y.state t).q * (deriv (fun σ => Tb σ X) t -
            lamf t ^ 2 * (deriv (deriv (Tb t)) X + F (y.τ t) X * expPow ρ (Tb t X))) := by
          rw [hid]; linarith only [hL_low, hg_up, hc_term, hcross_term, hε_term]
        have hq0 : 0 < (y.state t).q := div_pos hβ0 hK0
        linarith only [nonneg_of_mul_nonneg_right hpos_q hq0]
      · -- Outer flattened region `X ≥ 4 * C.R` (INCLUDING `X = 4 * C.R`!): directly from `hot_flat_theorem`!
        obtain ⟨hWh_d, hB_d⟩ := DynCold.clock_derivs hρ y (hctx.β_gt_one t (hsubE htI)) hK0 hBW hdβ hdK hdh
        obtain ⟨-, hlam_d, -, -⟩ := DynCold.chart_derivs hρ y (hctx.β_gt_one t (hsubE htI)) hK0 hBW hdβ hdK hdh.hasDerivAt
        have hW_d : HasDerivAt Wf (calWdot (y.β t) * (y.state t).speedE ν ρ) t := by
          have h := hasDerivAt_calW (show HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t from hdβ)
            (hctx.β_gt_one t (hsubE htI))
          exact h.congr_deriv (by field_simp [hβ0.ne'])
        obtain ⟨hΘ0, hq_eq, hΘpow⟩ := DynCold.theta_facts hρ hβ0 hK0
        have hΘ0' : 0 < Θf t := hΘ0
        have hΘpow' : Θf t ^ (ρ : ℝ) = (y.state t).B ρ := hΘpow
        have hB0 : 0 < (y.state t).B ρ := Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 hK0)) _
        have hq0 : 0 < (y.state t).q := div_pos hβ0 hK0
        set Bs := calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t + 2 * y.aEff ν t
        have hΘ_d : HasDerivAt Θf (Bs / (y.state t).q) t := by
          have hΘeq : ∀ᶠ σ in 𝓝 t, Θf σ = ((y.state σ).B ρ) ^ (1 / (ρ : ℝ)) := by
            filter_upwards [hdβ.continuousAt.eventually (Ioi_mem_nhds hβ0), hdK.continuousAt.eventually (Ioi_mem_nhds hK0)] with σ hβσ hKσ
            show (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) =
              ((y.β σ / ((ρ : ℝ) * y.K σ)) ^ pExp ρ) ^ (1 / (ρ : ℝ))
            rw [← Real.rpow_mul (div_pos hβσ (mul_pos hρ0 hKσ)).le]
            congr 1; unfold pExp; field_simp [hρ0.ne', (by linarith only [hρ2] : (ρ : ℝ) - 1 ≠ 0)]
          have h1 := hB_d.rpow_const (p := 1 / (ρ : ℝ)) (Or.inl hB0.ne')
          refine (h1.congr_of_eventuallyEq hΘeq).congr_deriv ?_
          have hBr : ((y.state t).B ρ) ^ (1 / (ρ : ℝ) - 1) = (Θf t) ^ (1 - (ρ : ℝ)) := by
            rw [← hΘpow', ← Real.rpow_mul hΘ0'.le]; congr 1; field_simp [hρ0.ne']
          have hinv : (Θf t) ^ (1 - (ρ : ℝ)) = ((Θf t) ^ ((ρ : ℝ) - 1))⁻¹ := by
            rw [show (1 : ℝ) - (ρ : ℝ) = -((ρ : ℝ) - 1) by ring, Real.rpow_neg hΘ0'.le]
          rw [hBr, hinv]
          have hΘne : Θf t ^ ((ρ : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hΘ0' _).ne'
          have hq' : (y.state t).q = (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) := hq_eq
          rw [hq']; field_simp [hρ0.ne', hΘne]; rfl
        have hchart : ∀ᶠ σ in 𝓝 t, lamf σ ^ 2 = Real.exp (Wf σ - Θf σ ^ (ρ : ℝ) + 2 * y.h σ) := by
          filter_upwards [hdβ.continuousAt.eventually (Ioi_mem_nhds hβ0), hdK.continuousAt.eventually (Ioi_mem_nhds hK0)] with σ hβσ hKσ
          have hpow : Θf σ ^ (ρ : ℝ) = chartB ρ (y.β σ) (y.K σ) := (DynCold.theta_facts hρ hβσ hKσ).2.2
          show Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ) ^ 2 = _
          rw [sq, ← Real.exp_add, hpow]; congr 1; unfold Wf; ring
        have hAs := hasym_on t htI
        have hWh_bd : |calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t| ≤ η * (y.state t).a ν := by
          rw [← hWh_d.deriv]
          exact hWh_r.trans (mul_le_mul_of_nonneg_right
            ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith only [hη0]))) ha0.le)
        have hδs_bd : |deriv δf t| ≤ η * (y.state t).a ν / 2 := by
          have h1 : |deriv δf t| ≤ (η / 2) * 1 := hδs_le.trans (mul_le_mul he_le_sm1 hδ1 hδ0 (half_pos hη0).le)
          nlinarith only [h1, ha1, hη0]
        have hbhs_bd : |deriv bhf t / bhf t| ≤ η * (y.state t).a ν :=
          hbhs_r.trans ((he_le_sm2.trans (min_le_left _ _)).trans (by nlinarith only [ha1, hη0]))
        have haeff_bd : |y.aEff ν t - (y.state t).a ν| ≤ η * (y.state t).a ν :=
          haeff_abs.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith only [hη0]))) ha0.le)
        obtain ⟨-, hflat_X⟩ := hflat
          (Θ := Θf) (W := Wf) (h := y.h) (lam := lamf) (δ := δf) (bh := bhf)
          (a := fun σ => (y.state σ).a ν) (aeff := y.aEff ν) (e := fun σ => (y.state σ).speedE ν ρ)
          (Pb := fun σ => (y.state σ).P ν)
          (w₀ := fun σ z => profW ν (y.β σ) z) (w1 := fun σ z => profW' ν (y.β σ) z)
          (w2 := fun σ z => deriv (profW' ν (y.β σ)) z) (w0dot := fun σ z => refSdotV ν (y.β σ) z)
          hΘ0' hΘ_d hlam0 hlam_d hchart hW_d hdh.hasDerivAt hδd hbhd hbh0 hAs.2.2.2.2.2.1
          (fun z hz => by
            have hz0 : 0 < z := lt_trans hbh0 hz
            have h1 := hode_t z hz0
            exact ⟨h1.2.2.1, h1.2.2.2.differentiableAt.hasDerivAt⟩)
          (fun z hz1 hz2 => by
            have hz0 : 0 < z := lt_of_lt_of_le (div_pos (by linarith only [C.hR_pos]) hlam0) hz1
            have hann_z := hann z ⟨hz1, hz2⟩
            have hβfd_lt : βfd < y.β t := by
              have h1 : βfd + 1 ≤ y.β t := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))).trans (hmisc_on t htI)
              linarith only [h1]
            have hdβ_e : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := hdβ.congr_deriv (mul_comm _ _)
            have hwf_z := hfd_chart ν hνI hβfd_lt hz0 hdβ_e
            have hdepth_eq : profW ν (y.β t) z - Wf t - 2 * y.h t + Θf t ^ (ρ : ℝ) -
                2 * Real.log ((y.state t).P ν) + 2 * Real.log (lamf t * z) =
                (y.state t).yh ν z - (-((y.state t).B ρ) + 2 * Real.log ((y.state t).P ν) -
                  2 * Real.log (lamf t * z)) := by
              rw [hΘpow']; unfold ChartState.yh ChartState.Wh ChartState.B Wf; dsimp only [ChartTraj.state]; ring
            have hew : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) z| ≤ η * (y.state t).a ν / 2 := by
              rw [abs_mul, abs_of_nonneg hH.2.2.1]
              have h1 := mul_le_mul_of_nonneg_left hann_z.2.2.2 hH.2.2.1
              have h2 : (y.state t).speedE ν ρ * Cflat ≤ η / 2 := by linarith only [he_le_sm1]
              nlinarith only [h1, h2, ha1, hη0]
            exact ⟨hwf_z, by rw [hdepth_eq]; exact hann_z.1, hann_z.2.1,
              hann_z.2.2.1.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith only [hη0]))), hew⟩)
          ha1 haeff_bd hWh_bd hδ0 hδ1 hδs_bd hbhs_bd
          (by rw [hΘpow']; exact hAs.2.2.2.2.2.2.2.1)
          hAs.2.2.2.2.2.2.1
          (by
            have h1 : Wf t + 2 * y.h t = (y.state t).Wh := rfl
            rw [h1, hΘpow']; exact hAs.2.2.2.2.2.2.2.2)
        obtain ⟨-, -, Ts, TX, TXX, hTs, hTX, hTXX, -, -, hsup_strict⟩ := hflat_X X hX_ge
        have hEq : deriv (Tb t) =ᶠ[𝓝 X] TX := hTX.mono fun X' h => h.deriv
        have hTXX' : HasDerivAt (deriv (Tb t)) TXX X := hTXX.congr_of_eventuallyEq hEq
        refine ⟨hTs.differentiableAt, hTX.self_of_nhds.differentiableAt, hTXX'.differentiableAt, ?_⟩
        rw [hTs.deriv, hTXX'.deriv]
        have hl2 : 0 < lamf t ^ 2 := pow_pos hlam0 2
        have hE : expPow ρ (Tb t X) = Real.exp (Tb t X ^ (ρ : ℝ)) := by rw [Real.rpow_natCast]; rfl
        have hF_bd := hFcap (y.τ t) (hctx.τ_mem t (hsubE htI)) X
        have hF_le : F (y.τ t) X * expPow ρ (Tb t X) ≤ Cbd * Real.exp (Tb t X ^ (ρ : ℝ)) := by
          rw [hE]; exact mul_le_mul_of_nonneg_right hF_bd.2 (Real.exp_pos _).le
        have hkey := mul_pos hl2 hsup_strict
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hl2.ne'] at hkey
        have hmul := mul_le_mul_of_nonneg_left hF_le hl2.le
        linarith only [hkey, hmul]
    -- Apply `chart_temperature_comparison_actual` on `[s₀, s_end]`!
    have hcmp := chart_temperature_comparison_actual hctx.sol (s₀ := s₀) (s₁ := s_end) (Fs := Cbd)
      (τc := y.τ) (lam := lamf) (ℓ := ℓ) (Tb := Tb)
      (hctx.cont_τ.mono hsubE)
      (fun t ht => (hctx.deriv_τ t (Ioo_subset_Icc_self (hIoc_ext ht))).hasDerivAt
        (Icc_mem_nhds (hIoc_ext ht).1 (hIoc_ext ht).2))
      (fun _ _ => Real.exp_pos _) hlam_c (by rw [hτ0])
      (hctx.τ_mem s_end (hsubE (right_mem_Icc.mpr hs_end.1.le))).2
      hℓ_cont
      (fun t ht X _ => hFcap (y.τ t) (hctx.τ_mem t (hsubE ht)) X)
      hTb_cont hTb_bdd
      (fun t ht X hX => (hsuper_all t ht X hX).1)
      (fun t ht X hX => (hsuper_all t ht X hX).2.1)
      (fun t ht X hX => (hsuper_all t ht X hX).2.2.1)
      (fun t ht X hX => (hsuper_all t ht X hX).2.2.2)
      -- Initial domination at `s₀`
      (fun X hX => by
        rw [hℓ_eq s₀ (left_mem_Icc.mpr hs_end.1.le)] at hX
        dsimp only [Tb]
        rw [flatBar_eq_chart hρ (hβ0_on s₀ (left_mem_Icc.mpr hs_end.1.le))
          (hctx.K_pos s₀ (hsubE (left_mem_Icc.mpr hs_end.1.le)))]
        exact hinit X hX)
      -- Inner boundary at `X = ℓ t = lamf t * bhf t` from `|rawZv t (bh t)| ≤ 4 Δ ≤ δ`!
      (fun t ht => by
        rw [hℓ_eq t ht]
        have hβ0 := hβ0_on t ht
        have hK0 := hctx.K_pos t (hsubE ht)
        have hq0 : 0 < (y.state t).q := div_pos hβ0 hK0
        have hlam0 : 0 < lamf t := Real.exp_pos _
        have hbh0 : 0 < bhf t := by linarith only [(hcut_on t ht).1]
        have hlb := (hasym_on t ht).2.2.2.2.2.1
        dsimp only [Tb]
        rw [flatBar_eq_chart hρ hβ0 hK0, flatEll_of_le C.hR_pos (by linarith only [hlb, C.hR_pos]),
          mul_div_cancel_left₀ _ hlam0.ne', div_self hbh0.ne', Real.sqrt_one]
        have hbd := hbdry0 t (hsub1 ht)
        have hFc := hCF_on t ht
        have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
        have ha0 : 0 < (y.state t).a ν := by linarith only [ha50]
        have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
          mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
        have h4δ : 4 * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ δf t := by
          have h4N : 4 ≤ Nδ.eval ((y.state t).a ν) := by
            linarith only [hNδ_ge ((y.state t).a ν) ha0.le, Ng.eval_nonneg ha0.le]
          exact mul_le_mul_of_nonneg_right h4N hΔ0
        have hv_le : (y.state t).rawZv ν ρ T (bhf t) ≤ δf t := (le_abs_self _).trans (hbd.trans h4δ)
        have hvdef : (y.state t).rawZv ν ρ T (bhf t) =
            (y.state t).q * (T (y.τ t) (lamf t * bhf t) - (y.state t).Theta ρ) - (y.state t).yh ν (bhf t) := by
          show (y.state t).q * (T (y.τ t) (lamf t * bhf t) - (y.state t).Theta ρ) - profW ν (y.β t) (bhf t) + (y.state t).Wh =
            (y.state t).q * (T (y.τ t) (lamf t * bhf t) - (y.state t).Theta ρ) - (profW ν (y.β t) (bhf t) - (y.state t).Wh)
          ring
        have h1 : (y.state t).q * (T (y.τ t) (lamf t * bhf t) - (y.state t).Theta ρ) ≤
            (y.state t).yh ν (bhf t) + δf t * (2 - 1) := by linarith only [hvdef, hv_le]
        have h2 : T (y.τ t) (lamf t * bhf t) - (y.state t).Theta ρ ≤
            ((y.state t).yh ν (bhf t) + δf t * (2 - 1)) / (y.state t).q :=
          (le_div_iff₀ hq0).mpr (by linarith only [h1])
        linarith only [h2])
    intro s hs; dsimp only; intro X hX
    have h1 := hcmp s hs X (by rw [hℓ_eq s hs]; exact hX)
    dsimp only [Tb] at h1
    rwa [flatBar_eq_chart hρ (hβ0_on s hs) (hctx.K_pos s (hsubE hs))] at h1
  -- Extend from `Ico s₀ s₁` to `s₁` by continuity via `le_at_right_endpoint_Ici'`!
  have hphys_all : ∀ s ∈ Icc s₀ s₁,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      ∀ X ≥ ys.lam ρ * bh,
        let z := flatEll C.R X / ys.lam ρ
        T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q := by
    intro s hs; dsimp only; intro X hX
    rcases hs.2.eq_or_lt with hs_eq | hslt
    · rw [hs_eq] at hX ⊢
      have hsubE : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
      have hβ0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.β t := fun t ht =>
        lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t ht))
      have hCF_all : ∀ t ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
        hcf (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t ht)) ν hνI
      have hmisc_all : ∀ t ∈ Icc s₀ s₁, β_misc ≤ y.β t := fun t ht =>
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge t ht)
      have hcut_all : ∀ t ∈ Icc s₀ s₁, 1 ≤ cutPoint C.Kh ((y.state t).P ν) ∧ cutPoint C.Kh ((y.state t).P ν) ≤ 2 :=
        fun t ht => by
          have h := hcut (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t ht)) ν hνI
          exact ⟨h.1, h.2.1⟩
      have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hda, _, _⟩ := (hCF_all t ht).hda
        exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
      have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
      have hW_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) := by
        have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
          unfold calW
          have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_all t ht).ne')
          exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
            (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
        exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
      have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
        unfold ChartState.B chartB
        exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
          (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
          (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
      have hΘ_c : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) := by
        unfold ChartState.Theta
        exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
          (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
          (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
      have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
        (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => by
          show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
            Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
      have hbh_c : ContinuousOn (fun t => cutPoint C.Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
        continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')).sub continuousOn_const).div
          hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')
      have hδ_c : ContinuousOn (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
        (((NδM.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _).mul
          ((hctx.cont_β.mono hsubE).rpow_const (p := 1 - pExp ρ) fun t ht => Or.inl (hβ0_all t ht).ne')).congr fun t _ => by
            dsimp only [Function.comp_apply, Pi.mul_apply, NδM, ChartState.a, ChartTraj.state]
            unfold deltaScale; rw [PosPoly.eval_mul]; ring
      have hq_c : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) :=
        (hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE) fun t ht => (hctx.K_pos t (hsubE ht)).ne'
      set Lf : ℝ → ℝ := fun t => (y.state t).lam ρ * cutPoint C.Kh ((y.state t).P ν)
      have hL_c : ContinuousOn Lf (Icc s₀ s₁) := hlam_c.mul hbh_c
      set D := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ Lf p.1 ≤ p.2}
      have hf_c : ContinuousOn (Function.uncurry fun t Y => T (y.τ t) Y) D :=
        hctx.sol.cont_T.comp (((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd)
          fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩
      have hU_c : ContinuousOn (fun t => 6 * C.R / (y.state t).lam ρ) (Icc s₀ s₁) :=
        continuousOn_const.div hlam_c fun _ _ => (Real.exp_pos _).ne'
      obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
      set Xmax : ℝ := max M_z 1
      have hlam_R_all : ∀ t ∈ Icc s₀ s₁, (y.state t).lam ρ ≤ C.R := by
        intro t ht
        have hFc := hCF_all t ht
        have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
        have ha1 : 1 ≤ (y.state t).a ν := by linarith only [ha50]
        have ha0 : 0 < (y.state t).a ν := by linarith only [ha1]
        have hloga : Real.log (y.β t) ≤ (y.state t).a ν := hFc.hloga
        have hlog25 : 25 ≤ Real.log (y.β t) := by
          have h1 : Real.exp 25 ≤ y.β t :=
            (Real.exp_le_exp.mpr (le_max_right _ _)).trans ((le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_all t ht))
          have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
        have hBlow : cB1 * (y.β t) ^ pExp ρ ≤ (y.state t).B ρ := by
          unfold ChartState.B chartB cB1
          rw [← Real.mul_rpow (by positivity) (hβ0_all t ht).le]
          apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_all t ht).le) _ hp0.le
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (hβ0_all t ht).le (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))
            (mul_le_mul_of_nonneg_left (hH1 t ht).2.1 hρ0.le)
        have hKB_B : K_B * (y.state t).a ν ≤ (y.state t).B ρ := by
          have h1 : β_Bbig ≤ y.β t :=
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hmisc_all t ht)
          have h2 := hBbig_ev (y.β t) h1 ((y.state t).a ν) ha0.le hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcB1_pos] at h2
          have h3 : (K_B + 10) * (y.state t).a ν ≤ (y.state t).B ρ := h2.trans (by rw [mul_comm]; exact hBlow)
          linarith only [h3, ha0]
        have hh1 : |y.h t| ≤ 1 / 8 := by
          have h1 := hsm_g (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge t ht))
            ((y.state t).a ν) ha1 hFc.halog
          simp only [pow_zero, mul_one] at h1
          have heq : Ng.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * (y.β t) ^ (-(pExp ρ - 1)) =
              Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
            unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
          rw [heq] at h1
          have h2 := (hH1 t ht).2.2.2.2.trans h1
          linarith only [h2, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
        have hWh6 : (y.state t).Wh ≤ 6 * (y.state t).a ν := by
          have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
            linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog25] : 0 < Real.log (y.β t))]
          have hWh_eq : (y.state t).Wh = 2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t := rfl
          rw [hWh_eq]
          linarith only [hll, hloga, (abs_le.mp hh1).2, ha1]
        have hKB2 : 2 * (6 + |Real.log (η * C.R ^ 2)| + |Real.log C.R| + 10) ≤ K_B :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        have h1 : ((y.state t).Wh - (y.state t).B ρ) / 2 ≤ Real.log C.R := by
          nlinarith only [hKB_B, hKB2, hWh6, neg_abs_le (Real.log C.R), abs_nonneg (Real.log (η * C.R ^ 2)), abs_nonneg (Real.log C.R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log C.hR_pos] at h2
        refine le_of_eq_of_le ?_ h2
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
        congr 1; unfold ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; ring
      have hg_c : ContinuousOn (Function.uncurry fun t Y =>
          (y.state t).Theta ρ + ((y.state t).yh ν (flatEll C.R Y / (y.state t).lam ρ) +
            Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) *
              (2 - √(cutPoint C.Kh ((y.state t).P ν) / (flatEll C.R Y / (y.state t).lam ρ)))) / (y.state t).q) D := by
        have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
        have hz_c : ContinuousOn (fun p : ℝ × ℝ => flatEll C.R p.2 / (y.state p.1).lam ρ) D :=
          ((flatEll_contDiff.continuous.continuousOn).comp continuousOn_snd fun _ _ => mem_univ _).div
            (hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1) fun _ _ => (Real.exp_pos _).ne'
        have hz_mem : ∀ p ∈ D, 1 ≤ flatEll C.R p.2 / (y.state p.1).lam ρ ∧
            flatEll C.R p.2 / (y.state p.1).lam ρ ≤ Xmax := by
          intro p hp
          have hlam0 : 0 < (y.state p.1).lam ρ := Real.exp_pos _
          have hlb : Lf p.1 ≤ 4 * C.R := by
            dsimp only [Lf]; nlinarith only [hlam_R_all p.1 hp.1, (hcut_all p.1 hp.1).2, C.hR_pos, hlam0]
          have hfe_lo : Lf p.1 ≤ flatEll C.R p.2 := by
            have h1 := flatEll_monotone C.hR_pos hp.2; rwa [flatEll_of_le C.hR_pos hlb] at h1
          have hfe_hi : flatEll C.R p.2 ≤ 6 * C.R := by
            have h1 := flatEll_monotone C.hR_pos (le_max_left p.2 (8 * C.R)); rwa [flatEll_of_ge C.hR_pos (le_max_right _ _)] at h1
          have hz_bh : cutPoint C.Kh ((y.state p.1).P ν) ≤ flatEll C.R p.2 / (y.state p.1).lam ρ := by
            rw [le_div_iff₀ hlam0]; linarith only [hfe_lo]
          have hz_hi : flatEll C.R p.2 / (y.state p.1).lam ρ ≤ Xmax :=
            (div_le_div_of_nonneg_right hfe_hi hlam0.le).trans
              (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_z p.1 hp.1)).trans (le_max_left _ _))
          exact ⟨(hcut_all p.1 hp.1).1.trans hz_bh, hz_hi⟩
        have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) (flatEll C.R p.2 / (y.state p.1).lam ρ)) D := by
          have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2)
            (f := fun p : ℝ × ℝ => (y.β p.1, flatEll C.R p.2 / (y.state p.1).lam ρ))
            hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk hz_c)
            fun p hp => ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hmisc_all p.1 hp.1),
              ⟨by linarith only [(hz_mem p hp).1], (hz_mem p hp).2⟩⟩
          exact h1
        have hsq_c : ContinuousOn (fun p : ℝ × ℝ => √(cutPoint C.Kh ((y.state p.1).P ν) / (flatEll C.R p.2 / (y.state p.1).lam ρ))) D :=
          ((hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).div hz_c fun p hp =>
            (by linarith only [(hz_mem p hp).1] : (0 : ℝ) < flatEll C.R p.2 / (y.state p.1).lam ρ).ne').sqrt
        exact (hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).add
          (((hw_c.sub (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).add
            ((hδ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul (continuousOn_const.sub hsq_c))).div
            (hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
            fun p hp => (div_pos (hβ0_all p.1 hp.1) (hctx.K_pos p.1 (hsubE hp.1))).ne')
      exact le_at_right_endpoint_Ici' hlt hL_c hf_c hg_c
        (fun t ht Y hY => by
          rcases ht.1.eq_or_lt with rfl | htgt
          · exact hinit Y hY
          · exact hsub_bar t ⟨htgt, ht.2⟩ t ⟨htgt.le, le_rfl⟩ Y hY) X hX
    · rcases hs.1.eq_or_lt with rfl | hsgt
      · exact hinit X hX
      · exact hsub_bar s ⟨hsgt, hslt⟩ s ⟨hsgt.le, le_rfl⟩ X hX
  intro s hs
  exact ⟨hphys_all s hs, hphys_to_chart s hs (hphys_all s hs)⟩

/-! ### 3. Dynamic `(R7)` — Hot lower temperature barrier (`hot_lower_barrier_chart`) -/

set_option maxHeartbeats 4000000 in
/-- **Dynamic `(R7)` (Theorem `hottempv5:theorem` lower)**:
on `[s₀, s₁]` (handling both `s₀ = s₁` and `s₀ < s₁`), under `Nδ ≥ Ng + 4`, `1 ≤ Cminus`,
inner boundary `|rawZv s (bh s)| ≤ 4 Δ`, and initial domination `-(Cminus * δ₀ * √(x / bh₀)) ≤ rawZv s₀ x`
on `[bh₀, 4 Ξ₀]`, proves `-(Cminus * δ * √(x / bh)) ≤ rawZv s x` on `[bh(s), 4 Ξ(s)]`. -/
theorem hot_lower_barrier_chart {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (M₀ Ng Nδ : PosPoly) (hNδ_ge : ∀ a ≥ 0, Ng.eval a + 4 ≤ Nδ.eval a)
    {Cminus : ℝ} (hCminus : 1 ≤ Cminus) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        s₀ ≤ s₁ → s₁ ≤ s_ext → y.τ s₀ = 0 → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
          |ys.rawZv ν ρ T bh| ≤ 4 * Δ) →
        (∀ x ∈ Icc (cutPoint C.Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ C.R),
          let ys₀ := y.state s₀; let a₀ := ys₀.a ν; let P₀ := ys₀.P ν
          let δ₀ := Nδ.eval a₀ * deltaScale M₀ ρ a₀ (y.β s₀); let bh₀ := cutPoint C.Kh P₀;
          -(Cminus * δ₀ * √(x / bh₀)) ≤ ys₀.rawZv ν ρ T x) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
          ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            -(Cminus * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  set NδM : PosPoly := Nδ.mul M₀
  set cδ : ℝ := Nδ.coeff 0 * M₀.coeff 0
  have hcδ0 : 0 < cδ := mul_pos Nδ.pos_zero M₀.pos_zero
  -- Reference and forcing theorems
  obtain ⟨Cflat, Nflat, _, hCflat0, _, href_chart⟩ := DynCold.hotflatv5_reference_chart
    hν1 hν2 hρ C.hKminus_pos C.hKmp M₀ Ng NδM C.hR_pos hKh_pos
  obtain ⟨βref, _, href_pt⟩ := href_chart (1 / 12) (by norm_num)
  obtain ⟨βfrc, C₀, hC₀0, hfrc⟩ := hot_forcing_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := C.Kh) le_rfl (by linarith only [hKh, hJf0, hp0])
  obtain ⟨βraw, _, hraw⟩ := DynCold.raw_v_equation hρ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βj, _, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βrd, _, hrd⟩ := Dyn.V.refDepth_bounds
  -- Smallness thresholds for `(R7)` subsolution & outer lower bound
  obtain ⟨βsm_e1, _, hsm_e1⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 (Cflat + 1) (by positivity)
    (κ := pExp ρ) (η := 1 / 12) hp0 (by norm_num)
  obtain ⟨βsm_e2, _, hsm_e2⟩ := DynCold.posPoly_prod_small Ng Nflat 0 1 zero_le_one
    (κ := pExp ρ) (η := 1 / 12) hp0 (by norm_num)
  set η_eps : ℝ := cδ / (18 * (2 * C₀ + 8))
  have hηeps0 : 0 < η_eps := by positivity
  obtain ⟨βsm_eps1, _, hsm_eps1⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 zero_le_one
    (κ := 1) (η := η_eps) one_pos hηeps0
  obtain ⟨βsm_eps2, _, hsm_eps2⟩ := DynCold.posPoly_prod_small (PosPoly.const 1 one_pos) (PosPoly.const 1 one_pos) 3
    (32 * Real.exp 7) (by positivity) (κ := ν⁻¹ - pExp ρ + 1) (η := η_eps) (by linarith only [hpL]) hηeps0
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 8) (by linarith only [hp1]) (by norm_num)
  set cB1 : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB1_pos : 0 < cB1 := Real.rpow_pos_of_pos (by positivity) _
  set K_B : ℝ := 8 * (6 + 2 * pExp ρ + |Real.log (cδ * √(2 * C.R))| + |Real.log C.R| + 20) + 128 * (ρ : ℝ) + 200
  obtain ⟨β_Bbig, hBbig_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (K_B / cB1) 1 hp0)
  set A_small : ℝ := max (max (9 / cδ + 1) (18 * C₀ + 18)) 25
  set β_misc : ℝ := max (max (Real.exp A_small) (max (8 * (ρ : ℝ) * C.Kplus) β_Bbig)) (max βj βrd)
  set βstar : ℝ := max (max (max (max βref βfrc) (max βcut βraw)) (max (max βcf βsm_e1) (max βsm_e2 βsm_eps1)))
    (max (max βsm_eps2 βsm_g) β_misc)
  have hβstar2 : 2 ≤ βstar := by
    have h1 : Real.exp 25 ≤ Real.exp A_small := Real.exp_le_exp.mpr (le_max_right _ _)
    have h2 : Real.exp A_small ≤ β_misc := le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : β_misc ≤ βstar := le_trans (le_max_right _ _) (le_max_right _ _)
    have h4 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 hβs₀ hH1 hbdry0 hinit => ?_⟩
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Handle `s₀ = s₁` directly from `hinit`!
  rcases hs01.eq_or_lt with hs01_eq | hlt
  · intro s hs; dsimp only; intro x hx
    have hs_eq : s = s₀ := le_antisymm (hs.2.trans hs01_eq.ge) hs.1
    rw [hs_eq] at hx ⊢
    exact hinit x hx
  -- Common asymptotic helper along `Icc s₀ s₁`
  have hCF_all : ∀ t ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
    hcf (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge t ht)) ν hνI
  have hmisc_all : ∀ t ∈ Icc s₀ s₁, β_misc ≤ y.β t := fun t ht =>
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hβge t ht)
  have hcut_all : ∀ t ∈ Icc s₀ s₁,
      1 ≤ cutPoint C.Kh ((y.state t).P ν) ∧ cutPoint C.Kh ((y.state t).P ν) ≤ 2 ∧
      aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * (1 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤
        cutPoint C.Kh ((y.state t).P ν) := fun t ht =>
    hcut (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t ht)) ν hνI
  have hβ0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.β t := fun t ht =>
    lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t ht))
  have hasym_all : ∀ t ∈ Icc s₀ s₁,
      let a := (y.state t).a ν; let B := (y.state t).B ρ
      A_small ≤ a ∧ K_B * a ≤ B ∧ |y.h t| ≤ 1 / 8 ∧ |(y.state t).Wh| ≤ 6 * a ∧
      (y.state t).lam ρ ≤ C.R ∧ cutPoint C.Kh ((y.state t).P ν) < 4 * (y.state t).Xi ρ C.R := by
    intro t ht a B
    have hFc := hCF_all t ht
    have hβt := hβge t ht
    have hH := hH1 t ht
    have hK0 := hctx.K_pos t (Icc_subset_Icc_right hs1e ht)
    have ha50 : (50000 : ℝ) ≤ a := hFc.ha
    have ha1 : 1 ≤ a := by linarith only [ha50]
    have ha0 : 0 < a := by linarith only [ha1]
    have hloga : Real.log (y.β t) ≤ a := hFc.hloga
    have hlogβ : A_small ≤ Real.log (y.β t) := by
      have h1 : Real.exp A_small ≤ y.β t := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_all t ht)
      have hl := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at hl
    have ha_small : A_small ≤ a := hlogβ.trans hloga
    have hBlow : cB1 * (y.β t) ^ pExp ρ ≤ B := by
      unfold B ChartState.B chartB cB1
      rw [← Real.mul_rpow (by positivity) (hβ0_all t ht).le]
      apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_all t ht).le) _ hp0.le
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (hβ0_all t ht).le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hH.2.1 hρ0.le)
    have hKB_B : K_B * a ≤ B := by
      have h1 : β_Bbig ≤ y.β t :=
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hmisc_all t ht)
      have h2 := hBbig_ev (y.β t) h1 a ha0.le hFc.halog
      rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcB1_pos] at h2
      exact h2.trans (by rw [mul_comm]; exact hBlow)
    have hh1 : |y.h t| ≤ 1 / 8 := by
      have h1 := hsm_g (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
        a ha1 hFc.halog
      simp only [pow_zero, mul_one] at h1
      have heq : Ng.eval a * M₀.eval a * (y.β t) ^ (-(pExp ρ - 1)) = Ng.eval a * deltaScale M₀ ρ a (y.β t) := by
        unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      rw [heq] at h1
      have h2 := hH.2.2.2.2.trans h1
      linarith only [h2, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
    have hWh6 : |(y.state t).Wh| ≤ 6 * a := by
      have hlog25 : 25 ≤ Real.log (y.β t) := (le_max_right _ _).trans hlogβ
      have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
        linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog25] : 0 < Real.log (y.β t))]
      have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlog25])
      rw [abs_le]; constructor <;> unfold ChartState.Wh calW <;> dsimp only [ChartTraj.state] <;>
        linarith only [hlog25, hll, hll0, hloga, (abs_le.mp hh1).1, (abs_le.mp hh1).2, ha1]
    have hlam_R : (y.state t).lam ρ ≤ C.R := by
      have h1 : ((y.state t).Wh - B) / 2 ≤ Real.log C.R := by
        dsimp only [K_B] at hKB_B
        nlinarith only [hKB_B, (abs_le.mp hWh6).2, neg_abs_le (Real.log C.R), abs_nonneg (Real.log C.R),
          abs_nonneg (Real.log (cδ * √(2 * C.R))), hp0, hρ0, ha1]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log C.hR_pos] at h2
      refine le_of_eq_of_le ?_ h2
      show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
      congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
    have hlt4 : cutPoint C.Kh ((y.state t).P ν) < 4 * (y.state t).Xi ρ C.R := by
      have h4 : 4 ≤ 4 * (y.state t).Xi ρ C.R := by
        have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
        show 4 ≤ 4 * (C.R / (y.state t).lam ρ)
        rw [← mul_div_assoc, le_div_iff₀ hlam0]; linarith only [hlam_R]
      linarith only [(hcut_all t ht).2.1, h4]
    exact ⟨ha_small, hKB_B, hh1, hWh6, hlam_R, hlt4⟩
  -- Apply `ParabolicComparison.semilinear_comparison_interval` on `[s₀, s_end]` for every `s_end ∈ Ioo s₀ s₁`
  have hsub_bar : ∀ s_end ∈ Ioo s₀ s₁, ∀ s ∈ Icc s₀ s_end,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
        -(Cminus * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x := by
    intro s_end hs_end
    have hsub1 : Icc s₀ s_end ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs_end.2.le
    have hsubE : Icc s₀ s_end ⊆ Icc s₀ s_ext := Icc_subset_Icc_right (hs_end.2.le.trans hs1e)
    have hIoc_sub : Ioc s₀ s_end ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs_end.2⟩
    have hIoc_ext : Ioc s₀ s_end ⊆ Ioo s₀ s_ext := fun t ht => ⟨ht.1, lt_of_lt_of_le (lt_of_le_of_lt ht.2 hs_end.2) hs1e⟩
    let δf : ℝ → ℝ := fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
    let bhf : ℝ → ℝ := fun t => cutPoint C.Kh ((y.state t).P ν)
    let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
    let aeff_f : ℝ → ℝ := fun t => refA ν (y.β t) + y.cVelOn ν (Icc s₀ s_ext) t
    let εf : ℝ → ℝ := fun t => (y.state t).eps ν ρ
    let w₁ : ℝ → ℝ → ℝ := fun t x => -(Cminus * δf t * (x / bhf t) ^ (1 / 2 : ℝ))
    let w₂ : ℝ → ℝ → ℝ := fun t x => (y.state t).rawZv ν ρ T x
    let g_frc : ℝ → ℝ → ℝ := fun t x =>
      -((1 / ν) * profEvalE ν (y.β t) x * profF ν (y.β t) x) -
        (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
        εf t * (y.state t).yh ν x +
        y.cVel ν t * (-(x * profW' ν (y.β t) x) - 2)
    have hδ_eq : ∀ t, δf t = NδM.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ) := fun t => by
      dsimp only [δf, NδM, ChartState.a, ChartTraj.state]; unfold deltaScale; rw [PosPoly.eval_mul]; ring
    -- Continuity on `Icc s₀ s_end`
    have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hda, _, _⟩ := (hCF_all t (hsub1 ht)).hda
      exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
    have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_all t (hsub1 ht)).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
    have hW_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s_end) := by
      have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s_end) := by
        unfold calW
        have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_all t (hsub1 ht)).ne')
        exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
          (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
      exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
    have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s_end) := by
      unfold ChartState.B chartB
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_all t (hsub1 ht)) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hΘ_c : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s_end) := by
      unfold ChartState.Theta
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_all t (hsub1 ht)) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hlam_c : ContinuousOn lamf (Icc s₀ s_end) :=
      (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
          Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
    have hbh_c : ContinuousOn bhf (Icc s₀ s_end) :=
      continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')).sub continuousOn_const).div
        hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')
    have hδ_c : ContinuousOn δf (Icc s₀ s_end) :=
      (((NδM.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _).mul
        ((hctx.cont_β.mono hsubE).rpow_const fun t ht => Or.inl (hβ0_all t (hsub1 ht)).ne')).congr fun t _ => hδ_eq t
    have hU_c : ContinuousOn (fun t => 4 * (y.state t).Xi ρ C.R) (Icc s₀ s_end) :=
      continuousOn_const.mul (continuousOn_const.div hlam_c fun _ _ => (Real.exp_pos _).ne')
    have haeff_c : ContinuousOn aeff_f (Icc s₀ s_end) := by
      have hdh_c : ContinuousOn (derivWithin y.h (Icc s₀ s_ext)) (Icc s₀ s_end) :=
        (hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl).mono hsubE
      have hb_c : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s_end) :=
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hctx.cont_h.mono hsubE))).sub continuousOn_const).div_const 2
      exact ha_c.add (((continuousOn_const.mul ha_c).mul hb_c).sub hdh_c)
    -- Global continuous endpoints `ℓ, r` via `clampIcc'`
    let ℓ : ℝ → ℝ := fun t => bhf (clampIcc' s₀ s_end t)
    let r : ℝ → ℝ := fun t => 4 * (y.state (clampIcc' s₀ s_end t)).Xi ρ C.R
    have hℓ_c : Continuous ℓ := hbh_c.comp_continuous (clampIcc'_continuous s₀ s_end) (clampIcc'_mem hs_end.1.le)
    have hr_c : Continuous r := hU_c.comp_continuous (clampIcc'_continuous s₀ s_end) (clampIcc'_mem hs_end.1.le)
    have hℓ_eq : ∀ t ∈ Icc s₀ s_end, ℓ t = bhf t := fun t ht => by dsimp only [ℓ]; rw [clampIcc'_eq_self ht]
    have hr_eq : ∀ t ∈ Icc s₀ s_end, r t = 4 * (y.state t).Xi ρ C.R := fun t ht => by dsimp only [r]; rw [clampIcc'_eq_self ht]
    -- Compact bounds for drift `B_drift` and `Xmax`
    obtain ⟨M_U, hM_U⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
    obtain ⟨M_a, hM_a⟩ := isCompact_Icc.exists_bound_of_continuousOn haeff_c
    set Xmax : ℝ := max M_U 1
    set B_drift : ℝ := max M_a 0 * Xmax
    set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1}
    have hc₁ : ContinuousOn (Function.uncurry w₁) D := by
      have hsq : ContinuousOn (fun p : ℝ × ℝ => (p.2 / bhf p.1) ^ (1 / 2 : ℝ)) D :=
        (continuousOn_snd.div (hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
          fun p hp => (by linarith only [(hcut_all p.1 (hsub1 hp.1)).1] : (0 : ℝ) < bhf p.1).ne').rpow_const
          fun _ _ => Or.inr (by norm_num)
      exact ((continuousOn_const.mul (hδ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).mul hsq).neg
    have hc₂ : ContinuousOn (Function.uncurry w₂) D := by
      have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
      have hq_c : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s_end) :=
        (hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE) fun t ht => (hctx.K_pos t (hsubE ht)).ne'
      have hT_c : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) (lamf p.1 * p.2)) D :=
        hctx.sol.cont_T.comp (((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk
          ((hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul continuousOn_snd))
          fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩
      have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) D := by
        have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2)
          (f := fun p : ℝ × ℝ => (y.β p.1, p.2))
          hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd)
          fun p hp => ⟨(le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_all p.1 (hsub1 hp.1)),
            ⟨by have h1 := hp.2.1; rw [hℓ_eq p.1 hp.1] at h1; linarith only [(hcut_all p.1 (hsub1 hp.1)).1, h1],
             by have h2 := hp.2.2; rw [hr_eq p.1 hp.1] at h2
                exact h2.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_U p.1 hp.1)).trans (le_max_left _ _))⟩⟩
        exact h1
      exact (((hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul
        (hT_c.sub (hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1))).sub hw_c).add
        (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
    -- Pointwise interior verification on `t ∈ Ioc s₀ s_end`, `ℓ t < x < r t`
    have hint : ∀ t ∈ Ioc s₀ s_end, ∀ x, ℓ t < x → x < r t →
        DifferentiableAt ℝ (fun σ => w₁ σ x) t ∧ DifferentiableAt ℝ (w₁ t) x ∧ DifferentiableAt ℝ (deriv (w₁ t)) x ∧
        DifferentiableAt ℝ (fun σ => w₂ σ x) t ∧ DifferentiableAt ℝ (w₂ t) x ∧ DifferentiableAt ℝ (deriv (w₂ t)) x ∧
        |aeff_f t * x| ≤ B_drift ∧
        deriv (fun σ => w₁ σ x) t - 1 * deriv (deriv (w₁ t)) x + (aeff_f t * x) * deriv (w₁ t) x ≤
          εf t * w₁ t x + g_frc t x ∧
        εf t * w₂ t x + g_frc t x ≤
          deriv (fun σ => w₂ σ x) t - 1 * deriv (deriv (w₂ t)) x + (aeff_f t * x) * deriv (w₂ t) x ∧
        0 ≤ εf t ∧ εf t ≤ 1 := by
      intro t ht x hx1 hx2
      have htI := Ioc_subset_Icc_self ht
      have ht1 := hsub1 htI
      have hts := hIoc_sub ht
      have hte := hIoc_ext ht
      rw [hℓ_eq t htI] at hx1; rw [hr_eq t htI] at hx2
      have hFc := hCF_all t ht1
      have hβt := hβge t ht1
      have hH := hH1 t ht1
      have hAs := hasym_all t ht1
      have hK0 := hctx.K_pos t (hsubE htI)
      have hβ0 := hβ0_all t ht1
      have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
      have ha1 : 1 ≤ (y.state t).a ν := by linarith only [ha50]
      have ha0 : 0 < (y.state t).a ν := by linarith only [ha1]
      have hbh1 : 1 ≤ bhf t := (hcut_all t ht1).1
      have hbh2 : bhf t ≤ 2 := (hcut_all t ht1).2.1
      have hbh0 : 0 < bhf t := by linarith only [hbh1]
      have hx_ge1 : 1 ≤ x := hbh1.trans hx1.le
      have hx0 : 0 < x := by linarith only [hx_ge1]
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have hP1 : 1 ≤ (y.state t).P ν := le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 8) hFc.hPb
      have hδ0 : 0 < δf t := mul_pos (Nδ.eval_pos ha0.le)
        (mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _))
      have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
        (hctx.deriv_β t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
        (hctx.deriv_K t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdh : DifferentiableAt ℝ y.h t :=
        (hctx.contDiff_h.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hte)).differentiableAt
          (Icc_mem_nhds hte.1 hte.2)
      have hc_eq := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t hts
      have haeff_eq : aeff_f t = y.aEff ν t := by
        dsimp only [aeff_f, ChartTraj.aEff]; rw [hc_eq]
      -- Drift bound
      have hdrift : |aeff_f t * x| ≤ B_drift := by
        rw [abs_mul, abs_of_pos hx0]
        have h1 : |aeff_f t| ≤ max M_a 0 :=
          (Real.norm_eq_abs _ ▸ hM_a t htI : |aeff_f t| ≤ M_a).trans (le_max_left _ _)
        have h2 : x ≤ Xmax :=
          hx2.le.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_U t htI)).trans (le_max_left _ _))
        exact mul_le_mul h1 h2 hx0.le (le_max_right _ _)
      -- `εf t` bounds (`0 ≤ εf t ≤ 1` and `εf t ≤ 2 η_eps β^{1-p}`)
      have he0 : 0 ≤ (y.state t).speedE ν ρ := hH.2.2.1
      have hμ0 : 0 < refMu ν (y.β t) := hFc.hmu
      have he_le_ε : (y.state t).speedE ν ρ ≤ εf t := by
        show (y.state t).speedE ν ρ ≤ (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t)
        linarith only [mul_nonneg (Real.exp_pos (2 * y.h t)).le hμ0.le]
      have hε0 : 0 ≤ εf t := he0.trans he_le_ε
      have hδ_lo : cδ * (y.β t) ^ (1 - pExp ρ) ≤ δf t := by
        unfold δf deltaScale cδ; rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (Nδ.eval_ge_const ha0.le) (M₀.eval_ge_const ha0.le)
          M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)) (Real.rpow_pos_of_pos hβ0 _).le
      have he_small : (y.state t).speedE ν ρ ≤ η_eps * (y.β t) ^ (1 - pExp ρ) := by
        have h1 := hsm_eps1 (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν) ha1 hFc.halog
        simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
        have hpow : (y.β t) ^ (-1 : ℝ) * (y.β t) ^ (1 - pExp ρ) = (y.β t) ^ (-pExp ρ) := by
          rw [← Real.rpow_add hβ0]; congr 1; ring
        rw [mul_assoc, hpow] at h2; exact hH.2.2.2.1.trans h2
      have hAμ_small : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ η_eps * (y.β t) ^ (1 - pExp ρ) := by
        have hexp2 : Real.exp (2 * y.h t) ≤ 2 :=
          (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hAs.2.2.1).2] : 2 * y.h t ≤ 1 / 2)).trans exp_half_lt_two.le
        have hmu_bd : refMu ν (y.β t) ≤ 16 * Real.exp 7 * (y.state t).a ν ^ 3 * (y.β t) ^ (-ν⁻¹) := by
          have h1 : refMu ν (y.β t) * (y.state t).P ν ≤
              16 * Real.exp 7 * (y.state t).a ν ^ 3 * (y.β t) ^ (1 - 1 / ν) := hFc.hmuP
          have hPβ : y.β t ≤ (y.state t).P ν := hFc.hPβ
          have h2 : refMu ν (y.β t) * y.β t ≤ 16 * Real.exp 7 * (y.state t).a ν ^ 3 * (y.β t) ^ (1 - 1 / ν) :=
            (mul_le_mul_of_nonneg_left hPβ hμ0.le).trans h1
          rw [← le_div_iff₀ hβ0, mul_div_assoc] at h2
          refine h2.trans_eq ?_
          congr 1; rw [← Real.rpow_sub_one hβ0.ne', show (1 : ℝ) - 1 / ν - 1 = -ν⁻¹ by rw [one_div]; ring]
        have hAμ1 : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 32 * Real.exp 7 * (y.state t).a ν ^ 3 * (y.β t) ^ (-ν⁻¹) := by
          have := mul_le_mul hexp2 hmu_bd hμ0.le zero_le_two; linarith only [this]
        have h1 := hsm_eps2 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
          ((y.state t).a ν) ha1 hFc.halog
        simp only [PosPoly.eval_const, one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
        have hpow : (y.β t) ^ (-(ν⁻¹ - pExp ρ + 1)) * (y.β t) ^ (1 - pExp ρ) = (y.β t) ^ (-ν⁻¹) := by
          rw [← Real.rpow_add hβ0]; congr 1; ring
        rw [mul_assoc, hpow] at h2; exact hAμ1.trans h2
      have hε_bd : εf t ≤ 2 * η_eps * (y.β t) ^ (1 - pExp ρ) := by
        show (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ _; linarith only [he_small, hAμ_small]
      have hε1 : εf t ≤ 1 := by
        have h3 : (2 * C₀ + 8) * (2 * η_eps) = (1 / 9) * cδ := by
          dsimp only [η_eps]; field_simp [(by positivity : 2 * C₀ + 8 ≠ 0)]; ring
        have h4 : (2 * C₀ + 8) * εf t ≤ (1 / 9) * δf t := by
          calc (2 * C₀ + 8) * εf t
              ≤ (2 * C₀ + 8) * (2 * η_eps * (y.β t) ^ (1 - pExp ρ)) := mul_le_mul_of_nonneg_left hε_bd (by positivity)
            _ = (1 / 9) * (cδ * (y.β t) ^ (1 - pExp ρ)) := by rw [← mul_assoc, h3]; ring
            _ ≤ (1 / 9) * δf t := mul_le_mul_of_nonneg_left hδ_lo (by norm_num)
        have hH_ref : |(y.state t).b| + |y.h t| + |y.cVel ν t| ≤
            Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) := by
          rw [← hc_eq]; exact hH.2.2.2.2
        have hβref_le : βref ≤ y.β t :=
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβt
        have hδ_12 : δf t ≤ 1 / 12 := by
          rw [hδ_eq]; exact (href_pt y t hβref_le hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 hH_ref hdβ hdK hdh).2.2.2.2.1
        nlinarith only [h4, hδ_12, hC₀0, hε0]
      -- Reference derivative bounds at `t` via `hotflatv5_reference_chart`
      have hH_ref : |(y.state t).b| + |y.h t| + |y.cVel ν t| ≤
          Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) := by
        rw [← hc_eq]; exact hH.2.2.2.2
      have hβref_le : βref ≤ y.β t :=
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβt
      obtain ⟨-, haeff_r, -, -, hδ_r, hδs_r, hbhs_r, ⟨_, _, hδ_diff, hbh_diff⟩, _⟩ :=
        href_pt y t hβref_le hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 hH_ref hdβ hdK hdh
      have hδ_eq_fun : δf = fun σ => NδM.eval (refA ν (y.β σ)) * (y.β σ) ^ (1 - pExp ρ) := funext hδ_eq
      have hδd : HasDerivAt δf (deriv δf t) t := by rw [hδ_eq_fun]; exact hδ_diff.hasDerivAt
      have hbhd : HasDerivAt bhf (deriv bhf t) t := hbh_diff.hasDerivAt
      have hδs_le : |deriv δf t| ≤ Cflat * (y.state t).speedE ν ρ * δf t := by rw [hδ_eq_fun]; exact hδs_r
      -- `w₁` derivatives and subsolution inequality via `minus_residual_fun` + `minus_residual_upper`
      obtain ⟨hw1_t, hw1_x, hw1_xx, hw1_res⟩ := minus_residual_fun (δ := δf) (bh := bhf)
        (aeff := aeff_f t) (ε := εf t) (Cm := Cminus) hbh0 hx0 hδ0.ne' hδd hbhd
      have hw1_d1 : deriv (w₁ t) =ᶠ[𝓝 x] fun z => -(Cminus * δf t * ((z / bhf t) ^ (1 / 2 : ℝ) / (2 * z))) :=
        hw1_x.mono fun z hz => hz.deriv
      have hw1_xx' : HasDerivAt (deriv (w₁ t)) (-(Cminus * δf t * -((x / bhf t) ^ (1 / 2 : ℝ) / (4 * x ^ 2)))) x :=
        hw1_xx.congr_of_eventuallyEq hw1_d1
      have hbrace : (y.state t).a ν / 3 ≤ 1 / 2 * (aeff_f t - deriv bhf t / bhf t) + deriv δf t / δf t - εf t := by
        have h1 : |y.aEff ν t - (y.state t).a ν| ≤ (1 / 12) * (y.state t).a ν := by
          have ha0' : 0 < refA ν (y.β t) := ha0
          have heq : y.aEff ν t / refA ν (y.β t) - 1 = (y.aEff ν t - refA ν (y.β t)) / refA ν (y.β t) := by
            field_simp [ha0'.ne']
          rw [heq, abs_div, abs_of_pos ha0', div_le_iff₀ ha0'] at haeff_r; exact haeff_r
        have h2 : |deriv bhf t / bhf t| ≤ 1 / 12 := by
          have hsm := hsm_e2 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν) ha1 hFc.halog
          simp only [pow_zero, mul_one] at hsm
          have hmul := mul_le_mul_of_nonneg_left hH.2.2.2.1 (Nflat.eval_nonneg ha0.le)
          exact hbhs_r.trans (hmul.trans (by linarith only [hsm]))
        have h3 : |deriv δf t / δf t| ≤ 1 / 12 := by
          rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
          have hsm := hsm_e1 (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν) ha1 hFc.halog
          simp only [PosPoly.eval_const, mul_one, pow_zero] at hsm
          have h4 : Cflat * (y.state t).speedE ν ρ ≤ 1 / 12 := by
            have hmul := mul_le_mul_of_nonneg_left hH.2.2.2.1 (by positivity : 0 ≤ Cflat + 1)
            have h5 : (Cflat + 1) * (y.state t).speedE ν ρ ≤ 1 / 12 := hmul.trans (by linarith only [hsm])
            nlinarith only [h5, he0]
          exact hδs_le.trans (mul_le_mul_of_nonneg_right h4 hδ0.le)
        rw [haeff_eq]; linarith only [(abs_le.mp h1).1, (abs_le.mp h2).2, (abs_le.mp h3).1, hε1, ha50]
      set ψ : ℝ := (x / bhf t) ^ (1 / 2 : ℝ)
      have hψ1 : 1 ≤ ψ := Real.one_le_rpow ((one_le_div hbh0).mpr hx1.le) (by norm_num)
      have hψ0 : 0 ≤ ψ := by linarith only [hψ1]
      have hL_up := minus_residual_upper hδ0.le hψ0 (by linarith only [hCminus]) hbrace (x := x)
      -- Lower bound on `g_frc t x` via `hot_forcing_family`
      have hβfrc_le : βfrc ≤ y.β t :=
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβt
      have hfrc_x := hfrc (y.β t) hβfrc_le ν hνI (y.h t) ((y.state t).speedE ν ρ) (εf t) (y.cVel ν t)
        (by linarith only [hAs.2.2.1]) he0 he_le_ε x ((hcut_all t ht1).2.2.trans hx1.le)
      have hg_lo : -(((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ))) -
          εf t * (2 * C₀ + 2 * Real.log x) -
          |y.cVel ν t| * (2 * C₀ / ((y.state t).a ν * x ^ 2) + ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ))) ≤
          g_frc t x := by
        have hw_eq : ∀ b, profW ν b x = asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
          show asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x| = _; rw [abs_of_pos hx0]
        have hf_eq : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
          show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _; rw [abs_of_pos hx0]
        have hw'_eq : profW' ν (y.β t) x = asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x :=
          ite_eq_left hx0.le
        have hsdot_eq : refSdotV ν (y.β t) x =
            y.β t * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) (y.β t) := by
          unfold refSdotV refDot; congr 2; exact funext hw_eq
        have heq : g_frc t x =
            -profR canonK canonK' ν (y.β t) x -
              (y.state t).speedE ν ρ * (y.β t * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) (y.β t)) +
              εf t * (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x - calW (y.β t) - 2 * y.h t) +
              y.cVel ν t * (-(x * asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) - 2) := by
          dsimp only [g_frc]; unfold profR profEvalE ChartState.yh ChartState.Wh; dsimp only [ChartTraj.state]
          rw [hw_eq, hf_eq, hw'_eq, hsdot_eq]; ring
        rw [heq]; exact hfrc_x.2.2.1
      -- Bound the three negative terms of `hg_lo` each by `(1 / 9) * Cminus * a * δ * ψ`!
      have ht1_bd : ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ (1 / 9) * (y.state t).a ν * δf t * ψ := by
        have hx74 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by norm_num)
        have hPinv : ((y.state t).P ν) ^ (-1 : ℝ) ≤ (y.β t) ^ (1 - pExp ρ) := by
          rw [Real.rpow_neg_one]
          have h1 : ((y.state t).P ν)⁻¹ ≤ (y.β t)⁻¹ := inv_anti₀ hβ0 hFc.hPβ
          have h2 : (y.β t)⁻¹ ≤ (y.β t) ^ (1 - pExp ρ) := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hβstar2, hβt]) (by linarith only [hp_le2])
          exact h1.trans h2
        have ha9 : 9 / cδ ≤ (y.state t).a ν := by
          have := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hAs.1; linarith only [this]
        have h9 : 1 ≤ (1 / 9) * cδ * (y.state t).a ν := by
          have := mul_le_mul_of_nonneg_left ha9 hcδ0.le
          rw [mul_div_cancel₀ _ hcδ0.ne'] at this; linarith only [this]
        calc ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ))
            ≤ ((y.state t).P ν) ^ (-1 : ℝ) := mul_le_of_le_one_right (Real.rpow_nonneg hP0.le _) hx74
          _ ≤ (y.β t) ^ (1 - pExp ρ) := hPinv
          _ ≤ ((1 / 9) * cδ * (y.state t).a ν) * (y.β t) ^ (1 - pExp ρ) :=
              le_mul_of_one_le_left (Real.rpow_pos_of_pos hβ0 _).le h9
          _ = (1 / 9) * (y.state t).a ν * (cδ * (y.β t) ^ (1 - pExp ρ)) := by ring
          _ ≤ (1 / 9) * (y.state t).a ν * δf t := mul_le_mul_of_nonneg_left hδ_lo (by positivity)
          _ ≤ (1 / 9) * (y.state t).a ν * δf t * ψ := le_mul_of_one_le_right (by positivity) hψ1
      have ht2_bd : εf t * (2 * C₀ + 2 * Real.log x) ≤ (1 / 9) * (y.state t).a ν * δf t * ψ := by
        have hlogx : 2 * Real.log x ≤ 8 * ψ := by
          have h1 : Real.log x = 2 * Real.log (√x) := by rw [Real.log_sqrt hx0.le]; ring
          have h2 : Real.log (√x) ≤ √x := by linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)]
          have h3 : √x ≤ 2 * ψ := by
            have hsq : √x = √(bhf t) * √(x / bhf t) := by
              rw [← Real.sqrt_mul hbh0.le, mul_div_cancel₀ _ hbh0.ne']
            have hbh_sq : √(bhf t) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hbh2]⟩
            rw [hsq, show ψ = √(x / bhf t) from (Real.sqrt_eq_rpow _).symm]
            exact mul_le_mul_of_nonneg_right hbh_sq (Real.sqrt_nonneg _)
          linarith only [h1, h2, h3]
        have hbr : 2 * C₀ + 2 * Real.log x ≤ (2 * C₀ + 8) * ψ := by nlinarith only [hlogx, hC₀0, hψ1]
        have h3 : (2 * C₀ + 8) * (2 * η_eps) = (1 / 9) * cδ := by
          dsimp only [η_eps]; field_simp [(by positivity : 2 * C₀ + 8 ≠ 0)]; ring
        have h4 : (2 * C₀ + 8) * εf t ≤ (1 / 9) * δf t := by
          calc (2 * C₀ + 8) * εf t
              ≤ (2 * C₀ + 8) * (2 * η_eps * (y.β t) ^ (1 - pExp ρ)) := mul_le_mul_of_nonneg_left hε_bd (by positivity)
            _ = (1 / 9) * (cδ * (y.β t) ^ (1 - pExp ρ)) := by rw [← mul_assoc, h3]; ring
            _ ≤ (1 / 9) * δf t := mul_le_mul_of_nonneg_left hδ_lo (by norm_num)
        calc εf t * (2 * C₀ + 2 * Real.log x)
            ≤ εf t * ((2 * C₀ + 8) * ψ) := mul_le_mul_of_nonneg_left hbr hε0
          _ = ((2 * C₀ + 8) * εf t) * ψ := by ring
          _ ≤ ((1 / 9) * δf t) * ψ := mul_le_mul_of_nonneg_right h4 hψ0
          _ ≤ (y.state t).a ν * (((1 / 9) * δf t) * ψ) := le_mul_of_one_le_left (by positivity) ha1
          _ = (1 / 9) * (y.state t).a ν * δf t * ψ := by ring
      have ht3_bd : |y.cVel ν t| * (2 * C₀ / ((y.state t).a ν * x ^ 2) + ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ))) ≤
          (1 / 9) * (y.state t).a ν * δf t * ψ := by
        have hc_le_δ : |y.cVel ν t| ≤ δf t := by
          have h1 : |y.cVel ν t| ≤ Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
            rw [← hc_eq]; linarith only [hH.2.2.2.2, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
          have h2 : Ng.eval ((y.state t).a ν) ≤ Nδ.eval ((y.state t).a ν) := by
            linarith only [hNδ_ge ((y.state t).a ν) ha0.le]
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)))
        have ha_big : 18 * C₀ + 18 ≤ (y.state t).a ν := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hAs.1
        have hPinv : ((y.state t).P ν) ^ (-1 : ℝ) ≤ 1 := by rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hP1
        have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx_ge1]
        have hx74 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by norm_num)
        have hbr : 2 * C₀ / ((y.state t).a ν * x ^ 2) + ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤
            (1 / 9) * (y.state t).a ν := by
          have h1 : 2 * C₀ / ((y.state t).a ν * x ^ 2) ≤ 2 * C₀ :=
            div_le_self (by positivity) (by nlinarith only [ha1, hx2])
          have h2 : ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ 1 :=
            (mul_le_of_le_one_right (Real.rpow_nonneg hP0.le _) hx74).trans hPinv
          linarith only [h1, h2, ha_big]
        calc |y.cVel ν t| * (2 * C₀ / ((y.state t).a ν * x ^ 2) + ((y.state t).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)))
            ≤ δf t * ((1 / 9) * (y.state t).a ν) := mul_le_mul hc_le_δ hbr (by positivity) hδ0.le
          _ = (1 / 9) * (y.state t).a ν * δf t := by ring
          _ ≤ (1 / 9) * (y.state t).a ν * δf t * ψ := le_mul_of_one_le_right (by positivity) hψ1
      have hsub_ineq : deriv (fun σ => w₁ σ x) t - 1 * deriv (deriv (w₁ t)) x + (aeff_f t * x) * deriv (w₁ t) x ≤
          εf t * w₁ t x + g_frc t x := by
        rw [hw1_t.deriv, hw1_xx'.deriv, hw1_x.self_of_nhds.deriv]
        have hLHS_eq : -(Cminus * (deriv δf t * ψ + δf t * -(ψ * deriv bhf t / (2 * bhf t)))) -
            1 * -(Cminus * δf t * -(ψ / (4 * x ^ 2))) +
            aeff_f t * x * -(Cminus * δf t * (ψ / (2 * x))) - εf t * w₁ t x =
            -(Cminus * δf t * ψ * (1 / 2 * (aeff_f t - deriv bhf t / bhf t) + 1 / (4 * x ^ 2) +
              deriv δf t / δf t - εf t)) := by
          dsimp only [w₁, ψ]; rw [one_mul]; exact hw1_res
        have hCm_mul : (1 / 3) * (y.state t).a ν * δf t * ψ ≤ (1 / 3) * Cminus * (y.state t).a ν * δf t * ψ := by
          have := mul_le_mul_of_nonneg_right hCminus (by positivity : 0 ≤ (1 / 3) * (y.state t).a ν * δf t * ψ)
          linarith only [this]
        linarith only [hLHS_eq, hL_up, hg_lo, ht1_bd, ht2_bd, ht3_bd, hCm_mul]
      -- `w₂ = rawZv` derivatives and supersolution inequality via `DynCold.raw_v_equation`!
      have hBW : 2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) := by
        have h8 : 8 * (ρ : ℝ) * C.Kplus ≤ y.β t :=
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hmisc_all t ht1)
        have he1 : Real.exp 1 ≤ y.β t :=
          (Real.exp_le_exp.mpr (le_trans (by norm_num : (1 : ℝ) ≤ 25) (le_max_right _ _))).trans
            ((le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_all t ht1))
        exact DynCold.two_calWdot_le hρ he1 hK0 hH.2.1 h8
      have hτpos := (chartCtx_tau_pos_Ioc hctx hlt hs1e hτ0 t ⟨hts.1, hts.2.le⟩).1
      have hβraw_le : βraw ≤ y.β t :=
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβt
      obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := hraw ν hνI (chartCtx_toDynCold_sub hctx hlt hs1e) t hts
        hβraw_le hK0 hτpos hBW x
      have hvx_eq : deriv (w₂ t) =ᶠ[𝓝 x] vx := hvx.mono fun z hz => hz.deriv
      have hvxx' : HasDerivAt (deriv (w₂ t)) vxx x := hvxx.congr_of_eventuallyEq hvx_eq
      have hsup_ineq : εf t * w₂ t x + g_frc t x ≤
          deriv (fun σ => w₂ σ x) t - 1 * deriv (deriv (w₂ t)) x + (aeff_f t * x) * deriv (w₂ t) x := by
        rw [hvs.deriv, hvxx'.deriv, hvx.self_of_nhds.deriv, haeff_eq]
        have hFnn : 0 ≤ refF canonK canonK' ν (y.β t) x + (y.state t).rawZu ν ρ F x := by
          rw [DynCold.fullFuel_eq]
          exact mul_nonneg (mul_nonneg (div_pos hβ0 hK0).le hν0.le) (hctx.nonneg_F _ (hctx.τ_mem t (hsubE htI)) _)
        have hreact_nn : 0 ≤ ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) *
            ((refF canonK canonK' ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
              rawExp ρ (chartB ρ (y.β t) (y.K t))
                (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)
                ((y.state t).rawZv ν ρ T x))) := by
          have hre_pos : 0 < rawExp ρ (chartB ρ (y.β t) (y.K t))
              (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)
              ((y.state t).rawZv ν ρ T x) := Real.exp_pos _
          exact mul_nonneg (inv_nonneg.mpr hν0.le) (mul_nonneg (Real.exp_pos _).le (mul_nonneg hFnn hre_pos.le))
        have hweq : refW canonK canonK' ν (y.β t) x = profW ν (y.β t) x := rfl
        have hfeq : refF canonK canonK' ν (y.β t) x = profF ν (y.β t) x := rfl
        have hw'eq : refW' canonK canonK' ν (y.β t) x = profW' ν (y.β t) x := rfl
        have hsdoteq : y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t) = refSdotV ν (y.β t) x := rfl
        have hyheq : refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t = (y.state t).yh ν x := by
          unfold ChartState.yh ChartState.Wh; dsimp only [ChartTraj.state]; rw [hweq]; ring
        have hEeq : Real.exp (refW canonK canonK' ν (y.β t) x) = profEvalE ν (y.β t) x := rfl
        have hdiff : (vxx - (refA ν (y.β t) + y.cVel ν t) * x * vx x +
            (y.state t).eps ν ρ * (y.state t).rawZv ν ρ T x +
            y.cVel ν t * (-(x * refW' canonK canonK' ν (y.β t) x) - 2) +
            (y.state t).eps ν ρ * (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) -
            (y.state t).speedE ν ρ * (y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t)) +
            ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) *
              ((refF canonK canonK' ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β t) (y.K t))
                  (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)
                  ((y.state t).rawZv ν ρ T x) -
                refF canonK canonK' ν (y.β t) x))) - 1 * vxx + (y.aEff ν t * x) * vx x -
            (εf t * w₂ t x + g_frc t x) =
            ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) *
              ((refF canonK canonK' ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β t) (y.K t))
                  (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)
                  ((y.state t).rawZv ν ρ T x))) := by
          dsimp only [g_frc, w₂, εf, ChartTraj.aEff]
          rw [hyheq, hsdoteq, hw'eq, ← hEeq, ← hfeq]
          ring
        linarith only [hdiff, hreact_nn]
      exact ⟨hw1_t.differentiableAt, hw1_x.self_of_nhds.differentiableAt, hw1_xx'.differentiableAt,
        hvs.differentiableAt, hvx.self_of_nhds.differentiableAt, hvxx'.differentiableAt,
        hdrift, hsub_ineq, hsup_ineq, hε0, hε1⟩
    -- Apply `ParabolicComparison.semilinear_comparison_interval` on `[s₀, s_end]`!
    have hcmp := semilinear_comparison_interval (t₀ := s₀) (t₁ := s_end)
      (L := 1) (D := 1) (B := B_drift) hℓ_c hr_c (w₁ := w₁) (w₂ := w₂)
      (d := fun _ _ => 1) (b := fun t x => aeff_f t * x) (f := fun t x w => εf t * w + g_frc t x)
      hc₁ hc₂
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.2.1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.2.2.1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.2.2.2.1)
      (fun _ _ _ _ _ => ⟨zero_le_one, le_rfl⟩)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.2.2.2.2.1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.2.2.2.2.2.1)
      (fun t ht x hx1 hx2 => (hint t ht x hx1 hx2).2.2.2.2.2.2.2.2.1)
      (fun t ht x hx1 hx2 hgt => by
        have hε := (hint t ht x hx1 hx2).2.2.2.2.2.2.2.2.2
        nlinarith only [hε.1, hε.2, hgt])
      -- Initial domination at `s₀`
      (fun x hx1 hx2 => by
        rw [hℓ_eq s₀ (left_mem_Icc.mpr hs_end.1.le)] at hx1
        rw [hr_eq s₀ (left_mem_Icc.mpr hs_end.1.le)] at hx2
        dsimp only [w₁, w₂]; rw [← Real.sqrt_eq_rpow]; exact hinit x ⟨hx1, hx2⟩)
      -- Inner boundary at `x = ℓ t = bhf t` from `|rawZv t (bh t)| ≤ 4 Δ ≤ δ ≤ Cminus * δ`!
      (fun t ht _ => by
        rw [hℓ_eq t ht]
        have hbh0 : 0 < bhf t := by linarith only [(hcut_all t (hsub1 ht)).1]
        dsimp only [w₁, w₂]
        rw [div_self hbh0.ne', Real.one_rpow, mul_one]
        have hbd := hbdry0 t (hsub1 ht)
        have hFc := hCF_all t (hsub1 ht)
        have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
        have ha0 : 0 < (y.state t).a ν := by linarith only [ha50]
        have hβ0 := hβ0_all t (hsub1 ht)
        have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
          mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
        have h4δ : 4 * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ δf t :=
          mul_le_mul_of_nonneg_right (by linarith only [hNδ_ge ((y.state t).a ν) ha0.le, Ng.eval_nonneg ha0.le]) hΔ0
        have hδ0 : 0 ≤ δf t := mul_nonneg (Nδ.eval_nonneg ha0.le) hΔ0
        have h1 : -(δf t) ≤ (y.state t).rawZv ν ρ T (bhf t) := by linarith only [(abs_le.mp (hbd.trans h4δ)).1]
        nlinarith only [h1, hCminus, hδ0])
      -- Automatic outer boundary at `x = r t = 4 Ξ(t)` from `T ≥ 0`!
      (fun t ht _ => by
        rw [hr_eq t ht]
        have ht1 := hsub1 ht
        have hAs := hasym_all t ht1
        have hFc := hCF_all t ht1
        have hβ0 := hβ0_all t ht1
        have hK0 := hctx.K_pos t (hsubE ht)
        have hq0 : 0 < (y.state t).q := div_pos hβ0 hK0
        have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
        have ha1 : 1 ≤ (y.state t).a ν := by linarith only [ha50]
        have ha0 : 0 < (y.state t).a ν := by linarith only [ha1]
        have hlam0 : 0 < lamf t := Real.exp_pos _
        have hbh0 : 0 < bhf t := by linarith only [(hcut_all t ht1).1]
        have hbh2 : bhf t ≤ 2 := (hcut_all t ht1).2.1
        set B := (y.state t).B ρ
        have hTnn : 0 ≤ T (y.τ t) (lamf t * (4 * (y.state t).Xi ρ C.R)) :=
          hctx.nonneg_T _ (hctx.τ_mem t (hsubE ht)) _
        have hqΘ : (y.state t).q * (y.state t).Theta ρ = (ρ : ℝ) * B := by
          obtain ⟨hTh0, h2, h3⟩ := DynCold.theta_facts hρ hβ0 hK0
          show (y.β t / y.K t) * ((y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1))) = (ρ : ℝ) * chartB ρ (y.β t) (y.K t)
          rw [h2, mul_assoc, ← Real.rpow_add_one hTh0.ne', sub_add_cancel, h3]
        have hv_lo : -((ρ : ℝ) * B) - (y.state t).yh ν (4 * (y.state t).Xi ρ C.R) ≤ w₂ t (4 * (y.state t).Xi ρ C.R) := by
          have hvdef : w₂ t (4 * (y.state t).Xi ρ C.R) =
              (y.state t).q * (T (y.τ t) (lamf t * (4 * (y.state t).Xi ρ C.R)) - (y.state t).Theta ρ) -
                (y.state t).yh ν (4 * (y.state t).Xi ρ C.R) := by
            show (y.state t).q * (T (y.τ t) (lamf t * (4 * (y.state t).Xi ρ C.R)) - (y.state t).Theta ρ) -
                profW ν (y.β t) (4 * (y.state t).Xi ρ C.R) + (y.state t).Wh =
              (y.state t).q * (T (y.τ t) (lamf t * (4 * (y.state t).Xi ρ C.R)) - (y.state t).Theta ρ) -
                (profW ν (y.β t) (4 * (y.state t).Xi ρ C.R) - (y.state t).Wh)
            ring
          have hqT : 0 ≤ (y.state t).q * T (y.τ t) (lamf t * (4 * (y.state t).Xi ρ C.R)) := mul_nonneg hq0.le hTnn
          linarith only [hvdef, hqΘ, hqT]
        have hyh_hi : (y.state t).yh ν (4 * (y.state t).Xi ρ C.R) ≤ 16 := by
          have hβrd : βrd ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
          have h14 := (hrd ν hνI (y.β t) hβrd).2.2.2.1
          have hd0 := (hrd ν hνI (y.β t) hβrd).2.1 (4 * (y.state t).Xi ρ C.R) (by
            show 0 ≤ 4 * (C.R / lamf t); exact mul_nonneg (by norm_num) (div_nonneg C.hR_pos.le hlam0.le))
          have hsp : (y.state t).yh ν (4 * (y.state t).Xi ρ C.R) =
              (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) - 2 * y.h t -
                refDepth ν (y.β t) (4 * (y.state t).Xi ρ C.R) := by
            unfold ChartState.yh ChartState.Wh refDepth; dsimp only [ChartTraj.state]; ring
          linarith only [hsp, (abs_le.mp h14).2, (abs_le.mp hAs.2.2.1).1, hd0]
        -- Lower bound `Y := δ * (4 Ξ / bh)^(1/2) ≥ exp(B / 8) ≥ ρ B + 16`!
        set Y : ℝ := δf t * (4 * (y.state t).Xi ρ C.R / bhf t) ^ (1 / 2 : ℝ)
        have hY_ge_exp : Real.exp (B / 8) ≤ Y := by
          have hδ_lo : cδ * (y.β t) ^ (1 - pExp ρ) ≤ δf t := by
            unfold δf deltaScale cδ; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (Nδ.eval_ge_const ha0.le) (M₀.eval_ge_const ha0.le)
              M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)) (Real.rpow_pos_of_pos hβ0 _).le
          have hrat : 2 * C.R / lamf t ≤ 4 * (y.state t).Xi ρ C.R / bhf t := by
            show 2 * C.R / lamf t ≤ 4 * (C.R / lamf t) / bhf t
            rw [show 4 * (C.R / lamf t) / bhf t = (4 * C.R / lamf t) / bhf t by ring,
              le_div_iff₀ hbh0]
            have h1 := mul_le_mul_of_nonneg_left hbh2 (div_nonneg (mul_nonneg zero_le_two C.hR_pos.le) hlam0.le)
            linarith only [h1, show 2 * C.R / lamf t * 2 = 4 * C.R / lamf t by ring]
          have hsq : √(2 * C.R) * Real.exp ((B - (y.state t).Wh) / 4) ≤ (4 * (y.state t).Xi ρ C.R / bhf t) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            have h1 : √(2 * C.R / lamf t) = √(2 * C.R) * Real.exp ((B - (y.state t).Wh) / 4) := by
              have hlam_eq : lamf t = Real.exp (((y.state t).Wh - B) / 2) := by
                show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
                congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
              rw [hlam_eq, Real.sqrt_div (mul_nonneg zero_le_two C.hR_pos.le), ← Real.exp_half, div_eq_mul_inv,
                ← Real.exp_neg]
              congr 2; ring
            rw [← h1]; exact Real.sqrt_le_sqrt hrat
          have hY1 : cδ * √(2 * C.R) * (y.β t) ^ (1 - pExp ρ) * Real.exp ((B - (y.state t).Wh) / 4) ≤ Y := by
            have hδ0' : 0 ≤ δf t := mul_nonneg (Nδ.eval_nonneg ha0.le)
              (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_pos_of_pos hβ0 _).le)
            have h1 := mul_le_mul hδ_lo hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hδ0'
            linarith only [h1]
          have hY_exp : Real.exp (B / 8) ≤ cδ * √(2 * C.R) * (y.β t) ^ (1 - pExp ρ) * Real.exp ((B - (y.state t).Wh) / 4) := by
            have hCpos : 0 < cδ * √(2 * C.R) := mul_pos hcδ0 (Real.sqrt_pos.mpr (by linarith only [C.hR_pos]))
            have hrew : cδ * √(2 * C.R) * (y.β t) ^ (1 - pExp ρ) * Real.exp ((B - (y.state t).Wh) / 4) =
                Real.exp (Real.log (cδ * √(2 * C.R)) + (1 - pExp ρ) * Real.log (y.β t) + (B - (y.state t).Wh) / 4) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_log hCpos, Real.rpow_def_of_pos hβ0]; ring
            rw [hrew]
            apply Real.exp_le_exp.mpr
            have hloga : Real.log (y.β t) ≤ (y.state t).a ν := hFc.hloga
            have hlog0 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith only [hβstar2, hβge t ht1])
            have hp_log : -(pExp ρ * (y.state t).a ν) ≤ (1 - pExp ρ) * Real.log (y.β t) := by
              nlinarith only [hp1, hloga, hlog0]
            have hKB := hAs.2.1
            dsimp only [K_B] at hKB
            nlinarith only [hKB, (abs_le.mp hAs.2.2.2.1).2, hp_log, neg_abs_le (Real.log (cδ * √(2 * C.R))),
              abs_nonneg (Real.log (cδ * √(2 * C.R))), abs_nonneg (Real.log C.R), hp0, hρ0, ha1]
          exact hY_exp.trans hY1
        have hB_ge : 128 * (ρ : ℝ) + 200 ≤ B := by
          have hKB := hAs.2.1; dsimp only [K_B] at hKB
          nlinarith only [hKB, ha1, hp0, hρ0, abs_nonneg (Real.log (cδ * √(2 * C.R))), abs_nonneg (Real.log C.R)]
        have hB0 : 0 ≤ B := by linarith only [hB_ge, hρ0]
        have hexp_sq : (B / 8) ^ 2 / 2 ≤ Real.exp (B / 8) := by
          have h1 := Real.pow_div_factorial_le_exp (B / 8) (by positivity) 2
          norm_num [Nat.factorial] at h1; exact h1
        have hY_big : (ρ : ℝ) * B + 16 ≤ Y := by
          have h1 : (ρ : ℝ) * B + 16 ≤ (B / 8) ^ 2 / 2 := by nlinarith only [hB_ge, hρ0]
          exact h1.trans (hexp_sq.trans hY_ge_exp)
        have hY0 : 0 ≤ Y := (Real.exp_pos _).le.trans hY_ge_exp
        dsimp only [w₁]; rw [show Cminus * δf t * (4 * (y.state t).Xi ρ C.R / bhf t) ^ (1 / 2 : ℝ) = Cminus * Y by ring]
        nlinarith only [hv_lo, hyh_hi, hY_big, hY0, hCminus])
    intro s hs; dsimp only; intro x hx
    have h1 := hcmp s hs x (by rw [hℓ_eq s hs]; exact hx.1) (by rw [hr_eq s hs]; exact hx.2)
    dsimp only [w₁, w₂] at h1; rwa [← Real.sqrt_eq_rpow] at h1
  -- Extend from `Ico s₀ s₁` to `s₁` by continuity via `le_at_right_endpoint_Icc'`!
  intro s hs; dsimp only; intro x hx
  rcases hs.2.eq_or_lt with hs_eq | hslt
  · rw [hs_eq] at hx ⊢
    have hsubE : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
    have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht => by
      obtain ⟨_, hda, _, _⟩ := (hCF_all t ht).hda
      exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
    have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
    have hW_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) := by
      have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
        unfold calW
        have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_all t ht).ne')
        exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
          (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
      exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
    have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
      unfold ChartState.B chartB
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hΘ_c : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) := by
      unfold ChartState.Theta
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
      (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
          Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
    have hbh_c : ContinuousOn (fun t => cutPoint C.Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
      continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')).sub continuousOn_const).div
        hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')
    have hU_c : ContinuousOn (fun t => 4 * (y.state t).Xi ρ C.R) (Icc s₀ s₁) :=
      continuousOn_const.mul (continuousOn_const.div hlam_c fun _ _ => (Real.exp_pos _).ne')
    have hδ_c : ContinuousOn (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
      (((NδM.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _).mul
        ((hctx.cont_β.mono hsubE).rpow_const (p := 1 - pExp ρ) fun t ht => Or.inl (hβ0_all t ht).ne')).congr fun t _ => by
          dsimp only [Function.comp_apply, Pi.mul_apply, NδM, ChartState.a, ChartTraj.state]
          unfold deltaScale; rw [PosPoly.eval_mul]; ring
    set D := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ cutPoint C.Kh ((y.state p.1).P ν) ≤ p.2 ∧ p.2 ≤ 4 * (y.state p.1).Xi ρ C.R}
    have hf_c : ContinuousOn (Function.uncurry fun t z =>
        -(Cminus * (Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) *
          √(z / cutPoint C.Kh ((y.state t).P ν)))) D :=
      ((continuousOn_const.mul (hδ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).mul
        ((continuousOn_snd.div (hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
          fun p hp => (by linarith only [(hcut_all p.1 hp.1).1] : (0 : ℝ) < cutPoint C.Kh ((y.state p.1).P ν)).ne').sqrt)).neg
    have hg_c : ContinuousOn (Function.uncurry fun t z => (y.state t).rawZv ν ρ T z) D := by
      obtain ⟨M_U, hM_U⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
      set Xmax : ℝ := max M_U 1
      have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
      have hq_c : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) :=
        (hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE) fun t ht => (hctx.K_pos t (hsubE ht)).ne'
      have hT_c : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) D :=
        hctx.sol.cont_T.comp (((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk
          ((hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul continuousOn_snd))
          fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩
      have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) D := by
        have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2)
          (f := fun p : ℝ × ℝ => (y.β p.1, p.2))
          hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd)
          fun p hp => ⟨(le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_all p.1 hp.1),
            ⟨by linarith only [(hcut_all p.1 hp.1).1, hp.2.1],
             hp.2.2.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_U p.1 hp.1)).trans (le_max_left _ _))⟩⟩
        exact h1
      exact (((hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul
        (hT_c.sub (hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1))).sub hw_c).add
        (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
    exact le_at_right_endpoint_Icc' hlt hbh_c hU_c (fun t ht => (hasym_all t ht).2.2.2.2.2.le)
      (hasym_all s₁ (right_mem_Icc.mpr hlt.le)).2.2.2.2.2 hf_c hg_c
      (fun t ht z hz => by
        rcases ht.1.eq_or_lt with rfl | htgt
        · exact hinit z hz
        · exact hsub_bar t ⟨htgt, ht.2⟩ t ⟨htgt.le, le_rfl⟩ z hz) x hx
  · rcases hs.1.eq_or_lt with rfl | hsgt
    · exact hinit x hx
    · exact hsub_bar s ⟨hsgt, hslt⟩ s ⟨hsgt.le, le_rfl⟩ x hx

end ThermoBlowup.Dyn.Final.C
