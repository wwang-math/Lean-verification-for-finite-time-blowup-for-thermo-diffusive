/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.FinC4a
import ThermoBlowup.DynHotTempGrad

/-!
# The flattened exterior temperature barrier for the chart of the physical solution

Theorem `hotflatv5:theorem` and Corollary `hotflatv5:comparison` for the chart of the physical solution. The general theorems
(`hot_flat_theorem`, `hot_flat_comparison`) have the reference estimates and the slow limits as hypotheses; here these are derived
for every chart trajectory which satisfies the gauge `(H1)`, and the inner supersolution property is assumed for the actual fuel. The
argument is that of `hot_upper_barrier_chart` (`FinC4b.lean`), in which the inner supersolution property is proved from the fuel
comparison.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. Elementary clamping and `flatBar` chart-identification helpers -/

private noncomputable def clampIccC (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampIccC_continuous (a b : ℝ) : Continuous (clampIccC a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIccC_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIccC a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIccC_eq_self {a b t : ℝ} (ht : t ∈ Icc a b) : clampIccC a b t = t := by
  unfold clampIccC; rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Exact identification of `HotFlatTheorem.flatBar` with the chart upper barrier formula. -/
private lemma flatBar_eq_chartC {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ}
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
private lemma flatBar_inner_pde_idC {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ} (hR : 0 < R)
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
        dsimp only [Tb]; rw [flatBar_eq_chartC hρ hβ0 hK0, hflatX]]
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

/-- **The flattened exterior temperature barrier along the chart**, `(hotflatv5:barrier)`:
`T̄(τ(s), X) = Θ(s) + (y_h(s, z) + V(s, z))/q(s)`, `z = ℓ(X)/λ(s)`, `V(s, x) = δ(s)(2 − (b_h(s)/x)^{1/2})`, `δ = N_δ(a)Δ`. -/
noncomputable def chartFlatBar (ν : ℝ) (ρ : ℕ) (M₀ Nδ : PosPoly) (R Kh : ℝ) (y : ChartTraj) (s X : ℝ) : ℝ :=
  (y.state s).Theta ρ + ((y.state s).yh ν (flatEll R X / (y.state s).lam ρ) +
    Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
      (2 - √(cutPoint Kh ((y.state s).P ν) / (flatEll R X / (y.state s).lam ρ)))) / (y.state s).q

set_option maxHeartbeats 4000000 in
/-- **Corollary `hotflatv5:comparison` for the chart of the physical solution** (no boundary condition for the temperature at an outer
radius). Let `1/2 ≤ ν < 1`, `ρ ≥ 2`, `0 < K₋ ≤ K₊`, `R > 0`, `K_h ≥ 86`, and let `T̄` be the flattened barrier `chartFlatBar`. For every
chart trajectory of a nonnegative classical solution (bounded on compact time slabs) with `0 ≤ F ≤ F_*` and large `β(s₀)` which
satisfies the gauge `(H1)`: if the reconstruction of `V` is a supersolution of `T_τ = T_XX + Fe^{T^ρ}` for `λb_h < X < 4R`, with the
inner boundary inequality at `X = λb_h`, and `T ≤ T̄` initially for `X ≥ λ(s₀)b_h(s₀)`, then `T ≤ T̄` on the entire moving exterior
half-line, and `v ≤ V ≤ 2δ` for `b_h ≤ x ≤ 4R/λ`. -/
theorem hotflatv5_comparison_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R Kh : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R) (hKh : 86 ≤ Kh)
    (M₀ Ng Nδ : PosPoly) {Cbd : ℝ} (hCbd : 0 < Cbd) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext → s₀ ≤ s₁ → s₁ ≤ s_ext → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Ioo s₀ s₁, ∀ X, (y.state s).lam ρ * cutPoint Kh ((y.state s).P ν) < X → X < 4 * R →
          (y.state s).lam ρ ^ 2 * (deriv (deriv (chartFlatBar ν ρ M₀ Nδ R Kh y s)) X +
            F (y.τ s) X * expPow ρ (chartFlatBar ν ρ M₀ Nδ R Kh y s X)) ≤
          deriv (fun σ => chartFlatBar ν ρ M₀ Nδ R Kh y σ X) s) →
        (∀ s ∈ Icc s₀ s₁, T (y.τ s) ((y.state s).lam ρ * cutPoint Kh ((y.state s).P ν)) ≤
          chartFlatBar ν ρ M₀ Nδ R Kh y s ((y.state s).lam ρ * cutPoint Kh ((y.state s).P ν))) →
        (∀ X ≥ (y.state s₀).lam ρ * cutPoint Kh ((y.state s₀).P ν), T (y.τ s₀) X ≤ chartFlatBar ν ρ M₀ Nδ R Kh y s₀ X) →
        ∀ s ∈ Icc s₀ s₁,
          (∀ X ≥ (y.state s).lam ρ * cutPoint Kh ((y.state s).P ν), T (y.τ s) X ≤ chartFlatBar ν ρ M₀ Nδ R Kh y s X) ∧
          ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
            (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (2 - √(cutPoint Kh ((y.state s).P ν) / x)) ∧
            (y.state s).rawZv ν ρ T x ≤ 2 * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh_pos : 0 < Kh := by linarith only [hKh]
  set NδM : PosPoly := Nδ.mul M₀
  -- Reference estimates on the annulus `4 R / λ ≤ z ≤ 6 R / λ`
  obtain ⟨Cflat, Nflat, βref0, hCflat0, _, href_chart⟩ := DynCold.hotflatv5_reference_chart
    hν1 hν2 hρ hKm hKmp M₀ Ng NδM hR hKh_pos
  -- Flattened barrier theorem `hot_flat_theorem` for `Cd = Cw = Cflat`, `Fs = Cbd`
  obtain ⟨η, _, hη0, _, _, _, _, _, _, hflat⟩ := hot_flat_theorem (ρ := (ρ : ℝ)) (R := R)
    (Fs := Cbd) (Cd := Cflat) (Cw := Cflat) hρ2 hR hCbd.le hCflat0.le
  set ε_ref : ℝ := min (min (η / 8) (1 / 12)) 1
  have hεref0 : 0 < ε_ref := by positivity
  obtain ⟨βref, _, href_pt⟩ := href_chart ε_ref hεref0
  -- Supporting static / dynamic facts
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := Kh) le_rfl (by linarith only [hKh])
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βj, _, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βfd, _, hfd_chart⟩ := hasFDerivAt_profW_chart
  -- Asymptotic smallness thresholds
  have hηmin : 0 < min (η / 2) (1 / 6) := lt_min (half_pos hη0) (by norm_num)
  obtain ⟨βsm_e1, _, hsm_e1⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 Cflat hCflat0.le
    (κ := pExp ρ) (η := η / 2) hp0 (half_pos hη0)
  obtain ⟨βsm_e2, _, hsm_e2⟩ := DynCold.posPoly_prod_small Ng Nflat 0 1 zero_le_one
    (κ := pExp ρ) (η := min (η / 2) (1 / 6)) hp0 hηmin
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
  set cB1 : ℝ := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
  have hcB1_pos : 0 < cB1 := Real.rpow_pos_of_pos (by positivity) _
  set K_B : ℝ := max (max ((2 + 2 * |Real.log R| + 6 + Cflat) / η) (2 * (6 + |Real.log (η * R ^ 2)| + |Real.log R| + 10)))
    (2 * (6 + 4) / (1 - σρ ^ (ρ : ℝ)))
  obtain ⟨β_Bbig, hBbig_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((K_B + 10) / cB1) 1 hp0)
  obtain ⟨β_expB, hExpB_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (2 / ((1 - σρ ^ (ρ : ℝ)) * cB1)) 0 (by linarith only [hp1] : 0 < pExp ρ - 1))
  obtain ⟨β_expq, hExpq_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (2 / (Kminus * η) + 1) 1 1 one_pos)
  set A_small : ℝ := max 0 25
  set β_misc : ℝ := max (max (Real.exp A_small) (max (8 * (ρ : ℝ) * Kplus) (max β_Bbig β_expB)))
    (max β_expq (max βj (max βode (βfd + 1))))
  set βstar : ℝ := max (max (max (max βref 0) (max βcut βcf)) (max (max βB7 0) (max βsm_e1 βsm_e2)))
    (max (max 0 0) (max βsm_g β_misc))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : Real.exp 25 ≤ Real.exp A_small := Real.exp_le_exp.mpr (le_max_right _ _)
    have h2 : Real.exp A_small ≤ β_misc := le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : β_misc ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h4 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hβs₀ hH1 hFcap hsup hbdry0 hinit => ?_⟩
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Helper: extract chart inequality `rawZv ≤ δ (2 - √(bh/x)) ≤ 2 δ` from physical `T ≤ flatBar`
  have hphys_to_chart : ∀ s ∈ Icc s₀ s₁,
      (∀ X ≥ (y.state s).lam ρ * cutPoint Kh ((y.state s).P ν),
        let ys := y.state s; let a := ys.a ν; let P := ys.P ν
        let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
        let z := flatEll R X / ys.lam ρ
        T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) →
      ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
        let ys := y.state s; let a := ys.a ν; let P := ys.P ν
        let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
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
    have hX_le : ys.lam ρ * x ≤ 4 * R := by
      have h1 : x ≤ 4 * (R / ys.lam ρ) := hx.2
      have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
      rw [show ys.lam ρ * (4 * (R / ys.lam ρ)) = 4 * R by field_simp [hlam0.ne']] at h2
      exact h2
    have hT := hTbar (ys.lam ρ * x) hX_ge
    dsimp only at hT
    rw [flatEll_of_le hR hX_le, mul_div_cancel_left₀ _ hlam0.ne'] at hT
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
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
      ∀ X ≥ ys.lam ρ * bh,
        let z := flatEll R X / ys.lam ρ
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
        1 ≤ cutPoint Kh ((y.state t).P ν) ∧ cutPoint Kh ((y.state t).P ν) ≤ 2 ∧
        aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * (1 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤
          cutPoint Kh ((y.state t).P ν) := fun t ht =>
      hcut (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t (hsub1 ht))) ν hνI
    -- Define scalar barrier profiles
    let Θf : ℝ → ℝ := fun t => (y.state t).Theta ρ
    let Wf : ℝ → ℝ := fun t => calW (y.β t)
    let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
    let δf : ℝ → ℝ := fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
    let bhf : ℝ → ℝ := fun t => cutPoint Kh ((y.state t).P ν)
    let Tb : ℝ → ℝ → ℝ := flatBar R (ρ : ℝ) Θf Wf y.h lamf δf bhf (fun t z => profW ν (y.β t) z)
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
    -- Global continuous moving endpoint `ℓ(t) := (lam * bh)(clampIccC s₀ s_end t)`
    let ℓ : ℝ → ℝ := fun t => lamf (clampIccC s₀ s_end t) * bhf (clampIccC s₀ s_end t)
    have hℓ_cont : Continuous ℓ :=
      (hlam_c.mul hbh_c).comp_continuous (clampIccC_continuous s₀ s_end) (clampIccC_mem hs_end.1.le)
    have hℓ_eq : ∀ t ∈ Icc s₀ s_end, ℓ t = lamf t * bhf t := fun t ht => by
      dsimp only [ℓ]; rw [clampIccC_eq_self ht]
    -- Key asymptotic bounds on `Icc s₀ s_end` (especially `lam * bh ≤ 2 R` and `B` largeness)
    have hasym_on : ∀ t ∈ Icc s₀ s_end,
        let a := (y.state t).a ν; let B := (y.state t).B ρ
        A_small ≤ a ∧ K_B * a ≤ B ∧ |y.h t| ≤ 1 / 8 ∧ |(y.state t).Wh| ≤ 6 * a ∧
        lamf t ≤ R ∧ lamf t * bhf t ≤ 2 * R ∧ lamf t ^ 2 ≤ η * a * R ^ 2 ∧
        2 * |Real.log ((y.state t).P ν)| + 2 * |Real.log R| + 4 + Cflat + 2 ≤ η * B ∧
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
      have hKB2 : 2 * (6 + |Real.log (η * R ^ 2)| + |Real.log R| + 10) ≤ K_B :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hlam_exp : lamf t ^ 2 = Real.exp ((y.state t).Wh - B) := by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) ^ 2 = _
        rw [sq, ← Real.exp_add]; congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
      have hlam_R : lamf t ≤ R := by
        have h1 : ((y.state t).Wh - B) / 2 ≤ Real.log R := by
          nlinarith only [hKB_B, hKB2, (abs_le.mp hWh6).2, neg_abs_le (Real.log R), abs_nonneg (Real.log (η * R ^ 2)), abs_nonneg (Real.log R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log hR] at h2
        refine le_of_eq_of_le ?_ h2
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
        congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
      have hlb : lamf t * bhf t ≤ 2 * R := by
        have hbh2 := (hcut_on t ht).2.1
        have h1 := mul_le_mul hlam_R hbh2 (by linarith only [(hcut_on t ht).1]) hR.le
        linarith only [h1]
      have hlam2 : lamf t ^ 2 ≤ η * a * R ^ 2 := by
        rw [hlam_exp]
        have h1 : (y.state t).Wh - B ≤ Real.log (η * R ^ 2) := by
          nlinarith only [hKB_B, hKB2, (abs_le.mp hWh6).2, neg_abs_le (Real.log (η * R ^ 2)),
            abs_nonneg (Real.log (η * R ^ 2)), abs_nonneg (Real.log R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (mul_pos hη0 (pow_pos hR 2))] at h2
        have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
        nlinarith only [h2, ha1, hη0, hR2, mul_nonneg hη0.le hR2]
      have hlarge : 2 * |Real.log ((y.state t).P ν)| + 2 * |Real.log R| + 4 + Cflat + 2 ≤ η * B := by
        have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := hFc.hPb
        have hlogP0 : 0 ≤ Real.log ((y.state t).P ν) := Real.log_nonneg (le_trans (by norm_num) hP8)
        have hlogP_le : |Real.log ((y.state t).P ν)| ≤ a := by rw [abs_of_nonneg hlogP0]; exact hFc.hlogP
        have hKB1 : (2 + 2 * |Real.log R| + 6 + Cflat) / η ≤ K_B :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have h1 := mul_le_mul_of_nonneg_left hKB1 hη0.le
        rw [mul_div_cancel₀ _ hη0.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left hKB_B hη0.le
        nlinarith only [h1, h2, hlogP_le, ha1, abs_nonneg (Real.log R), hCflat0]
      have hexp : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) * Real.exp ((y.state t).Wh - (1 - σρ ^ (ρ : ℝ)) * B) ≤ η * a := by
        have hqeq : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) = y.β t / y.K t := (DynCold.theta_facts hρ (hβ0_on t ht) hK0).2.1.symm
        rw [hqeq]
        have hq_hi : y.β t / y.K t ≤ 2 * y.β t / Kminus := by
          have hKm2 : 0 < Kminus / 2 := by linarith only [hKm]
          have h1 : y.β t / y.K t ≤ y.β t / (Kminus / 2) := div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
          linarith only [h1, show y.β t / (Kminus / 2) = 2 * y.β t / Kminus by ring]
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
        have hqexp : 2 * y.β t / Kminus * Real.exp (-(y.β t)) ≤ η := by
          have h1 : β_expq ≤ y.β t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_on t ht)
          have h2 := hExpq_ev (y.β t) h1
          rw [one_mul, pow_one] at h2
          have h3 : 2 / (Kminus * η) * y.β t ≤ Real.exp (y.β t) := by
            have hKη : 0 < 2 / (Kminus * η) := div_pos two_pos (mul_pos hKm hη0)
            exact (by nlinarith only [hβ0_on t ht, hKη] :
              2 / (Kminus * η) * y.β t ≤ (2 / (Kminus * η) + 1) * (y.β t + 1)).trans h2
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have h4 := mul_le_mul_of_nonneg_left h3 hη0.le
          have h5 : η * (2 / (Kminus * η) * y.β t) = 2 * y.β t / Kminus := by
            field_simp [hη0.ne', hKm.ne']
          linarith only [h4, h5]
        have hmul := mul_le_mul hq_hi (Real.exp_le_exp.mpr hexpo_le) (Real.exp_pos _).le
          (div_nonneg (mul_nonneg zero_le_two (hβ0_on t ht).le) hKm.le)
        exact hmul.trans (hqexp.trans (le_mul_of_one_le_right hη0.le ha1))
      exact ⟨ha_small, hKB_B, hh1, hWh6, hlam_R, hlb, hlam2, hlarge, hexp⟩
    -- Continuity and boundedness of `Tb` on `D := {p | p.1 ∈ Icc s₀ s_end ∧ ℓ p.1 ≤ p.2}`
    set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ ℓ p.1 ≤ p.2}
    have hU_c : ContinuousOn (fun t => 6 * R / lamf t) (Icc s₀ s_end) :=
      continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
    obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
    set Xmax : ℝ := max M_z 1
    have hz_range : ∀ p ∈ D, flatEll R p.2 / lamf p.1 ∈ Icc (1 : ℝ) Xmax ∧
        bhf p.1 ≤ flatEll R p.2 / lamf p.1 := by
      intro p hp
      have hlam0 : 0 < lamf p.1 := Real.exp_pos _
      have hlb : lamf p.1 * bhf p.1 ≤ 2 * R := (hasym_on p.1 hp.1).2.2.2.2.2.1
      have hℓp : lamf p.1 * bhf p.1 ≤ p.2 := by rw [← hℓ_eq p.1 hp.1]; exact hp.2
      have hfe_lo : lamf p.1 * bhf p.1 ≤ flatEll R p.2 := by
        have h1 := flatEll_monotone hR hℓp
        rwa [flatEll_of_le hR (by linarith only [hlb, hR])] at h1
      have hfe_hi : flatEll R p.2 ≤ 6 * R := by
        have h1 := flatEll_monotone hR (le_max_left p.2 (8 * R))
        rwa [flatEll_of_ge hR (le_max_right _ _)] at h1
      have hz_bh : bhf p.1 ≤ flatEll R p.2 / lamf p.1 := by
        rw [le_div_iff₀ hlam0]; linarith only [hfe_lo]
      have hz_hi : flatEll R p.2 / lamf p.1 ≤ Xmax := by
        have h1 : flatEll R p.2 / lamf p.1 ≤ 6 * R / lamf p.1 :=
          div_le_div_of_nonneg_right hfe_hi hlam0.le
        have h2 : 6 * R / lamf p.1 ≤ M_z :=
          (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_z p.1 hp.1)
        exact h1.trans (h2.trans (le_max_left _ _))
      exact ⟨⟨(hcut_on p.1 hp.1).1.trans hz_bh, hz_hi⟩, hz_bh⟩
    have hTb_cont : ContinuousOn (Function.uncurry Tb) D := by
      have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
      have hz_c : ContinuousOn (fun p : ℝ × ℝ => flatEll R p.2 / lamf p.1) D :=
        ((flatEll_contDiff.continuous.continuousOn).comp continuousOn_snd fun _ _ => mem_univ _).div
          (hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1) fun _ _ => (Real.exp_pos _).ne'
      have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) (flatEll R p.2 / lamf p.1)) D := by
        have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2)
          (f := fun p : ℝ × ℝ => (y.β p.1, flatEll R p.2 / lamf p.1))
          hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk hz_c)
          fun p hp => ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hmisc_on p.1 hp.1),
            ⟨by linarith only [(hz_range p hp).1.1], (hz_range p hp).1.2⟩⟩
        exact h1
      have hθ_c : ContinuousOn (fun p : ℝ × ℝ => (bhf p.1 / (flatEll R p.2 / lamf p.1)) ^ (1 / 2 : ℝ)) D :=
        ((hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).div hz_c fun p hp =>
          (by linarith only [(hz_range p hp).1.1] : (0 : ℝ) < flatEll R p.2 / lamf p.1).ne').rpow_const
          fun _ _ => Or.inr (by norm_num)
      have hq_c : ContinuousOn (fun p : ℝ × ℝ => (ρ : ℝ) * Θf p.1 ^ ((ρ : ℝ) - 1)) D :=
        continuousOn_const.mul ((hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).rpow_const
          fun p hp => Or.inl (DynCold.theta_facts hρ (hβ0_on p.1 hp.1) (hctx.K_pos p.1 (hsubE hp.1))).1.ne')
      have hnum_c : ContinuousOn (fun p : ℝ × ℝ =>
          (profW ν (y.β p.1) (flatEll R p.2 / lamf p.1) - Wf p.1 - 2 * y.h p.1) +
            δf p.1 * (2 - (bhf p.1 / (flatEll R p.2 / lamf p.1)) ^ (1 / 2 : ℝ))) D :=
        ((hw_c.sub (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).sub
          (continuousOn_const.mul ((hctx.cont_h.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1))).add
          ((hδ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul (continuousOn_const.sub hθ_c))
      exact (hΘ_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).add
        (hnum_c.div hq_c fun p hp =>
          (mul_pos hρ0 (Real.rpow_pos_of_pos (DynCold.theta_facts hρ (hβ0_on p.1 hp.1)
            (hctx.K_pos p.1 (hsubE hp.1))).1 _)).ne')
    have hTb_bdd : ∃ M, ∀ t ∈ Icc s₀ s_end, ∀ X, ℓ t ≤ X → |Tb t X| ≤ M := by
      -- Since `flatEll R X / lamf t ∈ [1, Xmax]`, `Tb t X` factors through a continuous function on the compact rectangle `Icc s₀ s_end ×ˢ Icc 1 Xmax`!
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
        have hq : (t, flatEll R X / lamf t) ∈ K_rec := ⟨ht, (hz_range (t, X) ⟨ht, hX⟩).1⟩
        simpa [G, Tb, flatBar, Real.norm_eq_abs] using hM (t, flatEll R X / lamf t) hq⟩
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
        have h8 : 8 * (ρ : ℝ) * Kplus ≤ y.β t :=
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
      -- Split at `X < 4 * R` vs `4 * R ≤ X`!
      rcases lt_or_ge X (4 * R) with hX_lt | hX_ge
      · -- the inner region: the assumed supersolution property of the unflattened reconstruction
        have hx_gt : bhf t < X / lamf t := by rw [lt_div_iff₀ hlam0]; linarith only [hX_gt]
        have hx0 : 0 < X / lamf t := by linarith only [hx_gt, hbh0]
        have hβfd_lt : βfd < y.β t := by
          have h1 : βfd + 1 ≤ y.β t := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))).trans (hmisc_on t htI)
          linarith only [h1]
        have hdβ_e : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := hdβ.congr_deriv (mul_comm _ _)
        have hwf := hfd_chart ν hνI hβfd_lt hx0 hdβ_e
        obtain ⟨hd_t, hd_x, hd_xx, -⟩ := flatBar_inner_pde_idC (F := F) hρ hR hν0
          (hctx.β_gt_one t (hsubE htI)) hK0 hBW hdβ hdK hdh hδd hbhd hbh0 hX_gt hX_lt hode_t hwf
        refine ⟨hd_t, hd_x, hd_xx, ?_⟩
        have E2 : Tb t = chartFlatBar ν ρ M₀ Nδ R Kh y t := funext fun Z => flatBar_eq_chartC hρ hβ0 hK0
        have E1 : (fun σ => Tb σ X) =ᶠ[𝓝 t] fun σ => chartFlatBar ν ρ M₀ Nδ R Kh y σ X := by
          filter_upwards [Ioo_mem_nhds hts.1 hts.2] with σ hσ
          have hσ' := Ioo_subset_Icc_self hσ
          exact flatBar_eq_chartC hρ (lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge σ hσ')))
            (hctx.K_pos σ (Icc_subset_Icc_right hs1e hσ'))
        rw [E1.deriv_eq, E2]
        exact hsup t hts X hX_gt hX_lt
      · -- Outer flattened region `X ≥ 4 * R` (INCLUDING `X = 4 * R`!): directly from `hot_flat_theorem`!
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
            have hz0 : 0 < z := lt_of_lt_of_le (div_pos (by linarith only [hR]) hlam0) hz1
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
      (fun _ _ => Real.exp_pos _) hlam_c (hctx.τ_mem s₀ (hsubE (left_mem_Icc.mpr hs_end.1.le))).1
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
        rw [flatBar_eq_chartC hρ (hβ0_on s₀ (left_mem_Icc.mpr hs_end.1.le))
          (hctx.K_pos s₀ (hsubE (left_mem_Icc.mpr hs_end.1.le)))]
        exact hinit X hX)
      -- the inner boundary
      (fun t ht => by
        rw [hℓ_eq t ht]
        dsimp only [Tb]
        rw [flatBar_eq_chartC hρ (hβ0_on t ht) (hctx.K_pos t (hsubE ht))]
        exact hbdry0 t (hsub1 ht))
    intro s hs; dsimp only; intro X hX
    have h1 := hcmp s hs X (by rw [hℓ_eq s hs]; exact hX)
    dsimp only [Tb] at h1
    rwa [flatBar_eq_chartC hρ (hβ0_on s hs) (hctx.K_pos s (hsubE hs))] at h1
  -- Extend from `Ico s₀ s₁` to `s₁` by continuity via `le_at_right_endpoint_Ici'`!
  have hphys_all : ∀ s ∈ Icc s₀ s₁,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint Kh P
      ∀ X ≥ ys.lam ρ * bh,
        let z := flatEll R X / ys.lam ρ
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
      have hcut_all : ∀ t ∈ Icc s₀ s₁, 1 ≤ cutPoint Kh ((y.state t).P ν) ∧ cutPoint Kh ((y.state t).P ν) ≤ 2 :=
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
      have hbh_c : ContinuousOn (fun t => cutPoint Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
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
      set Lf : ℝ → ℝ := fun t => (y.state t).lam ρ * cutPoint Kh ((y.state t).P ν)
      have hL_c : ContinuousOn Lf (Icc s₀ s₁) := hlam_c.mul hbh_c
      set D := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ Lf p.1 ≤ p.2}
      have hf_c : ContinuousOn (Function.uncurry fun t Y => T (y.τ t) Y) D :=
        hctx.sol.cont_T.comp (((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd)
          fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩
      have hU_c : ContinuousOn (fun t => 6 * R / (y.state t).lam ρ) (Icc s₀ s₁) :=
        continuousOn_const.div hlam_c fun _ _ => (Real.exp_pos _).ne'
      obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
      set Xmax : ℝ := max M_z 1
      have hlam_R_all : ∀ t ∈ Icc s₀ s₁, (y.state t).lam ρ ≤ R := by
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
        have hKB2 : 2 * (6 + |Real.log (η * R ^ 2)| + |Real.log R| + 10) ≤ K_B :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        have h1 : ((y.state t).Wh - (y.state t).B ρ) / 2 ≤ Real.log R := by
          nlinarith only [hKB_B, hKB2, hWh6, neg_abs_le (Real.log R), abs_nonneg (Real.log (η * R ^ 2)), abs_nonneg (Real.log R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log hR] at h2
        refine le_of_eq_of_le ?_ h2
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
        congr 1; unfold ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; ring
      have hg_c : ContinuousOn (Function.uncurry fun t Y =>
          (y.state t).Theta ρ + ((y.state t).yh ν (flatEll R Y / (y.state t).lam ρ) +
            Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) *
              (2 - √(cutPoint Kh ((y.state t).P ν) / (flatEll R Y / (y.state t).lam ρ)))) / (y.state t).q) D := by
        have hWc := (hjoint ν hνI Xmax (le_trans zero_le_one (le_max_right _ _))).2.2.1
        have hz_c : ContinuousOn (fun p : ℝ × ℝ => flatEll R p.2 / (y.state p.1).lam ρ) D :=
          ((flatEll_contDiff.continuous.continuousOn).comp continuousOn_snd fun _ _ => mem_univ _).div
            (hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1) fun _ _ => (Real.exp_pos _).ne'
        have hz_mem : ∀ p ∈ D, 1 ≤ flatEll R p.2 / (y.state p.1).lam ρ ∧
            flatEll R p.2 / (y.state p.1).lam ρ ≤ Xmax := by
          intro p hp
          have hlam0 : 0 < (y.state p.1).lam ρ := Real.exp_pos _
          have hlb : Lf p.1 ≤ 4 * R := by
            dsimp only [Lf]; nlinarith only [hlam_R_all p.1 hp.1, (hcut_all p.1 hp.1).2, hR, hlam0]
          have hfe_lo : Lf p.1 ≤ flatEll R p.2 := by
            have h1 := flatEll_monotone hR hp.2; rwa [flatEll_of_le hR hlb] at h1
          have hfe_hi : flatEll R p.2 ≤ 6 * R := by
            have h1 := flatEll_monotone hR (le_max_left p.2 (8 * R)); rwa [flatEll_of_ge hR (le_max_right _ _)] at h1
          have hz_bh : cutPoint Kh ((y.state p.1).P ν) ≤ flatEll R p.2 / (y.state p.1).lam ρ := by
            rw [le_div_iff₀ hlam0]; linarith only [hfe_lo]
          have hz_hi : flatEll R p.2 / (y.state p.1).lam ρ ≤ Xmax :=
            (div_le_div_of_nonneg_right hfe_hi hlam0.le).trans
              (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_z p.1 hp.1)).trans (le_max_left _ _))
          exact ⟨(hcut_all p.1 hp.1).1.trans hz_bh, hz_hi⟩
        have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) (flatEll R p.2 / (y.state p.1).lam ρ)) D := by
          have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2)
            (f := fun p : ℝ × ℝ => (y.β p.1, flatEll R p.2 / (y.state p.1).lam ρ))
            hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk hz_c)
            fun p hp => ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hmisc_all p.1 hp.1),
              ⟨by linarith only [(hz_mem p hp).1], (hz_mem p hp).2⟩⟩
          exact h1
        have hsq_c : ContinuousOn (fun p : ℝ × ℝ => √(cutPoint Kh ((y.state p.1).P ν) / (flatEll R p.2 / (y.state p.1).lam ρ))) D :=
          ((hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).div hz_c fun p hp =>
            (by linarith only [(hz_mem p hp).1] : (0 : ℝ) < flatEll R p.2 / (y.state p.1).lam ρ).ne').sqrt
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
/-- **Theorem `hotflatv5:theorem` for the chart of the physical solution** (explicit physical exterior supersolution). Let
`1/2 ≤ ν < 1`, `ρ ≥ 2`, `0 < K₋ ≤ K₊`, `R > 0`, `K_h ≥ 86`, a fuel cap `F_* > 0`. The flattening `ℓ` is smooth and nondecreasing with
`ℓ(X) = X` for `X ≤ 4R`, `ℓ(X) = 6R` for `X ≥ 8R`, `0 ≤ ℓ′ ≤ 1`, `|ℓ″| ≤ C/R`. For every chart trajectory with large `β(s₀)` which
satisfies the gauge `(H1)`, the barrier `T̄ = chartFlatBar` agrees with the reconstruction of `V` for `X ≤ 4R`, is smooth in `X > 0`,
and for `X ≥ 4R`, with `σ₋ = ½(1 − 1/ρ)`, `σ_ρ = 1 − 1/(2ρ)`: `σ₋Θ ≤ T̄ ≤ σ_ρΘ` (`(hotflatv5:fraction)`),
`∂_τT̄ = ∂_sT̄/λ² ≥ c_ρa/(qλ²)`, `c_ρ = 1 − 1/ρ`, `|∂_X²T̄| ≤ C/(qR²)` (`(hotflatv5:derivatives)`), and
`∂_τT̄ − ∂_X²T̄ − F_*e^{T̄^ρ} > 0` (`(hotflatv5:super)`). For every fixed number `T_far` the threshold can be taken so that `T_far ≤ σ₋Θ`;
hence far initial temperatures which are bounded by `T_far` lie below `T̄` for `X ≥ 4R` (`(hotflatv5:initial)`). -/
theorem hotflatv5_theorem_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus R Kh : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R) (hKh : 86 ≤ Kh)
    (M₀ Ng Nδ : PosPoly) {Cbd : ℝ} (hCbd : 0 < Cbd) (Tfar : ℝ) :
    ∃ Cfl βstar : ℝ, 0 ≤ Cfl ∧ 2 ≤ βstar ∧
      (ContDiff ℝ ∞ (flatEll R) ∧ Monotone (flatEll R) ∧ (∀ X, X ≤ 4 * R → flatEll R X = X) ∧
        (∀ X, 8 * R ≤ X → flatEll R X = 6 * R) ∧
        ∀ X, 0 ≤ deriv (flatEll R) X ∧ deriv (flatEll R) X ≤ 1 ∧ |deriv (deriv (flatEll R)) X| ≤ Cfl / R) ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext → s₀ < s₁ → s₁ ≤ s_ext → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁,
          (∀ X, X ≤ 4 * R → chartFlatBar ν ρ M₀ Nδ R Kh y s X = (y.state s).Theta ρ +
            ((y.state s).yh ν (X / (y.state s).lam ρ) + Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (2 - √(cutPoint Kh ((y.state s).P ν) / (X / (y.state s).lam ρ)))) / (y.state s).q) ∧
          ContDiffOn ℝ ∞ (chartFlatBar ν ρ M₀ Nδ R Kh y s) (Ioi 0) ∧
          Tfar ≤ (1 - 1 / (ρ : ℝ)) / 2 * (y.state s).Theta ρ ∧
          ∀ X, 4 * R ≤ X → (1 - 1 / (ρ : ℝ)) / 2 * (y.state s).Theta ρ ≤ chartFlatBar ν ρ M₀ Nδ R Kh y s X ∧
            chartFlatBar ν ρ M₀ Nδ R Kh y s X ≤ (1 - 1 / (2 * (ρ : ℝ))) * (y.state s).Theta ρ) ∧
        ∀ s ∈ Ioo s₀ s₁, ∀ X, 4 * R ≤ X → ∃ (Ts : ℝ) (TX : ℝ → ℝ) (TXX : ℝ),
          HasDerivAt (fun σ => chartFlatBar ν ρ M₀ Nδ R Kh y σ X) Ts s ∧
          (∀ᶠ X' in 𝓝 X, HasDerivAt (chartFlatBar ν ρ M₀ Nδ R Kh y s) (TX X') X') ∧ HasDerivAt TX TXX X ∧
          ((ρ : ℝ) - 1) / ρ * (y.state s).a ν / ((y.state s).q * (y.state s).lam ρ ^ 2) ≤ Ts / (y.state s).lam ρ ^ 2 ∧
          |TXX| ≤ Cfl / ((y.state s).q * R ^ 2) ∧
          0 < Ts / (y.state s).lam ρ ^ 2 - TXX - Cbd * Real.exp (chartFlatBar ν ρ M₀ Nδ R Kh y s X ^ (ρ : ℝ)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh_pos : 0 < Kh := by linarith only [hKh]
  set NδM : PosPoly := Nδ.mul M₀
  -- Reference estimates on the annulus `4 R / λ ≤ z ≤ 6 R / λ`
  obtain ⟨Cflat, Nflat, βref0, hCflat0, _, href_chart⟩ := DynCold.hotflatv5_reference_chart
    hν1 hν2 hρ hKm hKmp M₀ Ng NδM hR hKh_pos
  -- Flattened barrier theorem `hot_flat_theorem` for `Cd = Cw = Cflat`, `Fs = Cbd`
  obtain ⟨η, Cfl, hη0, hCfl0, hl1, hl2, hl3, hl4, hl5, hflat⟩ := hot_flat_theorem (ρ := (ρ : ℝ)) (R := R)
    (Fs := Cbd) (Cd := Cflat) (Cw := Cflat) hρ2 hR hCbd.le hCflat0.le
  set ε_ref : ℝ := min (min (η / 8) (1 / 12)) 1
  have hεref0 : 0 < ε_ref := by positivity
  obtain ⟨βref, _, href_pt⟩ := href_chart ε_ref hεref0
  -- Supporting static / dynamic facts
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := Kh) le_rfl (by linarith only [hKh])
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βj, _, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βfd, _, hfd_chart⟩ := hasFDerivAt_profW_chart
  -- Asymptotic smallness thresholds
  have hηmin : 0 < min (η / 2) (1 / 6) := lt_min (half_pos hη0) (by norm_num)
  obtain ⟨βsm_e1, _, hsm_e1⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 Cflat hCflat0.le
    (κ := pExp ρ) (η := η / 2) hp0 (half_pos hη0)
  obtain ⟨βsm_e2, _, hsm_e2⟩ := DynCold.posPoly_prod_small Ng Nflat 0 1 zero_le_one
    (κ := pExp ρ) (η := min (η / 2) (1 / 6)) hp0 hηmin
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
  set cB1 : ℝ := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
  have hcB1_pos : 0 < cB1 := Real.rpow_pos_of_pos (by positivity) _
  set K_B : ℝ := max (max ((2 + 2 * |Real.log R| + 6 + Cflat) / η) (2 * (6 + |Real.log (η * R ^ 2)| + |Real.log R| + 10)))
    (2 * (6 + 4) / (1 - σρ ^ (ρ : ℝ)))
  obtain ⟨β_Bbig, hBbig_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((K_B + 10) / cB1) 1 hp0)
  obtain ⟨β_expB, hExpB_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (2 / ((1 - σρ ^ (ρ : ℝ)) * cB1)) 0 (by linarith only [hp1] : 0 < pExp ρ - 1))
  obtain ⟨β_expq, hExpq_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (2 / (Kminus * η) + 1) 1 1 one_pos)
  set A_small : ℝ := max 0 25
  set β_misc : ℝ := max (max (Real.exp A_small) (max (8 * (ρ : ℝ) * Kplus) (max β_Bbig β_expB)))
    (max β_expq (max βj (max βode (βfd + 1))))
  set βstar : ℝ := max (max (max (max βref 0) (max βcut βcf)) (max (max βB7 0) (max βsm_e1 βsm_e2)))
    (max (max 0 0) (max βsm_g β_misc))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : Real.exp 25 ≤ Real.exp A_small := Real.exp_le_exp.mpr (le_max_right _ _)
    have h2 : Real.exp A_small ≤ β_misc := le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : β_misc ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h4 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h4.trans (h1.trans (h2.trans h3))
  -- a fixed number lies below `σ₋Θ` for a large parameter
  have hσm : 0 < (1 - 1 / (ρ : ℝ)) / 2 := by
    have h1 : 1 / (ρ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hρ2
    linarith only [h1]
  obtain ⟨βT, hβT⟩ : ∃ b : ℝ, ∀ β ≥ b, Tfar ≤ (1 - 1 / (ρ : ℝ)) / 2 * (β / ((ρ : ℝ) * Kplus)) ^ (1 / ((ρ : ℝ) - 1)) := by
    have h1 : Tendsto (fun β : ℝ => (1 - 1 / (ρ : ℝ)) / 2 * (β / ((ρ : ℝ) * Kplus)) ^ (1 / ((ρ : ℝ) - 1))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hσm ((tendsto_rpow_atTop (one_div_pos.mpr (by linarith only [hρ2]))).comp
        (tendsto_id.atTop_div_const (mul_pos hρ0 hKp)))
    exact eventually_atTop.mp (h1.eventually_ge_atTop Tfar)
  refine ⟨Cfl, max βstar βT, hCfl0, hβstar2.trans (le_max_left _ _), ⟨hl1, hl2, hl3, hl4, hl5⟩, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hlt hs1e hβs₀' hH1
  have hβs₀ : βstar ≤ y.β s₀ := (le_max_left _ _).trans hβs₀'
  have hs01 : s₀ ≤ s₁ := hlt.le
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  have hcore : ∀ s_end ∈ Ioo s₀ s₁, ∀ t ∈ Ioc s₀ s_end, ∀ X, 4 * R ≤ X →
      (1 - 1 / (ρ : ℝ)) / 2 * (y.state t).Theta ρ ≤ flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) t X ∧
      flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) t X ≤ (1 - 1 / (2 * (ρ : ℝ))) * (y.state t).Theta ρ ∧
      ∃ Ts : ℝ, ∃ TX : ℝ → ℝ, ∃ TXX : ℝ,
        HasDerivAt (fun σ => flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) σ X) Ts t ∧
        (∀ᶠ X' in 𝓝 X, HasDerivAt (flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) t) (TX X') X') ∧
        HasDerivAt TX TXX X ∧
        ((ρ : ℝ) - 1) / ρ * (y.state t).a ν / ((ρ : ℝ) * (y.state t).Theta ρ ^ ((ρ : ℝ) - 1) * (y.state t).lam ρ ^ 2) ≤
          Ts / (y.state t).lam ρ ^ 2 ∧
        |TXX| ≤ Cfl / ((ρ : ℝ) * (y.state t).Theta ρ ^ ((ρ : ℝ) - 1) * R ^ 2) ∧
        0 < Ts / (y.state t).lam ρ ^ 2 - TXX - Cbd * Real.exp (flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) t X ^ (ρ : ℝ)) := by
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
        1 ≤ cutPoint Kh ((y.state t).P ν) ∧ cutPoint Kh ((y.state t).P ν) ≤ 2 ∧
        aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * (1 + 3) * Real.log ((y.state t).P ν) / (y.state t).P ν ≤
          cutPoint Kh ((y.state t).P ν) := fun t ht =>
      hcut (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t (hsub1 ht))) ν hνI
    -- Define scalar barrier profiles
    let Θf : ℝ → ℝ := fun t => (y.state t).Theta ρ
    let Wf : ℝ → ℝ := fun t => calW (y.β t)
    let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
    let δf : ℝ → ℝ := fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
    let bhf : ℝ → ℝ := fun t => cutPoint Kh ((y.state t).P ν)
    let Tb : ℝ → ℝ → ℝ := flatBar R (ρ : ℝ) Θf Wf y.h lamf δf bhf (fun t z => profW ν (y.β t) z)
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
    -- Global continuous moving endpoint `ℓ(t) := (lam * bh)(clampIccC s₀ s_end t)`
    let ℓ : ℝ → ℝ := fun t => lamf (clampIccC s₀ s_end t) * bhf (clampIccC s₀ s_end t)
    have hℓ_cont : Continuous ℓ :=
      (hlam_c.mul hbh_c).comp_continuous (clampIccC_continuous s₀ s_end) (clampIccC_mem hs_end.1.le)
    have hℓ_eq : ∀ t ∈ Icc s₀ s_end, ℓ t = lamf t * bhf t := fun t ht => by
      dsimp only [ℓ]; rw [clampIccC_eq_self ht]
    -- Key asymptotic bounds on `Icc s₀ s_end` (especially `lam * bh ≤ 2 R` and `B` largeness)
    have hasym_on : ∀ t ∈ Icc s₀ s_end,
        let a := (y.state t).a ν; let B := (y.state t).B ρ
        A_small ≤ a ∧ K_B * a ≤ B ∧ |y.h t| ≤ 1 / 8 ∧ |(y.state t).Wh| ≤ 6 * a ∧
        lamf t ≤ R ∧ lamf t * bhf t ≤ 2 * R ∧ lamf t ^ 2 ≤ η * a * R ^ 2 ∧
        2 * |Real.log ((y.state t).P ν)| + 2 * |Real.log R| + 4 + Cflat + 2 ≤ η * B ∧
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
      have hKB2 : 2 * (6 + |Real.log (η * R ^ 2)| + |Real.log R| + 10) ≤ K_B :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hlam_exp : lamf t ^ 2 = Real.exp ((y.state t).Wh - B) := by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) ^ 2 = _
        rw [sq, ← Real.exp_add]; congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
      have hlam_R : lamf t ≤ R := by
        have h1 : ((y.state t).Wh - B) / 2 ≤ Real.log R := by
          nlinarith only [hKB_B, hKB2, (abs_le.mp hWh6).2, neg_abs_le (Real.log R), abs_nonneg (Real.log (η * R ^ 2)), abs_nonneg (Real.log R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log hR] at h2
        refine le_of_eq_of_le ?_ h2
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) = _
        congr 1; unfold ChartState.Wh B ChartState.B; dsimp only [ChartTraj.state]; ring
      have hlb : lamf t * bhf t ≤ 2 * R := by
        have hbh2 := (hcut_on t ht).2.1
        have h1 := mul_le_mul hlam_R hbh2 (by linarith only [(hcut_on t ht).1]) hR.le
        linarith only [h1]
      have hlam2 : lamf t ^ 2 ≤ η * a * R ^ 2 := by
        rw [hlam_exp]
        have h1 : (y.state t).Wh - B ≤ Real.log (η * R ^ 2) := by
          nlinarith only [hKB_B, hKB2, (abs_le.mp hWh6).2, neg_abs_le (Real.log (η * R ^ 2)),
            abs_nonneg (Real.log (η * R ^ 2)), abs_nonneg (Real.log R), ha1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (mul_pos hη0 (pow_pos hR 2))] at h2
        have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
        nlinarith only [h2, ha1, hη0, hR2, mul_nonneg hη0.le hR2]
      have hlarge : 2 * |Real.log ((y.state t).P ν)| + 2 * |Real.log R| + 4 + Cflat + 2 ≤ η * B := by
        have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := hFc.hPb
        have hlogP0 : 0 ≤ Real.log ((y.state t).P ν) := Real.log_nonneg (le_trans (by norm_num) hP8)
        have hlogP_le : |Real.log ((y.state t).P ν)| ≤ a := by rw [abs_of_nonneg hlogP0]; exact hFc.hlogP
        have hKB1 : (2 + 2 * |Real.log R| + 6 + Cflat) / η ≤ K_B :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have h1 := mul_le_mul_of_nonneg_left hKB1 hη0.le
        rw [mul_div_cancel₀ _ hη0.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left hKB_B hη0.le
        nlinarith only [h1, h2, hlogP_le, ha1, abs_nonneg (Real.log R), hCflat0]
      have hexp : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) * Real.exp ((y.state t).Wh - (1 - σρ ^ (ρ : ℝ)) * B) ≤ η * a := by
        have hqeq : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) = y.β t / y.K t := (DynCold.theta_facts hρ (hβ0_on t ht) hK0).2.1.symm
        rw [hqeq]
        have hq_hi : y.β t / y.K t ≤ 2 * y.β t / Kminus := by
          have hKm2 : 0 < Kminus / 2 := by linarith only [hKm]
          have h1 : y.β t / y.K t ≤ y.β t / (Kminus / 2) := div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
          linarith only [h1, show y.β t / (Kminus / 2) = 2 * y.β t / Kminus by ring]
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
        have hqexp : 2 * y.β t / Kminus * Real.exp (-(y.β t)) ≤ η := by
          have h1 : β_expq ≤ y.β t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_on t ht)
          have h2 := hExpq_ev (y.β t) h1
          rw [one_mul, pow_one] at h2
          have h3 : 2 / (Kminus * η) * y.β t ≤ Real.exp (y.β t) := by
            have hKη : 0 < 2 / (Kminus * η) := div_pos two_pos (mul_pos hKm hη0)
            exact (by nlinarith only [hβ0_on t ht, hKη] :
              2 / (Kminus * η) * y.β t ≤ (2 / (Kminus * η) + 1) * (y.β t + 1)).trans h2
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have h4 := mul_le_mul_of_nonneg_left h3 hη0.le
          have h5 : η * (2 / (Kminus * η) * y.β t) = 2 * y.β t / Kminus := by
            field_simp [hη0.ne', hKm.ne']
          linarith only [h4, h5]
        have hmul := mul_le_mul hq_hi (Real.exp_le_exp.mpr hexpo_le) (Real.exp_pos _).le
          (div_nonneg (mul_nonneg zero_le_two (hβ0_on t ht).le) hKm.le)
        exact hmul.trans (hqexp.trans (le_mul_of_one_le_right hη0.le ha1))
      exact ⟨ha_small, hKB_B, hh1, hWh6, hlam_R, hlb, hlam2, hlarge, hexp⟩
    intro t ht X hX_ge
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
      have h8 : 8 * (ρ : ℝ) * Kplus ≤ y.β t :=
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
        have hz0 : 0 < z := lt_of_lt_of_le (div_pos (by linarith only [hR]) hlam0) hz1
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
    exact hflat_X X hX_ge
  -- the closed form of the barrier
  have hβ0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.β t := fun t ht => lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t ht))
  have hK0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.K t := fun t ht => hctx.K_pos t (Icc_subset_Icc_right hs1e ht)
  have hform : ∀ t ∈ Icc s₀ s₁, ∀ X, flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) t X = chartFlatBar ν ρ M₀ Nδ R Kh y t X := fun t ht X =>
    flatBar_eq_chartC hρ (hβ0_all t ht) (hK0_all t ht)
  have hqΘ : ∀ t ∈ Icc s₀ s₁, (ρ : ℝ) * (y.state t).Theta ρ ^ ((ρ : ℝ) - 1) = (y.state t).q := fun t ht =>
    (DynCold.theta_facts hρ (hβ0_all t ht) (hK0_all t ht)).2.1.symm
  have hin : ∀ t ∈ Ioo s₀ s₁, ∀ X, 4 * R ≤ X → _ := fun t ht X hX => hcore t ht t ⟨ht.1, le_rfl⟩ X hX
  -- continuity in time of the barrier
  have hctxD := chartCtx_toDynCold_sub hctx hlt hs1e
  obtain ⟨cW, cB, clam⟩ := DynCold.chart_scalar_continuousOn hρ hctxD
    (fun t ht => hctx.β_gt_one t (Icc_subset_Icc_right hs1e ht)) hK0_all
  have hell0 : ∀ X, 0 < X → 0 < flatEll R X := fun X hX => by
    have h1 := flatEll_monotone hR (min_le_left X (4 * R))
    rw [flatEll_of_le hR (min_le_right _ _)] at h1
    exact lt_of_lt_of_le (lt_min hX (by linarith only [hR])) h1
  have hCF_all : ∀ t ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
    hcf (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge t ht)) ν hνI
  have hP0_all : ∀ t ∈ Icc s₀ s₁, 0 < (y.state t).P ν := fun t ht => lt_of_lt_of_le (by norm_num) (hCF_all t ht).hPb
  have hΘc : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) := by
    unfold ChartState.Theta
    exact (hctxD.cont_β.div (continuousOn_const.mul hctxD.cont_K) (fun t ht => (mul_pos hρ0 (hK0_all t ht)).ne')).rpow_const
      (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hK0_all t ht))).ne')
  have hbarc : ∀ X, 0 < X → ContinuousOn (fun t => chartFlatBar ν ρ M₀ Nδ R Kh y t X) (Icc s₀ s₁) := by
    intro X hX
    have hX0 := hell0 X hX
    have cz : ContinuousOn (fun t => flatEll R X / (y.state t).lam ρ) (Icc s₀ s₁) :=
      continuousOn_const.div clam fun t _ => (Real.exp_pos _).ne'
    have ca : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht => by
      obtain ⟨_, hda, _, _⟩ := (hCF_all t ht).hda
      exact hda.continuousAt.comp_continuousWithinAt (hctxD.cont_β t ht)
    have cP : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctxD.cont_β t ht)
    have cbh : ContinuousOn (fun t => cutPoint Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
      continuousOn_const.add (((continuousOn_const.mul (cP.log fun t ht => (hP0_all t ht).ne')).sub continuousOn_const).div
        cP fun t ht => (hP0_all t ht).ne')
    have cδ : ContinuousOn (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) := by
      unfold deltaScale
      exact (Nδ.continuous_eval.comp_continuousOn ca).mul ((M₀.continuous_eval.comp_continuousOn ca).mul
        (hctxD.cont_β.rpow_const fun t ht => Or.inl (hβ0_all t ht).ne'))
    have cq : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) := hctxD.cont_β.div hctxD.cont_K fun t ht => (hK0_all t ht).ne'
    have cw : ContinuousOn (fun t => profW ν (y.β t) (flatEll R X / (y.state t).lam ρ)) (Icc s₀ s₁) := by
      obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn cz
      have hWc := (hjoint ν hνI (max Mz 0) (le_max_right _ _)).2.2.1
      have h1 := ContinuousOn.comp (g := fun p : ℝ × ℝ => profW ν p.1 p.2)
        (f := fun t : ℝ => (y.β t, flatEll R X / (y.state t).lam ρ)) hWc (hctxD.cont_β.prodMk cz)
        fun t ht => ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans
            ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge t ht)),
          ⟨(div_pos hX0 (Real.exp_pos _)).le,
            ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMz t ht)).trans (le_max_left _ _)⟩⟩
      exact h1
    unfold chartFlatBar ChartState.yh
    exact hΘc.add (((cw.sub cW).add (cδ.mul (continuousOn_const.sub ((cbh.div cz fun t _ =>
      (div_pos hX0 (Real.exp_pos _)).ne').sqrt)))).div cq fun t ht => (div_pos (hβ0_all t ht) (hK0_all t ht)).ne')
  have hcl : closure (Ioo s₀ s₁) = Icc s₀ s₁ := closure_Ioo hlt.ne
  refine ⟨fun s hs => ⟨fun X hX => ?_, ?_, ?_, fun X hX => ⟨?_, ?_⟩⟩, fun s hs X hX => ?_⟩
  · unfold chartFlatBar; rw [flatEll_of_le hR hX]
  · -- smoothness in `X`
    have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
    have hsm : ContDiff ℝ ∞ (profW ν (y.β s)) := (hode_all ν hνI (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))).trans
        ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge s hs)))).2.2
    have hz : ContDiffOn ℝ ∞ (fun X => flatEll R X / (y.state s).lam ρ) (Ioi 0) := (hl1.div_const _).contDiffOn
    have hbh0 : 0 < cutPoint Kh ((y.state s).P ν) := by
      have h := (hcut (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))).trans (hβge s hs)) ν hνI).1
      have h' : 1 ≤ cutPoint Kh ((y.state s).P ν) := h
      linarith only [h']
    unfold chartFlatBar ChartState.yh
    refine contDiffOn_const.add ((((hsm.comp_contDiffOn hz).sub contDiffOn_const).add
      (contDiffOn_const.mul (contDiffOn_const.sub ((contDiffOn_const.div hz fun X hX =>
        (div_pos (hell0 X hX) hlam0).ne').sqrt fun X hX =>
          (div_pos hbh0 (div_pos (hell0 X hX) hlam0)).ne')))).div_const _)
  · -- a fixed number below `σ₋Θ`
    refine (hβT (y.β s₀) ((le_max_right _ _).trans hβs₀')).trans (mul_le_mul_of_nonneg_left ?_ hσm.le)
    show (y.β s₀ / ((ρ : ℝ) * Kplus)) ^ (1 / ((ρ : ℝ) - 1)) ≤ (y.β s / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1))
    refine Real.rpow_le_rpow (div_nonneg (hβ0_all s₀ (left_mem_Icc.mpr hs01)).le (mul_pos hρ0 hKp).le) ?_
      (one_div_pos.mpr (by linarith only [hρ2])).le
    exact div_le_div₀ (hβ0_all s hs).le (hβ_mono s hs) (mul_pos hρ0 (hK0_all s hs))
      (mul_le_mul_of_nonneg_left (hH1 s hs).2.1 hρ0.le)
  · have hX0 : 0 < X := by linarith only [hX, hR]
    refine le_on_closure (s := Ioo s₀ s₁) (f := fun t => (1 - 1 / (ρ : ℝ)) / 2 * (y.state t).Theta ρ)
      (g := fun t => chartFlatBar ν ρ M₀ Nδ R Kh y t X) (fun t ht => ?_) (by rw [hcl]; exact continuousOn_const.mul hΘc)
      (by rw [hcl]; exact hbarc X hX0) (by rw [hcl]; exact hs)
    have h := (hin t ht X hX).1
    rwa [hform t (Ioo_subset_Icc_self ht) X] at h
  · have hX0 : 0 < X := by linarith only [hX, hR]
    refine le_on_closure (s := Ioo s₀ s₁) (f := fun t => chartFlatBar ν ρ M₀ Nδ R Kh y t X)
      (g := fun t => (1 - 1 / (2 * (ρ : ℝ))) * (y.state t).Theta ρ) (fun t ht => ?_) (by rw [hcl]; exact hbarc X hX0)
      (by rw [hcl]; exact continuousOn_const.mul hΘc) (by rw [hcl]; exact hs)
    have h := (hin t ht X hX).2.1
    rwa [hform t (Ioo_subset_Icc_self ht) X] at h
  · have hsI := Ioo_subset_Icc_self hs
    obtain ⟨-, -, Ts, TX, TXX, h1, h2, h3, h4, h5, h6⟩ := hin s hs X hX
    rw [hqΘ s hsI] at h4 h5
    have E1 : (fun σ => chartFlatBar ν ρ M₀ Nδ R Kh y σ X) =ᶠ[𝓝 s] fun σ => flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) σ X := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
      exact (hform σ (Ioo_subset_Icc_self hσ) X).symm
    have E2 : flatBar R (ρ : ℝ) (fun t => (y.state t).Theta ρ) (fun t => calW (y.β t)) y.h (fun t => (y.state t).lam ρ)
        (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))
        (fun t => cutPoint Kh ((y.state t).P ν)) (fun t z => profW ν (y.β t) z) s = chartFlatBar ν ρ M₀ Nδ R Kh y s := funext fun X => hform s hsI X
    rw [E2] at h2 h6
    exact ⟨Ts, TX, TXX, h1.congr_of_eventuallyEq E1, h2, h3, h4, h5, h6⟩

end ThermoBlowup.Dyn.Final.C
