/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `hotfuelgradv5:theorem` and Corollary `hotfuelgradv5:gaussian` along the chart

The chart-level forms of Theorem `hotfuelgradv5:theorem` ("hot fuel and compensated fuel
gradients") and of Corollary `hotfuelgradv5:gaussian`: for an even nonnegative classical solution
`(F, T)` and a chart trajectory of it (`DynCold.ChartCtx`) satisfying the gauge `(H1)`, the value
barrier `(hotfuelgradv5:value)` `0 ≤ 𝓕 ≤ F̄ = C_*aδ²P^{−J}E₀^{−1}(b₀/x)^{1/2}` and the potential
bound `(hotfuelgradv5:potential)` `𝒜 = Ee^{v + Q_B(y_h + v)} ≤ C_pP²` on `b₀ ≤ x ≤ R_e/λ`, and the
initial spatial bound `(hotfuelgradv5:initialgradient)`, give on `b₁ ≤ x ≤ R_g/λ`, uniformly down
to the initial time, `(hotfuelgradv5:barriergradient)`, `(hotfuelgradv5:polynomial)` and
`(hotfuelgradv5:compensated)` for the full scaled fuel `𝓕 = fullFuel` and the raw fuel
perturbation `u = rawZu` (`hotfuelgradv5_chart`), and the four Gaussian norms of `Du` on
`ℋ = [b₁, R_g/λ]` (`hotfuelgaussv5_chart`), for every hot cut `K₀ ≥ 20(J + 2p + 4) + 7` and every
`K₁ > K₀`, `0 < R_g < R_e`.

They are `hot_fuel_gradient_weak`, `hot_fuel_gaussian_weak` (`HotFuelGradientWeak.lean`) applied
to the chart; `hotfuel_chart_core` collects their hypotheses:

* the chart and profile facts `HotFuelChartW`: the slow chart `chart_slowO` (with `Ξ = 1/λ`),
  the clocks `(hotflatv5:clocks)` (`clock_derivs`, `|(𝒲_h)_s| ≤ a`), the scalar range
  `−B ≤ y_h ≤ B`, `|w₀′| ≤ 3/x` and `|∂_sw₀ + a_eff(xw₀′ + 2)| ≤ a`
  (`hot_fuel_profile_family`, `hot_profile_family`, `hot_forcing_family`);
* the full fuel equation is the first component of `raw_equations_full`;
* the reference subtraction `f ≤ F̄` at every current parameter
  (`hotfuelgradv5:referencesubtraction`) is `hot_fuel_initial_family_wide`
  (`HotFuelInitialWide.lean`), the hot Riccati bound `|Df| ≤ 5P_bf` and `E ≥ P_b²/(50x²)` are
  `hot_profile_family`, `hot_fuel_profile_family`;
* `P_b^{−L} ≤ μ` (`cold_grad_facts`) for the natural norms.
-/
import ThermoBlowup.DynHotTempGrad
import ThermoBlowup.HotFuelGradientWeak
import ThermoBlowup.HotFuelInitialWide
import ThermoBlowup.ColdGradFamily

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Theorem `hotfuelgradv5:theorem` along the chart -/

/-- `exp(−(w + Q))·(√b/√x) = (e^w e^Q)^{−1}·√(b/x)`. -/
lemma barrier_form {c w Q b x : ℝ} (hb : 0 ≤ b) :
    c * Real.exp (-(w + Q)) * (√b / √x) = c / (Real.exp w * Real.exp Q) * √(b / x) := by
  rw [Real.exp_neg, Real.exp_add, Real.sqrt_div hb]
  ring

set_option maxHeartbeats 12800000 in
/-- **The hypotheses of the abstract hot fuel gradient theorems along a chart trajectory.** For
the data of `hotfuelgradv5_chart` and any constant `P₀` there is a threshold such that along
every chart trajectory with `β(s₀)` large which satisfies the gauge `(H1)`, the value barrier,
the potential bound and the initial spatial bound: the chart and profile facts `HotFuelChartW`
hold (with `Ξ = 1/λ`, `C₁ = 3`), `P₀a² ≤ P_b`, the full scaled fuel is jointly continuous,
differentiable in `x` after the initial time and solves
`𝓕_s = ν𝓕_xx − a_effx𝓕_x + (ε − 𝒜)𝓕` pointwise at interior times, `|ε| ≤ 1`, the barrier, the
potential and the initial gradient have the form required by `hot_fuel_gradient_weak`, the
reference fuel satisfies `f ≤ F̄`, `|xf′| ≤ 5P_bf` and `E ≥ P_b²/(50x²)` on the gradient region,
`P_b ≤ 4√a e^{a/2}` and `P_b^{−L} ≤ μ`, and the barrier `fuelBar` is
`C_*aδ²P_b^{−J}E₀^{−1}(b₀/x)^{1/2}`. -/
theorem hotfuel_chart_core {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nin : PosPoly) {K₀ K₁ Rg Re Cst Cp J : ℝ}
    (hK₀ : 20 * (J + 2 * pExp ρ + 4) + 7 ≤ K₀) (hK₁ : K₀ < K₁) (hRg : 0 < Rg) (hRe : Rg < Re)
    (hCst : 0 < Cst) (hJ : 0 ≤ J) (P₀ : ℝ) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧
            (y.state s).fullFuel ν ρ F x ≤
              Cst * (y.state s).a ν *
                (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
                (y.state s).P ν ^ (-J) /
                (profEvalE ν (y.β s) x *
                  Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
                √(cutPoint K₀ ((y.state s).P ν) / x)) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
            Cp * (y.state s).P ν ^ 2) →
        (∀ x ∈ Ioo (cutPoint K₀ ((y.state s₀).P ν)) (Re / (y.state s₀).lam ρ),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Nin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) *
              (Cst * (y.state s₀).a ν *
                (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 *
                (y.state s₀).P ν ^ (-J) /
                (profEvalE ν (y.β s₀) x *
                  Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) *
                √(cutPoint K₀ ((y.state s₀).P ν) / x))) →
      HotFuelChartW s₀ s₁ (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) K₀ innerC0 3 Re
        (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t)) (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)))
        (fun t => (1 / (y.state t).lam ρ)) (fun t => y.aEff ν t) (fun t => (y.state t).speedE ν ρ)
        (fun t => (calW (y.β t) + 2 * y.h t)) (fun t => chartB ρ (y.β t) (y.K t)) (fun t => (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t)) (fun t => (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t + 2 * (refA ν (y.β t) + y.cVel ν t)))
        (fun t x => refW canonK canonK' ν (y.β t) x) (fun t x => (deriv (fun β' => refW canonK canonK' ν β' x) (y.β t) * (y.β t * (y.state t).speedE ν ρ))) (fun t x => refW' canonK canonK' ν (y.β t) x) ∧
      (∀ t ∈ Icc s₀ s₁, P₀ * (refA ν (y.β t)) ^ 2 ≤ Dyn.refP ν (y.β t)) ∧
      ContinuousOn (Function.uncurry fun t x => (y.state t).fullFuel ν ρ F x)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ innerC0 (Dyn.refP ν (y.β p.1)) ≤ p.2 ∧ p.2 ≤ Re * (1 / (y.state p.1).lam ρ)} ∧
      (∀ t ∈ Ioc s₀ s₁, ∀ x ∈ Ioo (stripCut K₀ innerC0 (Dyn.refP ν (y.β t))) (Re * (1 / (y.state t).lam ρ)),
        DifferentiableAt ℝ (fun x => (y.state t).fullFuel ν ρ F x) x) ∧
      (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (stripCut K₀ innerC0 (Dyn.refP ν (y.β t))) (Re * (1 / (y.state t).lam ρ)),
        ∃ Fxx Ft : ℝ, HasDerivAt (deriv (fun x => (y.state t).fullFuel ν ρ F x)) Fxx x ∧
          HasDerivAt (fun t' => (y.state t').fullFuel ν ρ F x) Ft t ∧
          Ft = ν * Fxx - y.aEff ν t * x * deriv (fun x => (y.state t).fullFuel ν ρ F x) x +
            ((y.state t).eps ν ρ - (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x))) * (y.state t).fullFuel ν ρ F x) ∧
      (∀ t ∈ Icc s₀ s₁, |(y.state t).eps ν ρ| ≤ 1) ∧
      (∀ t ∈ Icc s₀ s₁, ∀ x, stripCut K₀ innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ Re * (1 / (y.state t).lam ρ) →
        0 ≤ (y.state t).fullFuel ν ρ F x ∧ (y.state t).fullFuel ν ρ F x ≤ fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (fun t => (calW (y.β t) + 2 * y.h t))
        (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => refW canonK canonK' ν (y.β t) x) t x) ∧
      (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (stripCut K₀ innerC0 (Dyn.refP ν (y.β t))) (Re * (1 / (y.state t).lam ρ)),
        0 ≤ (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x)) ∧ (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x)) ≤ Cp * (Dyn.refP ν (y.β t)) ^ 2) ∧
      (∀ x ∈ Ioo (stripCut K₀ innerC0 (Dyn.refP ν (y.β s₀))) (Re * (1 / (y.state s₀).lam ρ)),
        HasDerivAt (fun x => (y.state s₀).fullFuel ν ρ F x) (deriv (fun x => (y.state s₀).fullFuel ν ρ F x) x) x ∧
          |deriv (fun x => (y.state s₀).fullFuel ν ρ F x) x| ≤
            (∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k) * (refA ν (y.β s₀)) ^ Nin.deg *
              (Dyn.refP ν (y.β s₀) + refA ν (y.β s₀) * x) * fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (fun t => (calW (y.β t) + 2 * y.h t))
        (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => refW canonK canonK' ν (y.β t) x) s₀ x) ∧
      (∀ t ∈ Icc s₀ s₁, ∀ x, stripCut K₁ innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ Rg * (1 / (y.state t).lam ρ) →
        HasDerivAt (fun x => refF canonK canonK' ν (y.β t) x) (refF' canonK canonK' ν (y.β t) x) x ∧ 0 ≤ refF canonK canonK' ν (y.β t) x ∧
          refF canonK canonK' ν (y.β t) x ≤ fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (fun t => (calW (y.β t) + 2 * y.h t))
        (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => refW canonK canonK' ν (y.β t) x) t x ∧
          |x * refF' canonK canonK' ν (y.β t) x| ≤ 5 * Dyn.refP ν (y.β t) * refF canonK canonK' ν (y.β t) x ∧
          1 / 50 * (Dyn.refP ν (y.β t)) ^ 2 / x ^ 2 ≤ Real.exp (refW canonK canonK' ν (y.β t) x)) ∧
      (∀ t ∈ Icc s₀ s₁, Dyn.refP ν (y.β t) ≤ 4 * √(refA ν (y.β t)) * Real.exp (refA ν (y.β t) / 2) ∧
        (0 : ℝ) ≤ 1 ∧ 0 ≤ refMu ν (y.β t) ∧ (Dyn.refP ν (y.β t)) ^ (-ν⁻¹) ≤ 1 * refMu ν (y.β t)) ∧
      (∀ t ∈ Icc s₀ s₁, ∀ x, 0 < x → fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (fun t => (calW (y.β t) + 2 * y.h t))
        (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => refW canonK canonK' ν (y.β t) x) t x = (Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * Dyn.refP ν (y.β t) ^ (-J) /
          (profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β t)) / x))) ∧
      (∀ t ∈ Icc s₀ s₁, 50000 ≤ refA ν (y.β t) ∧ (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) ∧
        0 ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ∧ 1 ≤ stripCut K₀ innerC0 (Dyn.refP ν (y.β t)) ∧ stripCut K₀ innerC0 (Dyn.refP ν (y.β t)) ≤ stripCut K₁ innerC0 (Dyn.refP ν (y.β t))) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hK₀0 : 0 < K₀ := by linarith
  have hK₀86 : 86 ≤ K₀ := by linarith
  have hL1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
  have hRe0 : 0 < Re := by linarith
  obtain ⟨cδ, hcδ⟩ : ∃ c : ℝ, c = Nδ.coeff 0 * M₀.coeff 0 := ⟨_, rfl⟩
  have hcδ0 : 0 < cδ := by rw [hcδ]; exact mul_pos Nδ.pos_zero M₀.pos_zero
  obtain ⟨βF, C₀, hC₀, hforce⟩ := hot_forcing_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  have hKhw : 20 * (J + 2 * ((ρ : ℝ) / ((ρ : ℝ) - 1)) + ((0 : ℕ) : ℝ) + 1 + 3) + 7 ≤ K₀ := by
    have h := hK₀
    unfold pExp at h
    rw [Nat.cast_zero]
    linarith
  obtain ⟨B₁, βI, hI⟩ := hot_fuel_initial_family_wide canonColdFamily (ρ := (ρ : ℝ)) (J := J)
    (Cs := Cst) (Re := Re) (Cin := 1) (cδ := cδ) 0 hρ2 hJ hCst hRe0 (by norm_num) hcδ0 hKhw
  obtain ⟨CH, -, hGFk⟩ := cold_grad_facts canonColdFamily
  obtain ⟨βG, hGF⟩ := hGFk 21 le_rfl
  obtain ⟨βslow, hβslow1, hslow⟩ := chart_slowO hν1 hν2 hρ hKm hKmp M₀ Ng Nδ (R := 1) one_pos
  obtain ⟨βraw, hβraw1, hraw⟩ := raw_equations_full hρ
  obtain ⟨βcont, hβcont1, hcont⟩ := raw_continuousOn_all hρ
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 1 8 (by norm_num)
    (κ := pExp ρ - 1) (η := 1 / 2) (by linarith) (by norm_num)
  obtain ⟨β7, hβ7, h7⟩ := posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 (by norm_num)
    (κ := pExp ρ) (η := 1 / 2) (by linarith) (by norm_num)
  obtain ⟨β8, hβ8, h8⟩ := poly_rpow_small (128 * Real.exp 7) 3 (κ := ν⁻¹)
    (η := 1 / 2) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βslow| + |βraw| + |βcont| + |βC| + |βS| + |βZ| + |βA| + |βB| + |β5| + |β7| + |β8| + |βHF| + |βHP| + |βF| + |βI| + |βG| + |Real.exp 1| + |8 * (ρ : ℝ) * Kplus| + |Real.exp (384 * |P₀| + 1)| + |B₁| + |C₀ + 1| + |Real.exp (C₀ + |Real.log Re| + 1)| + 5 := ⟨_, rfl⟩
  have hs_slow : βslow ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βslow), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_raw : βraw ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βraw), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_cont : βcont ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βcont), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_C : βC ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βC), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_S : βS ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βS), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_Z : βZ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βZ), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_A : βA ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βA), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_5 : β5 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β5), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_7 : β7 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β7), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_8 : β8 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β8), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_HF : βHF ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βHF), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_HP : βHP ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βHP), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_force : βF ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βF), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_I : βI ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βI), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_G : βG ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βG), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_E : Real.exp 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp 1), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_8K : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (8 * (ρ : ℝ) * Kplus), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_P0 : Real.exp (384 * |P₀| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (384 * |P₀| + 1)), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_B1 : B₁ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (B₁), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_C0 : C₀ + 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (C₀ + 1), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_W : Real.exp (C₀ + |Real.log Re| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (C₀ + |Real.log Re| + 1)), abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βslow), abs_nonneg (βraw), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β7), abs_nonneg (β8), abs_nonneg (βHF), abs_nonneg (βHP), abs_nonneg (βF), abs_nonneg (βI), abs_nonneg (βG), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (B₁), abs_nonneg (C₀ + 1), abs_nonneg (Real.exp (C₀ + |Real.log Re| + 1))]
  refine ⟨βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hpot hinit
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hmono s hs)
  have hΔdef : ∀ b : ℝ, deltaScale M₀ ρ (refA ν b) b = M₀.eval (refA ν b) * b ^ (1 - pExp ρ) :=
    fun b => rfl
  have hlaw : ∀ Bq z : ℝ, lawQB ρ Bq z = QBf (ρ : ℝ) Bq z := fun Bq z => by
    unfold lawQB QBf
    rw [Real.rpow_natCast]
  -- profile facts at a large parameter
  have hprofb : ∀ b : ℝ, βstar ≤ b →
      ColdFacts canonK canonK' ν 7 b ∧ 0 ≤ deltaScale M₀ ρ (refA ν b) b ∧
      Ng.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b * (4 * refA ν b + 4) ≤ 1 / 2 ∧
      Ng.eval (refA ν b) * b ^ (-pExp ρ) ≤ 1 / 2 ∧
      8 * refMu ν b ≤ 1 / 2 ∧
      P₀ * refA ν b ^ 2 ≤ Dyn.refP ν b ∧
      cδ * b ^ (1 - pExp ρ) ≤ Nδ.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ∧
      Dyn.refP ν b ^ (-ν⁻¹) ≤ refMu ν b ∧
      1 ≤ stripCut K₀ innerC0 (Dyn.refP ν b) ∧
      stripCut K₀ innerC0 (Dyn.refP ν b) ≤ stripCut K₁ innerC0 (Dyn.refP ν b) ∧
      aR b (mZero canonK canonK' b ν) + 80 * Real.log (Dyn.refP ν b) / Dyn.refP ν b ≤
        stripCut K₀ innerC0 (Dyn.refP ν b) := by
    intro b hb
    have Fc := hCFacts b (hs_C.trans hb) ν hνI
    have ha50 : (50000 : ℝ) ≤ refA ν b := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν b := by linarith
    have ha0 : (0 : ℝ) < refA ν b := by linarith
    have halog : refA ν b ≤ 3 * Real.log b := Fc.halog
    have hloga : Real.log b ≤ refA ν b := Fc.hloga
    have hb5 : (5 : ℝ) ≤ b := hs_five.trans hb
    have hb0 : 0 < b := by linarith
    have hexp : b ^ (1 - pExp ρ) = b ^ (-(pExp ρ - 1)) := by congr 1; ring
    have hr0 : 0 < b ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hb0 _
    have hPb : b ≤ Dyn.refP ν b := Fc.hPβ
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν b := Fc.hPb
    have hP0 : 0 < Dyn.refP ν b := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hlogP0 : 0 ≤ Real.log (Dyn.refP ν b) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith)
    have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν b) b := by
      rw [hΔdef]
      exact mul_nonneg (M₀.eval_nonneg ha0.le) hr0.le
    have hc0 := innerC0_bounds
    refine ⟨Fc, hΔ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := h5 b (hs_5.trans hb) _ ha1 halog
      rw [hΔdef, hexp]
      have h48 : 4 * refA ν b + 4 ≤ 8 * refA ν b ^ 1 := by rw [pow_one]; linarith
      have hnn : 0 ≤ Ng.eval (refA ν b) * (M₀.eval (refA ν b) * b ^ (-(pExp ρ - 1))) :=
        mul_nonneg (Ng.eval_nonneg ha0.le)
          (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hb0.le _))
      have := mul_le_mul_of_nonneg_left h48 hnn
      refine le_trans this (le_of_eq_of_le ?_ h)
      ring
    · have h := h7 b (hs_7.trans hb) _ ha1 halog
      rw [PosPoly.eval_const, pow_zero] at h
      linarith
    · have hμP : refMu ν b * Dyn.refP ν b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (1 - 1 / ν) :=
        Fc.hmuP
      have hμ0 : 0 < refMu ν b := Fc.hmu
      have h1 : refMu ν b * b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (1 - 1 / ν) :=
        le_trans (mul_le_mul_of_nonneg_left hPb hμ0.le) hμP
      have hsplit2 : b ^ (1 - 1 / ν) = b * b ^ (-(ν⁻¹)) := by
        rw [show (1 : ℝ) - 1 / ν = 1 + (-(ν⁻¹)) by rw [one_div]; ring, Real.rpow_add hb0,
          Real.rpow_one]
      rw [hsplit2] at h1
      have h2 : refMu ν b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹)) := by
        have : refMu ν b * b ≤ (16 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹))) * b := by
          linarith
        exact le_of_mul_le_mul_right this hb0
      have h3 := h8 b (hs_8.trans hb) _ ha0.le halog
      linarith
    · have hlogb : 384 * |P₀| + 1 ≤ Real.log b := by
        have := Real.log_le_log (Real.exp_pos _) (hs_P0.trans hb)
        rwa [Real.log_exp] at this
      have h1 : P₀ ≤ |P₀| := le_abs_self _
      have h2 : 384 * |P₀| ≤ refA ν b := by linarith
      have ha2 : 0 ≤ refA ν b ^ 2 := sq_nonneg _
      have h3 : 384 * (P₀ * refA ν b ^ 2) ≤ refA ν b * refA ν b ^ 2 := by
        have e1 := mul_le_mul_of_nonneg_right h1 ha2
        have e2 := mul_le_mul_of_nonneg_right h2 ha2
        linarith
      have h4 : refA ν b * refA ν b ^ 2 ≤ refA ν b ^ 4 := by
        have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ refA ν b ^ 3) ha1
        calc refA ν b * refA ν b ^ 2 = refA ν b ^ 3 := by ring
          _ ≤ refA ν b * refA ν b ^ 3 := this
          _ = refA ν b ^ 4 := by ring
      have h5 : refA ν b ^ 4 / 384 ≤ Dyn.refP ν b := Pstar_ge_pow4 ha1
      linarith
    · rw [hΔdef, hcδ]
      have h1 : Nδ.coeff 0 ≤ Nδ.eval (refA ν b) := Nδ.eval_ge_const ha0.le
      have h2 : M₀.coeff 0 ≤ M₀.eval (refA ν b) := M₀.eval_ge_const ha0.le
      have h3 : Nδ.coeff 0 * M₀.coeff 0 ≤ Nδ.eval (refA ν b) * M₀.eval (refA ν b) :=
        mul_le_mul h1 h2 M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)
      have := mul_le_mul_of_nonneg_right h3 hr0.le
      linarith
    · -- `P^{−L} ≤ μ`
      have hlo : Real.exp (-(refA ν b / (2 * ν))) ≤ refMu ν b :=
        (hGF b (hs_G.trans hb) ν hνI).hmu_lo
      have hPlow : Real.exp (refA ν b / 2) ≤ Dyn.refP ν b := Fc.hexpP
      have h1 : Dyn.refP ν b ^ (-ν⁻¹) ≤ Real.exp (refA ν b / 2) ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hPlow (by linarith)
      have h2 : Real.exp (refA ν b / 2) ^ (-ν⁻¹) = Real.exp (-(refA ν b / (2 * ν))) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
      linarith
    · show 1 ≤ 1 + (K₀ * Real.log (Dyn.refP ν b) - innerC0) / Dyn.refP ν b
      have hl1 : 1 ≤ Real.log (Dyn.refP ν b) := by
        have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ Dyn.refP ν b by
          have := Real.exp_one_lt_d9
          have h8 : (3 : ℝ) ≤ 10 ^ 8 := by norm_num
          linarith)
        rwa [Real.log_exp] at h
      have : 0 ≤ (K₀ * Real.log (Dyn.refP ν b) - innerC0) / Dyn.refP ν b := by
        apply div_nonneg _ hP0.le
        have : 86 * 1 ≤ K₀ * Real.log (Dyn.refP ν b) :=
          mul_le_mul hK₀86 hl1 (by norm_num) hK₀0.le
        linarith [hc0.2]
      linarith
    · show 1 + (K₀ * Real.log (Dyn.refP ν b) - innerC0) / Dyn.refP ν b ≤
        1 + (K₁ * Real.log (Dyn.refP ν b) - innerC0) / Dyn.refP ν b
      have h1 : K₀ * Real.log (Dyn.refP ν b) ≤ K₁ * Real.log (Dyn.refP ν b) :=
        mul_le_mul_of_nonneg_right hK₁.le hlogP0
      have := div_le_div_of_nonneg_right (by linarith : K₀ * Real.log (Dyn.refP ν b) - innerC0 ≤
        K₁ * Real.log (Dyn.refP ν b) - innerC0) hP0.le
      linarith
    · obtain ⟨hy, hy0⟩ := hZ b (hs_Z.trans hb) ν hνI
      have Fa := hA b (hs_A.trans hb) ν hνI _ hy hy0
      have hηR : innerC0 + Dyn.refP ν b * (aR b (mZero canonK canonK' b ν) - 1) = cutZ b :=
        Fa.hηR
      have haR : aR b (mZero canonK canonK' b ν) = 1 + (cutZ b - innerC0) / Dyn.refP ν b := by
        have : Dyn.refP ν b * (aR b (mZero canonK canonK' b ν) - 1) = cutZ b - innerC0 := by
          linarith
        field_simp
        linarith
      rw [haR]
      show _ ≤ 1 + (K₀ * Real.log (Dyn.refP ν b) - innerC0) / Dyn.refP ν b
      have hcutZ : cutZ b = 6 * Real.log b := rfl
      rw [hcutZ]
      have hlogβP : Real.log b ≤ Real.log (Dyn.refP ν b) := Real.log_le_log hb0 hPb
      have h1 : 86 * Real.log (Dyn.refP ν b) ≤ K₀ * Real.log (Dyn.refP ν b) :=
        mul_le_mul_of_nonneg_right hK₀86 hlogP0
      have h2 : 6 * Real.log b - innerC0 + 80 * Real.log (Dyn.refP ν b) ≤
          K₀ * Real.log (Dyn.refP ν b) - innerC0 := by linarith
      have e : 1 + (6 * Real.log b - innerC0) / Dyn.refP ν b +
          80 * Real.log (Dyn.refP ν b) / Dyn.refP ν b =
          1 + (6 * Real.log b - innerC0 + 80 * Real.log (Dyn.refP ν b)) / Dyn.refP ν b := by
        ring
      rw [e]
      have := div_le_div_of_nonneg_right h2 hP0.le
      linarith
  -- chart facts at each time
  have hchart : ∀ t ∈ Icc s₀ s₁, 0 < y.K t ∧ |y.h t| ≤ 1 ∧
      2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) ∧
      7 * y.β t * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t) ∧
      1 ≤ Real.log (y.β t) ∧
      |y.cVel ν t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ∧
      |(y.state t).b| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ∧
      0 ≤ (y.state t).speedE ν ρ ∧ (y.state t).speedE ν ρ ≤ 1 / 2 := by
    intro t ht
    obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH t ht
    have hβt := hβge t ht
    obtain ⟨Fc, hΔ0, hσ, he12, -, -, -, -, -, -, -⟩ := hprofb (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have hK0 : 0 < y.K t := by linarith
    have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β t) := Fc.hlogβ
    have hlog1 : 1 ≤ Real.log (y.β t) := by
      have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
      linarith
    have hσ0 : 0 ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
      mul_nonneg (Ng.eval_nonneg (by linarith)) hΔ0
    have hσ1 : Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 / 2 :=
      le_trans (le_mul_of_one_le_right hσ0 (by linarith)) hσ
    have hh1 : |y.h t| ≤ 1 := by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVel ν t)]
    have hc : |y.cVel ν t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    have hb : |(y.state t).b| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      linarith [abs_nonneg (y.h t), abs_nonneg (y.cVel ν t)]
    have hB7 : 7 * y.β t * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t) :=
      hBB (y.β t) (hs_B.trans hβt) (y.K t) hK0 hK2
    exact ⟨hK0, hh1, two_calWdot_le hρ (hs_E.trans hβt) hK0 hK2 (hs_8K.trans hβt), hB7,
      hlog1, hc, hb, he0, he1.trans he12⟩
  -- the profile at a point of the hot fuel region
  have hpoint : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut K₀ innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ Re * (1 / (y.state t).lam ρ) →
      1 ≤ x ∧
      refW canonK canonK' ν (y.β t) x = asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x ∧
      |(refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t)) + 2 * Real.log x| ≤ C₀ ∧
      -(chartB ρ (y.β t) (y.K t)) ≤ refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t) ∧ refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t) ≤ chartB ρ (y.β t) (y.K t) ∧
      |x * refW' canonK canonK' ν (y.β t) x| ≤ 3 ∧
      |x * refW' canonK canonK' ν (y.β t) x + 2| ≤ 5 / refA ν (y.β t) ∧
      (∃ wd, HasDerivAt (fun β' => refW canonK canonK' ν β' x) wd (y.β t) ∧
        |y.β t * wd| ≤ 450) ∧
      |x * refF' canonK canonK' ν (y.β t) x| ≤ 5 * Dyn.refP ν (y.β t) * refF canonK canonK' ν (y.β t) x ∧
      1 / 50 * (Dyn.refP ν (y.β t)) ^ 2 / x ^ 2 ≤ Real.exp (refW canonK canonK' ν (y.β t) x) ∧
      0 < refF canonK canonK' ν (y.β t) x ∧
      refF canonK canonK' ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
    intro t ht x hx1 hx2
    have hβt := hβge t ht
    obtain ⟨hK0, hh1, hBW, hB7, hlog1, hc, hb, he0, he12⟩ := hchart t ht
    obtain ⟨Fc, hΔ0, hσ, -, -, -, -, -, hcut1, hcut01, hcut80⟩ := hprofb (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β t) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hPβ : y.β t ≤ Dyn.refP ν (y.β t) := Fc.hPβ
    have hlogP0 : 0 ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith)
    have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
    obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
    have hx1' : 1 ≤ x := le_trans hcut1 hx1
    have hx0 : 0 < x := by linarith
    have hx80 : x ≥ aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) := by
      have e : 20 * ((1 : ℝ) + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) =
          80 * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) := by ring
      rw [e]
      exact le_trans hcut80 hx1
    have hx20 : x ≥ aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * 1 * Real.log (Pstar (mZero canonK canonK' (y.β t) ν).2.2.2.1) /
          Pstar (mZero canonK canonK' (y.β t) ν).2.2.2.1 := by
      have h1 : 20 * 1 * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) ≤
          80 * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) :=
        div_le_div_of_nonneg_right (by linarith) hP0.le
      have h2 : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
          20 * 1 * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) ≤ x := by linarith
      exact h2
    obtain ⟨hy, hy0⟩ := hZ (y.β t) (hs_Z.trans hβt) ν hνI
    have Fa := hA (y.β t) (hs_A.trans hβt) ν hνI _ hy hy0
    obtain ⟨⟨hyh, -, -, -, -⟩, -, -, -⟩ := hforce (y.β t) (hs_force.trans hβt) ν hνI
      (y.h t) 0 0 0 hh1 le_rfl le_rfl x hx80
    obtain ⟨-, -, hptHF⟩ := hHF (y.β t) (hs_HF.trans hβt) ν hνI
    obtain ⟨hE1, -, -, ⟨wd, hwd, hwd1⟩, -, -, -, -, -, hxw, -⟩ := hptHF x hx80
    obtain ⟨-, hptHP⟩ := hHP (y.β t) (hs_HP.trans hβt) ν hνI
    obtain ⟨-, hfd, hxw3, -⟩ := hptHP x hx20
    have hW : refW canonK canonK' ν (y.β t) x = asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
      rw [refW_eq_abs, abs_of_pos hx0]
    have hWd : (fun β' => refW canonK canonK' ν β' x) =
        fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'
      rw [refW_eq_abs, abs_of_pos hx0]
    have hF : refF canonK canonK' ν (y.β t) x =
        asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
      show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _
      rw [abs_of_pos hx0]
    have hW' : refW' canonK canonK' ν (y.β t) x =
        asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x :=
      oddExt_of_nonneg hx0.le
    have hF' : refF' canonK canonK' ν (y.β t) x =
        asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x :=
      oddExt_of_nonneg hx0.le
    have hyh' : |(refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t)) + 2 * Real.log x| ≤ C₀ := by
      rw [hW]
      have e : asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x - (calW (y.β t) + 2 * y.h t) +
          2 * Real.log x = asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x -
            calW (y.β t) - 2 * y.h t + 2 * Real.log x := by ring
      rw [e]; exact hyh
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1'
    have hβB : y.β t ≤ chartB ρ (y.β t) (y.K t) := by
      have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right hβ0.le hlog1
      linarith
    refine ⟨hx1', hW, hyh', ?_, ?_, ?_, ?_, ⟨wd, by rw [hWd]; exact hwd, hwd1⟩, ?_, ?_, ?_, hF⟩
    · -- `y_h ≥ −B`
      have hyl : -C₀ - 2 * Real.log x ≤ refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t) := by
        linarith [(abs_le.mp hyh').1]
      have hlogx : Real.log x ≤ Real.log Re - ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) := by
        have h1 := Real.log_le_log hx0 hx2
        have h2 : Real.log (Re * (1 / (y.state t).lam ρ)) = Real.log Re - Real.log ((y.state t).lam ρ) := by
          rw [show Re * (1 / (y.state t).lam ρ) = Re / (y.state t).lam ρ by ring,
            Real.log_div hRe0.ne' hlam0.ne']
        have h3 : Real.log ((y.state t).lam ρ) = (calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t :=
          Real.log_exp _
        linarith
      have hWlow : 2 * Real.log (y.β t) ≤ calW (y.β t) := by
        unfold calW
        linarith [Real.log_nonneg hlog1]
      have hlogβ : C₀ + |Real.log Re| + 1 ≤ Real.log (y.β t) := by
        have := Real.log_le_log (Real.exp_pos _) (hs_W.trans hβt)
        rwa [Real.log_exp] at this
      have := le_abs_self (Real.log Re)
      linarith
    · -- `y_h ≤ B`
      have hyu : refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t) ≤ C₀ - 2 * Real.log x := by
        linarith [(abs_le.mp hyh').2]
      have := hs_C0.trans hβt
      linarith
    · rw [hW']; exact hxw3
    · rw [hW']
      refine hxw.trans ?_
      have hx2' : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have h1 : 2 / (refA ν (y.β t) * x ^ 2) ≤ 2 / refA ν (y.β t) := by
        apply div_le_div_of_nonneg_left (by norm_num) ha0
        exact le_mul_of_one_le_right ha0.le hx2'
      have h2 : x ^ (-(7 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1' (by norm_num)
      have h3 : Pstar (famA canonK canonK' ν (y.β t)) ^ (-(1 : ℝ)) ≤ 3 / refA ν (y.β t) := by
        rw [Real.rpow_neg_one]
        have halog : refA ν (y.β t) ≤ 3 * Real.log (y.β t) := Fc.halog
        have hlogle : Real.log (y.β t) ≤ y.β t := Real.log_le_self hβ0.le
        have haP : refA ν (y.β t) ≤ 3 * Dyn.refP ν (y.β t) := by linarith
        rw [show (Pstar (famA canonK canonK' ν (y.β t)))⁻¹ = 1 / Dyn.refP ν (y.β t) from (one_div _).symm,
          div_le_div_iff₀ hP0 ha0]
        linarith
      have hPpos : 0 ≤ Pstar (famA canonK canonK' ν (y.β t)) ^ (-(1 : ℝ)) :=
        Real.rpow_nonneg hP0.le _
      have h4 : Pstar (famA canonK canonK' ν (y.β t)) ^ (-(1 : ℝ)) * x ^ (-(7 / 4 : ℝ)) ≤
          3 / refA ν (y.β t) := by
        calc Pstar (famA canonK canonK' ν (y.β t)) ^ (-(1 : ℝ)) * x ^ (-(7 / 4 : ℝ))
            ≤ Pstar (famA canonK canonK' ν (y.β t)) ^ (-(1 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h2 hPpos
          _ ≤ 3 / refA ν (y.β t) := by rw [mul_one]; exact h3
      have e5 : (5 : ℝ) / refA ν (y.β t) = 2 / refA ν (y.β t) + 3 / refA ν (y.β t) := by ring
      rw [e5]
      exact add_le_add h1 h4
    · rw [hF', hF]; exact hfd
    · rw [hW]
      have e : 1 / 50 * (Dyn.refP ν (y.β t)) ^ 2 / x ^ 2 = Dyn.refP ν (y.β t) ^ 2 / (50 * x ^ 2) := by
        field_simp
      rw [e]; exact hE1
    · rw [hF]; exact Fa.fpos x hx0.le
  -- the identity of the two forms of the barrier
  have hbar' : ∀ t : ℝ, βstar ≤ y.β t → ∀ x, 0 < x → fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (fun t => (calW (y.β t) + 2 * y.h t))
        (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => refW canonK canonK' ν (y.β t) x) t x = (Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * Dyn.refP ν (y.β t) ^ (-J) /
          (profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β t)) / x)) := by
    intro t hβt x hx0
    obtain ⟨-, -, -, -, -, -, -, -, hcut1, -, -⟩ := hprofb (y.β t) hβt
    have hb0 : 0 < stripCut K₀ innerC0 (Dyn.refP ν (y.β t)) := by linarith
    rw [fuelBar_eq (ρ := (ρ : ℝ)) (J := J) (Cst := Cst) (K₀ := K₀) (c₀ := innerC0)
      (a := fun t => refA ν (y.β t)) (P := fun t => Dyn.refP ν (y.β t)) (δ := fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)))
      (W := fun t => (calW (y.β t) + 2 * y.h t)) (B := fun t => chartB ρ (y.β t) (y.K t)) (w₀ := fun t x => refW canonK canonK' ν (y.β t) x)
      (t := t) (x := x) hb0 hx0]
    have h1 := barrier_form (c := Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * (Dyn.refP ν (y.β t)) ^ (-J))
      (w := refW canonK canonK' ν (y.β t) x) (Q := QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t)))
      (x := x) hb0.le
    rw [h1]
    have hyheq : (y.state t).yh ν x = refW canonK canonK' ν (y.β t) x - (calW (y.β t) + 2 * y.h t) := rfl
    rw [hyheq, hlaw]
    rfl
  have hbar : ∀ t ∈ Icc s₀ s₁, ∀ x, 0 < x → fuelBar (ρ : ℝ) J Cst K₀ innerC0 (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
        (fun t => (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (fun t => (calW (y.β t) + 2 * y.h t))
        (fun t => chartB ρ (y.β t) (y.K t)) (fun t x => refW canonK canonK' ν (y.β t) x) t x = (Cst * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * Dyn.refP ν (y.β t) ^ (-J) /
          (profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β t)) / x)) :=
    fun t ht => hbar' t (hβge t ht)
  have hinit' : ∀ x ∈ Ioo (stripCut K₀ innerC0 (Dyn.refP ν (y.β s₀))) (Re / (y.state s₀).lam ρ),
      DifferentiableAt ℝ (fun x => (y.state s₀).fullFuel ν ρ F x) x ∧
      |deriv (fun x => (y.state s₀).fullFuel ν ρ F x) x| ≤
        Nin.eval (refA ν (y.β s₀)) * (Dyn.refP ν (y.β s₀) + refA ν (y.β s₀) * x) * (Cst * refA ν (y.β s₀) * (Nδ.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) ^ 2 * Dyn.refP ν (y.β s₀) ^ (-J) /
          (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ (chartB ρ (y.β s₀) (y.K s₀)) ((y.state s₀).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β s₀)) / x)) :=
    fun x hx => hinit x hx
  have hslowO := hslow (hs_slow.trans hβs₀) hctx hH1
  obtain ⟨cWh, cB, clam⟩ := chart_scalar_continuousOn hρ hctx
    (fun s hs => by linarith [hs_five.trans (hβge s hs)]) (fun s hs => (hchart s hs).1)
  obtain ⟨-, hcF, hcW⟩ := hcont ν hνI hctx (fun s hs => hs_cont.trans (hβge s hs))
    (fun s hs => (hchart s hs).1)
  have hXI : ∀ t : ℝ, Re * (1 / (y.state t).lam ρ) = Re / (y.state t).lam ρ := fun t => by ring
  have hXIg : ∀ t : ℝ, Rg * (1 / (y.state t).lam ρ) ≤ Re * (1 / (y.state t).lam ρ) := fun t =>
    mul_le_mul_of_nonneg_right hRe.le (by
      have : 0 < (y.state t).lam ρ := Real.exp_pos _
      positivity)
  refine ⟨⟨hslowO, cWh, cB, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbar, ?_⟩
  · -- the clocks
    intro t ht
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hβt := hβge t htI
    obtain ⟨hK0, hh1, hBW, hB7, hlog1, hc, hb, he0, he12⟩ := hchart t htI
    obtain ⟨Fc, hΔ0, hσ, -, -, -, -, -, -, -, -⟩ := hprofb (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ1 : 1 < y.β t := by linarith [hs_five.trans hβt]
    obtain ⟨hWh, hBs⟩ := clock_derivs (ν := ν) hρ y hβ1 hK0 hBW (hctx.dβ t ht) (hctx.dK t ht)
      (hctx.dh t ht)
    refine ⟨hWh, hBs, rfl, ?_⟩
    have hhs : deriv y.h t = 2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t := by
      show deriv y.h t = 2 * refA ν (y.β t) * (y.state t).b -
        (2 * refA ν (y.β t) * (y.state t).b - deriv y.h t)
      ring
    have hWd4 : calWdot (y.β t) ≤ 4 := by
      unfold calWdot
      have : 2 / Real.log (y.β t) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hWd0 : 0 ≤ calWdot (y.β t) := (calWdot_pos hβ1).le
    have hWe : |calWdot (y.β t) * (y.state t).speedE ν ρ| ≤ 2 := by
      rw [abs_of_nonneg (mul_nonneg hWd0 he0)]
      nlinarith
    have hσ0 : 0 ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
      mul_nonneg (Ng.eval_nonneg ha0.le) hΔ0
    have hab : |2 * refA ν (y.β t) * (y.state t).b| ≤ 2 * refA ν (y.β t) * (Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * refA ν (y.β t))]
      exact mul_le_mul_of_nonneg_left hb (by linarith)
    show |calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t| ≤ refA ν (y.β t)
    rw [hhs]
    have t1 := abs_add_le (calWdot (y.β t) * (y.state t).speedE ν ρ)
      (2 * (2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t))
    have t2 : |2 * (2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t)| =
        2 * |2 * refA ν (y.β t) * (y.state t).b - y.cVel ν t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have t3 := abs_sub (2 * refA ν (y.β t) * (y.state t).b) (y.cVel ν t)
    have h2 : 2 * (2 * refA ν (y.β t) * (Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) +
        Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≤
        Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (4 * refA ν (y.β t) + 4) := by nlinarith
    linarith
  · intro t ht
    obtain ⟨-, -, -, hB7, hlog1, -, -, -, -⟩ := hchart t ht
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans (hβge t ht)
    have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right (by linarith) hlog1
    linarith
  · exact hcW.mono fun p hp => hp.1
  · -- the profile in `x`
    intro t ht x hx1 hx2
    obtain ⟨hx1', hW, hyh, hylo, hyhi, hxw3, -, -, -, -, -, -⟩ := hpoint t ht x hx1.le hx2.le
    have hSP := hS (y.β t) (hs_S.trans (hβge t ht)) ν hνI
    have hx0 : 0 < x := by linarith
    refine ⟨(steady_even hSP hν0 x).2.2.1, hylo, hyhi, ?_⟩
    rw [le_div_iff₀ hx0]
    have : |refW' canonK canonK' ν (y.β t) x| * x = |x * refW' canonK canonK' ν (y.β t) x| := by
      rw [abs_mul, abs_of_pos hx0]; ring
    rw [this]; exact hxw3
  · -- the profile in the parameter
    intro t ht x hx1 hx2
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hβt := hβge t htI
    obtain ⟨hx1', hW, hyh, hylo, hyhi, hxw3, hxw5, ⟨wd, hwd, hwd1⟩, -, -, -, -⟩ :=
      hpoint t htI x hx1.le hx2.le
    obtain ⟨hK0, hh1, hBW, hB7, hlog1, hc, hb, he0, he12⟩ := hchart t htI
    obtain ⟨Fc, hΔ0, hσ, -, -, -, -, -, -, -, -⟩ := hprofb (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ0 : 0 < y.β t := by linarith [hs_five.trans hβt]
    have hdβ' : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := hctx.dβ t ht
    have hcomp : HasDerivAt (fun σ => refW canonK canonK' ν (y.β σ) x)
        (wd * (y.β t * (y.state t).speedE ν ρ)) t :=
      HasDerivAt.comp (h₂ := fun β' => refW canonK canonK' ν β' x) t hwd hdβ'
    have hwt : (deriv (fun β' => refW canonK canonK' ν β' x) (y.β t) * (y.β t * (y.state t).speedE ν ρ)) = wd * (y.β t * (y.state t).speedE ν ρ) := by rw [hwd.deriv]
    refine ⟨by rw [hwt]; exact hcomp, ?_⟩
    rw [hwt]
    have hσ0 : 0 ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
      mul_nonneg (Ng.eval_nonneg ha0.le) hΔ0
    have hc1 : |y.cVel ν t| ≤ 1 := by
      have : Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 / 2 :=
        le_trans (le_mul_of_one_le_right hσ0 (by linarith)) hσ
      linarith
    have haeff : |y.aEff ν t| ≤ 2 * refA ν (y.β t) := by
      show |refA ν (y.β t) + y.cVel ν t| ≤ 2 * refA ν (y.β t)
      obtain ⟨h1, h2⟩ := abs_le.mp hc1
      rw [abs_le]; constructor <;> linarith
    have t1 : |wd * (y.β t * (y.state t).speedE ν ρ)| ≤ 450 := by
      have e1 : wd * (y.β t * (y.state t).speedE ν ρ) = (y.β t * wd) * (y.state t).speedE ν ρ := by ring
      rw [e1, abs_mul, abs_of_nonneg he0]
      calc |y.β t * wd| * (y.state t).speedE ν ρ ≤ 450 * 1 :=
            mul_le_mul hwd1 (by linarith) he0 (by norm_num)
        _ = 450 := by norm_num
    have t2 : |y.aEff ν t * (x * refW' canonK canonK' ν (y.β t) x + 2)| ≤ 10 := by
      rw [abs_mul]
      calc |y.aEff ν t| * |x * refW' canonK canonK' ν (y.β t) x + 2| ≤ 2 * refA ν (y.β t) * (5 / refA ν (y.β t)) :=
            mul_le_mul haeff hxw5 (abs_nonneg _) (by linarith)
        _ = 10 := by field_simp; norm_num
    have t3 := abs_add_le (wd * (y.β t * (y.state t).speedE ν ρ)) (y.aEff ν t * (x * refW' canonK canonK' ν (y.β t) x + 2))
    linarith
  · intro t ht
    exact (hprofb (y.β t) (hβge t ht)).2.2.2.2.2.1
  · exact hcF.mono fun p hp => hp.1
  · intro t ht x _
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2⟩
    have hτ0 : 0 < y.τ t := tau_pos hctx t ht
    have hτ : y.τ t ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem t htI).2⟩
    have hF2 : Differentiable ℝ (F (y.τ t)) :=
      (hctx.sol.contDiffSpace_F _ hτ).differentiable (by norm_num)
    have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state t).lam ρ * z) x :=
      differentiableAt_id.const_mul _
    exact ((hF2 _).comp x hlin).const_mul _
  · intro t ht x _
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hτ0 : 0 < y.τ t := tau_pos hctx t ⟨ht.1, ht.2.le⟩
    obtain ⟨hK0, -, hBW, -, -, -, -, -, -⟩ := hchart t htI
    obtain ⟨⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩, -⟩ := hraw ν hνI hctx t ht (hs_raw.trans (hβge t htI))
      hK0 hτ0 hBW x
    have hd1 : deriv (fun x => (y.state t).fullFuel ν ρ F x) =ᶠ[𝓝 x] Φx := hΦx.mono fun z hz => hz.deriv
    have hd2 : HasDerivAt (deriv (fun x => (y.state t).fullFuel ν ρ F x)) Φxx x :=
      hΦxx.congr_of_eventuallyEq hd1
    have hd3 : deriv (fun x => (y.state t).fullFuel ν ρ F x) x = Φx x := hΦx.self_of_nhds.deriv
    refine ⟨Φxx, _, hd2, hΦs, ?_⟩
    rw [hd3]
    rfl
  · -- `|ε| ≤ 1`
    intro t ht
    obtain ⟨hK0, hh1, hBW, hB7, hlog1, hc, hb, he0, he12⟩ := hchart t ht
    obtain ⟨Fc, -, -, -, hμ8, -, -, -, -, -, -⟩ := hprofb (y.β t) (hβge t ht)
    have hμ0 : 0 < refMu ν (y.β t) := Fc.hmu
    have hA8 : Real.exp (2 * y.h t) ≤ 8 := by
      have : Real.exp (2 * y.h t) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh1).2])
      exact this.trans exp_two_le_eight
    have heps : (y.state t).eps ν ρ = (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) := rfl
    have hAμ : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 8 * refMu ν (y.β t) :=
      mul_le_mul_of_nonneg_right hA8 hμ0.le
    have hAμ0 : 0 ≤ Real.exp (2 * y.h t) * refMu ν (y.β t) :=
      mul_nonneg (Real.exp_pos _).le hμ0.le
    rw [heps, abs_of_nonneg (by linarith)]
    linarith
  · -- the value barrier
    intro t ht x hx1 hx2
    obtain ⟨-, -, -, -, -, -, -, -, hcut1, -, -⟩ := hprofb (y.β t) (hβge t ht)
    have hx0 : 0 < x := by linarith
    have h := hvalue t ht x ⟨hx1, by rw [← hXI]; exact hx2⟩
    rw [hbar t ht x hx0]
    exact h
  · -- the potential
    intro t ht x hx
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have h := hpot t htI x ⟨hx.1.le, by rw [← hXI]; exact hx.2.le⟩
    have hyheq : (y.state t).yh ν x = refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t := by
      show profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t) = _
      rw [profW_eq]; ring
    rw [hyheq, hlaw] at h
    exact ⟨mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, h⟩
  · -- the initial gradient
    intro x hx
    obtain ⟨hd, hb⟩ := hinit' x ⟨hx.1, by rw [← hXI]; exact hx.2⟩
    obtain ⟨Fc, hΔ0, -, -, -, -, -, -, hcut1, -, -⟩ := hprofb (y.β s₀) hβs₀
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β s₀) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β s₀) := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s₀) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β s₀) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hx0 : 0 < x := by linarith [hx.1]
    refine ⟨hd.hasDerivAt, ?_⟩
    rw [hbar' s₀ hβs₀ x hx0]
    refine hb.trans ?_
    have h1 : Nin.eval (refA ν (y.β s₀)) ≤
        (∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k) * (refA ν (y.β s₀)) ^ Nin.deg :=
      posPoly_eval_le Nin ha1
    have hbar0 : 0 ≤ (Cst * refA ν (y.β s₀) * (Nδ.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) ^ 2 * Dyn.refP ν (y.β s₀) ^ (-J) /
          (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ (chartB ρ (y.β s₀) (y.K s₀)) ((y.state s₀).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β s₀)) / x)) := by
      have hE : 0 < profEvalE ν (y.β s₀) x *
          Real.exp (lawQB ρ (chartB ρ (y.β s₀) (y.K s₀)) ((y.state s₀).yh ν x)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hδ0 : 0 ≤ (Nδ.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) := mul_nonneg (Nδ.eval_nonneg (by linarith)) hΔ0
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCst.le (by linarith))
        (pow_nonneg hδ0 2)) (Real.rpow_nonneg hP0.le _)) hE.le) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (add_nonneg hP0.le (mul_nonneg (by linarith) hx0.le))) hbar0
  · -- the reference facts
    intro t ht x hx1 hx2
    have hβt := hβge t ht
    obtain ⟨Fc, hΔ0, -, -, -, -, hcδle, -, hcut1, hcut01, -⟩ := hprofb (y.β t) hβt
    obtain ⟨hK0, hh1, hBW, hB7, hlog1, hc, hb, he0, he12⟩ := hchart t ht
    have hx1₀ : stripCut K₀ innerC0 (Dyn.refP ν (y.β t)) ≤ x := le_trans hcut01 hx1
    have hx2e : x ≤ Re * (1 / (y.state t).lam ρ) := le_trans hx2 (hXIg t)
    obtain ⟨hx1', hW, hyh, hylo, hyhi, hxw3, hxw5, -, hfd, hE1, hf0, hF⟩ :=
      hpoint t ht x hx1₀ hx2e
    have hx0 : 0 < x := by linarith
    have hSP := hS (y.β t) (hs_S.trans hβt) ν hνI
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
    refine ⟨(steady_even hSP hν0 x).1, hf0.le, ?_, hfd, hE1⟩
    -- `f ≤ F̄`
    obtain ⟨⟨hc1, -⟩, hmainI⟩ := hI (y.β t) (hs_I.trans hβt) ν hνI
    obtain ⟨hy, hy0⟩ := hZ (y.β t) (hs_Z.trans hβt) ν hνI
    have Fa := hA (y.β t) (hs_A.trans hβt) ν hνI _ hy hy0
    have hB₁ : chartB ρ (y.β t) (y.K t) ≥ B₁ := by
      have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right hβ0.le hlog1
      have := hs_B1.trans hβt
      linarith
    have hδge : (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≥ cδ * (y.β t) ^ (1 - (ρ : ℝ) / ((ρ : ℝ) - 1)) := hcδle
    have hlam_eq : Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2) = (y.state t).lam ρ := by
      show _ = Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)
      congr 1; ring
    have hxI : x ∈ Icc (hfiCut canonK canonK' K₀ (y.β t) ν)
        (Re / Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2)) := by
      refine ⟨hx1₀, ?_⟩
      rw [hlam_eq, ← hXI]; exact hx2e
    have hfF := hmainI (chartB ρ (y.β t) (y.K t)) hB₁ (y.h t) ⟨hhl, hhu⟩ ((Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) hδge
      (fun z => asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z)
      (fun z hz => ⟨(Fa.fpos z (by linarith [hc1, hz.1])).le, by simp⟩) x hxI
    rw [hbar t ht x hx0, hF]
    refine hfF.trans (le_of_eq ?_)
    have h1 : profEvalE ν (y.β t) x =
        Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) := by
      show Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x|) = _
      rw [abs_of_pos hx0]
    have h2 : lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x) =
        hfQ (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x -
          (calW (y.β t) + 2 * y.h t)) := by
      show lawQB ρ (chartB ρ (y.β t) (y.K t)) (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| -
          (calW (y.β t) + 2 * y.h t)) = _
      rw [abs_of_pos hx0]
      unfold lawQB hfQ
      rw [Real.rpow_natCast]
    rw [h1, h2]
    rfl
  · -- the scales
    intro t ht
    obtain ⟨Fc, -, -, -, -, -, -, hPμ, -, -, -⟩ := hprofb (y.β t) (hβge t ht)
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have hμ0 : 0 < refMu ν (y.β t) := Fc.hmu
    refine ⟨(Pstar_bounds (by linarith)).2, zero_le_one, hμ0.le, ?_⟩
    rw [one_mul]; exact hPμ
  · intro t ht
    obtain ⟨Fc, hΔ0, -, -, -, -, -, -, hcut1, hcut01, -⟩ := hprofb (y.β t) (hβge t ht)
    exact ⟨Fc.ha, Fc.hPb, hΔ0, hcut1, hcut01⟩


set_option maxHeartbeats 3200000 in
/-- **Theorem `hotfuelgradv5:theorem` for the chart of the physical solution.** Let
`1/2 ≤ ν < 1`, `ρ ≥ 2` an integer, `0 < K₋ ≤ K₊`, `M₀, N_g, N_δ, N_in` polynomials, a suppression
order `J ≥ 0`, cuts `K₁ > K₀ ≥ 20(J + 2p + 4) + 7`, radii `0 < R_g < R_e` and constants `C_* > 0`,
`C_p ≥ 0`. There are a polynomial `N` and a threshold such that for every even nonnegative
classical solution `(F, T)` and every chart trajectory of it on `[s₀, s₁]` (`ChartCtx`) with
`β(s₀)` large which satisfies the gauge `(H1)`: if, with `δ = N_δ(a)Δ`, `b_j = x(K_j)`,
`F̄ = C_*aδ²P_b^{−J}E₀^{−1}(b₀/x)^{1/2}`, `E₀ = Ee^{Q_B(y_h)}`,

* `(hotfuelgradv5:value)` `0 ≤ 𝓕 ≤ F̄` on `b₀ ≤ x ≤ R_e/λ`,
* `(hotfuelgradv5:potential)` `𝒜 = Ee^{v + Q_B(y_h + v)} ≤ C_pP_b²` on `b₀ ≤ x ≤ R_e/λ`,
* `(hotfuelgradv5:initialgradient)` `|∂_x𝓕(s₀, x)| ≤ N_in(a₀)(P₀ + a₀x)F̄(s₀, x)` on
  `(b₀, R_e/λ₀)`,

then for every `s ∈ [s₀, s₁]` and `b₁ ≤ x ≤ R_g/λ`:

* `(hotfuelgradv5:barriergradient)` `|D𝓕| + |Du| ≤ N(a)x(P_b + ax)F̄`,
* `(hotfuelgradv5:polynomial)` `|Du| ≤ N(a)δ²P_b^{−J−1}{x^{5/2} + (a/P_b)x^{7/2}}`,
* `(hotfuelgradv5:compensated)` `√E e^{Q_B(y_h)}|Du| ≤ N(a)δ²P_b^{−J}{x^{3/2} + (a/P_b)x^{5/2}}`.

Here `𝓕 = fullFuel`, `u = rawZu = 𝓕 − f`, `v = rawZv` and `D = −x∂_x`. -/
theorem hotfuelgradv5_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nin : PosPoly) {K₀ K₁ Rg Re Cst Cp J : ℝ}
    (hK₀ : 20 * (J + 2 * pExp ρ + 4) + 7 ≤ K₀) (hK₁ : K₀ < K₁) (hRg : 0 < Rg) (hRe : Rg < Re)
    (hCst : 0 < Cst) (hCp : 0 ≤ Cp) (hJ : 0 ≤ J) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧
            (y.state s).fullFuel ν ρ F x ≤
              Cst * (y.state s).a ν *
                (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
                (y.state s).P ν ^ (-J) /
                (profEvalE ν (y.β s) x *
                  Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
                √(cutPoint K₀ ((y.state s).P ν) / x)) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
            Cp * (y.state s).P ν ^ 2) →
        (∀ x ∈ Ioo (cutPoint K₀ ((y.state s₀).P ν)) (Re / (y.state s₀).lam ρ),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Nin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) *
              (Cst * (y.state s₀).a ν *
                (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 *
                (y.state s₀).P ν ^ (-J) /
                (profEvalE ν (y.β s₀) x *
                  Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) *
                √(cutPoint K₀ ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ),
          |Dyn.dilOp ((y.state s).fullFuel ν ρ F) x| + |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤
              N.eval ((y.state s).a ν) * x * ((y.state s).P ν + (y.state s).a ν * x) *
                (Cst * (y.state s).a ν *
                (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
                (y.state s).P ν ^ (-J) /
                (profEvalE ν (y.β s) x *
                  Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
                √(cutPoint K₀ ((y.state s).P ν) / x)) ∧
            |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 1) *
                (x ^ (5 / 2 : ℝ) + (y.state s).a ν / (y.state s).P ν * x ^ (7 / 2 : ℝ)) ∧
            √(profEvalE ν (y.β s) x) *
                Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) *
                |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J) *
                (x ^ (3 / 2 : ℝ) + (y.state s).a ν / (y.state s).P ν * x ^ (5 / 2 : ℝ)) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hK₀0 : 0 < K₀ := by linarith
  have hCl0 : (0 : ℝ) ≤ 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by
    have h1 : (0 : ℝ) ≤ (Nδ.deg : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (M₀.deg : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨P₀, Nabs, hN0, habs⟩ := hot_fuel_gradient_weak (ρ := (ρ : ℝ)) (ν₀ := 1 / 2) (J := J)
    (Cst := Cst) (K₀ := K₀) (K₁ := K₁) (c₀ := innerC0)
    (Cl := 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) (C₁ := 3) (Rg := Rg) (Re := Re)
    (Cp := Cp) (Nin := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k) (CR := 5) (cE := 1 / 50)
    (kin := Nin.deg) hρ2 (by norm_num) (by norm_num) le_rfl hJ hCst hK₀0 hK₁ hCl0 (by norm_num)
    hRg hRe hCp (posPoly_sum_nonneg Nin) (by norm_num) (by norm_num)
  obtain ⟨Nout, hNout⟩ := exists_posPoly_ge Nabs (Nin.deg + 1)
  obtain ⟨βstar, hβ1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nin hK₀ hK₁ hRg
    hRe hCst hJ (Cp := Cp) P₀
  refine ⟨Nout, βstar, hβ1, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hpot hinit s hs x hx
  obtain ⟨hW, hbig, hFc, hdx, hpde, hε, hval, hpotA, hinitA, href, hsc, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hpot hinit
  have hx2 : x ≤ Rg * (1 / (y.state s).lam ρ) := by rw [mul_one_div]; exact hx.2
  obtain ⟨hm1, hm2, hm3⟩ := habs (ν := ν) (ε := fun t => (y.state t).eps ν ρ) (F := fun t x => (y.state t).fullFuel ν ρ F x)
    (Ab := fun t x => (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x))) (f := fun t x => refF canonK canonK' ν (y.β t) x)
    (f1 := fun t x => refF' canonK canonK' ν (y.β t) x) hν1 hν2.le hW hbig hFc hdx hpde hε hval hpotA hinitA href
    s hs x hx.1 hx2
  obtain ⟨ha50, hP8, hΔ0, hcut1, hcut01⟩ := hfacts s hs
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have ha0 : (0 : ℝ) < refA ν (y.β s) := by linarith
  have hP0 : 0 < Dyn.refP ν (y.β s) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hx1 : stripCut K₁ innerC0 (Dyn.refP ν (y.β s)) ≤ x := hx.1
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 ≤ (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := mul_nonneg (Nδ.eval_nonneg ha0.le) hΔ0
  have hNa : Nabs * (refA ν (y.β s)) ^ (Nin.deg + 1) ≤ Nout.eval (refA ν (y.β s)) := hNout _ ha0.le
  have hNa' : Nabs * (refA ν (y.β s)) ^ Nin.deg ≤ Nout.eval (refA ν (y.β s)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hN0) hNa
    exact pow_le_pow_right₀ ha1 (Nat.le_succ _)
  have hlaw : ∀ Bq z : ℝ, lawQB ρ Bq z = QBf (ρ : ℝ) Bq z := fun Bq z => by
    unfold lawQB QBf
    rw [Real.rpow_natCast]
  have hbar0 : 0 ≤ (Cst * refA ν (y.β s) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * Dyn.refP ν (y.β s) ^ (-J) /
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (chartB ρ (y.β s) (y.K s)) ((y.state s).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β s)) / x)) := by
    have hE : 0 < profEvalE ν (y.β s) x *
        Real.exp (lawQB ρ (chartB ρ (y.β s) (y.K s)) ((y.state s).yh ν x)) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCst.le ha0.le)
      (pow_nonneg hδ0 2)) (Real.rpow_nonneg hP0.le _)) hE.le) (Real.sqrt_nonneg _)
  rw [hbar s hs x hx0] at hm1
  have hpx : 0 ≤ Dyn.refP ν (y.β s) + refA ν (y.β s) * x := add_nonneg hP0.le (mul_nonneg ha0.le hx0.le)
  refine ⟨?_, ?_, ?_⟩
  · show |-(x * deriv (fun x => (y.state s).fullFuel ν ρ F x) x)| +
        |-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)| ≤
      Nout.eval (refA ν (y.β s)) * x * (Dyn.refP ν (y.β s) + refA ν (y.β s) * x) * (Cst * refA ν (y.β s) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * Dyn.refP ν (y.β s) ^ (-J) /
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (chartB ρ (y.β s) (y.K s)) ((y.state s).yh ν x))) *
          √(cutPoint K₀ (Dyn.refP ν (y.β s)) / x))
    rw [abs_neg, abs_neg]
    refine hm1.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNa' hx0.le) hpx) hbar0
  · show |-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)| ≤
      Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 1) *
        (x ^ (5 / 2 : ℝ) + refA ν (y.β s) / Dyn.refP ν (y.β s) * x ^ (7 / 2 : ℝ))
    rw [abs_neg]
    refine hm2.trans ?_
    have hbr : 0 ≤ x ^ (5 / 2 : ℝ) + refA ν (y.β s) / Dyn.refP ν (y.β s) * x ^ (7 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg hx0.le _)
        (mul_nonneg (div_nonneg ha0.le hP0.le) (Real.rpow_nonneg hx0.le _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNa (pow_nonneg hδ0 2)) (Real.rpow_nonneg hP0.le _)) hbr
  · have hyheq : (y.state s).yh ν x = refW canonK canonK' ν (y.β s) x - (calW (y.β s) + 2 * y.h s) := rfl
    show √(Real.exp (refW canonK canonK' ν (y.β s) x)) *
        Real.exp (lawQB ρ (chartB ρ (y.β s) (y.K s)) ((y.state s).yh ν x)) *
        |-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)| ≤
      Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J) *
        (x ^ (3 / 2 : ℝ) + refA ν (y.β s) / Dyn.refP ν (y.β s) * x ^ (5 / 2 : ℝ))
    rw [abs_neg, hyheq, hlaw]
    refine hm3.trans ?_
    have hbr : 0 ≤ x ^ (3 / 2 : ℝ) + refA ν (y.β s) / Dyn.refP ν (y.β s) * x ^ (5 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg hx0.le _)
        (mul_nonneg (div_nonneg ha0.le hP0.le) (Real.rpow_nonneg hx0.le _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNa (pow_nonneg hδ0 2)) (Real.rpow_nonneg hP0.le _)) hbr

set_option maxHeartbeats 3200000 in
/-- **Corollary `hotfuelgradv5:gaussian` for the chart of the physical solution.** Under the
hypotheses of `hotfuelgradv5_chart`, on `ℋ = [b₁, R_g/λ]` and for every `s ∈ [s₀, s₁]`:
`‖Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P_b^{−J−3/2}` (`hotfuelgradv5:common`),
`∫_ℋ m_ν|Du| ≤ N(a)δ²P_b^{−J−1−L}` and `≤ N(a)δ²P_b^{−J−1}μ` (`hotfuelgradv5:naturalmass`),
`‖Du‖_{L²(m_ν;ℋ)} ≤ N(a)δ²P_b^{−J−1−L/2}` and `≤ N(a)δ²P_b^{−J−1}√μ`
(`hotfuelgradv5:naturalnorm`), and `‖√Ee^{Q_B(y_h)}Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P_b^{−J−1/2}`
(`hotfuelgradv5:boostnorm`); `m₁ = e^{−ax²/2}`, `m_ν = e^{−ax²/(2ν)}`, `L = 1/ν`. -/
theorem hotfuelgaussv5_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nin : PosPoly) {K₀ K₁ Rg Re Cst Cp J : ℝ}
    (hK₀ : 20 * (J + 2 * pExp ρ + 4) + 7 ≤ K₀) (hK₁ : K₀ < K₁) (hRg : 0 < Rg) (hRe : Rg < Re)
    (hCst : 0 < Cst) (hCp : 0 ≤ Cp) (hJ : 0 ≤ J) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧
            (y.state s).fullFuel ν ρ F x ≤
              Cst * (y.state s).a ν *
                (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
                (y.state s).P ν ^ (-J) /
                (profEvalE ν (y.β s) x *
                  Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
                √(cutPoint K₀ ((y.state s).P ν) / x)) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint K₀ ((y.state s).P ν)) (Re / (y.state s).lam ρ),
          profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x +
              lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
            Cp * (y.state s).P ν ^ 2) →
        (∀ x ∈ Ioo (cutPoint K₀ ((y.state s₀).P ν)) (Re / (y.state s₀).lam ρ),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Nin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) *
              (Cst * (y.state s₀).a ν *
                (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 *
                (y.state s₀).P ν ^ (-J) /
                (profEvalE ν (y.β s₀) x *
                  Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) *
                √(cutPoint K₀ ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁,
          √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gw ((y.state s).a ν) x) ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 3 / 2) ∧
            (∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| * gwNu ((y.state s).a ν) ν x) ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 1 - ν⁻¹) ∧
            (∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| * gwNu ((y.state s).a ν) ν x) ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 1) * (y.state s).mu ν ∧
            √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gwNu ((y.state s).a ν) ν x) ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 1 - ν⁻¹ / 2) ∧
            √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gwNu ((y.state s).a ν) ν x) ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 1) *
                √((y.state s).mu ν) ∧
            √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (√(profEvalE ν (y.β s) x) *
                Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) * Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 *
                  gw ((y.state s).a ν) x) ≤
              N.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-J - 1 / 2) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hK₀0 : 0 < K₀ := by linarith
  have hCl0 : (0 : ℝ) ≤ 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by
    have h1 : (0 : ℝ) ≤ (Nδ.deg : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (M₀.deg : ℝ) := Nat.cast_nonneg _
    linarith
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
  have hL2 : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]
    linarith
  obtain ⟨P₀, Nabs, hN0, habs⟩ := hot_fuel_gaussian_weak (ρ := (ρ : ℝ)) (ν₀ := 1 / 2) (J := J)
    (Cst := Cst) (K₀ := K₀) (K₁ := K₁) (c₀ := innerC0)
    (Cl := 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) (C₁ := 3) (Rg := Rg) (Re := Re)
    (Cp := Cp) (Nin := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k) (CR := 5) (cE := 1 / 50)
    (L := ν⁻¹) (cP := 4) (kin := Nin.deg) hρ2 (by norm_num) (by norm_num) le_rfl hJ hCst hK₀0
    hK₁ hCl0 (by norm_num) hRg hRe hCp (posPoly_sum_nonneg Nin) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  obtain ⟨Nout, hNout⟩ := exists_posPoly_ge (2 * Nabs) (Nin.deg + 2)
  obtain ⟨βstar, hβ1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nin hK₀ hK₁ hRg
    hRe hCst hJ (Cp := Cp) P₀
  refine ⟨Nout, βstar, hβ1, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hpot hinit s hs
  obtain ⟨hW, hbig, hFc, hdx, hpde, hε, hval, hpotA, hinitA, href, hsc, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hpot hinit
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := habs (ν := ν) (ε := fun t => (y.state t).eps ν ρ)
    (F := fun t x => (y.state t).fullFuel ν ρ F x) (Ab := fun t x => (Real.exp (refW canonK canonK' ν (y.β t) x) * rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x)))
    (f := fun t x => refF canonK canonK' ν (y.β t) x) (f1 := fun t x => refF' canonK canonK' ν (y.β t) x)
    (N' := fun _ => (1 : ℝ)) (μ := fun t => refMu ν (y.β t)) hν1 hν2.le hW hbig hFc hdx hpde hε
    hval hpotA hinitA href hsc s hs
  obtain ⟨ha50, hP8, hΔ0, hcut1, hcut01⟩ := hfacts s hs
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have ha0 : (0 : ℝ) < refA ν (y.β s) := by linarith
  have hP0 : 0 < Dyn.refP ν (y.β s) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hδ0 : 0 ≤ (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := mul_nonneg (Nδ.eval_nonneg ha0.le) hΔ0
  have hδ2 : 0 ≤ (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 := pow_nonneg hδ0 2
  have hμ0 : 0 ≤ refMu ν (y.β s) := (hsc s hs).2.2.1
  have hlaw : ∀ Bq z : ℝ, lawQB ρ Bq z = QBf (ρ : ℝ) Bq z := fun Bq z => by
    unfold lawQB QBf
    rw [Real.rpow_natCast]
  have hset : Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ) = Icc (stripCut K₁ innerC0 (Dyn.refP ν (y.β s))) (Rg * (1 / (y.state s).lam ρ)) := by
    rw [mul_one_div]; rfl
  have hgw : ∀ x : ℝ, gwNu (refA ν (y.β s)) ν x = gw (ν⁻¹ * refA ν (y.β s)) x := fun x => by
    unfold gwNu gw
    congr 1
    ring
  -- polynomial domination
  have hpow : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      Nabs * (refA ν (y.β s)) ^ (Nin.deg + 1) * (1 + refA ν (y.β s)) ^ θ ≤ Nout.eval (refA ν (y.β s)) := by
    intro θ hθ0 hθ1
    have h1 : (1 + refA ν (y.β s)) ^ θ ≤ (1 + refA ν (y.β s)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
    rw [Real.rpow_one] at h1
    have h2 : (1 + refA ν (y.β s)) ^ θ ≤ 2 * refA ν (y.β s) := by linarith
    have h3 := hNout (refA ν (y.β s)) ha0.le
    calc Nabs * (refA ν (y.β s)) ^ (Nin.deg + 1) * (1 + refA ν (y.β s)) ^ θ
        ≤ Nabs * (refA ν (y.β s)) ^ (Nin.deg + 1) * (2 * refA ν (y.β s)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hN0 (pow_nonneg ha0.le _))
      _ = 2 * Nabs * (refA ν (y.β s)) ^ (Nin.deg + 2) := by ring
      _ ≤ Nout.eval (refA ν (y.β s)) := h3
  have hf1 : (fun x => (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gw (refA ν (y.β s)) x) =
      fun x => (x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x) ^ 2 * gw (refA ν (y.β s)) x := by
    funext x
    show (-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)) ^ 2 * _ = _
    ring
  have hf2 : (fun x => |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| * gwNu (refA ν (y.β s)) ν x) =
      fun x => |(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)| * gw (ν⁻¹ * refA ν (y.β s)) x := by
    funext x
    rw [hgw]
    show |-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)| * _ = _
    rw [abs_neg]
  have hf3 : (fun x => (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gwNu (refA ν (y.β s)) ν x) =
      fun x => (x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x) ^ 2 * gw (ν⁻¹ * refA ν (y.β s)) x := by
    funext x
    rw [hgw]
    show (-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)) ^ 2 * _ = _
    ring
  have hf4 : (fun x => (√(profEvalE ν (y.β s) x) *
        Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) * Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 *
          gw (refA ν (y.β s)) x) =
      fun x => (√(Real.exp (refW canonK canonK' ν (y.β s) x)) *
        Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β s) (y.K s)) (refW canonK canonK' ν (y.β s) x - (calW (y.β s) + 2 * y.h s))) * (x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x)) ^ 2 *
          gw (refA ν (y.β s)) x := by
    funext x
    have hyheq : (y.state s).yh ν x = refW canonK canonK' ν (y.β s) x - (calW (y.β s) + 2 * y.h s) := rfl
    show (√(Real.exp (refW canonK canonK' ν (y.β s) x)) *
        Real.exp (lawQB ρ (chartB ρ (y.β s) (y.K s)) ((y.state s).yh ν x)) *
        (-(x * deriv (fun z => (y.state s).fullFuel ν ρ F z - refF canonK canonK' ν (y.β s) z) x))) ^ 2 * _ = _
    rw [hyheq, hlaw]
    ring
  show √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gw (refA ν (y.β s)) x) ≤
        Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 3 / 2) ∧
      (∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| * gwNu (refA ν (y.β s)) ν x) ≤
        Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 1 - ν⁻¹) ∧
      (∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| * gwNu (refA ν (y.β s)) ν x) ≤
        Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 1) * refMu ν (y.β s) ∧
      √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gwNu (refA ν (y.β s)) ν x) ≤
        Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 1 - ν⁻¹ / 2) ∧
      √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 * gwNu (refA ν (y.β s)) ν x) ≤
        Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 1) * √(refMu ν (y.β s)) ∧
      √(∫ x in Icc (cutPoint K₁ ((y.state s).P ν)) (Rg / (y.state s).lam ρ), (√(profEvalE ν (y.β s) x) *
          Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)) * Dyn.dilOp ((y.state s).rawZu ν ρ F) x) ^ 2 *
            gw (refA ν (y.β s)) x) ≤
        Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 * (Dyn.refP ν (y.β s)) ^ (-J - 1 / 2)
  rw [hset, hf1, hf2, hf3, hf4]
  have hP1 : ∀ e : ℝ, 0 ≤ (Dyn.refP ν (y.β s)) ^ e := fun e => Real.rpow_nonneg hP0.le _
  refine ⟨g1.trans ?_, g2.trans ?_, g3.trans ?_, g4.trans ?_, g5.trans ?_, g6.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ (by norm_num) (by norm_num)) hδ2) (hP1 _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ (by linarith) (by linarith)) hδ2) (hP1 _)
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ (by linarith) (by linarith)) hδ2) (hP1 _)) hμ0
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ (by linarith) (by linarith)) hδ2) (hP1 _)
  · rw [Real.sqrt_one, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ (by linarith) (by linarith)) hδ2) (hP1 _)) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ (by norm_num) (by norm_num)) hδ2) (hP1 _)

end ThermoBlowup.DynCold
