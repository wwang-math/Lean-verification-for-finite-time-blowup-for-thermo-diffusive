/-
Copyright (c) 2026. All rights reserved.

# Lemma `centralspacev4:hot`: Uniform hot control of an actual central column

Establishes the complete statement of Lemma `centralspacev4:hot` (`centralspacev4:hotboundary`,
`centralspacev4:hotpoint`, `centralspacev4:hottempderivative`, and arbitrarily small inverse-`P`
Gaussian-weighted hot fuel, derivative, and reaction moments of every fixed polynomial order `q ≥ 0`)
for BOTH normalized real central columns `φ_s` and `φ_amp` of the constructed family (`hF : ColdFamily K K'`).

Proof structure (following `paper.txt` lines 10820–10968):
1. **Real coupled ODE & Gaussian tail integral engine**:
   - `ouRep_re_of_star` / `real_coupled_ode`: extracts real `C²` classical solutions `(u, v)` on `(0, ∞)`
     from any real coupled eigenpair `(w, lam)`.
   - `gw_poly_tail_le`: elementary Gaussian-tail inequality
     `∫_x^∞ gw d y * (1 + y)^q dy ≤ (2 / (d x)) * gw d x * (1 + x)^q` whenever `2 q ≤ d x (1 + x)`.
   - `zero_flux_repr_of_ode`: polynomial growth implies `gw d x * w'(x) → 0` and the exact zero-flux
     representation `gw d x * w'(x) = -∫_x^∞ gw d y * g(y) dy`.
2. **Hot boundary decay (`centralspacev4:hotboundary`)**:
   - On `[0, 3]`, `norm_ouRep_le_of_norm_form` and `exp (a / 2) ≤ 120 P` bound `|u|, |v| ≤ N(a) P^5`.
   - On `[s, 3]` (`s = x(20 log P)`), `E ≥ P²/6400` and `E f ≤ 40 P² e^{-P(x-s)/200}`, so scalar
     comparison (`ODEComparison.interval_comparison`) against `M (e^{-P(x-s)/200} + e^{-P(3-x)/200})`
     gives `|u(x_h)| ≤ N(a) P^{-H₁}`, `f(x_h) ≤ P^{-H₁-4}`, `|v(x_h)| ≤ N(a)` at `x_h = x(K_h log P)`.
3. **Infinite-interval cooperative comparison on `[x_h, ∞)`**:
   - Using `HotTail.htail_comparison`, `AmpFamily.{ft_operator_identity, quarter_power_derivs,
     ft_lower_bound, gauss_super_coeff}`, `ObstructionFamily.family_hot_asymptotics` (positive
     algebraic lower bound on `f(x)` at infinity), and `CoopComparison.coop_comparison` against
     `Q₀ + ε Q_G` on `[x_h, T]` (`T → ∞`, then `ε ↓ 0`), proves
     `|v(x)| ≤ N(a) (1 + x)^{1/4}` and `|u(x)| ≤ N(a) P^{-H₁} (1 + x)^{1/2}` for all `x ≥ x_h`.
4. **Zero-flux derivative bounds (`centralspacev4:hotpoint`, `centralspacev4:hottempderivative`) &
   polynomial-order Gaussian moments**:
   - Applying `zero_flux_repr_of_ode` and `gw_poly_tail_le` gives
     `|u'(x)| ≤ N(a) P^{-H} (1 + x)^{-1/2}` and `|v'(x)| ≤ N(a) (|lam| + P^{-H}) (1 + x)^{-1/2}`
     for `x ≥ x_h`, plus arbitrarily small `P^{-H}` bounds on all Gaussian-weighted hot fuel,
     derivative, and reaction moments of any fixed order `q ≥ 0`.
-/
import ThermoBlowup.CentralSp5
import ThermoBlowup.CoopComparison
import ThermoBlowup.ODEComparison
import ThermoBlowup.TailGrowth
import ThermoBlowup.HotTail
import ThermoBlowup.AmpFamily
import ThermoBlowup.HotTailAsymptotics
import ThermoBlowup.ActualB2

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.CentralSp

section HotEngine

/-! ### Section 1: Real coupled ODE, Gaussian tail inequality, and zero-flux representation -/

/-- A self-conjugate `ouDomain` element has real `ouRep` on `[0, ∞)` and real `ouRepD` on `(0, ∞)`. -/
lemma ouRep_re_of_star {a : ℝ} (ha : 0 < a) (u : ouDomain ha)
    (hu : star (u : Lp ℂ 2 (ouMeasure a)) = (u : Lp ℂ 2 (ouMeasure a))) :
    (∀ x ≥ 0, ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x =
      (((ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) ∧
      ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ = |(ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x).re|) ∧
    (∀ x > 0, HasDerivAt (fun t => (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t).re)
      (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re x ∧
      ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x =
        (((ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) ∧
      ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x‖ = |(ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re|) := by
  have hdom := ouRep_domain ha u
  have hre : ∀ x ≥ 0, ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x =
      (((ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) := by
    intro x hx
    have h := ouRep_star ha (mem_formDomain_of_ouDomain ha u) hx
    rw [hu] at h
    exact (Complex.conj_eq_iff_re.mp h.symm).symm
  refine ⟨fun x hx => ⟨hre x hx, ?_⟩, fun x hx => ?_⟩
  · conv_lhs => rw [hre x hx]
    rw [Complex.norm_real, Real.norm_eq_abs]
  · have hd := hdom.2.2.1 x hx
    have hd_re : HasDerivAt (fun t => (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t).re)
        (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    have hd_im : HasDerivAt (fun t => (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t).im)
        (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
    have him0 : (fun t => (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [hre t ht.le, Complex.ofReal_im]
    have hd_im0 : (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).im = 0 := by
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x (0 : ℝ)
      exact hd_im.unique (h0.congr_of_eventuallyEq him0)
    have hDre : ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x =
        (((ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hd_im0])
    refine ⟨hd_re, hDre, ?_⟩
    conv_lhs => rw [hDre]
    rw [Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 800000 in
/-- Real classical coupled ODE on `(0, ∞)` for a real eigenvector `(w, lam)` of `coupledOp`. -/
lemma real_coupled_ode {a ν lam : ℝ} (Pr : CoupledProfile) (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (w : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (heig : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) w =
      (lam : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) :
    let u : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    (∀ x > 0, HasDerivAt u (u' x) x ∧
      HasDerivAt u' ((a * x * u' x + (Pr.E x + lam - Pr.μ) * u x + Pr.F x * v x) / ν) x) ∧
    (∀ x > 0, HasDerivAt v (v' x) x ∧
      HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x) x) := by
  have hν0 : 0 < ν := by linarith
  set w1 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp w.2).1⟩
  set w2 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp w.2).2⟩
  have hst1 : star (w1 : Lp ℂ 2 (ouMeasure a)) = (w1 : Lp ℂ 2 (ouMeasure a)) :=
    congrArg Prod.fst hstar
  have hst2 : star (w2 : Lp ℂ 2 (ouMeasure a)) = (w2 : Lp ℂ 2 (ouMeasure a)) :=
    congrArg Prod.snd hstar
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha w1 hst1
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha w2 hst2
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous Pr.Bm.f := hPFc.neg
  have hCc : Continuous (Pr.Cm hν0).f := continuous_const.mul hPEc
  have hRc : Continuous (Pr.Rm hν0).f := continuous_const.mul hPFc
  refine ⟨fun x hx => ⟨(h1_d x hx).1, ?_⟩, fun x hx => ⟨(h2_d x hx).1, ?_⟩⟩
  · have hcf := coupled_fuel_classical ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) hVc hBc w
      heig hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcf
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have h1d := (h1_d x hx).2.1
    have h10 := (h1_0 x hx.le).1
    have h20 := (h2_0 x hx.le).1
    have hV : Pr.Vm.f x = Pr.μ - Pr.E x := rfl
    have hB : Pr.Bm.f x = -Pr.F x := rfl
    change (((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x +
      ((lam : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
        (Pr.Bm.f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x) -
      (Pr.Vm.f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x))).re = _
    rw [h1d, h10, h20, hV, hB]
    have hprod : ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) *
        (((ouRepD ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) +
        ((lam : ℂ) * (((ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) -
          ((-Pr.F x : ℝ) : ℂ) * (((ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ)) -
        ((Pr.μ - Pr.E x : ℝ) : ℂ) *
          (((ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ))) =
        ((((a * x * (ouRepD ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re +
          (Pr.E x + lam - Pr.μ) * (ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re +
          Pr.F x * (ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re) / ν : ℝ) : ℂ)) := by
      push_cast
      have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
      field_simp [hνc]; ring
    rw [hprod, Complex.ofReal_re]; rfl
  · have hct := coupled_thermal_classical ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) hCc hRc w
      heig hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hct
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have h2d := (h2_d x hx).2.1
    have h10 := (h1_0 x hx.le).1
    have h20 := (h2_0 x hx.le).1
    have hC : (Pr.Cm hν0).f x = ν⁻¹ * Pr.E x := rfl
    have hR : (Pr.Rm hν0).f x = ν⁻¹ * Pr.F x := rfl
    change (((a * x : ℝ) : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x +
      ((lam : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x -
        ((Pr.Cm hν0).f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
        ((Pr.Rm hν0).f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x)).re = _
    rw [h2d, h10, h20, hC, hR]
    have hprod : (((a * x : ℝ) : ℂ) *
        (((ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) +
        ((lam : ℂ) * (((ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) -
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * (((ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) -
          ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * (((ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ))) =
        (((a * x * (ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re +
          (lam - ν⁻¹ * Pr.F x) * (ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re -
          ν⁻¹ * Pr.E x * (ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hprod, Complex.ofReal_re]; rfl

/-- **Elementary Gaussian-tail inequality** (`paper.txt` lines 10958–10960):
for ANY `q : ℝ`, `d > 0`, `x > 0` with `2 * q ≤ d * x * (1 + x)`,
`∫_x^∞ gw d y * (1 + y)^q dy ≤ (2 / (d * x)) * gw d x * (1 + x)^q`. -/
theorem gw_poly_tail_le {d x q : ℝ} (hd : 0 < d) (hx : 0 < x) (hdx : 2 * q ≤ d * x * (1 + x)) :
    IntegrableOn (fun y => gw d y * (1 + y) ^ q) (Ioi x) ∧
    ∫ y in Ioi x, gw d y * (1 + y) ^ q ≤ 2 / (d * x) * gw d x * (1 + x) ^ q := by
  -- Antiderivative `G(y) = -(gw d y * (1 + y)^q / (d * y))`
  set G : ℝ → ℝ := fun y => -(gw d y * (1 + y) ^ q / (d * y))
  set g : ℝ → ℝ := fun y => gw d y * (1 + y) ^ q *
    (1 - q / (d * y * (1 + y)) + 1 / (d * y ^ 2))
  have hG' : ∀ y ≥ x, HasDerivAt G (g y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx hy
    have h1y : 0 < 1 + y := by linarith
    have hdy : d * y ≠ 0 := (mul_pos hd hy0).ne'
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ q) (q * (1 + y) ^ (q - 1)) y := by
      have hb : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id' y).const_add 1
      simpa [mul_one] using hb.rpow_const (p := q) (Or.inl h1y.ne')
    have h2 : HasDerivAt (fun t : ℝ => d * t) d y := by
      simpa [mul_one] using (hasDerivAt_id' y).const_mul d
    have h3 := (((hasDerivAt_gw d y).mul h1).div h2 hdy).neg
    refine h3.congr_deriv ?_
    have hrpow : (1 + y) ^ (q - 1) = (1 + y) ^ q / (1 + y) := rpow_sub_one h1y.ne' q
    rw [hrpow]
    simp only [Pi.mul_apply, g]
    field_simp [hd.ne', hy0.ne', h1y.ne']
    ring
  have hbr_ge : ∀ y ≥ x, (1 / 2 : ℝ) ≤ 1 - q / (d * y * (1 + y)) + 1 / (d * y ^ 2) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx hy
    have h1y : 0 < 1 + y := by linarith
    have hdy_ge : d * x * (1 + x) ≤ d * y * (1 + y) := by
      have h1 : d * x ≤ d * y := mul_le_mul_of_nonneg_left hy hd.le
      exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    have hq_le : q / (d * y * (1 + y)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpos2 : 0 ≤ 1 / (d * y ^ 2) := by positivity
    linarith
  have hbr_le : ∀ y ≥ x, 1 - q / (d * y * (1 + y)) + 1 / (d * y ^ 2) ≤
      1 + |q| / (d * x * (1 + x)) + 1 / (d * x ^ 2) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx hy
    have h1y : 0 < 1 + y := by linarith
    have hdy_ge : d * x * (1 + x) ≤ d * y * (1 + y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy hd.le) (by linarith) (by linarith) (by positivity)
    have h1 : -q / (d * y * (1 + y)) ≤ |q| / (d * x * (1 + x)) := by
      calc -q / (d * y * (1 + y)) ≤ |q| / (d * y * (1 + y)) :=
            div_le_div_of_nonneg_right (neg_le_abs q) (by positivity)
        _ ≤ |q| / (d * x * (1 + x)) :=
            div_le_div_of_nonneg_left (abs_nonneg q) (by positivity) hdy_ge
    have h2 : 1 / (d * y ^ 2) ≤ 1 / (d * x ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hy 2) hd.le)
    rw [neg_div] at h1
    linarith
  have hI_poly : IntegrableOn (fun y => gw d y * (1 + y) ^ q) (Ioi x) := by
    have hbase : IntegrableOn (fun y => (1 + y) ^ (max q 0) * gw d y) (Ioi x) :=
      (integrableOn_poly_gw' (le_max_right q 0) hd).mono_set (Ioi_subset_Ioi hx.le)
    refine Integrable.mono' hbase ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (continuous_gw d).continuousOn.mul ?_
      intro y hy
      have h1y : (0 : ℝ) < 1 + y := by linarith [lt_trans hx hy]
      exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1y.ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h1y : 1 ≤ 1 + y := by linarith [lt_trans hx hy]
      have hg0 := gw_pos d y
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hg0 (rpow_pos_of_pos (by linarith) q))]
      have hp : (1 + y) ^ q ≤ (1 + y) ^ (max q 0) :=
        rpow_le_rpow_of_exponent_le h1y (le_max_left q 0)
      calc gw d y * (1 + y) ^ q ≤ gw d y * (1 + y) ^ (max q 0) :=
            mul_le_mul_of_nonneg_left hp hg0.le
        _ = (1 + y) ^ (max q 0) * gw d y := mul_comm _ _
  have hIg : IntegrableOn g (Ioi x) := by
    set M := 1 + |q| / (d * x * (1 + x)) + 1 / (d * x ^ 2)
    refine Integrable.mono' (hI_poly.const_mul M) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have h1 : ContinuousOn (fun y => gw d y * (1 + y) ^ q) (Ioi x) := by
        refine (continuous_gw d).continuousOn.mul ?_
        intro y hy
        have h1y : (0 : ℝ) < 1 + y := by linarith [lt_trans hx hy]
        exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1y.ne')).continuousWithinAt
      have h2 : ContinuousOn (fun y => 1 - q / (d * y * (1 + y)) + 1 / (d * y ^ 2)) (Ioi x) := by
        intro y hy
        have hy0 : 0 < y := lt_trans hx hy
        have h1y : 0 < 1 + y := by linarith
        refine (continuousAt_const.sub (continuousAt_const.div
          ((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.add continuousAt_id))
          (by positivity : 0 < d * y * (1 + y)).ne')).add (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity : 0 < d * y ^ 2).ne') |>.continuousWithinAt
      exact h1.mul h2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h1y : 0 < 1 + y := by linarith [lt_trans hx hy]
      have hpos : 0 < gw d y * (1 + y) ^ q := mul_pos (gw_pos d y) (rpow_pos_of_pos h1y q)
      have hb1 := hbr_ge y hy.le
      have hb2 := hbr_le y hy.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos.le (by linarith))]
      calc gw d y * (1 + y) ^ q * (1 - q / (d * y * (1 + y)) + 1 / (d * y ^ 2))
          ≤ gw d y * (1 + y) ^ q * M := mul_le_mul_of_nonneg_left hb2 hpos.le
        _ = M * (gw d y * (1 + y) ^ q) := mul_comm _ _
  -- `G(y) → 0` as `y → ∞`
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have hdom : Tendsto (fun y : ℝ => (1 / (d * x)) * ((1 + y) ^ (max q 0) * exp (-(d / 2) * y)))
        atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (max q 0) (d / 2) (by positivity)
      have h2 : Tendsto (fun y : ℝ => (1 + y) ^ (max q 0) * exp (-(d / 2) * (1 + y)))
          atTop (𝓝 0) := h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      have h3 := (h2.const_mul (exp (d / 2))).const_mul (1 / (d * x))
      simp only [mul_zero] at h3
      refine h3.congr fun y => ?_
      have he : exp (d / 2) * exp (-(d / 2) * (1 + y)) = exp (-(d / 2) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 1 / (d * x) * (exp (d / 2) * ((1 + y) ^ max q 0 * exp (-(d / 2) * (1 + y))))
          = 1 / (d * x) * ((1 + y) ^ max q 0 * (exp (d / 2) * exp (-(d / 2) * (1 + y)))) := by ring
        _ = 1 / (d * x) * ((1 + y) ^ max q 0 * exp (-(d / 2) * y)) := by rw [he]
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max x 1)] with y hy
    have hyx : x ≤ y := le_trans (le_max_left _ _) hy
    have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
    have hy0 : 0 < y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (gw_pos d y),
      abs_of_pos (rpow_pos_of_pos (by linarith) q), abs_of_pos (by positivity : 0 < d * y)]
    have hgw_le : gw d y ≤ exp (-(d / 2) * y) := by
      unfold gw
      apply Real.exp_le_exp.mpr
      have : y ≤ y ^ 2 := by nlinarith
      nlinarith
    have hrpow_le : (1 + y) ^ q ≤ (1 + y) ^ (max q 0) :=
      rpow_le_rpow_of_exponent_le h1y (le_max_left q 0)
    have hdiv_le : gw d y * (1 + y) ^ q / (d * y) ≤ gw d y * (1 + y) ^ q / (d * x) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (gw_pos d y).le (rpow_pos_of_pos (by linarith) q).le)
        (mul_pos hd hx)
        (mul_le_mul_of_nonneg_left hyx hd.le)
    calc gw d y * (1 + y) ^ q / (d * y) ≤ gw d y * (1 + y) ^ q / (d * x) := hdiv_le
      _ = 1 / (d * x) * ((1 + y) ^ q * gw d y) := by ring
      _ ≤ 1 / (d * x) * ((1 + y) ^ max q 0 * exp (-(d / 2) * y)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hrpow_le hgw_le (gw_pos d y).le (rpow_nonneg (by linarith) _)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hG' x le_rfl).continuousAt.continuousWithinAt
    (fun y hy => hG' y (le_of_lt hy)) hIg hGlim
  have hmono : ∫ y in Ioi x, (1 / 2 : ℝ) * (gw d y * (1 + y) ^ q) ≤ ∫ y in Ioi x, g y := by
    refine setIntegral_mono_on (hI_poly.const_mul (1 / 2)) hIg measurableSet_Ioi fun y hy => ?_
    have h1y : 0 < 1 + y := by linarith [lt_trans hx hy]
    have hpos : 0 < gw d y * (1 + y) ^ q := mul_pos (gw_pos d y) (rpow_pos_of_pos h1y q)
    have hb := hbr_ge y hy.le
    dsimp only [g]
    nlinarith
  rw [integral_const_mul, hFTC, zero_sub] at hmono
  simp only [G, neg_neg] at hmono
  refine ⟨hI_poly, ?_⟩
  have heq : 2 / (d * x) * gw d x * (1 + x) ^ q = 2 * (gw d x * (1 + x) ^ q / (d * x)) := by ring
  linarith

/-- **Zero-flux integral representation on `[R, ∞)`** for any `C²` solution of
`w'' - d x w' = g` with `|w(x)| ≤ C √(1 + x)` and `|g(x)| ≤ K (1 + x)^q` (`q ≥ 0`, `R ≥ 1`):
`gw d x * w'(x) → 0` and `gw d x * w'(x) = -∫_x^∞ gw d y * g(y) dy` for all `x ≥ R`. -/
theorem zero_flux_repr_of_ode {d R C K q : ℝ} {w w' g : ℝ → ℝ}
    (hd : 0 < d) (hR : 1 ≤ R) (hC : 0 ≤ C) (_hK : 0 ≤ K) (hq : 0 ≤ q)
    (hw1 : ∀ x ≥ R, HasDerivAt w (w' x) x)
    (hw2 : ∀ x ≥ R, HasDerivAt w' (d * x * w' x + g x) x)
    (hgc : ContinuousOn g (Ici R))
    (hwb : ∀ x ≥ R, |w x| ≤ C * (1 + x) ^ (1 / 2 : ℝ))
    (hgb : ∀ x ≥ R, |g x| ≤ K * (1 + x) ^ q) :
    Tendsto (fun x => gw d x * w' x) atTop (𝓝 0) ∧
    ∀ x ≥ R, IntegrableOn (fun y => gw d y * g y) (Ioi x) ∧
      gw d x * w' x = -∫ y in Ioi x, gw d y * g y := by
  have hF' : ∀ x ≥ R, HasDerivAt (fun t => gw d t * w' t) (gw d x * g x) x := by
    intro x hx
    refine ((hasDerivAt_gw d x).mul (hw2 x hx)).congr_deriv ?_
    ring
  have hint_R : IntegrableOn (fun y => gw d y * g y) (Ioi R) := by
    have hI : IntegrableOn (fun y : ℝ => (1 + y) ^ q * gw d y) (Ioi R) :=
      (integrableOn_poly_gw' hq hd).mono_set (Ioi_subset_Ioi (by linarith))
    refine Integrable.mono' (hI.const_mul K) ?_ ?_
    · exact ((continuous_gw d).continuousOn.mul (hgc.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos d y)]
      calc gw d y * |g y| ≤ gw d y * (K * (1 + y) ^ q) :=
            mul_le_mul_of_nonneg_left (hgb y hy.le) (gw_pos d y).le
        _ = K * ((1 + y) ^ q * gw d y) := by ring
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx => hF' x (le_of_lt hx)) hint_R
  set ℓ := limUnder atTop (fun x => gw d x * w' x) with hℓ
  have hgw1 : ∀ x, gw d x ≤ 1 := fun x => by
    unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  have hsqrt : ∀ x ≥ R, |w x| ≤ (2 * C) * √x := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hR hx
    have h1x : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 * √x := by
      rw [Real.sqrt_eq_rpow]
      calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 * x) ^ (1 / 2 : ℝ) :=
            rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := mul_rpow (by norm_num) (by linarith)
        _ = 2 * x ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = √4 from (Real.sqrt_eq_rpow 4).symm,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc |w x| ≤ C * (1 + x) ^ (1 / 2 : ℝ) := hwb x hx
      _ ≤ C * (2 * √x) := mul_le_mul_of_nonneg_left h1x hC
      _ = 2 * C * √x := by ring
  have hℓ0 : ℓ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by linarith : ℓ < ℓ / 2)))
      set X := max X₀ R
      refine linear_vs_sqrt (w := fun x => -w x) (w' := fun x => -w' x) (X := X)
        (c := -(ℓ / 2)) (C := 2 * C) (by positivity) (by linarith)
        (fun x hx => (hw1 x (le_trans (le_max_right _ _) hx)).neg) ?_ ?_
      · intro x hx
        have h1 : gw d x * w' x < ℓ / 2 := hX₀ x (le_trans (le_max_left _ _) hx)
        have hg0 := gw_pos d x
        have h2 : w' x < ℓ / 2 / gw d x := by rw [lt_div_iff₀ hg0]; linarith
        have h3 : ℓ / 2 / gw d x ≤ ℓ / 2 := by rw [div_le_iff₀ hg0]; nlinarith [hgw1 x]
        linarith
      · intro x hx
        show |-w x| ≤ 2 * C * √x
        rw [abs_neg]
        exact hsqrt x (le_trans (le_max_right _ _) hx)
    · obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith : ℓ / 2 < ℓ)))
      set X := max X₀ R
      refine linear_vs_sqrt (w := w) (w' := w') (X := X)
        (c := ℓ / 2) (C := 2 * C) (by positivity) (by linarith)
        (fun x hx => hw1 x (le_trans (le_max_right _ _) hx)) ?_ ?_
      · intro x hx
        have h1 : ℓ / 2 < gw d x * w' x := hX₀ x (le_trans (le_max_left _ _) hx)
        have hg0 := gw_pos d x
        have h2 : ℓ / 2 / gw d x < w' x := by rw [div_lt_iff₀ hg0]; linarith
        have h3 : ℓ / 2 ≤ ℓ / 2 / gw d x := by rw [le_div_iff₀ hg0]; nlinarith [hgw1 x]
        linarith
      · intro x hx
        exact hsqrt x (le_trans (le_max_right _ _) hx)
  rw [hℓ0] at hlim
  refine ⟨hlim, fun x hx => ?_⟩
  have hint_x : IntegrableOn (fun y => gw d y * g y) (Ioi x) :=
    hint_R.mono_set (Ioi_subset_Ioi hx)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
    (hF' x hx).continuousAt.continuousWithinAt
    (fun y hy => hF' y (le_trans hx hy.le)) hint_x hlim
  refine ⟨hint_x, ?_⟩
  linarith

end HotEngine

section HotSteps

/-! ### Section 2: Hot boundary decay (`centralspacev4:hotboundary`) -/

/-- `exp (9 * a / 4) ≤ 120 ^ 5 * P ^ 5` from `1 / 120 ≤ P * exp (-(a / 2))`. -/
lemma exp_nine_quarter_le {a P : ℝ} (ha : 0 ≤ a)
    (hm1 : 1 / 120 ≤ P * exp (-(a / 2))) :
    exp (9 * a / 4) ≤ 120 ^ 5 * P ^ 5 := by
  have h1 : exp (a / 2) ≤ 120 * P := by
    have he := exp_pos (a / 2)
    have hmul : exp (a / 2) * exp (-(a / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : 1 / 120 * exp (a / 2) ≤ P * exp (-(a / 2)) * exp (a / 2) :=
      mul_le_mul_of_nonneg_right hm1 he.le
    rw [mul_assoc, mul_comm (exp (-(a / 2))) (exp (a / 2)), hmul, mul_one] at h2
    linarith
  have h2 : exp (9 * a / 4) ≤ exp (a / 2) ^ 5 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast; linarith
  have h3 : exp (a / 2) ^ 5 ≤ (120 * P) ^ 5 := pow_le_pow_left₀ (exp_pos _).le h1 5
  calc exp (9 * a / 4) ≤ (120 * P) ^ 5 := h2.trans h3
    _ = 120 ^ 5 * P ^ 5 := by ring

/-- `exp (-K * log P) = P ^ (-K)` for `P > 0`. -/
lemma exp_neg_mul_log_eq_rpow {P K : ℝ} (hP : 0 < P) :
    exp (-(K * log P)) = P ^ (-K) := by
  rw [Real.rpow_def_of_pos hP]
  congr 1; ring

set_option maxHeartbeats 1200000 in
/-- **Step 1 (`centralspacev4:hotboundary`)**: for a real coupled eigenpair `(u, v)` solving the
fuel equation `-ν u'' + a x u' + (E + lam - μ) u = -E f v` with `|u|, |v| ≤ Cp * exp (a x² / 4)`
on `[0, 3]` and `DirectHyp`, comparison on `[s, 3]` (`s = xof P innerC0 (20 * log P)`) gives
`|u(x_h)| ≤ 2 * 120 ^ 5 * 10 ^ 6 * Cp * P ^ (-H₁)` and `f(x_h) ≤ P ^ (-(H₁ + 4))` at
`x_h = xof P innerC0 (K_h * log P)`. -/
theorem hot_boundary_decay_at {a ν μ P Cq lam Cp H₁ K_h : ℝ} {E F f f' u u' v : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (hlam : |lam| ≤ 1) (hμ1 : μ ≤ 1) (hCp : 0 ≤ Cp)
    (hH₁ : 1 ≤ H₁) (hKh : 20 + 200 * (H₁ + 6) ≤ K_h)
    (hP_log : 2 * K_h * log P + 4 ≤ P)
    (_hP_exp : 400 * (H₁ + 6) * log P ≤ 3 * P)
    (hP_a : 600 * a ≤ P)
    (hu1 : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu2 : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + F x * v x) / ν) x)
    (hub : ∀ x ∈ Icc (0 : ℝ) 3, |u x| ≤ Cp * exp (a * x ^ 2 / 4))
    (hvb : ∀ x ∈ Icc (0 : ℝ) 3, |v x| ≤ Cp * exp (a * x ^ 2 / 4)) :
    let x_h := xof P innerC0 (K_h * log P)
    1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
    |u x_h| ≤ 2 * 120 ^ 5 * 10 ^ 6 * Cp * P ^ (-H₁) ∧
    f x_h ≤ P ^ (-(H₁ + 4)) := by
  have ha0 : 0 < a := by linarith [H.ha]
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hlogP_ge : 1 ≤ log P := by
    have h1 : exp 1 ≤ P := by
      have : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have := Real.log_le_log (exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogP0 : 0 < log P := by linarith
  have hc0 := innerC0_bounds
  -- Cuts `s = xof P innerC0 (20 * log P)` and `x_h = xof P innerC0 (K_h * log P)`
  set s : ℝ := xof P innerC0 (20 * log P)
  set x_h : ℝ := xof P innerC0 (K_h * log P)
  have hKh_ge20 : 20 ≤ K_h := by linarith
  have hs1 : 1 ≤ s := by
    simp only [s, xof]
    have : 0 ≤ (20 * log P - innerC0) / P := div_nonneg (by linarith [hc0.2]) hP0.le
    linarith
  have hs_le_xh : s ≤ x_h := by
    simp only [s, x_h, xof]
    have : (20 * log P - innerC0) / P ≤ (K_h * log P - innerC0) / P :=
      div_le_div_of_nonneg_right (by nlinarith) hP0.le
    linarith
  have hxh_le : x_h ≤ 3 / 2 := by
    simp only [x_h, xof]
    have h1 : (K_h * log P - innerC0) / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith [hc0.1]
    linarith
  have hxh1 : 1 ≤ x_h := le_trans hs1 hs_le_xh
  -- Pointwise bound `|u|, |v| ≤ Cp * 120^5 * P^5` on `[0, 3]`
  have h94 : exp (9 * a / 4) ≤ 120 ^ 5 * P ^ 5 := exp_nine_quarter_le ha0.le H.hm1.1
  have huv_bd : ∀ x ∈ Icc (0 : ℝ) 3, |u x| ≤ Cp * 120 ^ 5 * P ^ 5 ∧
      |v x| ≤ Cp * 120 ^ 5 * P ^ 5 := by
    intro x hx
    have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
    have hex : exp (a * x ^ 2 / 4) ≤ exp (9 * a / 4) := Real.exp_le_exp.mpr (by nlinarith)
    have hle : exp (a * x ^ 2 / 4) ≤ 120 ^ 5 * P ^ 5 := hex.trans h94
    exact ⟨(hub x hx).trans (by nlinarith [mul_le_mul_of_nonneg_left hle hCp]),
      (hvb x hx).trans (by nlinarith [mul_le_mul_of_nonneg_left hle hCp])⟩
  -- Lower bound `E x ≥ P^2 / 6400` and upper bound `E x * f x ≤ 40 * P^2 * exp (-P(x-s)/200)` on `[s, 3]`
  have hE_lo : ∀ x ∈ Icc s 3, P ^ 2 / 6400 ≤ E x := by
    intro x hx
    by_cases hx2 : x ≤ 2
    · have hη : 20 ≤ innerC0 + P * (x - 1) := by
        have h1 : innerC0 + P * (s - 1) = 20 * log P := by
          simp only [s, xof]; field_simp [hP0.ne']; ring
        have h2 : P * (s - 1) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hP0.le
        linarith
      have h3i := H.hH3i x hη hx2
      have hfpos := (H.henv x (by linarith [hx.1])).1
      have h1f : 1 - f x ≤ 1 := by linarith
      have hE0 := (H.hE x (by linarith [hx.1])).1
      have hdiv : E x / (ν * P ^ 2) * (1 - f x) ≤ E x / (ν * P ^ 2) :=
        mul_le_of_le_one_right (div_nonneg hE0 (by positivity)) h1f
      have hge : 1 / 400 ≤ E x / (ν * P ^ 2) := h3i.trans hdiv
      rw [le_div_iff₀ (by positivity)] at hge
      nlinarith [H.hν1]
    · push Not at hx2
      have h3ii := (H.hH3ii x hx2.le).1
      have h1x : (1 + x) ^ 2 ≤ 16 := by nlinarith [hx.2]
      have hden : 400 * (1 + x) ^ 2 ≤ 6400 := by linarith
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans h3ii
  have hEF_hi : ∀ x ∈ Icc s 3, E x * f x ≤ 40 * P ^ 2 * exp (-(P * (x - s) / 200)) := by
    intro x hx
    by_cases hx2 : x ≤ 2
    · have hη_eq : innerC0 + P * (x - 1) = 20 * log P + P * (x - s) := by
        simp only [s, xof]; field_simp [hP0.ne']; ring
      have hη : 20 ≤ innerC0 + P * (x - 1) := by
        have : 0 ≤ P * (x - s) := mul_nonneg hP0.le (by linarith [hx.1])
        linarith
      have hf_le := H.hH3iii x hη hx2
      have hexp1 : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤
          exp (2 / 5) * exp (-(P * (x - s) / 200)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [hη_eq]
        have : 0 ≤ P * (x - s) := mul_nonneg hP0.le (by linarith [hx.1])
        linarith
      have he25 : exp (2 / 5 : ℝ) ≤ 40 / 23 := by
        have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at h1
        norm_num at h1
        linarith [(abs_le.mp h1).2]
      have hf2 : f x ≤ 40 * exp (-(P * (x - s) / 200)) := by
        have hpos := exp_pos (-(P * (x - s) / 200))
        calc f x ≤ 23 * (exp (2 / 5) * exp (-(P * (x - s) / 200))) :=
              hf_le.trans (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
          _ ≤ 23 * (40 / 23 * exp (-(P * (x - s) / 200))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he25 hpos.le) (by norm_num)
          _ = 40 * exp (-(P * (x - s) / 200)) := by ring
      have hE_hi : E x ≤ P ^ 2 := by
        have := (H.hE x (by linarith [hx.1])).2
        nlinarith [H.hν2]
      calc E x * f x ≤ P ^ 2 * (40 * exp (-(P * (x - s) / 200))) :=
            mul_le_mul hE_hi hf2 (H.henv x (by linarith [hx.1])).1.le (by positivity)
        _ = 40 * P ^ 2 * exp (-(P * (x - s) / 200)) := by ring
    · push Not at hx2
      have h3iv := H.hH3iv x hx2.le
      have h1 : exp (-(P / 50)) / (1 + x) ≤ exp (-(P / 50)) :=
        div_le_self (exp_pos _).le (by linarith)
      have h2 : exp (-(P / 50)) ≤ exp (-(P * (x - s) / 200)) := by
        apply Real.exp_le_exp.mpr
        have : x - s ≤ 2 := by linarith [hx.2]
        nlinarith
      have h3 : exp (-(P * (x - s) / 200)) ≤ 40 * P ^ 2 * exp (-(P * (x - s) / 200)) := by
        have : 1 ≤ 40 * P ^ 2 := by nlinarith
        exact le_mul_of_one_le_left (exp_pos _).le this
      exact (h3iv.trans h1).trans (h2.trans h3)
  -- Scalar comparison on `[s, 3]` with `Ω(x) = M * (exp (-γ P (x - s)) + exp (-γ P (3 - x)))`
  set γ : ℝ := 1 / 200
  set M : ℝ := 120 ^ 5 * 10 ^ 6 * Cp * P ^ 5
  have hM0 : 0 ≤ M := by positivity
  set w₁ : ℝ → ℝ := fun x => exp (-(γ * P * (x - s)))
  set w₂ : ℝ → ℝ := fun x => exp (-(γ * P * (3 - x)))
  set Ω : ℝ → ℝ := fun x => M * (w₁ x + w₂ x)
  have hw₁' : ∀ x, HasDerivAt w₁ (-(γ * P) * w₁ x) x := fun x => by
    have h : HasDerivAt (fun t => -(γ * P * (t - s))) (-(γ * P)) x := by
      have := (((hasDerivAt_id' x).sub_const s).const_mul (γ * P)).fun_neg
      simpa using this
    simpa [w₁, mul_comm] using h.exp
  have hw₂' : ∀ x, HasDerivAt w₂ (γ * P * w₂ x) x := fun x => by
    have h : HasDerivAt (fun t => -(γ * P * (3 - t))) (γ * P) x := by
      have := (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id' x)).const_mul (γ * P)).fun_neg
      simpa using this
    simpa [w₂, mul_comm] using h.exp
  have hΩ' : ∀ x, HasDerivAt Ω (M * (-(γ * P) * w₁ x + γ * P * w₂ x)) x := fun x =>
    ((hw₁' x).add (hw₂' x)).const_mul M
  have hΩ'' : ∀ x, HasDerivAt (deriv Ω) (M * ((γ * P) ^ 2 * w₁ x + (γ * P) ^ 2 * w₂ x)) x := by
    intro x
    have heq : deriv Ω = fun t => M * (-(γ * P) * w₁ t + γ * P * w₂ t) := funext fun t => (hΩ' t).deriv
    rw [heq]
    have h := ((((hw₁' x).const_mul (-(γ * P))).add ((hw₂' x).const_mul (γ * P))).const_mul M)
    refine h.congr_deriv ?_
    ring
  -- `odeOp ν (a * ·) (E + lam - μ)` on `u` and `Ω`
  set b : ℝ → ℝ := fun x => a * x
  set κ : ℝ → ℝ := fun x => E x + lam - μ
  have hκ_ge : ∀ x ∈ Ioo s 3, P ^ 2 / 7000 ≤ κ x := by
    intro x hx
    have hE := hE_lo x (Ioo_subset_Icc_self hx)
    have hlam' : -1 ≤ lam := (abs_le.mp hlam).1
    have hP2_big : (2 : ℝ) ≤ P ^ 2 * (1 / 6400 - 1 / 7000) := by nlinarith
    simp only [κ]
    linarith
  have hLΩ : ∀ x ∈ Ioo s 3, P ^ 2 / 20000 * Ω x ≤ odeOp ν b κ Ω x := by
    intro x hx
    have hx3 : x ≤ 3 := hx.2.le
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hκx := hκ_ge x hx
    unfold odeOp
    rw [(hΩ'' x).deriv, (hΩ' x).deriv]
    have hw1p : 0 < w₁ x := exp_pos _
    have hw2p : 0 < w₂ x := exp_pos _
    have hcoeff1 : P ^ 2 / 20000 ≤ -ν * (γ * P) ^ 2 - a * x * (γ * P) + κ x := by
      have h1 : ν * (γ * P) ^ 2 ≤ P ^ 2 / 40000 := by
        simp only [γ]; nlinarith only [H.hν2, sq_nonneg P]
      have h2 : a * x * (γ * P) ≤ P ^ 2 / 40000 := by
        have hax : a * x ≤ 3 * a := by nlinarith only [ha0, hx3]
        simp only [γ]; nlinarith only [hax, hP_a, hP0]
      have hneg : -ν * (γ * P) ^ 2 = -(ν * (γ * P) ^ 2) := by ring
      rw [hneg]; linarith only [h1, h2, hκx, sq_nonneg P]
    have hcoeff2 : P ^ 2 / 20000 ≤ -ν * (γ * P) ^ 2 + a * x * (γ * P) + κ x := by
      have h1 : 0 ≤ a * x * (γ * P) := by positivity
      have heq : (-ν * (γ * P) ^ 2 - a * x * (γ * P) + κ x) + 2 * (a * x * (γ * P)) =
          -ν * (γ * P) ^ 2 + a * x * (γ * P) + κ x := by ring
      rw [← heq]
      exact hcoeff1.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) h1))
    have he : -ν * (M * ((γ * P) ^ 2 * w₁ x + (γ * P) ^ 2 * w₂ x)) +
        a * x * (M * (-(γ * P) * w₁ x + γ * P * w₂ x)) + κ x * (M * (w₁ x + w₂ x)) =
        M * ((-ν * (γ * P) ^ 2 - a * x * (γ * P) + κ x) * w₁ x +
          (-ν * (γ * P) ^ 2 + a * x * (γ * P) + κ x) * w₂ x) := by ring
    rw [he]
    have hge1 : P ^ 2 / 20000 * w₁ x ≤ (-ν * (γ * P) ^ 2 - a * x * (γ * P) + κ x) * w₁ x :=
      mul_le_mul_of_nonneg_right hcoeff1 hw1p.le
    have hge2 : P ^ 2 / 20000 * w₂ x ≤ (-ν * (γ * P) ^ 2 + a * x * (γ * P) + κ x) * w₂ x :=
      mul_le_mul_of_nonneg_right hcoeff2 hw2p.le
    have hsum : P ^ 2 / 20000 * (w₁ x + w₂ x) ≤
        (-ν * (γ * P) ^ 2 - a * x * (γ * P) + κ x) * w₁ x +
          (-ν * (γ * P) ^ 2 + a * x * (γ * P) + κ x) * w₂ x := by linarith
    calc P ^ 2 / 20000 * Ω x = M * (P ^ 2 / 20000 * (w₁ x + w₂ x)) := by simp only [Ω]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hM0
  have hLu : ∀ x ∈ Ioo s 3, odeOp ν b κ u x = -(E x * f x * v x) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hu1_ev : deriv u =ᶠ[𝓝 x] u' := by
      filter_upwards [lt_mem_nhds hx0] with t ht
      exact (hu1 t ht).deriv
    have hd1 : deriv u x = u' x := (hu1 x hx0).deriv
    have hd2 : deriv (deriv u) x = (a * x * u' x + (E x + lam - μ) * u x + F x * v x) / ν := by
      rw [hu1_ev.deriv_eq]; exact (hu2 x hx0).deriv
    unfold odeOp
    rw [hd2, hd1, H.hF x hx0.le]
    simp only [b, κ]
    field_simp [hν0.ne']
    ring
  -- Apply `interval_comparison` on `[s, 3]`
  have hcmp := interval_comparison (α := s) (β := 3) (d := ν) (b := b) (κ := κ) (y := u) (Ω := Ω)
    (U := Ioi 0) hν0.le isOpen_Ioi (fun x hx => by show (0 : ℝ) < x; linarith [hx.1])
    (fun x hx => (hu1 x hx).differentiableAt)
    (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      have hev : deriv u =ᶠ[𝓝 x] u' := by
        filter_upwards [lt_mem_nhds hx0] with t ht; exact (hu1 t ht).deriv
      exact ((hu2 x hx0).congr_of_eventuallyEq hev).differentiableAt)
    (fun x _ => (hΩ' x).differentiableAt)
    (fun x _ => (hΩ'' x).differentiableAt)
    (fun x hx => lt_of_lt_of_le (by positivity) (hκ_ge x hx))
    (fun x hx => by
      rw [hLu x hx, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (H.hE x (by linarith [hx.1])).1
        (H.henv x (by linarith [hx.1])).1.le)]
      have hEF := hEF_hi x (Ioo_subset_Icc_self hx)
      have hv := (huv_bd x ⟨by linarith [hx.1], hx.2.le⟩).2
      have h1 : E x * f x * |v x| ≤
          40 * P ^ 2 * w₁ x * (Cp * 120 ^ 5 * P ^ 5) := by
        have hw1eq : exp (-(P * (x - s) / 200)) = w₁ x := by simp only [w₁, γ]; ring_nf
        rw [hw1eq] at hEF
        exact mul_le_mul hEF hv (abs_nonneg _) (by positivity)
      have h2 : 40 * P ^ 2 * w₁ x * (Cp * 120 ^ 5 * P ^ 5) ≤ P ^ 2 / 20000 * Ω x := by
        have hw2p : 0 < w₂ x := exp_pos _
        have hw1p : 0 < w₁ x := exp_pos _
        have hM_le : 40 * P ^ 2 * w₁ x * (Cp * 120 ^ 5 * P ^ 5) ≤ P ^ 2 / 20000 * (M * w₁ x) := by
          simp only [M]
          have : 0 ≤ P ^ 2 * w₁ x * (Cp * 120 ^ 5 * P ^ 5) := by positivity
          nlinarith
        have hΩ_ge : M * w₁ x ≤ Ω x := by simp only [Ω]; nlinarith
        exact hM_le.trans (mul_le_mul_of_nonneg_left hΩ_ge (by positivity))
      exact (h1.trans h2).trans (hLΩ x hx))
    (by
      have hu_s := (huv_bd s ⟨by linarith, by linarith⟩).1
      have hw1s : w₁ s = 1 := by simp [w₁]
      have hw2p : 0 < w₂ s := exp_pos _
      have hMs : Cp * 120 ^ 5 * P ^ 5 ≤ M := by
        simp only [M]; nlinarith [mul_nonneg hCp (pow_nonneg hP0.le 5)]
      calc |u s| ≤ Cp * 120 ^ 5 * P ^ 5 := hu_s
        _ ≤ M := hMs
        _ ≤ M * (1 + w₂ s) := by nlinarith
        _ = Ω s := by simp only [Ω, hw1s])
    (by
      have hu_3 := (huv_bd 3 ⟨by norm_num, le_rfl⟩).1
      have hw23 : w₂ 3 = 1 := by simp [w₂]
      have hw1p : 0 < w₁ 3 := exp_pos _
      have hM3 : Cp * 120 ^ 5 * P ^ 5 ≤ M := by
        simp only [M]; nlinarith [mul_nonneg hCp (pow_nonneg hP0.le 5)]
      calc |u 3| ≤ Cp * 120 ^ 5 * P ^ 5 := hu_3
        _ ≤ M := hM3
        _ ≤ M * (w₁ 3 + 1) := by nlinarith
        _ = Ω 3 := by simp only [Ω, hw23])
  -- Evaluate at `x_h ∈ [s, 3]`
  have huxh := hcmp x_h ⟨hs_le_xh, by linarith⟩
  have hw1_xh : w₁ x_h ≤ P ^ (-(H₁ + 6)) := by
    rw [← exp_neg_mul_log_eq_rpow hP0]
    simp only [w₁, γ]
    apply Real.exp_le_exp.mpr
    have hdiff : P * (x_h - s) = (K_h - 20) * log P := by
      simp only [x_h, s, xof]; field_simp [hP0.ne']; ring
    have : -(1 / 200 * P * (x_h - s)) = -((K_h - 20) / 200 * log P) := by
      calc -(1 / 200 * P * (x_h - s)) = -(1 / 200 * (P * (x_h - s))) := by ring
        _ = -(1 / 200 * ((K_h - 20) * log P)) := by rw [hdiff]
        _ = -((K_h - 20) / 200 * log P) := by ring
    rw [this]
    nlinarith
  have hw2_xh : w₂ x_h ≤ P ^ (-(H₁ + 6)) := by
    rw [← exp_neg_mul_log_eq_rpow hP0]
    simp only [w₂, γ]
    apply Real.exp_le_exp.mpr
    have : 3 / 2 ≤ 3 - x_h := by linarith
    nlinarith
  have hP5_mul : P ^ 5 * P ^ (-(H₁ + 6)) ≤ P ^ (-H₁) := by
    have h1 : P ^ 5 * P ^ (-(H₁ + 6)) = P ^ (-(H₁ + 1)) := by
      rw [← Real.rpow_natCast P 5, ← Real.rpow_add hP0]
      congr 1; push_cast; ring
    rw [h1]
    exact rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hu_final : |u x_h| ≤ 2 * 120 ^ 5 * 10 ^ 6 * Cp * P ^ (-H₁) := by
    calc |u x_h| ≤ M * (w₁ x_h + w₂ x_h) := huxh
      _ ≤ M * (2 * P ^ (-(H₁ + 6))) := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = 2 * 120 ^ 5 * 10 ^ 6 * Cp * (P ^ 5 * P ^ (-(H₁ + 6))) := by simp only [M]; ring
      _ ≤ 2 * 120 ^ 5 * 10 ^ 6 * Cp * P ^ (-H₁) :=
          mul_le_mul_of_nonneg_left hP5_mul (by positivity)
  -- `f(x_h) ≤ P^{-(H₁ + 4)}`
  have hf_final : f x_h ≤ P ^ (-(H₁ + 4)) := by
    have hη_eq : innerC0 + P * (x_h - 1) = K_h * log P := by
      simp only [x_h, xof]; field_simp [hP0.ne']; ring
    have hη : 20 ≤ innerC0 + P * (x_h - 1) := by rw [hη_eq]; nlinarith
    have hf3 := H.hH3iii x_h hη (by linarith)
    rw [hη_eq] at hf3
    have he25 : 23 * exp (20 / 50 : ℝ) ≤ 40 := by
      have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at h1
      norm_num at h1
      have : exp (20 / 50 : ℝ) = exp (2 / 5 : ℝ) := by norm_num
      rw [this]; linarith [(abs_le.mp h1).2]
    have hsplit : exp (-((K_h * log P - 20) / 50)) =
        exp (20 / 50) * exp (-(K_h / 50 * log P)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, exp_neg_mul_log_eq_rpow hP0] at hf3
    have hexp_le : P ^ (-(K_h / 50)) ≤ P ^ (-(H₁ + 5)) :=
      rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have h40_le : 40 * P ^ (-(H₁ + 5)) ≤ P ^ (-(H₁ + 4)) := by
      have hP1eq : P ^ (-(H₁ + 5)) = P⁻¹ * P ^ (-(H₁ + 4)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; ring
      rw [hP1eq]
      have h40P : 40 * P⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hP0]; linarith
      calc 40 * (P⁻¹ * P ^ (-(H₁ + 4))) = (40 * P⁻¹) * P ^ (-(H₁ + 4)) := by ring
        _ ≤ 1 * P ^ (-(H₁ + 4)) := mul_le_mul_of_nonneg_right h40P (rpow_pos_of_pos hP0 _).le
        _ = P ^ (-(H₁ + 4)) := one_mul _
    calc f x_h ≤ 23 * exp (20 / 50) * P ^ (-(K_h / 50)) := by linarith
      _ ≤ 40 * P ^ (-(H₁ + 5)) :=
          mul_le_mul he25 hexp_le (rpow_pos_of_pos hP0 _).le (by norm_num)
      _ ≤ P ^ (-(H₁ + 4)) := h40_le
  exact ⟨hxh1, hxh_le, hu_final, hf_final⟩

/-! ### Section 3: Infinite-interval cooperative comparison on `[x_h, ∞)` -/

/-- `E x ≤ 20 * P ^ 2 / (1 + x) ^ 2` for ALL `x ≥ 1` from `DirectHyp`. -/
lemma directHyp_E_tail {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {x : ℝ} (hx : 1 ≤ x) :
    E x ≤ 20 * P ^ 2 / (1 + x) ^ 2 := by
  by_cases hx2 : x ≤ 2
  · have hE0 := (H.hE x (by linarith)).1
    have h1 := (H.hE x (by linarith)).2
    have h2 : (1 + x) ^ 2 ≤ 9 := by nlinarith
    have hP0 : 0 < P := by linarith [P_large H.ha H.hPa.1]
    have hE2 : E x ≤ P ^ 2 / 2 := by nlinarith [H.hν2]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact (H.hH3ii x (by linarith)).2

set_option maxHeartbeats 1200000 in
/-- **Step 2 (Infinite-interval cooperative comparison on `[x_h, ∞)`)**:
from `DirectHyp`, `f(x) ≥ c₀ > 0` eventually, `|u(x)| + |v(x)| ≤ Cp * exp (a x² / 4)` on `[0, ∞)`,
and small `u(x_h), f(x_h)` at `x_h ∈ [1, 3/2]`, proves for ALL `x ≥ x_h`:
`|u(x)| ≤ A * (f x / f x_h) * (1 + x)^{1/4}` (hence `|u(x)| ≤ A * (1 + x)^{1/2}`)
and `|v(x)| ≤ Cv * (1 + x)^{1/4}`,
where `Cv = 2 * |v x_h| + 1` and `A = 2 * |u x_h| + 200 * P^2 / a * f x_h * Cv`. -/
theorem hot_coop_comparison_at {a ν μ P Cq lam Cp x_h : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (ha800 : 800 ≤ a) (hμ0 : 0 < μ) (hμa4 : 4 * μ ≤ a) (hlam : |lam| ≤ 1)
    (hxh1 : 1 ≤ x_h) (_hxh2 : x_h ≤ 3 / 2)
    (_hCp : 0 ≤ Cp)
    (hf_inf : ∃ c₀ > 0, ∀ᶠ x in atTop, c₀ ≤ f x)
    (hu1 : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu2 : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + F x * v x) / ν) x)
    (hv1 : ∀ x > 0, HasDerivAt v (v' x) x)
    (hv2 : ∀ x > 0, HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x) x)
    (hpre : ∀ x ≥ 0, |u x| + |v x| ≤ Cp * exp (a * x ^ 2 / 4))
    (hr_small : 40 * P ^ 2 * f x_h ≤ 1)
    (hcross : 40 * P ^ 2 * (2 * |u x_h| + 200 * P ^ 2 / a * f x_h * (2 * |v x_h| + 1)) <
      a / 32 * (2 * |v x_h| + 1)) :
    let Cv := 2 * |v x_h| + 1
    let A := 2 * |u x_h| + 200 * P ^ 2 / a * f x_h * Cv
    ∀ x ≥ x_h,
      |u x| ≤ A * (f x / f x_h) * (1 + x) ^ (1 / 4 : ℝ) ∧
      |u x| ≤ A * (1 + x) ^ (1 / 2 : ℝ) ∧
      |v x| ≤ Cv * (1 + x) ^ (1 / 4 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hν2 : ν ≤ 1 := H.hν2.le
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hfh0 : 0 < f x_h := (H.henv x_h (by linarith)).1
  -- Power comparison on `[x_h, ∞)` from `HotTail.htail_comparison`
  have htail := htail_comparison ha0 hν0 hμ0 (by linarith) (by linarith : 0 < x_h)
    (f := f) (f' := f') (f'' := fun x => (a * x * f' x - (μ - E x) * f x) / ν)
    (fun x hx => (H.hode x (by linarith)).1)
    (fun x hx => (H.hode x (by linarith)).2)
    (fun x _ => by field_simp [hν0.ne']; ring)
    (fun x hx => (H.hE x (by linarith)).1)
    (fun x hx => (H.henv x (by linarith)).1)
    ⟨H.hf0.trans (le_refl P) |> fun _ => f 0, 1, fun x hx => by
      have h1 := (H.henv x (by linarith)).2
      have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      have hf0_pos : 0 < f 0 := (H.henv 0 le_rfl).1
      simpa [pow_one] using h1.trans (mul_le_mul_of_nonneg_left h2 hf0_pos.le)⟩
  have hfrat_deriv : ∀ x ≥ x_h, f' x / f x ≤ μ / (a * x) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hfx : 0 < f x := (H.henv x (by linarith)).1
    have hneg := (htail.1 x hx).2
    have hnum : f' x * x ^ (μ / a) - f x * ((μ / a) * x ^ (μ / a - 1)) < 0 := by
      have hden : 0 < (x ^ (μ / a)) ^ 2 := sq_pos_of_pos (rpow_pos_of_pos hx0 _)
      exact (div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2]) |>.1
    rw [rpow_sub_one hx0.ne'] at hnum
    have hxp : 0 < x ^ (μ / a) := rpow_pos_of_pos hx0 _
    have h1 : f' x * x ^ (μ / a) < (f x * (μ / (a * x))) * x ^ (μ / a) := by
      have he : f x * (μ / a * (x ^ (μ / a) / x)) = f x * (μ / (a * x)) * x ^ (μ / a) := by ring
      linarith
    have h2 : f' x < f x * (μ / (a * x)) := lt_of_mul_lt_mul_right h1 hxp.le
    rw [div_le_iff₀ hfx]; linarith
  have hf_growth : ∀ x ≥ x_h, f x / f x_h ≤ (1 + x) ^ (1 / 4 : ℝ) := by
    intro x hx
    have h1 := (htail.2 x hx).2
    rw [← div_le_iff₀' hfh0] at h1
    have h2 : 1 ≤ x / x_h := (one_le_div (by linarith)).mpr hx
    have h3 : x / x_h ≤ 1 + x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : (x / x_h) ^ (μ / a) ≤ (x / x_h) ^ (1 / 4 : ℝ) :=
      rpow_le_rpow_of_exponent_le h2 (by rw [div_le_iff₀ ha0]; linarith)
    have h5 : (x / x_h) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
      rpow_le_rpow (by linarith) h3 (by norm_num)
    exact h1.trans (h4.trans h5)
  -- Constants and comparison functions
  set Cv : ℝ := 2 * |v x_h| + 1
  set A : ℝ := 2 * |u x_h| + 200 * P ^ 2 / a * f x_h * Cv
  have hCv1 : 1 ≤ Cv := by linarith [abs_nonneg (v x_h)]
  have hCv0 : 0 < Cv := by linarith
  have hA0 : 0 < A := by
    have : 0 < 200 * P ^ 2 / a * f x_h * Cv := by positivity
    linarith [abs_nonneg (u x_h)]
  set t : ℝ → ℝ := fun x => (1 + x) ^ (1 / 4 : ℝ)
  set g : ℝ → ℝ := expSq (3 * a / 8)
  set B₁ : ℝ → ℝ := fun x => (A / f x_h) * (f x * t x)
  set B₂ : ℝ → ℝ := fun x => Cv * t x
  set G₁ : ℝ → ℝ := fun x => (A / f x_h) * (f x * g x)
  set G₂ : ℝ → ℝ := fun x => Cv * g x
  -- Derivatives of `B₁, B₂, G₁, G₂` on `Ioi 0`
  have ht1 : ∀ x > 0, HasDerivAt t (t x / (4 * (1 + x))) x := fun x hx =>
    (quarter_power_derivs (by linarith)).1
  have ht2 : ∀ x > 0, HasDerivAt (deriv t) (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)) x := by
    intro x hx
    have hev : deriv t =ᶠ[𝓝 x] fun y => (1 / 4 : ℝ) * (1 + y) ^ ((1 : ℝ) / 4 - 1) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [(ht1 y hy).deriv]
      have h1y : 0 < 1 + y := by linarith
      rw [rpow_sub_one h1y.ne']; simp only [t]; field_simp [h1y.ne']
    exact (quarter_power_derivs (by linarith)).2.1.congr_of_eventuallyEq hev
  have hf''_def : ∀ x > 0, HasDerivAt f' ((a * x * f' x - (μ - E x) * f x) / ν) x :=
    fun x hx => (H.hode x hx.le).2
  have hB₁_d : ∀ x > 0, HasDerivAt B₁ ((A / f x_h) * (f' x * t x + f x * (t x / (4 * (1 + x))))) x :=
    fun x hx => (((H.hode x hx.le).1.mul (ht1 x hx)).const_mul (A / f x_h))
  have hB₁_d2 : ∀ x > 0, HasDerivAt (deriv B₁)
      ((A / f x_h) * (((a * x * f' x - (μ - E x) * f x) / ν) * t x +
        2 * f' x * (t x / (4 * (1 + x))) + f x * (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)))) x := by
    intro x hx
    have hev : deriv B₁ =ᶠ[𝓝 x] fun y => (A / f x_h) * (f' y * t y + f y * deriv t y) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [(hB₁_d y hy).deriv, (ht1 y hy).deriv]
    have hd := ((((hf''_def x hx).mul (ht1 x hx)).add
      ((H.hode x hx.le).1.mul (ht2 x hx))).const_mul (A / f x_h))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [(ht1 x hx).deriv]; ring
  have hB₂_d : ∀ x > 0, HasDerivAt B₂ (Cv * (t x / (4 * (1 + x)))) x :=
    fun x hx => (ht1 x hx).const_mul Cv
  have hB₂_d2 : ∀ x > 0, HasDerivAt (deriv B₂) (Cv * (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2))) x := by
    intro x hx
    have hev : deriv B₂ =ᶠ[𝓝 x] fun y => Cv * deriv t y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [(hB₂_d y hy).deriv, (ht1 y hy).deriv]
    exact ((ht2 x hx).const_mul Cv).congr_of_eventuallyEq hev
  have hg1 : ∀ x, HasDerivAt g (2 * (3 * a / 8) * x * g x) x := fun x => hasDerivAt_expSq (3 * a / 8) x
  have hg2 : ∀ x, HasDerivAt (deriv g) ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x) x :=
    fun x => hasDerivAt_deriv_expSq (3 * a / 8) x
  have hG₁_d : ∀ x > 0, HasDerivAt G₁ ((A / f x_h) * (f' x * g x + f x * (2 * (3 * a / 8) * x * g x))) x :=
    fun x hx => (((H.hode x hx.le).1.mul (hg1 x)).const_mul (A / f x_h))
  have hG₁_d2 : ∀ x > 0, HasDerivAt (deriv G₁)
      ((A / f x_h) * (((a * x * f' x - (μ - E x) * f x) / ν) * g x +
        2 * f' x * (2 * (3 * a / 8) * x * g x) +
        f x * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x))) x := by
    intro x hx
    have hev : deriv G₁ =ᶠ[𝓝 x] fun y => (A / f x_h) * (f' y * g y + f y * deriv g y) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [(hG₁_d y hy).deriv, deriv_expSq]
    have hd := ((((hf''_def x hx).mul (hg1 x)).add
      ((H.hode x hx.le).1.mul (hg2 x))).const_mul (A / f x_h))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [deriv_expSq]; ring
  have hG₂_d : ∀ x, HasDerivAt G₂ (Cv * (2 * (3 * a / 8) * x * g x)) x :=
    fun x => (hg1 x).const_mul Cv
  have hG₂_d2 : ∀ x, HasDerivAt (deriv G₂)
      (Cv * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x)) x := by
    intro x
    have hev : deriv G₂ =ᶠ[𝓝 x] fun y => Cv * deriv g y :=
      Eventually.of_forall fun y => by rw [(hG₂_d y).deriv, deriv_expSq]
    exact ((hg2 x).const_mul Cv).congr_of_eventuallyEq hev
  -- Common bracket inequalities for all `x ≥ x_h`
  have hbr1 : ∀ x ≥ x_h, E x * Cv < A * a / (16 * f x_h) := by
    intro x hx
    have hEx : E x ≤ P ^ 2 / 2 := by
      have := (H.hE x (by linarith)).2; nlinarith [H.hν2]
    have hA_lo : 200 * P ^ 2 / a * f x_h * Cv ≤ A := by
      simp only [A]; linarith [abs_nonneg (u x_h)]
    have h1 : 200 / 16 * P ^ 2 * Cv ≤ A * a / (16 * f x_h) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hA_lo ha0.le
      have he : 200 * P ^ 2 / a * f x_h * Cv * a = 200 * P ^ 2 * f x_h * Cv := by
        field_simp [ha0.ne']
      linarith
    nlinarith
  have hbr2 : ∀ x ≥ x_h, ν⁻¹ * E x * (A * (f x / f x_h)) < (a / 32) * Cv ∧
      ν⁻¹ * E x * f x ≤ 1 := by
    intro x hx
    have hEx : E x ≤ 20 * P ^ 2 / (1 + x) ^ 2 := directHyp_E_tail H (by linarith)
    have hfg : f x / f x_h ≤ (1 + x) ^ (1 / 4 : ℝ) := hf_growth x hx
    have hEfg : E x * (f x / f x_h) ≤ 20 * P ^ 2 := by
      have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
        calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (1 + x) ^ 2 := by exact_mod_cast rpow_natCast (1 + x) 2
      have h2 : 20 * P ^ 2 / (1 + x) ^ 2 * (1 + x) ^ (1 / 4 : ℝ) ≤ 20 * P ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + x))]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact (mul_le_mul hEx hfg (div_nonneg (H.henv x (by linarith)).1.le hfh0.le) (by positivity)).trans h2
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hν0]; linarith [H.hν1]
    have hEf_le : E x * f x ≤ 20 * P ^ 2 * f x_h := by
      have := mul_le_mul_of_nonneg_right hEfg hfh0.le
      rwa [mul_assoc, div_mul_cancel₀ _ hfh0.ne'] at this
    refine ⟨?_, ?_⟩
    · have h1 : ν⁻¹ * E x * (A * (f x / f x_h)) = ν⁻¹ * (E x * (f x / f x_h)) * A := by ring
      rw [h1]
      have h2 : ν⁻¹ * (E x * (f x / f x_h)) ≤ 40 * P ^ 2 := by
        have hE0 : 0 ≤ E x * (f x / f x_h) :=
          mul_nonneg (H.hE x (by linarith)).1 (div_nonneg (H.henv x (by linarith)).1.le hfh0.le)
        calc ν⁻¹ * (E x * (f x / f x_h)) ≤ 2 * (20 * P ^ 2) :=
              mul_le_mul hνi hEfg hE0 (by norm_num)
          _ = 40 * P ^ 2 := by ring
      calc ν⁻¹ * (E x * (f x / f x_h)) * A ≤ 40 * P ^ 2 * A :=
            mul_le_mul_of_nonneg_right h2 hA0.le
        _ < a / 32 * Cv := hcross
    · calc ν⁻¹ * E x * f x = ν⁻¹ * (E x * f x) := by ring
        _ ≤ 2 * (20 * P ^ 2 * f x_h) :=
            mul_le_mul hνi hEf_le (mul_nonneg (H.hE x (by linarith)).1 (H.henv x (by linarith)).1.le)
              (by norm_num)
        _ = 40 * P ^ 2 * f x_h := by ring
        _ ≤ 1 := hr_small
  -- Barrier inequalities for `B = (B₁, B₂)` and `G = (G₁, G₂)`
  have hMB1 : ∀ x > x_h, deriv (deriv B₁) x + -(a / ν * x) * deriv B₁ x -
      (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x < 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hfx : 0 < f x := (H.henv x hx0.le).1
    have htx : 0 < t x := rpow_pos_of_pos (by linarith) _
    rw [(hB₁_d2 x hx0).deriv, (hB₁_d x hx0).deriv]
    -- Multiply by `-ν < 0`: suffice `-ν (...) > 0`
    have hft := ft_operator_identity (ν := ν) (a := a) (x := x) (f := f x) (f' := f' x)
      (f'' := (a * x * f' x - (μ - E x) * f x) / ν) (t := t x) (t' := t x / (4 * (1 + x)))
      (t'' := -(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)) (E := E x) (lam := lam) (μ := μ)
      hfx.ne' (by field_simp [hν0.ne']; ring)
    have hlow := ft_lower_bound hν0 hν2 ha0 hx1 htx rfl
      (quarter_power_derivs (by linarith : -1 < x)).2.2.le
      (hfrat_deriv x hx.le) hμ0.le (by linarith) (lam := lam)
    have hlow' : a / 16 * t x ≤ -ν * (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)) +
        (a * x - 2 * ν * (f' x / f x)) * (t x / (4 * (1 + x))) + lam * t x := by
      have : a / 16 ≤ a / 8 - 1 / 16 - |lam| := by linarith
      exact (mul_le_mul_of_nonneg_right this htx.le).trans hlow
    have hpos_lhs : 0 < (A / f x_h) * (f x * (a / 16 * t x)) - E x * f x * (Cv * t x) := by
      have hbr := hbr1 x hx.le
      have hprod : 0 < f x * t x := mul_pos hfx htx
      have he : (A / f x_h) * (f x * (a / 16 * t x)) - E x * f x * (Cv * t x) =
          (A * a / (16 * f x_h) - E x * Cv) * (f x * t x) := by ring
      rw [he]; exact mul_pos (by linarith) hprod
    have hneg_nu : -ν * (A / f x_h * ((a * x * f' x - (μ - E x) * f x) / ν * t x +
        2 * f' x * (t x / (4 * (1 + x))) + f x * (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2))) +
        -(a / ν * x) * (A / f x_h * (f' x * t x + f x * (t x / (4 * (1 + x))))) -
        (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x) > 0 := by
      have halg : -ν * (A / f x_h * ((a * x * f' x - (μ - E x) * f x) / ν * t x +
          2 * f' x * (t x / (4 * (1 + x))) + f x * (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2))) +
          -(a / ν * x) * (A / f x_h * (f' x * t x + f x * (t x / (4 * (1 + x))))) -
          (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x) =
          (A / f x_h) * (-ν * ((a * x * f' x - (μ - E x) * f x) / ν * t x +
            2 * f' x * (t x / (4 * (1 + x))) + f x * (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2))) +
            a * x * (f' x * t x + f x * (t x / (4 * (1 + x)))) + (E x + lam - μ) * (f x * t x)) -
          E x * f x * (Cv * t x) := by
        simp only [B₁, B₂]; field_simp [hν0.ne']; ring
      rw [halg, hft]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow' hfx.le)
        (div_nonneg hA0.le hfh0.le)
      linarith
    nlinarith
  have hMB2 : ∀ x > x_h, deriv (deriv B₂) x + -(a * x) * deriv B₂ x -
      (lam - ν⁻¹ * E x * f x) * B₂ x + ν⁻¹ * E x * B₁ x < 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have htx : 0 < t x := rpow_pos_of_pos (by linarith) _
    rw [(hB₂_d2 x hx0).deriv, (hB₂_d x hx0).deriv]
    have hlow := ft_lower_bound (ν := 1) (ρ := 0) (μ := 0) zero_lt_one le_rfl ha0 hx1 htx rfl
      (quarter_power_derivs (by linarith : -1 < x)).2.2.le (by positivity) le_rfl (by linarith)
      (lam := lam)
    obtain ⟨hc1, hr1⟩ := hbr2 x hx.le
    have hdiag : a / 32 * t x ≤ -(-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)) +
        a * x * (t x / (4 * (1 + x))) + (lam - ν⁻¹ * E x * f x) * t x := by
      have : a / 32 + 1 ≤ a / 8 - 1 / 16 - |lam| := by linarith
      have hrt : ν⁻¹ * E x * f x * t x ≤ 1 * t x := mul_le_mul_of_nonneg_right hr1 htx.le
      nlinarith
    have hB1eq : ν⁻¹ * E x * B₁ x = (ν⁻¹ * E x * (A * (f x / f x_h))) * t x := by
      simp only [B₁]; ring
    rw [hB1eq]
    have hcross_t : ν⁻¹ * E x * (A * (f x / f x_h)) * t x < a / 32 * Cv * t x :=
      mul_lt_mul_of_pos_right hc1 htx
    have hCv_diag : a / 32 * Cv * t x ≤ Cv * (-(-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)) +
        a * x * (t x / (4 * (1 + x))) + (lam - ν⁻¹ * E x * f x) * t x) := by
      have := mul_le_mul_of_nonneg_left hdiag hCv0.le; linarith
    simp only [B₂]
    linarith
  have hMG1 : ∀ x > x_h, deriv (deriv G₁) x + -(a / ν * x) * deriv G₁ x -
      (E x + lam - μ) / ν * G₁ x + E x * f x / ν * G₂ x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hfx : 0 < f x := (H.henv x hx0.le).1
    have hgx : 0 < g x := expSq_pos _ _
    rw [(hG₁_d2 x hx0).deriv, (hG₁_d x hx0).deriv]
    have hft := ft_operator_identity (ν := ν) (a := a) (x := x) (f := f x) (f' := f' x)
      (f'' := (a * x * f' x - (μ - E x) * f x) / ν) (t := g x)
      (t' := 2 * (3 * a / 8) * x * g x)
      (t'' := (2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x)
      (E := E x) (lam := lam) (μ := μ) hfx.ne' (by field_simp [hν0.ne']; ring)
    have hgc := gauss_super_coeff ha0 hν0 hν2 hμ0.le (x := x) (lam := lam)
    have hfr := hfrat_deriv x hx.le
    have hxf : x * (f' x / f x) ≤ μ / a := by
      calc x * (f' x / f x) ≤ x * (μ / (a * x)) := mul_le_mul_of_nonneg_left hfr hx0.le
        _ = μ / a := by field_simp [hx0.ne']
    have hdiag_coeff : a / 16 ≤
        2 * (3 * a / 8) * (a - 2 * ν * (3 * a / 8)) * x ^ 2 - 2 * ν * (3 * a / 8) -
          4 * ν * (3 * a / 8) * (x * (f' x / f x)) + lam := by
      have h1 : 4 * ν * (3 * a / 8) * (x * (f' x / f x)) ≤ 4 * ν * (3 * a / 8) * μ / a := by
        have := mul_le_mul_of_nonneg_left hxf (by positivity : 0 ≤ 4 * ν * (3 * a / 8))
        exact this.trans_eq (by ring)
      have h2 : -|lam| ≤ lam := neg_abs_le lam
      have h3 : 1 ≤ x ^ 2 := by nlinarith
      have h4 : 3 / 16 * a ^ 2 ≤ 3 / 16 * a ^ 2 * x ^ 2 := by nlinarith [sq_nonneg a]
      nlinarith
    have hdiag_eq : -ν * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x) +
        (a * x - 2 * ν * (f' x / f x)) * (2 * (3 * a / 8) * x * g x) + lam * g x =
        (2 * (3 * a / 8) * (a - 2 * ν * (3 * a / 8)) * x ^ 2 - 2 * ν * (3 * a / 8) -
          4 * ν * (3 * a / 8) * (x * (f' x / f x)) + lam) * g x := by ring
    have hpos_lhs : 0 ≤ (A / f x_h) * (f x * (a / 16 * g x)) - E x * f x * (Cv * g x) := by
      have hbr := hbr1 x hx.le
      have he : (A / f x_h) * (f x * (a / 16 * g x)) - E x * f x * (Cv * g x) =
          (A * a / (16 * f x_h) - E x * Cv) * (f x * g x) := by ring
      rw [he]; exact mul_nonneg (by linarith) (mul_pos hfx hgx).le
    have hneg_nu : 0 ≤ -ν * (A / f x_h * ((a * x * f' x - (μ - E x) * f x) / ν * g x +
        2 * f' x * (2 * (3 * a / 8) * x * g x) +
        f x * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x)) +
        -(a / ν * x) * (A / f x_h * (f' x * g x + f x * (2 * (3 * a / 8) * x * g x))) -
        (E x + lam - μ) / ν * G₁ x + E x * f x / ν * G₂ x) := by
      have halg : -ν * (A / f x_h * ((a * x * f' x - (μ - E x) * f x) / ν * g x +
          2 * f' x * (2 * (3 * a / 8) * x * g x) +
          f x * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x)) +
          -(a / ν * x) * (A / f x_h * (f' x * g x + f x * (2 * (3 * a / 8) * x * g x))) -
          (E x + lam - μ) / ν * G₁ x + E x * f x / ν * G₂ x) =
          (A / f x_h) * (-ν * ((a * x * f' x - (μ - E x) * f x) / ν * g x +
            2 * f' x * (2 * (3 * a / 8) * x * g x) +
            f x * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x)) +
            a * x * (f' x * g x + f x * (2 * (3 * a / 8) * x * g x)) +
            (E x + lam - μ) * (f x * g x)) - E x * f x * (Cv * g x) := by
        simp only [G₁, G₂]; field_simp [hν0.ne']; ring
      rw [halg, hft, hdiag_eq]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiag_coeff hgx.le) hfx.le)
        (div_nonneg hA0.le hfh0.le)
      linarith
    nlinarith
  have hMG2 : ∀ x > x_h, deriv (deriv G₂) x + -(a * x) * deriv G₂ x -
      (lam - ν⁻¹ * E x * f x) * G₂ x + ν⁻¹ * E x * G₁ x ≤ 0 := by
    intro x hx
    have hgx : 0 < g x := expSq_pos _ _
    rw [(hG₂_d2 x).deriv, (hG₂_d x).deriv]
    have hgc := gauss_super_coeff ha0 zero_lt_one le_rfl le_rfl (x := x) (lam := lam)
    obtain ⟨hc1, hr1⟩ := hbr2 x hx.le
    have h1 : 1 ≤ x ^ 2 := by nlinarith
    have h4 : 3 / 16 * a ^ 2 ≤ 3 / 16 * a ^ 2 * x ^ 2 := by nlinarith [sq_nonneg a]
    have hcoeff : a / 32 ≤ 2 * (3 * a / 8) * (a - 2 * 1 * (3 * a / 8)) * x ^ 2 -
        2 * 1 * (3 * a / 8) + lam - ν⁻¹ * E x * f x := by
      have := neg_abs_le lam; nlinarith
    have hG1eq : ν⁻¹ * E x * G₁ x = (ν⁻¹ * E x * (A * (f x / f x_h))) * g x := by
      simp only [G₁]; ring
    rw [hG1eq]
    have halg : -(Cv * ((2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * g x) +
        -(a * x) * (Cv * (2 * (3 * a / 8) * x * g x)) - (lam - ν⁻¹ * E x * f x) * G₂ x) =
        Cv * ((2 * (3 * a / 8) * (a - 2 * 1 * (3 * a / 8)) * x ^ 2 -
          2 * 1 * (3 * a / 8) + lam - ν⁻¹ * E x * f x) * g x) := by
      simp only [G₂]; ring
    have hmul1 : a / 32 * Cv * g x ≤ Cv * ((2 * (3 * a / 8) * (a - 2 * 1 * (3 * a / 8)) * x ^ 2 -
        2 * 1 * (3 * a / 8) + lam - ν⁻¹ * E x * f x) * g x) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hgx.le) hCv0.le
      linarith
    have hmul2 : ν⁻¹ * E x * (A * (f x / f x_h)) * g x ≤ a / 32 * Cv * g x :=
      mul_le_mul_of_nonneg_right hc1.le hgx.le
    linarith
  -- Comparison on `[x_h, T]` for every `ε > 0`
  obtain ⟨c₀, hc₀, hf_ev⟩ := hf_inf
  have key : ∀ ε > 0, ∀ x ≥ x_h, |u x| ≤ B₁ x + ε * G₁ x ∧ |v x| ≤ B₂ x + ε * G₂ x := by
    intro ε hε x hx
    set δ := ε * min (A / f x_h * c₀) Cv
    have hδ : 0 < δ := mul_pos hε (lt_min (by positivity) hCv0)
    have hfar : ∀ᶠ T in atTop, Cp * (1 + T) ^ (0 : ℝ) < δ * expSq (a / 8) T :=
      eventually_poly_lt_expSq (by positivity) hδ
    obtain ⟨T, ⟨hT_far, hT_f⟩, hT_x⟩ :=
      ((hfar.and hf_ev).and (eventually_ge_atTop (max x x_h + 1))).exists
    have hxT : x ≤ T := by linarith [le_max_left x x_h]
    have hxhT : x_h ≤ T := by linarith [le_max_right x x_h]
    have hT0 : 0 ≤ T := by linarith
    have hTend : |u T| + |v T| < δ * g T := by
      have h1 := hpre T hT0
      rw [Real.rpow_zero, mul_one] at hT_far
      have h2 : Cp * exp (a * T ^ 2 / 4) < δ * expSq (a / 8) T * expSq (a / 4) T := by
        have he : exp (a * T ^ 2 / 4) = expSq (a / 4) T := by simp [expSq]; ring_nf
        rw [he]
        exact mul_lt_mul_of_pos_right hT_far (expSq_pos _ _)
      have h3 : δ * expSq (a / 8) T * expSq (a / 4) T = δ * g T := by
        rw [mul_assoc, expSq_mul_expSq]; simp only [g]
        congr 2; ring
      linarith
    have hT1 : |u T| ≤ B₁ T + ε * G₁ T := by
      have hB1p : 0 < B₁ T := mul_pos (div_pos hA0 hfh0) (mul_pos (H.henv T hT0).1
        (rpow_pos_of_pos (by linarith) _))
      have hG1_ge : δ * g T ≤ ε * G₁ T := by
        have h1 : δ ≤ ε * (A / f x_h * f T) := by
          have := mul_le_mul_of_nonneg_left hT_f (div_nonneg hA0.le hfh0.le)
          exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans this) hε.le
        calc δ * g T ≤ ε * (A / f x_h * f T) * g T := mul_le_mul_of_nonneg_right h1 (expSq_pos _ _).le
          _ = ε * G₁ T := by simp only [G₁]; ring
      linarith [abs_nonneg (v T)]
    have hT2 : |v T| ≤ B₂ T + ε * G₂ T := by
      have hB2p : 0 < B₂ T := mul_pos hCv0 (rpow_pos_of_pos (by linarith) _)
      have hG2_ge : δ * g T ≤ ε * G₂ T := by
        have h1 : δ ≤ ε * Cv := mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le
        calc δ * g T ≤ ε * Cv * g T := mul_le_mul_of_nonneg_right h1 (expSq_pos _ _).le
          _ = ε * G₂ T := by simp only [G₂]; ring
      linarith [abs_nonneg (u T)]
    have hcmp := coop_comparison (R := x_h) (T := T) (C := 1) (ε := ε)
      (y₁ := u) (y₂ := v)
      (b₁ := fun y => -(a / ν * y)) (c₁ := fun y => (E y + lam - μ) / ν)
      (e₁ := fun y => -(E y * f y / ν)) (d₁ := fun y => E y * f y / ν)
      (b₂ := fun y => -(a * y)) (c₂ := fun y => lam - ν⁻¹ * E y * f y)
      (e₂ := fun y => ν⁻¹ * E y) (d₂ := fun y => ν⁻¹ * E y)
      (B₁ := B₁) (B₂ := B₂) (G₁ := G₁) (G₂ := G₂) (U := Ioi 0)
      zero_le_one hε.le isOpen_Ioi (fun y hy => show (0 : ℝ) < y by linarith [hy.1])
      (fun y hy => (hu1 y hy).differentiableAt)
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have hev : deriv u =ᶠ[𝓝 y] u' := by
          filter_upwards [lt_mem_nhds hy0] with z hz; exact (hu1 z hz).deriv
        exact ((hu2 y hy0).congr_of_eventuallyEq hev).differentiableAt)
      (fun y hy => (hv1 y hy).differentiableAt)
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have hev : deriv v =ᶠ[𝓝 y] v' := by
          filter_upwards [lt_mem_nhds hy0] with z hz; exact (hv1 z hz).deriv
        exact ((hv2 y hy0).congr_of_eventuallyEq hev).differentiableAt)
      (fun y hy => (hB₁_d y hy).differentiableAt)
      (fun y hy => (hB₁_d2 y (by linarith [hy.1])).differentiableAt)
      (fun y hy => (hB₂_d y hy).differentiableAt)
      (fun y hy => (hB₂_d2 y (by linarith [hy.1])).differentiableAt)
      (fun y hy => (hG₁_d y hy).differentiableAt)
      (fun y hy => (hG₁_d2 y (by linarith [hy.1])).differentiableAt)
      (fun y _ => (hG₂_d y).differentiableAt)
      (fun y _ => (hG₂_d2 y).differentiableAt)
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have hev : deriv u =ᶠ[𝓝 y] u' := by
          filter_upwards [lt_mem_nhds hy0] with z hz; exact (hu1 z hz).deriv
        rw [hev.deriv_eq, (hu2 y hy0).deriv, (hu1 y hy0).deriv, H.hF y hy0.le]
        field_simp [hν0.ne']; ring)
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have hev : deriv v =ᶠ[𝓝 y] v' := by
          filter_upwards [lt_mem_nhds hy0] with z hz; exact (hv1 z hz).deriv
        rw [hev.deriv_eq, (hv2 y hy0).deriv, (hv1 y hy0).deriv, H.hF y hy0.le]
        ring)
      (fun y hy => by
        rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (H.hE y (by linarith [hy.1])).1
          (H.henv y (by linarith [hy.1])).1.le) hν0.le)])
      (fun y hy => by
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (H.hE y (by linarith [hy.1])).1)])
      (fun y hy => mul_pos (div_pos hA0 hfh0) (mul_pos (H.henv y (by linarith [hy.1])).1
        (rpow_pos_of_pos (by linarith [hy.1]) _)))
      (fun y hy => mul_pos hCv0 (rpow_pos_of_pos (by linarith [hy.1]) _))
      (fun y hy => hMB1 y hy.1) (fun y hy => hMB2 y hy.1)
      (fun y hy => hMG1 y hy.1) (fun y hy => hMG2 y hy.1)
      (by
        rw [one_mul]
        have ht_ge1 : 1 ≤ t x_h := one_le_rpow (by linarith) (by norm_num)
        have hB1_xh : B₁ x_h = A * t x_h := by simp only [B₁]; field_simp [hfh0.ne']
        have hG1p : 0 ≤ ε * G₁ x_h := mul_nonneg hε.le (mul_pos (div_pos hA0 hfh0)
          (mul_pos hfh0 (expSq_pos _ _))).le
        have hA_ge : |u x_h| ≤ A := by
          simp only [A]; have : 0 < 200 * P ^ 2 / a * f x_h * Cv := by positivity
          linarith [abs_nonneg (u x_h)]
        rw [hB1_xh]
        nlinarith [le_mul_of_one_le_right hA0.le ht_ge1])
      (by
        rw [one_mul]
        have ht_ge1 : 1 ≤ t x_h := one_le_rpow (by linarith) (by norm_num)
        have hG2p : 0 ≤ ε * G₂ x_h := mul_nonneg hε.le (mul_pos hCv0 (expSq_pos _ _)).le
        have hCv_ge : |v x_h| ≤ Cv := by simp only [Cv]; linarith [abs_nonneg (v x_h)]
        simp only [B₂]
        nlinarith [le_mul_of_one_le_right hCv0.le ht_ge1])
      (by simpa [one_mul] using hT1)
      (by simpa [one_mul] using hT2)
    simpa [one_mul] using hcmp x ⟨hx, hxT⟩
  -- Let `ε ↓ 0`
  dsimp only
  intro x hx
  have hx0 : 0 < x := by linarith
  have hG1p : 0 < G₁ x := mul_pos (div_pos hA0 hfh0) (mul_pos (H.henv x hx0.le).1 (expSq_pos _ _))
  have hG2p : 0 < G₂ x := mul_pos hCv0 (expSq_pos _ _)
  have huB : |u x| ≤ B₁ x := by
    apply le_of_forall_pos_le_add; intro δ hδ
    have h := (key (δ / G₁ x) (div_pos hδ hG1p) x hx).1
    rwa [div_mul_cancel₀ _ hG1p.ne'] at h
  have hvB : |v x| ≤ B₂ x := by
    apply le_of_forall_pos_le_add; intro δ hδ
    have h := (key (δ / G₂ x) (div_pos hδ hG2p) x hx).2
    rwa [div_mul_cancel₀ _ hG2p.ne'] at h
  have hu1 : |u x| ≤ A * (f x / f x_h) * (1 + x) ^ (1 / 4 : ℝ) := by
    convert huB using 1; simp only [B₁, t]; ring
  have hu2 : |u x| ≤ A * (1 + x) ^ (1 / 2 : ℝ) := by
    have hfg := hf_growth x hx
    have hpow : (1 + x) ^ (1 / 4 : ℝ) * (1 + x) ^ (1 / 4 : ℝ) = (1 + x) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc |u x| ≤ A * (f x / f x_h) * (1 + x) ^ (1 / 4 : ℝ) := hu1
      _ ≤ A * (1 + x) ^ (1 / 4 : ℝ) * (1 + x) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfg hA0.le)
            (rpow_nonneg (by linarith) _)
      _ = A * (1 + x) ^ (1 / 2 : ℝ) := by rw [mul_assoc, hpow]
  exact ⟨hu1, hu2, hvB⟩

/-! ### Section 4: Zero-flux hot derivatives and polynomial-order Gaussian moments -/

set_option maxHeartbeats 1200000 in
/-- **Step 3 (Hot derivative bounds and Gaussian-weighted hot moments)**:
from the pointwise bounds `|u(x)| ≤ A (1 + x)^{1/2}`, `|v(x)| ≤ Cv (1 + x)^{1/4}` on `[x_h, ∞)`
and the coupled ODE, proves:
- `|u'(x)| ≤ (4 * A + P² * A + P² * f x_h * Cv) * (1 + x)^{-1/2}` for all `x ≥ x_h`;
- `|v'(x)| ≤ (Cv * |lam| + P² * A + P² * f x_h * Cv) * (1 + x)^{-1/2}` for all `x ≥ x_h`;
- for any fixed `q ≥ 0` with `2 * (q + 2) ≤ a`, explicit Gaussian-weighted hot moments of
  `u, u', E u, E f v, u², (u')², (v')²` on `(x_h, ∞)`. -/
theorem hot_derivs_and_moments_at {a ν μ P Cq lam x_h A Cv q : ℝ}
    {E F f f' u u' v v' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (ha800 : 800 ≤ a) (hμ0 : 0 < μ) (hμa4 : 4 * μ ≤ a) (hlam : |lam| ≤ 1)
    (hxh1 : 1 ≤ x_h) (hxh2 : x_h ≤ 3 / 2)
    (hA0 : 0 ≤ A) (hCv0 : 0 ≤ Cv) (hq : 0 ≤ q) (haq : 2 * (q + 2) ≤ a)
    (hu1 : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu2 : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + F x * v x) / ν) x)
    (hv1 : ∀ x > 0, HasDerivAt v (v' x) x)
    (hv2 : ∀ x > 0, HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x) x)
    (hub : ∀ x ≥ x_h, |u x| ≤ A * (1 + x) ^ (1 / 2 : ℝ))
    (hvb : ∀ x ≥ x_h, |v x| ≤ Cv * (1 + x) ^ (1 / 4 : ℝ)) :
    let Du := 4 * A + P ^ 2 * A + P ^ 2 * f x_h * Cv
    let Dv := Cv * |lam| + P ^ 2 * A + P ^ 2 * f x_h * Cv
    (∀ x ≥ x_h, |u' x| ≤ Du * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      |v' x| ≤ Dv * (1 + x) ^ (-(1 / 2 : ℝ))) ∧
    -- Gaussian-weighted hot fuel, derivative, reaction, and squared-derivative moments of order `q`
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * |u x|) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * |u x| ≤ 3 ^ (q + 1) * A) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * |u' x|) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * |u' x| ≤ 3 ^ (q + 1) * Du) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * (E x * |u x|)) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * (E x * |u x|) ≤ 20 * 3 ^ (q + 1) * P ^ 2 * A) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * (F x * |v x|)) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * (F x * |v x|) ≤
        20 * 3 ^ (q + 1) * P ^ 2 * f x_h * Cv) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * u' x ^ 2) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * u' x ^ 2 ≤ 3 ^ (q + 1) * Du ^ 2) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * v' x ^ 2) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * v' x ^ 2 ≤ 3 ^ (q + 1) * Dv ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hν2 : ν ≤ 1 := H.hν2.le
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hν0]; linarith [H.hν1]
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hfh0 : 0 < f x_h := (H.henv x_h (by linarith)).1
  -- Power comparison on `[x_h, ∞)` gives `f(x) ≤ f(x_h) (1 + x)^{1/4}`
  have htail := htail_comparison ha0 hν0 hμ0 (by linarith) (by linarith : 0 < x_h)
    (f := f) (f' := f') (f'' := fun x => (a * x * f' x - (μ - E x) * f x) / ν)
    (fun x hx => (H.hode x (by linarith)).1)
    (fun x hx => (H.hode x (by linarith)).2)
    (fun x _ => by field_simp [hν0.ne']; ring)
    (fun x hx => (H.hE x (by linarith)).1)
    (fun x hx => (H.henv x (by linarith)).1)
    ⟨f 0, 1, fun x hx => by
      have h1 := (H.henv x (by linarith)).2
      have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      simpa [pow_one] using h1.trans (mul_le_mul_of_nonneg_left h2 (H.henv 0 le_rfl).1.le)⟩
  have hf_le : ∀ x ≥ x_h, f x ≤ f x_h * (1 + x) ^ (1 / 4 : ℝ) := by
    intro x hx
    have h1 := (htail.2 x hx).2
    have h2 : 1 ≤ x / x_h := (one_le_div (by linarith)).mpr hx
    have h3 : x / x_h ≤ 1 + x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h4 : (x / x_h) ^ (μ / a) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
      (rpow_le_rpow_of_exponent_le h2 (by rw [div_le_iff₀ ha0]; linarith)).trans
        (rpow_le_rpow (by linarith) h3 (by norm_num))
    exact h1.trans (mul_le_mul_of_nonneg_left h4 hfh0.le)
  -- Pointwise bounds on `E * |u|` and `F * |v|` for `x ≥ x_h`
  have hEu_bd : ∀ x ≥ x_h, E x * |u x| ≤ 20 * P ^ 2 * A * (1 + x) ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hE := directHyp_E_tail H (by linarith : 1 ≤ x)
    have hu := hub x hx
    have he : 20 * P ^ 2 / (1 + x) ^ 2 * (A * (1 + x) ^ (1 / 2 : ℝ)) =
        20 * P ^ 2 * A * (1 + x) ^ (-(3 / 2 : ℝ)) := by
      have hp : (1 + x) ^ (1 / 2 : ℝ) / (1 + x) ^ 2 = (1 + x) ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) from by exact_mod_cast (rpow_natCast (1 + x) 2).symm,
          ← rpow_sub h1x]; norm_num
      calc 20 * P ^ 2 / (1 + x) ^ 2 * (A * (1 + x) ^ (1 / 2 : ℝ))
          = 20 * P ^ 2 * A * ((1 + x) ^ (1 / 2 : ℝ) / (1 + x) ^ 2) := by ring
        _ = 20 * P ^ 2 * A * (1 + x) ^ (-(3 / 2 : ℝ)) := by rw [hp]
    exact (mul_le_mul hE hu (abs_nonneg _) (by positivity)).trans he.le
  have hFv_bd : ∀ x ≥ x_h, F x * |v x| ≤ 20 * P ^ 2 * f x_h * Cv * (1 + x) ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    rw [H.hF x (by linarith)]
    have hE := directHyp_E_tail H (by linarith : 1 ≤ x)
    have hf := hf_le x hx
    have hv := hvb x hx
    have hEF : E x * f x ≤ 20 * P ^ 2 / (1 + x) ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) :=
      mul_le_mul hE hf (H.henv x (by linarith)).1.le (by positivity)
    have he : 20 * P ^ 2 / (1 + x) ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) *
        (Cv * (1 + x) ^ (1 / 4 : ℝ)) = 20 * P ^ 2 * f x_h * Cv * (1 + x) ^ (-(3 / 2 : ℝ)) := by
      have hp : (1 + x) ^ (1 / 4 : ℝ) * (1 + x) ^ (1 / 4 : ℝ) / (1 + x) ^ 2 =
          (1 + x) ^ (-(3 / 2 : ℝ)) := by
        rw [← rpow_add h1x,
          show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) from by exact_mod_cast (rpow_natCast (1 + x) 2).symm,
          ← rpow_sub h1x]; norm_num
      calc 20 * P ^ 2 / (1 + x) ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) *
              (Cv * (1 + x) ^ (1 / 4 : ℝ))
          = 20 * P ^ 2 * f x_h * Cv * ((1 + x) ^ (1 / 4 : ℝ) * (1 + x) ^ (1 / 4 : ℝ) /
              (1 + x) ^ 2) := by ring
        _ = 20 * P ^ 2 * f x_h * Cv * (1 + x) ^ (-(3 / 2 : ℝ)) := by rw [hp]
    exact (mul_le_mul hEF hv (abs_nonneg _) (by positivity)).trans he.le
  -- Zero-flux representation for `u` (`d = a / ν`) and `v` (`d = a`)
  set gu : ℝ → ℝ := fun x => ν⁻¹ * ((E x + lam - μ) * u x + F x * v x)
  set gv : ℝ → ℝ := fun x => (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x
  have huc : ContinuousOn u (Ici x_h) := fun x hx =>
    (hu1 x (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici x_h) := fun x hx =>
    (hv1 x (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  have hEc_xh : ContinuousOn E (Ici x_h) := H.hEc.mono fun x hx => show (0 : ℝ) ≤ x by linarith [mem_Ici.mp hx]
  have hFc_xh : ContinuousOn F (Ici x_h) := H.hFc.mono fun x hx => show (0 : ℝ) ≤ x by linarith [mem_Ici.mp hx]
  have hgu_c : ContinuousOn gu (Ici x_h) :=
    continuousOn_const.mul ((((hEc_xh.add continuousOn_const).sub continuousOn_const).mul huc).add
      (hFc_xh.mul hvc))
  have hgv_c : ContinuousOn gv (Ici x_h) :=
    ((continuousOn_const.sub (continuousOn_const.mul hFc_xh)).mul hvc).sub
      ((continuousOn_const.mul hEc_xh).mul huc)
  have hgu_bd : ∀ x ≥ x_h, |gu x| ≤
      ν⁻¹ * ((|lam| + μ) * A * (1 + x) ^ (1 / 2 : ℝ) +
        (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(3 / 2 : ℝ))) := by
    intro x hx
    have hE0 := (H.hE x (by linarith)).1
    have hF0 : 0 ≤ F x := by rw [H.hF x (by linarith)]; exact mul_nonneg hE0 (H.henv x (by linarith)).1.le
    have h1 : |(E x + lam - μ) * u x + F x * v x| ≤
        (|lam| + μ) * |u x| + E x * |u x| + F x * |v x| := by
      have hsplit : (E x + lam - μ) * u x + F x * v x =
          (lam - μ) * u x + E x * u x + F x * v x := by ring
      rw [hsplit]
      have ha1 := abs_add_le ((lam - μ) * u x + E x * u x) (F x * v x)
      have ha2 := abs_add_le ((lam - μ) * u x) (E x * u x)
      simp only [abs_mul, abs_of_nonneg hE0, abs_of_nonneg hF0] at ha1 ha2
      have hlm : |lam - μ| ≤ |lam| + μ := by
        have := abs_sub lam μ; rwa [abs_of_pos hμ0] at this
      have hmul := mul_le_mul_of_nonneg_right hlm (abs_nonneg (u x))
      linarith
    have h2 : (|lam| + μ) * |u x| + E x * |u x| + F x * |v x| ≤
        (|lam| + μ) * A * (1 + x) ^ (1 / 2 : ℝ) +
          (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(3 / 2 : ℝ)) := by
      have t1 := mul_le_mul_of_nonneg_left (hub x hx) (by positivity : 0 ≤ |lam| + μ)
      have t2 := hEu_bd x hx
      have t3 := hFv_bd x hx
      linarith
    simp only [gu]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hν0.le)
  have hgv_bd : ∀ x ≥ x_h, |gv x| ≤
      |lam| * Cv * (1 + x) ^ (1 / 4 : ℝ) +
        (40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hE0 := (H.hE x (by linarith)).1
    have hF0 : 0 ≤ F x := by rw [H.hF x (by linarith)]; exact mul_nonneg hE0 (H.henv x (by linarith)).1.le
    have h1 : |(lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x| ≤
        |lam| * |v x| + ν⁻¹ * (F x * |v x|) + ν⁻¹ * (E x * |u x|) := by
      have hsplit : (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x =
          lam * v x - ν⁻¹ * (F x * v x) - ν⁻¹ * (E x * u x) := by ring
      rw [hsplit]
      have ha1 := abs_sub (lam * v x - ν⁻¹ * (F x * v x)) (ν⁻¹ * (E x * u x))
      have ha2 := abs_sub (lam * v x) (ν⁻¹ * (F x * v x))
      simp only [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE0, abs_of_nonneg hF0] at ha1 ha2
      linarith
    have t1 := mul_le_mul_of_nonneg_left (hvb x hx) (abs_nonneg lam)
    have t2 : ν⁻¹ * (F x * |v x|) ≤ 40 * P ^ 2 * f x_h * Cv * (1 + x) ^ (-(3 / 2 : ℝ)) := by
      have h := mul_le_mul hνi (hFv_bd x hx) (mul_nonneg hF0 (abs_nonneg _)) (by norm_num)
      linarith
    have t3 : ν⁻¹ * (E x * |u x|) ≤ 40 * P ^ 2 * A * (1 + x) ^ (-(3 / 2 : ℝ)) := by
      have h := mul_le_mul hνi (hEu_bd x hx) (mul_nonneg hE0 (abs_nonneg _)) (by norm_num)
      linarith
    simp only [gv]
    linarith
  have hflux_u := (zero_flux_repr_of_ode (d := a / ν) (R := x_h) (C := A)
    (K := ν⁻¹ * ((|lam| + μ) * A + 20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv)) (q := 1 / 2)
    (by positivity) hxh1 hA0 (by positivity) (by norm_num)
    (fun x hx => hu1 x (by linarith))
    (fun x hx => (hu2 x (by linarith)).congr_deriv (by simp only [gu]; field_simp [hν0.ne']; ring))
    hgu_c hub
    (fun x hx => (hgu_bd x hx).trans (by
      have h1x : 1 ≤ 1 + x := by linarith
      have hp : (1 + x) ^ (-(3 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow_of_exponent_le h1x (by norm_num)
      have hcoeff : 0 ≤ 20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv := by positivity
      have hmul := mul_le_mul_of_nonneg_left hp hcoeff
      have := inv_nonneg.mpr hν0.le
      nlinarith))).2
  have hflux_v := (zero_flux_repr_of_ode (d := a) (R := x_h) (C := Cv)
    (K := |lam| * Cv + 40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) (q := 1 / 4)
    ha0 hxh1 hCv0 (by positivity) (by norm_num)
    (fun x hx => hv1 x (by linarith))
    (fun x hx => (hv2 x (by linarith)).congr_deriv (by simp only [gv]; ring))
    hgv_c
    (fun x hx => (hvb x hx).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hCv0))
    (fun x hx => (hgv_bd x hx).trans (by
      have h1x : 1 ≤ 1 + x := by linarith
      have hp : (1 + x) ^ (-(3 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
        rpow_le_rpow_of_exponent_le h1x (by norm_num)
      have hcoeff : 0 ≤ 40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv := by positivity
      have hmul := mul_le_mul_of_nonneg_left hp hcoeff
      linarith))).2
  -- Pointwise bounds on `|u'(x)|` and `|v'(x)|` for `x ≥ x_h`
  set Du : ℝ := 4 * A + P ^ 2 * A + P ^ 2 * f x_h * Cv
  set Dv : ℝ := Cv * |lam| + P ^ 2 * A + P ^ 2 * f x_h * Cv
  have hDu0 : 0 ≤ Du := by positivity
  have hDv0 : 0 ≤ Dv := by positivity
  have hderiv_bds : ∀ x ≥ x_h, |u' x| ≤ Du * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      |v' x| ≤ Dv * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxh1 hx
    have hx0 : 0 < x := by linarith
    have h1x : 0 < 1 + x := by linarith
    have h1x_inv : 1 / x ≤ 2 / (1 + x) := by rw [div_le_div_iff₀ hx0 h1x]; linarith only [hx1]
    have hd_u : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [ha800, hν2]
    have hx12 : 1 ≤ x * (1 + x) := by nlinarith only [hx1]
    have hdx_u : 2 * (1 / 2 : ℝ) ≤ (a / ν) * x * (1 + x) := by
      have : 1 ≤ (a / ν) * (x * (1 + x)) := by nlinarith only [ha800, hd_u, hx12]
      linarith only [this]
    have hdx_u2 : 2 * (-(3 / 2 : ℝ)) ≤ (a / ν) * x * (1 + x) := by linarith only [hdx_u]
    have hdx_v : 2 * (1 / 4 : ℝ) ≤ a * x * (1 + x) := by
      have : 1 ≤ a * (x * (1 + x)) := by nlinarith only [ha800, hx12]
      linarith only [this]
    have hdx_v2 : 2 * (-(3 / 2 : ℝ)) ≤ a * x * (1 + x) := by linarith only [hdx_v]
    obtain ⟨hIu_half, htu_half⟩ := gw_poly_tail_le (d := a / ν) (x := x) (q := 1 / 2)
      (by positivity) hx0 hdx_u
    obtain ⟨hIu_m32, htu_m32⟩ := gw_poly_tail_le (d := a / ν) (x := x) (q := -(3 / 2))
      (by positivity) hx0 hdx_u2
    obtain ⟨hIv_qtr, htv_qtr⟩ := gw_poly_tail_le (d := a) (x := x) (q := 1 / 4) ha0 hx0 hdx_v
    obtain ⟨hIv_m32, htv_m32⟩ := gw_poly_tail_le (d := a) (x := x) (q := -(3 / 2)) ha0 hx0 hdx_v2
    constructor
    · -- `|u'(x)|`
      obtain ⟨hInt_u, hEq_u⟩ := hflux_u x hx
      have hgw_pos := gw_pos (a / ν) x
      have habs : gw (a / ν) x * |u' x| ≤ ∫ y in Ioi x, gw (a / ν) y * |gu y| := by
        rw [← abs_of_pos hgw_pos, ← abs_mul, hEq_u, abs_neg, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos (a / ν) y)]
      have hmaj : ∫ y in Ioi x, gw (a / ν) y * |gu y| ≤
          (ν⁻¹ * ((|lam| + μ) * A)) * (∫ y in Ioi x, gw (a / ν) y * (1 + y) ^ (1 / 2 : ℝ)) +
          (ν⁻¹ * (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv)) *
            (∫ y in Ioi x, gw (a / ν) y * (1 + y) ^ (-(3 / 2 : ℝ))) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hIu_half.const_mul _) (hIu_m32.const_mul _)]
        have hInt_abs : IntegrableOn (fun y => gw (a / ν) y * |gu y|) (Ioi x) :=
          IntegrableOn.congr_fun hInt_u.norm (fun y _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos (a / ν) y)]) measurableSet_Ioi
        refine setIntegral_mono_on hInt_abs
          ((hIu_half.const_mul _).add (hIu_m32.const_mul _)) measurableSet_Ioi fun y hy => ?_
        have h := mul_le_mul_of_nonneg_left (hgu_bd y (le_trans hx hy.le)) (gw_pos (a / ν) y).le
        linarith
      have hcomb := (habs.trans hmaj).trans (add_le_add
        (mul_le_mul_of_nonneg_left htu_half (by positivity))
        (mul_le_mul_of_nonneg_left htu_m32 (by positivity)))
      -- Factor out `gw (a / ν) x` and cancel `ν⁻¹ * (a / ν)⁻¹ = a⁻¹`
      have hcancel : ∀ c : ℝ, ν⁻¹ * c * (2 / (a / ν * x) * gw (a / ν) x) =
          gw (a / ν) x * (2 * c / (a * x)) := fun c => by field_simp [hν0.ne', ha0.ne', hx0.ne']
      have hcomb' : gw (a / ν) x * |u' x| ≤ gw (a / ν) x *
          (2 * ((|lam| + μ) * A) / (a * x) * (1 + x) ^ (1 / 2 : ℝ) +
           2 * (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv) / (a * x) *
             (1 + x) ^ (-(3 / 2 : ℝ))) := by
        calc gw (a / ν) x * |u' x|
            ≤ ν⁻¹ * ((|lam| + μ) * A) * (2 / (a / ν * x) * gw (a / ν) x) *
                (1 + x) ^ (1 / 2 : ℝ) +
              ν⁻¹ * (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv) *
                (2 / (a / ν * x) * gw (a / ν) x) * (1 + x) ^ (-(3 / 2 : ℝ)) := by linarith only [hcomb]
          _ = _ := by rw [hcancel, hcancel]; ring
      have hu'_le := le_of_mul_le_mul_left hcomb' hgw_pos
      have hp1 : (1 + x) ^ (1 / 2 : ℝ) / (1 + x) = (1 + x) ^ (-(1 / 2 : ℝ)) := by
        rw [← rpow_sub_one h1x.ne']; norm_num
      have ht1 : 2 * ((|lam| + μ) * A) / (a * x) * (1 + x) ^ (1 / 2 : ℝ) ≤
          4 * A * (1 + x) ^ (-(1 / 2 : ℝ)) := by
        have hcoeff : 2 * (|lam| + μ) / a ≤ 2 := by
          rw [div_le_iff₀ ha0]; linarith only [hlam, hμa4, ha800]
        have hstep1 : 2 * ((|lam| + μ) * A) / (a * x) = (2 * (|lam| + μ) / a) * A * (1 / x) := by ring
        rw [hstep1]
        calc (2 * (|lam| + μ) / a) * A * (1 / x) * (1 + x) ^ (1 / 2 : ℝ)
            ≤ 2 * A * (2 / (1 + x)) * (1 + x) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_right hcoeff hA0) h1x_inv (by positivity)
                  (by positivity))
                (rpow_nonneg h1x.le _)
          _ = 4 * A * ((1 + x) ^ (1 / 2 : ℝ) / (1 + x)) := by ring
          _ = 4 * A * (1 + x) ^ (-(1 / 2 : ℝ)) := by rw [hp1]
      have ht2 : 2 * (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv) / (a * x) *
          (1 + x) ^ (-(3 / 2 : ℝ)) ≤ (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
        have hax : 40 / (a * x) ≤ 1 := by
          rw [div_le_one (mul_pos ha0 hx0)]; nlinarith only [ha800, hx1]
        have hpow : (1 + x) ^ (-(3 / 2 : ℝ)) ≤ (1 + x) ^ (-(1 / 2 : ℝ)) :=
          rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by norm_num)
        have hstep : 2 * (20 * P ^ 2 * A + 20 * P ^ 2 * f x_h * Cv) / (a * x) =
            (40 / (a * x)) * (P ^ 2 * A + P ^ 2 * f x_h * Cv) := by ring
        rw [hstep]
        calc (40 / (a * x)) * (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(3 / 2 : ℝ))
            ≤ 1 * (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hax (by positivity)) hpow
                (rpow_nonneg h1x.le _) (by positivity)
          _ = (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(1 / 2 : ℝ)) := by ring
      simp only [Du]; linarith only [hu'_le, ht1, ht2]
    · -- `|v'(x)|`
      obtain ⟨hInt_v, hEq_v⟩ := hflux_v x hx
      have hgw_pos := gw_pos a x
      have habs : gw a x * |v' x| ≤ ∫ y in Ioi x, gw a y * |gv y| := by
        rw [← abs_of_pos hgw_pos, ← abs_mul, hEq_v, abs_neg, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a y)]
      have hmaj : ∫ y in Ioi x, gw a y * |gv y| ≤
          (|lam| * Cv) * (∫ y in Ioi x, gw a y * (1 + y) ^ (1 / 4 : ℝ)) +
          (40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) *
            (∫ y in Ioi x, gw a y * (1 + y) ^ (-(3 / 2 : ℝ))) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hIv_qtr.const_mul _) (hIv_m32.const_mul _)]
        have hInt_abs : IntegrableOn (fun y => gw a y * |gv y|) (Ioi x) :=
          IntegrableOn.congr_fun hInt_v.norm (fun y _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a y)]) measurableSet_Ioi
        refine setIntegral_mono_on hInt_abs
          ((hIv_qtr.const_mul _).add (hIv_m32.const_mul _)) measurableSet_Ioi fun y hy => ?_
        have h := mul_le_mul_of_nonneg_left (hgv_bd y (le_trans hx hy.le)) (gw_pos a y).le
        linarith
      have hcomb := (habs.trans hmaj).trans (add_le_add
        (mul_le_mul_of_nonneg_left htv_qtr (by positivity))
        (mul_le_mul_of_nonneg_left htv_m32 (by positivity)))
      have hcomb' : gw a x * |v' x| ≤ gw a x *
          (2 * (|lam| * Cv) / (a * x) * (1 + x) ^ (1 / 4 : ℝ) +
           2 * (40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) / (a * x) *
             (1 + x) ^ (-(3 / 2 : ℝ))) := by
        calc gw a x * |v' x|
            ≤ |lam| * Cv * (2 / (a * x) * gw a x * (1 + x) ^ (1 / 4 : ℝ)) +
              (40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) *
                (2 / (a * x) * gw a x * (1 + x) ^ (-(3 / 2 : ℝ))) := hcomb
          _ = _ := by ring
      have hv'_le := le_of_mul_le_mul_left hcomb' hgw_pos
      have ht1 : 2 * (|lam| * Cv) / (a * x) * (1 + x) ^ (1 / 4 : ℝ) ≤
          Cv * |lam| * (1 + x) ^ (-(1 / 2 : ℝ)) := by
        have h4a : 4 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [ha800]
        have hp : (1 + x) ^ (1 / 4 : ℝ) / (1 + x) ≤ (1 + x) ^ (-(1 / 2 : ℝ)) := by
          rw [← rpow_sub_one h1x.ne']
          exact rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by norm_num)
        have hstep : 2 * (|lam| * Cv) / (a * x) = (2 / a) * (Cv * |lam|) * (1 / x) := by ring
        rw [hstep]
        calc (2 / a) * (Cv * |lam|) * (1 / x) * (1 + x) ^ (1 / 4 : ℝ)
            ≤ (2 / a) * (Cv * |lam|) * (2 / (1 + x)) * (1 + x) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1x_inv (by positivity)) (rpow_nonneg h1x.le _)
          _ = (4 / a) * (Cv * |lam|) * ((1 + x) ^ (1 / 4 : ℝ) / (1 + x)) := by ring
          _ ≤ 1 * (Cv * |lam|) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h4a (by positivity)) hp
                (by positivity) (by positivity)
          _ = Cv * |lam| * (1 + x) ^ (-(1 / 2 : ℝ)) := by ring
      have ht2 : 2 * (40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) / (a * x) *
          (1 + x) ^ (-(3 / 2 : ℝ)) ≤ (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
        have hax : 80 / (a * x) ≤ 1 := by
          rw [div_le_one (mul_pos ha0 hx0)]; nlinarith only [ha800, hx1]
        have hpow : (1 + x) ^ (-(3 / 2 : ℝ)) ≤ (1 + x) ^ (-(1 / 2 : ℝ)) :=
          rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by norm_num)
        have hstep : 2 * (40 * P ^ 2 * A + 40 * P ^ 2 * f x_h * Cv) / (a * x) =
            (80 / (a * x)) * (P ^ 2 * A + P ^ 2 * f x_h * Cv) := by ring
        rw [hstep]
        calc (80 / (a * x)) * (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(3 / 2 : ℝ))
            ≤ 1 * (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hax (by positivity)) hpow
                (rpow_nonneg h1x.le _) (by positivity)
          _ = (P ^ 2 * A + P ^ 2 * f x_h * Cv) * (1 + x) ^ (-(1 / 2 : ℝ)) := by ring
      simp only [Dv]; linarith only [hv'_le, ht1, ht2]
  -- Gaussian-weighted hot moments of order `q ≥ 0`
  have htail_q1 : IntegrableOn (fun x => gw a x * (1 + x) ^ (q + 1)) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ (q + 1) ≤ 3 ^ (q + 1) := by
    have hdx : 2 * (q + 1) ≤ a * x_h * (1 + x_h) := by
      have h1 : 1 ≤ x_h * (1 + x_h) := by nlinarith only [hxh1]
      have h2 : a ≤ a * (x_h * (1 + x_h)) := by nlinarith only [ha0, h1]
      linarith only [haq, h2]
    obtain ⟨hI, hle⟩ := gw_poly_tail_le (d := a) (x := x_h) (q := q + 1) ha0 (by linarith) hdx
    refine ⟨hI, hle.trans ?_⟩
    have hgw1 : gw a x_h ≤ 1 := by unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x_h]
    have h2ax : 2 / (a * x_h) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h3 : (1 + x_h) ^ (q + 1) ≤ 3 ^ (q + 1) :=
      rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc 2 / (a * x_h) * gw a x_h * (1 + x_h) ^ (q + 1)
        ≤ 1 * 1 * 3 ^ (q + 1) :=
          mul_le_mul (mul_le_mul h2ax hgw1 (gw_pos a x_h).le zero_le_one) h3
            (rpow_nonneg (by linarith) _) (by norm_num)
      _ = 3 ^ (q + 1) := by ring
  have hmom_aux : ∀ (φ : ℝ → ℝ) (M : ℝ), 0 ≤ M → ContinuousOn φ (Ioi x_h) →
      (∀ x > x_h, 0 ≤ φ x ∧ φ x ≤ M * (1 + x) ^ (1 : ℝ)) →
      IntegrableOn (fun x => gw a x * (1 + x) ^ q * φ x) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * φ x ≤ 3 ^ (q + 1) * M := by
    intro φ M hM hφc hφb
    have hInt : IntegrableOn (fun x => gw a x * (1 + x) ^ q * φ x) (Ioi x_h) := by
      refine Integrable.mono' (htail_q1.1.const_mul M) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ((continuous_gw a).continuousOn.mul ?_).mul hφc
        intro x hx
        exact ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by linarith [mem_Ioi.mp hx] : (1 + x) ≠ 0))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have h1x : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
        obtain ⟨hφ0, hφ1⟩ := hφb x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (gw_pos a x).le
          (rpow_nonneg h1x.le q)) hφ0)]
        have hp : (1 + x) ^ q * (1 + x) ^ (1 : ℝ) = (1 + x) ^ (q + 1) := (rpow_add h1x q 1).symm
        calc gw a x * (1 + x) ^ q * φ x
            ≤ gw a x * (1 + x) ^ q * (M * (1 + x) ^ (1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hφ1 (mul_nonneg (gw_pos a x).le (rpow_nonneg h1x.le q))
          _ = M * (gw a x * ((1 + x) ^ q * (1 + x) ^ (1 : ℝ))) := by ring
          _ = M * (gw a x * (1 + x) ^ (q + 1)) := by rw [hp]
    refine ⟨hInt, ?_⟩
    have hle : ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * φ x ≤
        ∫ x in Ioi x_h, M * (gw a x * (1 + x) ^ (q + 1)) := by
      refine setIntegral_mono_on hInt (htail_q1.1.const_mul M) measurableSet_Ioi fun x hx => ?_
      have h1x : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
      have hp : (1 + x) ^ q * (1 + x) ^ (1 : ℝ) = (1 + x) ^ (q + 1) := (rpow_add h1x q 1).symm
      calc gw a x * (1 + x) ^ q * φ x
          ≤ gw a x * (1 + x) ^ q * (M * (1 + x) ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hφb x hx).2 (mul_nonneg (gw_pos a x).le (rpow_nonneg h1x.le q))
        _ = M * (gw a x * (1 + x) ^ (q + 1)) := by rw [← hp]; ring
    rw [integral_const_mul] at hle
    exact hle.trans (by nlinarith [htail_q1.2])
  have hu'c : ContinuousOn u' (Ioi x_h) := fun x hx =>
    (hu2 x (by linarith [mem_Ioi.mp hx])).continuousAt.continuousWithinAt
  have hv'c : ContinuousOn v' (Ioi x_h) := fun x hx =>
    (hv2 x (by linarith [mem_Ioi.mp hx])).continuousAt.continuousWithinAt
  refine ⟨hderiv_bds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmom_aux (fun x => |u x|) A hA0 (huc.mono Ioi_subset_Ici_self).abs fun x hx =>
      ⟨abs_nonneg _, (hub x hx.le).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hA0)⟩
  · exact hmom_aux (fun x => |u' x|) Du hDu0 hu'c.abs fun x hx =>
      ⟨abs_nonneg _, (hderiv_bds x hx.le).1.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hDu0)⟩
  · have h := hmom_aux (fun x => E x * |u x|) (20 * P ^ 2 * A) (by positivity)
      ((hEc_xh.mono Ioi_subset_Ici_self).mul (huc.mono Ioi_subset_Ici_self).abs) fun x hx =>
      ⟨mul_nonneg (H.hE x (by linarith)).1 (abs_nonneg _),
        (hEu_bd x hx.le).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity))⟩
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  · have h := hmom_aux (fun x => F x * |v x|) (20 * P ^ 2 * f x_h * Cv) (by positivity)
      ((hFc_xh.mono Ioi_subset_Ici_self).mul (hvc.mono Ioi_subset_Ici_self).abs) fun x hx =>
      ⟨mul_nonneg (by
          rw [H.hF x (by linarith)]
          exact mul_nonneg (H.hE x (by linarith)).1 (H.henv x (by linarith)).1.le)
          (abs_nonneg _),
        (hFv_bd x hx.le).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity))⟩
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  · exact hmom_aux (fun x => u' x ^ 2) (Du ^ 2) (sq_nonneg _) (hu'c.pow 2) fun x hx => by
      refine ⟨sq_nonneg _, ?_⟩
      have h1 := (hderiv_bds x hx.le).1
      have h2 : u' x ^ 2 ≤ (Du * (1 + x) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [← sq_abs (u' x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine h2.trans ?_
      rw [mul_pow]
      have hp : ((1 + x) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (1 + x) ^ (1 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul (by linarith)]
        exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
  · exact hmom_aux (fun x => v' x ^ 2) (Dv ^ 2) (sq_nonneg _) (hv'c.pow 2) fun x hx => by
      refine ⟨sq_nonneg _, ?_⟩
      have h1 := (hderiv_bds x hx.le).2
      have h2 : v' x ^ 2 ≤ (Dv * (1 + x) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [← sq_abs (v' x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine h2.trans ?_
      rw [mul_pow]
      have hp : ((1 + x) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (1 + x) ^ (1 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul (by linarith)]
        exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

set_option maxHeartbeats 2400000 in
/-- **Bundled opaque-`a` Lemma `centralspacev4:hot` for a single real coupled eigenpair `(w, lam)`**:
combines Steps 1–3 cleanly without unfolding `mZero`. -/
theorem centralspacev4_hot_column_at {a ν μ P Cq lam N_col N_D N_mode Hexp q K_h : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (H : DirectHyp a ν μ P innerC0 Cq Pr.E Pr.F f f')
    (hPr_μ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμa4 : 4 * μ ≤ a) (hlam : |lam| ≤ 1)
    (hNcol : 0 ≤ N_col) (hND : 0 ≤ N_D) (hNmode : 0 ≤ N_mode)
    (hHexp : 0 ≤ Hexp) (hq : 0 ≤ q) (haq : 2 * (q + 2) ≤ a)
    (hKh : 20 + 200 * (Hexp + 10) ≤ K_h)
    (hP_log : 2 * K_h * log P + 4 ≤ P)
    (hP_exp : 400 * (Hexp + 10) * log P ≤ 3 * P)
    (hP_a : 600 * a ≤ P)
    (hP_small : 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 17) +
        200 * (2 * N_mode * (a + 1) ^ 22 + 1)) * P ^ (-(Hexp + 2)) < a)
    (hf_inf : ∃ c₀ > 0, ∀ᶠ x in atTop, c₀ ≤ f x)
    (w : (ouDomain ha).prod (ouDomain ha))
    (hw_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) w =
      (lam : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hw_star : star (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hw_norm : ‖(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hw_f1 : formNormSq ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤
      (N_D * (a + 1) ^ 17) ^ 2)
    (hw_f2 : formNormSq ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤
      (N_D * (a + 1) ^ 17) ^ 2)
    (hw_xh : ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2
      (xof P innerC0 (K_h * log P))‖ ≤ N_mode * (a + 1) ^ 22) :
    let x_h := xof P innerC0 (K_h * log P)
    let N_h := (4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) + 400 * N_mode + 400) * (a + 1) ^ 22
    let u : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
    -- `centralspacev4:hotpoint` & `centralspacev4:hottempderivative` (both complex `‖ouRep‖` and real forms)
    (∀ x ≥ x_h,
      ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        N_h * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_h * P ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_h * P ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        2 * N_h * P ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        N_h * (|lam| + P ^ (-Hexp)) * (1 + x) ^ (-(1 / 2 : ℝ))) ∧
    -- Gaussian-weighted hot fuel, derivative, reaction, and squared-derivative moments of order `q`
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * |u x|) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * |u x| ≤ 3 ^ (q + 1) * N_h * P ^ (-Hexp)) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * |u' x|) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * |u' x| ≤ 3 ^ (q + 1) * N_h * P ^ (-Hexp)) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * (Pr.E x * |u x|)) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * (Pr.E x * |u x|) ≤
        20 * 3 ^ (q + 1) * N_h * P ^ (-Hexp)) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * (Pr.F x * |v x|)) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * (Pr.F x * |v x|) ≤
        20 * 3 ^ (q + 1) * N_h * P ^ (-Hexp)) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * u' x ^ 2) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * u' x ^ 2 ≤ 3 ^ (q + 1) * (N_h * P ^ (-Hexp)) ^ 2) ∧
    (IntegrableOn (fun x => gw a x * (1 + x) ^ q * v' x ^ 2) (Ioi x_h) ∧
      ∫ x in Ioi x_h, gw a x * (1 + x) ^ q * v' x ^ 2 ≤
        3 ^ (q + 1) * (N_h * (|lam| + P ^ (-Hexp))) ^ 2) := by
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have ha1 : 1 ≤ a + 1 := by linarith
  set w1 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp w.2).1⟩
  set w2 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp w.2).2⟩
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha w1 (congrArg Prod.fst hw_star)
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha w2 (congrArg Prod.snd hw_star)
  obtain ⟨hode_u, hode_v⟩ := real_coupled_ode Pr ha hν1 hν2.le hPEc hPFc w hw_star hw_eig
  simp only [hPr_μ] at hode_u hode_v
  set u : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  set u' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  set v : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  set v' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  -- Global conjugated point bound from `norm_ouRep_le_of_norm_form`
  set Cp : ℝ := (2 * N_col + 2 * N_D) * (a + 1) ^ 17
  have hCp0 : 0 ≤ Cp := by positivity
  have h1_norm : ‖(w1 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 :=
    (le_max_left _ _).trans hw_norm
  have h2_norm : ‖(w2 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 :=
    (le_max_right _ _).trans hw_norm
  have hpre_each : ∀ x ≥ 0, |u x| ≤ Cp * exp (a * x ^ 2 / 4) ∧ |v x| ≤ Cp * exp (a * x ^ 2 / 4) := by
    intro x hx
    have hpow : (a + 1) ^ 3 ≤ (a + 1) ^ 17 := pow_le_pow_right₀ ha1 (by norm_num)
    have hcoeff : 2 * (N_col * (a + 1) ^ 2) * (a + 1) + 2 * Real.sqrt ((N_D * (a + 1) ^ 17) ^ 2) ≤ Cp := by
      rw [Real.sqrt_sq (by positivity)]
      have h1 : 2 * (N_col * (a + 1) ^ 2) * (a + 1) = 2 * N_col * (a + 1) ^ 3 := by ring
      have h2 : 2 * N_col * (a + 1) ^ 3 ≤ 2 * N_col * (a + 1) ^ 17 :=
        mul_le_mul_of_nonneg_left hpow (by linarith only [hNcol])
      have h3 : 2 * N_col * (a + 1) ^ 17 + 2 * (N_D * (a + 1) ^ 17) = Cp := by simp only [Cp]; ring
      linarith only [h1, h2, h3]
    have hb1 := norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w1) hx h1_norm hw_f1
    have hb2 := norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w2) hx h2_norm hw_f2
    rw [(h1_0 x hx).2] at hb1
    rw [(h2_0 x hx).2] at hb2
    exact ⟨hb1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le),
      hb2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le)⟩
  -- Step 1 with `H₁ = Hexp + 4`
  set H₁ : ℝ := Hexp + 4
  have hH₁ : 1 ≤ H₁ := by linarith only [hHexp]
  obtain ⟨hxh1, hxh2, huxh, hfxh⟩ := hot_boundary_decay_at H hlam hμ1 hCp0 hH₁ (by linarith only [hKh])
    hP_log (by linarith only [hP_exp]) hP_a
    (fun x hx => (hode_u x hx).1) (fun x hx => (hode_u x hx).2)
    (fun x hx => (hpre_each x hx.1).1) (fun x hx => (hpre_each x hx.1).2)
  set x_h := xof P innerC0 (K_h * log P)
  have hvxh : |v x_h| ≤ N_mode * (a + 1) ^ 22 := by
    have h := hw_xh; rwa [(h2_0 x_h (by linarith only [hxh1])).2] at h
  -- Verify `hr_small` and `hcross` for Step 2
  have hr_small : 40 * P ^ 2 * f x_h ≤ 1 := by
    have h1 : P ^ 2 * P ^ (-(H₁ + 4)) = P ^ (-(H₁ + 2)) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
    have h2 : P ^ (-(H₁ + 2)) ≤ P ^ (-3 : ℝ) :=
      rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH₁])
    have h3 : P ^ (-3 : ℝ) ≤ 1 / 40 := by
      rw [rpow_neg hP0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_eq_one_div]
      have hp3 : (40 : ℝ) ≤ P ^ 3 := by
        have h4 : (4 : ℝ) ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hPl]) 3
        norm_num at h4; linarith only [h4]
      exact one_div_le_one_div_of_le (by norm_num) hp3
    calc 40 * P ^ 2 * f x_h = 40 * (P ^ 2 * f x_h) := by ring
      _ ≤ 40 * (P ^ 2 * P ^ (-(H₁ + 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfxh (sq_nonneg _)) (by norm_num)
      _ = 40 * P ^ (-(H₁ + 2)) := by rw [h1]
      _ ≤ 40 * (1 / 40) := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)
      _ = 1 := by norm_num
  set Cv : ℝ := 2 * |v x_h| + 1
  set A : ℝ := 2 * |u x_h| + 200 * P ^ 2 / a * f x_h * Cv
  have hCv_le : Cv ≤ 2 * N_mode * (a + 1) ^ 22 + 1 := by simp only [Cv]; linarith only [hvxh]
  have hA_le : A ≤ (2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) + 200 * (2 * N_mode * (a + 1) ^ 22 + 1)) *
      P ^ (-H₁) := by
    have hP2f : P ^ 2 * f x_h ≤ P ^ (-H₁) := by
      have h1 : P ^ 2 * P ^ (-(H₁ + 4)) = P ^ (-(H₁ + 2)) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
      have h2 : P ^ (-(H₁ + 2)) ≤ P ^ (-H₁) :=
        rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH₁])
      calc P ^ 2 * f x_h ≤ P ^ 2 * P ^ (-(H₁ + 4)) := mul_le_mul_of_nonneg_left hfxh (sq_nonneg _)
        _ ≤ P ^ (-H₁) := by rw [h1]; exact h2
    have ha_inv : 1 / a ≤ 1 := by rw [div_le_one ha]; linarith only [ha800]
    have hterm2 : 200 * P ^ 2 / a * f x_h * Cv ≤
        200 * (2 * N_mode * (a + 1) ^ 22 + 1) * P ^ (-H₁) := by
      have hCv0 : 0 ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h)]
      calc 200 * P ^ 2 / a * f x_h * Cv = (1 / a) * (200 * Cv * (P ^ 2 * f x_h)) := by ring
        _ ≤ 1 * (200 * (2 * N_mode * (a + 1) ^ 22 + 1) * P ^ (-H₁)) :=
            mul_le_mul ha_inv
              (mul_le_mul (by linarith only [hCv_le]) hP2f
                (mul_nonneg (sq_nonneg _) (H.henv x_h (by linarith only [hxh1])).1.le)
                (by positivity))
              (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (H.henv x_h (by linarith only [hxh1])).1.le))
              zero_le_one
        _ = 200 * (2 * N_mode * (a + 1) ^ 22 + 1) * P ^ (-H₁) := one_mul _
    simp only [A]; linarith only [huxh, hterm2]
  have hcross : 40 * P ^ 2 * A < a / 32 * Cv := by
    have hCv1 : 1 ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h)]
    have hP2H1 : P ^ 2 * P ^ (-H₁) = P ^ (-(Hexp + 2)) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; simp only [H₁]; ring
    have h1 : 40 * P ^ 2 * A ≤ 40 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) +
        200 * (2 * N_mode * (a + 1) ^ 22 + 1)) * P ^ (-(Hexp + 2)) := by
      calc 40 * P ^ 2 * A ≤ 40 * P ^ 2 * ((2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) +
            200 * (2 * N_mode * (a + 1) ^ 22 + 1)) * P ^ (-H₁)) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ = 40 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) + 200 * (2 * N_mode * (a + 1) ^ 22 + 1)) *
            (P ^ 2 * P ^ (-H₁)) := by ring
        _ = _ := by rw [hP2H1]
    have h2 : 40 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) + 200 * (2 * N_mode * (a + 1) ^ 22 + 1)) *
        P ^ (-(Hexp + 2)) < a / 32 := by
      have he : 32 * (40 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) +
          200 * (2 * N_mode * (a + 1) ^ 22 + 1)) * P ^ (-(Hexp + 2))) =
          40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 17) +
          200 * (2 * N_mode * (a + 1) ^ 22 + 1)) * P ^ (-(Hexp + 2)) := by
        simp only [Cp]; ring
      linarith only [hP_small, he]
    nlinarith only [h1, h2, hCv1, ha]
  -- Step 2: Cooperative comparison on `[x_h, ∞)`
  have hcoop := hot_coop_comparison_at H ha800 hμ0 hμa4 hlam hxh1 hxh2 (by positivity : 0 ≤ 2 * Cp)
    hf_inf (fun x hx => (hode_u x hx).1) (fun x hx => (hode_u x hx).2)
    (fun x hx => (hode_v x hx).1) (fun x hx => (hode_v x hx).2)
    (fun x hx => by linarith only [(hpre_each x hx).1, (hpre_each x hx).2])
    hr_small hcross
  -- Step 3: Zero-flux derivatives & moments
  have hA0 : 0 ≤ A := by
    have hfxh0 : 0 ≤ f x_h := (H.henv x_h (by linarith only [hxh1])).1.le
    have hCv0 : 0 ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h)]
    have h1 : 0 ≤ 2 * |u x_h| := by linarith only [abs_nonneg (u x_h)]
    have h2 : 0 ≤ 200 * P ^ 2 / a * f x_h * Cv := by positivity
    simp only [A]; linarith only [h1, h2]
  have hCv0 : 0 ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h)]
  obtain ⟨hderivs, hmu, hmu', hmEu, hmFv, hmu'2, hmv'2⟩ :=
    hot_derivs_and_moments_at H ha800 hμ0 hμa4 hlam hxh1 hxh2 hA0 hCv0 hq haq
      (fun x hx => (hode_u x hx).1) (fun x hx => (hode_u x hx).2)
      (fun x hx => (hode_v x hx).1) (fun x hx => (hode_v x hx).2)
      (fun x hx => (hcoop x hx).2.1) (fun x hx => (hcoop x hx).2.2)
  -- Consolidate constants into `N_h`
  set N_h : ℝ := (4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) + 400 * N_mode + 400) * (a + 1) ^ 22
  have hNh0 : 0 ≤ N_h := by positivity
  have hA_pow17 : (a + 1) ^ 17 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
  have hA_pow0 : (1 : ℝ) ≤ (a + 1) ^ 22 := one_le_pow₀ ha1
  have hCv_Nh : Cv ≤ N_h := by
    have h1 : 0 ≤ 4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 22 := by positivity
    have h2 : 2 * N_mode * (a + 1) ^ 22 ≤ 400 * N_mode * (a + 1) ^ 22 := by
      have : 0 ≤ N_mode * (a + 1) ^ 22 := by positivity
      linarith only [this]
    have h3 : 1 ≤ 400 * (a + 1) ^ 22 := by linarith only [hA_pow0]
    have h4 : 4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 22 +
        400 * N_mode * (a + 1) ^ 22 + 400 * (a + 1) ^ 22 = N_h := by simp only [N_h]; ring
    linarith only [hCv_le, h1, h2, h3, h4]
  have hA_bound : A ≤ N_h * P ^ (-H₁) := by
    refine hA_le.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hP0.le _))
    have hc : 0 ≤ 4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hA_pow17 hc
    have h2 : 2 * (2 * 120 ^ 5 * 10 ^ 6 * Cp) =
        4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 17 := by simp only [Cp]; ring
    have h3 : 4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) * (a + 1) ^ 22 +
        400 * N_mode * (a + 1) ^ 22 + 400 * (a + 1) ^ 22 = N_h := by simp only [N_h]; ring
    linarith only [h1, h2, h3, hA_pow0]
  -- Note `P^2 * P^(-H₁) = P^(-2) * P^(-Hexp) ≤ (1/2) * P^(-Hexp)`
  have hP2_H1 : P ^ 2 * P ^ (-H₁) ≤ (1 / 2) * P ^ (-Hexp) := by
    have he : P ^ 2 * P ^ (-H₁) = P ^ (-2 : ℝ) * P ^ (-Hexp) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
      congr 1; push_cast; simp only [H₁]; ring
    rw [he]
    have h2 : P ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [rpow_neg hP0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_eq_one_div]
      have hp2 : (2 : ℝ) ≤ P ^ 2 := by
        have : (2 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hPl]) 2
        norm_num at this; linarith only [this]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    exact mul_le_mul_of_nonneg_right h2 (rpow_nonneg hP0.le _)
  have hH1_Hexp : P ^ (-H₁) ≤ P ^ (-Hexp) := rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH₁])
  have hP2_A : P ^ 2 * A ≤ (N_h / 2) * P ^ (-Hexp) := by
    calc P ^ 2 * A ≤ P ^ 2 * (N_h * P ^ (-H₁)) := mul_le_mul_of_nonneg_left hA_bound (sq_nonneg _)
      _ = N_h * (P ^ 2 * P ^ (-H₁)) := by ring
      _ ≤ N_h * ((1 / 2) * P ^ (-Hexp)) := mul_le_mul_of_nonneg_left hP2_H1 hNh0
      _ = (N_h / 2) * P ^ (-Hexp) := by ring
  have h4A_le : 4 * A ≤ (N_h / 4) * P ^ (-Hexp) := by
    have hP4 : 16 * P ^ (-H₁) ≤ P ^ (-Hexp) := by
      have he : P ^ (-H₁) = P ^ (-4 : ℝ) * P ^ (-Hexp) := by
        rw [← Real.rpow_add hP0]; congr 1; simp only [H₁]; ring
      rw [he]
      have h16 : 16 * P ^ (-4 : ℝ) ≤ 1 := by
        rw [rpow_neg hP0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
        have hp4 : (16 : ℝ) ≤ P ^ 4 := by
          have : (2 : ℝ) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hPl]) 4
          norm_num at this; linarith only [this]
        rwa [mul_inv_le_iff₀ (by positivity), one_mul]
      calc 16 * (P ^ (-4 : ℝ) * P ^ (-Hexp)) = (16 * P ^ (-4 : ℝ)) * P ^ (-Hexp) := by ring
        _ ≤ 1 * P ^ (-Hexp) := mul_le_mul_of_nonneg_right h16 (rpow_nonneg hP0.le _)
        _ = P ^ (-Hexp) := one_mul _
    calc 4 * A ≤ 4 * (N_h * P ^ (-H₁)) := mul_le_mul_of_nonneg_left hA_bound (by norm_num)
      _ = (N_h / 4) * (16 * P ^ (-H₁)) := by ring
      _ ≤ (N_h / 4) * P ^ (-Hexp) := mul_le_mul_of_nonneg_left hP4 (by positivity)
  have hP2fCv : P ^ 2 * f x_h * Cv ≤ (N_h / 4) * P ^ (-Hexp) := by
    have hP2f : P ^ 2 * f x_h ≤ (1 / 4) * P ^ (-Hexp) := by
      have he : P ^ 2 * P ^ (-(H₁ + 4)) = P ^ (-6 : ℝ) * P ^ (-Hexp) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
        congr 1; push_cast; simp only [H₁]; ring
      have h6 : P ^ (-6 : ℝ) ≤ 1 / 4 := by
        rw [rpow_neg hP0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_eq_one_div]
        have hp6 : (4 : ℝ) ≤ P ^ 6 := by
          have h2 : (2 : ℝ) ^ 6 ≤ P ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith only [hPl]) 6
          norm_num at h2; linarith only [h2]
        exact one_div_le_one_div_of_le (by norm_num) hp6
      calc P ^ 2 * f x_h ≤ P ^ 2 * P ^ (-(H₁ + 4)) := mul_le_mul_of_nonneg_left hfxh (sq_nonneg _)
        _ = P ^ (-6 : ℝ) * P ^ (-Hexp) := he
        _ ≤ (1 / 4) * P ^ (-Hexp) := mul_le_mul_of_nonneg_right h6 (rpow_nonneg hP0.le _)
    calc P ^ 2 * f x_h * Cv ≤ (1 / 4) * P ^ (-Hexp) * N_h :=
          mul_le_mul hP2f hCv_Nh hCv0 (by positivity)
      _ = (N_h / 4) * P ^ (-Hexp) := by ring
  have hDu_le : 4 * A + P ^ 2 * A + P ^ 2 * f x_h * Cv ≤ N_h * P ^ (-Hexp) := by
    linarith only [h4A_le, hP2_A, hP2fCv]
  have hDv_le : Cv * |lam| + P ^ 2 * A + P ^ 2 * f x_h * Cv ≤ N_h * (|lam| + P ^ (-Hexp)) := by
    have h1 : Cv * |lam| ≤ N_h * |lam| := mul_le_mul_of_nonneg_right hCv_Nh (abs_nonneg _)
    have h2 : N_h * |lam| + (N_h / 2) * P ^ (-Hexp) + (N_h / 4) * P ^ (-Hexp) ≤
        N_h * (|lam| + P ^ (-Hexp)) := by
      have hnn : 0 ≤ N_h * P ^ (-Hexp) := mul_nonneg hNh0 (rpow_nonneg hP0.le _)
      linarith only [hnn]
    linarith only [h1, hP2_A, hP2fCv, h2]
  have hA_Nh : A ≤ N_h * P ^ (-Hexp) :=
    hA_bound.trans (mul_le_mul_of_nonneg_left hH1_Hexp hNh0)
  have h3q : 0 ≤ (3 : ℝ) ^ (q + 1) := rpow_nonneg (by norm_num) _
  refine ⟨hxh1, hxh2, ?_, ⟨hmu.1, ?_⟩, ⟨hmu'.1, ?_⟩, ⟨hmEu.1, ?_⟩, ⟨hmFv.1, ?_⟩,
    ⟨hmu'2.1, ?_⟩, ⟨hmv'2.1, ?_⟩⟩
  · intro x hx
    have hx0 : 0 < x := by linarith only [hxh1, hx]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x0 : 0 ≤ 1 + x := by linarith only [hx0]
    rw [(h1_0 x hx0.le).2, (h2_0 x hx0.le).2, (h1_d x hx0).2.2, (h2_d x hx0).2.2]
    have hvx : |v x| ≤ N_h * (1 + x) ^ (1 / 4 : ℝ) :=
      (hcoop x hx).2.2.trans (mul_le_mul_of_nonneg_right hCv_Nh (rpow_nonneg h1x0 _))
    have hux : |u x| ≤ N_h * P ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) :=
      (hcoop x hx).2.1.trans (mul_le_mul_of_nonneg_right hA_Nh (rpow_nonneg h1x0 _))
    have hu'x : |u' x| ≤ N_h * P ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
      (hderivs x hx).1.trans (mul_le_mul_of_nonneg_right hDu_le (rpow_nonneg h1x0 _))
    have hv'x : |v' x| ≤ N_h * (|lam| + P ^ (-Hexp)) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
      (hderivs x hx).2.trans (mul_le_mul_of_nonneg_right hDv_le (rpow_nonneg h1x0 _))
    have hpow_le : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le h1x (by norm_num)
    refine ⟨hvx, hux, hu'x, ?_, hv'x⟩
    have hu'x2 : |u' x| ≤ N_h * P ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) :=
      hu'x.trans (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hNh0 (rpow_nonneg hP0.le _)))
    linarith only [hux, hu'x2]
  · exact (hmu.2.trans (mul_le_mul_of_nonneg_left hA_Nh h3q)).trans_eq (mul_assoc _ _ _).symm
  · exact (hmu'.2.trans (mul_le_mul_of_nonneg_left hDu_le h3q)).trans_eq (mul_assoc _ _ _).symm
  · refine hmEu.2.trans ?_
    have hnn : 0 ≤ 20 * 3 ^ (q + 1) * N_h * P ^ (-Hexp) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h3q) hNh0) (rpow_nonneg hP0.le _)
    calc 20 * 3 ^ (q + 1) * P ^ 2 * A = 20 * 3 ^ (q + 1) * (P ^ 2 * A) := by ring
      _ ≤ 20 * 3 ^ (q + 1) * ((N_h / 2) * P ^ (-Hexp)) :=
          mul_le_mul_of_nonneg_left hP2_A (mul_nonneg (by norm_num) h3q)
      _ ≤ 20 * 3 ^ (q + 1) * N_h * P ^ (-Hexp) := by linarith only [hnn]
  · refine hmFv.2.trans ?_
    have hnn : 0 ≤ 20 * 3 ^ (q + 1) * N_h * P ^ (-Hexp) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h3q) hNh0) (rpow_nonneg hP0.le _)
    calc 20 * 3 ^ (q + 1) * P ^ 2 * f x_h * Cv = 20 * 3 ^ (q + 1) * (P ^ 2 * f x_h * Cv) := by ring
      _ ≤ 20 * 3 ^ (q + 1) * ((N_h / 4) * P ^ (-Hexp)) :=
          mul_le_mul_of_nonneg_left hP2fCv (mul_nonneg (by norm_num) h3q)
      _ ≤ 20 * 3 ^ (q + 1) * N_h * P ^ (-Hexp) := by linarith only [hnn]
  · have hfxh0 : 0 ≤ f x_h := (H.henv x_h (by linarith only [hxh1])).1.le
    exact hmu'2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hDu_le 2) h3q)
  · have hfxh0 : 0 ≤ f x_h := (H.henv x_h (by linarith only [hxh1])).1.le
    exact hmv'2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hDv_le 2) h3q)

end HotSteps

section HotFamily

/-! ### Section 5: Main family theorem `centralspacev4_hot_family` (Lemma `centralspacev4:hot`) -/

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: extract `∃ c₀ > 0, ∀ᶠ x in atTop, c₀ ≤ asmF K K' β ν (mZero K K' β ν) x`
from `HotTailAsymptotics.htail_asymptotics` (in fact `f(x) → +∞`). -/
lemma hot_f_eventually_ge_one (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∃ c₀ > 0, ∀ᶠ x in atTop, c₀ ≤ asmF K K' β ν (mZero K K' β ν) x := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨Cq, -, βH, hH⟩ := directHyp_family hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βH βS) (max βc (max βZ βA)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβS⟩, hβc, hβZ, hβA⟩ := hβ
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have hSP := hS β hβS ν hνI
  obtain ⟨ha400, -, -, -, -, -, hμpos, -, -⟩ := hcore β hβc ν hνI
  obtain ⟨hy, hG⟩ := hZ β hβZ ν hνI
  have hAsm := hA β hβA ν hνI _ hy hG
  have ha : 0 < (mZero K K' β ν).2.2.2.1 := by unfold famA at ha400; linarith
  have hμa : famMu K K' ν β < (mZero K K' β ν).2.2.2.1 := by
    have := hAsm.hμ.2; unfold famMu; linarith
  obtain ⟨_, _, _, _, _, _, _, _, _, htop⟩ := htail_asymptotics (a := (mZero K K' β ν).2.2.2.1)
    (μ := famMu K K' ν β) (ν := ν) (L := 1 / ν) (R := 2) ha hν0 hμpos hμa (by positivity)
    (by norm_num) (f := asmF K K' β ν (mZero K K' β ν)) (f' := asmF' K K' β ν (mZero K K' β ν))
    (f'' := fun x => ((mZero K K' β ν).2.2.2.1 * x * asmF' K K' β ν (mZero K K' β ν) x -
      (famMu K K' ν β - exp (asmW K K' β ν (mZero K K' β ν) x)) *
        asmF K K' β ν (mZero K K' β ν) x) / ν)
    (w := asmW K K' β ν (mZero K K' β ν)) (w' := asmW' K K' β ν (mZero K K' β ν))
    (w'' := fun x => (mZero K K' β ν).2.2.2.1 * x * asmW' K K' β ν (mZero K K' β ν) x -
      1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x +
        2 * (mZero K K' β ν).2.2.2.1)
    (fun x hx => (hSP.ode x (by linarith)).1) (fun x hx => (hSP.ode x (by linarith)).2.1)
    (fun x hx => (hSP.ode x (by linarith)).2.2.1) (fun x hx => (hSP.ode x (by linarith)).2.2.2)
    (fun x _ => by field_simp [hν0.ne']; ring) (fun x _ => by ring)
    (fun x hx => (H.henv x (by linarith)).1)
    (by obtain ⟨C, k, hC⟩ := hSP.pf; exact ⟨C, k, fun x hx => (le_abs_self _).trans (hC x (by linarith))⟩)
    (by obtain ⟨C, k, hC⟩ := hSP.pw; exact ⟨C, k, fun x hx => hC x (by linarith)⟩)
    (by
      refine ⟨20 * Pd ^ 2, fun x hx => ?_⟩
      have h := (H.hH3ii x hx).2
      have hE : profE K K' β ν (mZero K K' β ν) x = exp (asmW K K' β ν (mZero K K' β ν) x) := by
        unfold profE; rw [max_eq_left (by linarith)]
      rw [hE] at h
      exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)))
  exact ⟨1, zero_lt_one, htop.eventually_ge_atTop 1⟩

/-- Helper: `DirectHyp` holds at the exact scale `Ps` of any maximizer of `asmW`. -/
lemma directHyp_at_Ps_family (hF : ColdFamily K K') :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ Ps : ℝ, (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
          asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) →
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Ps innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
  obtain ⟨Cq, hCq, βH, hH⟩ := profile_hyp_H hF (M := 100) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βE, -, hEnv⟩ := core_envelope_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨Cq, hCq, max (max βH βZ) (max βS (max βE βc)), fun β hβ ν hν1 hν2 Ps hξPs => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβZ⟩, hβS, hβE, hβc⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨hy, hG⟩ := hZ β hβZ ν hνI
  obtain ⟨ξm, hξm, hwmax, ⟨hP1, hP2, hμ1, hμ2, hm1, hm2, hf00, hβP, hfc⟩, hH2, ⟨h3i, h3ii, h3iii,
    h3iv⟩, hH4⟩ := hH β hβH ν hνI _ hy hG
  obtain ⟨ξm', hξm', hwmax', hPs_eq⟩ := hξPs
  have hPs_same : asmP K K' β ν (mZero K K' β ν) ξm = Ps :=
    (asmP_congr hξm hξm' hwmax hwmax').trans hPs_eq.symm
  rw [hPs_same] at hP1 hP2 hμ1 hμ2 hm1 hm2 hβP hfc hH2 h3i h3ii h3iii h3iv hH4
  have hSP := hS β hβS ν hνI
  obtain ⟨hfcont, henv⟩ := hEnv β hβE ν hνI
  obtain ⟨ha400, -, -, h1b, -, -, -, -, -, -, -, -⟩ := hcore β hβc ν hνI
  have hβν : 0 < β * ν := mul_pos (by linarith) hν0
  have hPsq : Ps ^ 2 = 2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
    rw [← hPs_same]; unfold asmP; rw [Real.sq_sqrt (by positivity)]
  have hPl := P_large ha400 hP1
  have hP0 : 0 < Ps := by linarith
  have hwc : ContinuousOn (asmW K K' β ν (mZero K K' β ν)) (Ici 0) := fun x hx =>
    ((hSP.ode x hx).2.2.1).continuousAt.continuousWithinAt
  have hEc' : ContinuousOn (profE K K' β ν (mZero K K' β ν)) (Ici 0) := by
    have : ContinuousOn (fun x => exp (asmW K K' β ν (mZero K K' β ν) x)) (Ici 0) :=
      continuous_exp.comp_continuousOn hwc
    exact this.congr (fun x hx => by unfold profE; rw [max_eq_left (mem_Ici.mp hx)])
  exact {
    ha := ha400
    hν1 := hν1
    hν2 := hν2
    hPa := ⟨hP1, hP2⟩
    hμ := ⟨hμ1, hμ2⟩
    hm1 := ⟨hm1, hm2⟩
    hf0 := by rw [hf00]; exact hβP
    hfcold := fun ξ hξ => (hfc ξ hξ).2
    henv := fun x hx => by
      obtain ⟨h1, h2⟩ := henv x hx
      rw [hf00]
      refine ⟨by have := mul_pos h1 hβν; rwa [div_mul_cancel₀ _ hβν.ne'] at this, ?_⟩
      rw [div_le_iff₀ hβν] at h2; linarith
    hE := fun x hx => by
      refine ⟨(exp_pos _).le, ?_⟩
      unfold profE; rw [max_eq_left hx]
      have h1 := exp_le_exp.mpr (hwmax x hx)
      have h2 : exp (asmW K K' β ν (mZero K K' β ν) ξm) = ν * Ps ^ 2 / 2 := by
        rw [hPsq]; field_simp
      linarith
    hEc := hEc'
    hF := fun x hx => by simp only [max_eq_left hx]
    hFc := by
      have h1 : ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) x) (Ici 0) := hEc'.mul hfcont
      exact h1.congr (fun x hx => by simp only [max_eq_left (mem_Ici.mp hx)])
    hfc := hfcont
    hode := fun x hx => by
      obtain ⟨h1, h2, -, -⟩ := hSP.ode x hx
      refine ⟨h1, ?_⟩
      unfold profE; rw [max_eq_left hx]; exact h2
    hf'0 := hSP.nf
    hH2 := fun η hη => by
      have h := hH2 η hη
      unfold momQ momF at h
      unfold profE; rw [max_eq_left (xi_nonneg_of_cut hPl (by linarith))]; exact h
    hH3i := fun ξ h1 h2 => by
      unfold profE
      have hc := innerC0_bounds
      have hξ : 0 ≤ ξ := by
        by_contra hneg; push Not at hneg
        have : Ps * (ξ - 1) < 0 := mul_neg_of_pos_of_neg hP0 (by linarith)
        linarith
      rw [max_eq_left hξ]; exact h3i ξ h1 h2
    hH3ii := fun ξ h2 => by
      unfold profE; rw [max_eq_left (by linarith)]; exact h3ii ξ h2
    hH3iii := h3iii
    hH3iv := fun ξ h2 => by
      unfold profE; rw [max_eq_left (by linarith)]; exact h3iv ξ h2
    hH4 := fun ξ hξ => by
      unfold profE; rw [max_eq_left hξ.1]; exact hH4 ξ hξ }

/-- Elementary threshold helper: for any fixed `C, B ≥ 0` and `k : ℕ`, eventually in `a` (hence in
`P ≥ exp (a / 3)`), `C * log P ≤ P`, `B * (a + 1)^k * P^{-2} < a`, and `600 * a ≤ P`. -/
lemma hot_scale_thresholds {C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B) :
    ∃ A₀ : ℝ, ∀ a ≥ A₀, ∀ P : ℝ, exp (a / 3) ≤ P → P ≤ exp a →
      C₁ * log P + 4 ≤ P ∧ C₂ * log P ≤ 3 * P ∧ 600 * a ≤ P ∧
      B * (a + 1) ^ 22 * P ^ (-(2 : ℝ)) < a := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 / 3) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (max (max (C₁ + 4) C₂) 600 + 1) by positivity))
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (22 : ℝ) (2 / 3) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (B * 2 ^ 22 + 1) by positivity))
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨max A₁ 2, fun a ha P hP1 hP2 => ?_⟩
  have ha1 : A₁ ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : 2 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) hP1
  have hlogP : log P ≤ a := by
    calc log P ≤ log (exp a) := Real.log_le_log hP0 hP2
      _ = a := Real.log_exp a
  obtain ⟨hs1, hs2⟩ := hA₁ a ha1
  rw [Real.rpow_one] at hs1
  rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hs2
  have ha_exp : a / exp (a / 3) < 1 / (max (max (C₁ + 4) C₂) 600 + 1) := by
    rw [show -(1 / 3 : ℝ) * a = -(a / 3) by ring, Real.exp_neg, ← div_eq_mul_inv] at hs1
    exact hs1
  have ha_mul : (max (max (C₁ + 4) C₂) 600 + 1) * a ≤ exp (a / 3) := by
    have hpos : 0 < max (max (C₁ + 4) C₂) 600 + 1 := by positivity
    rw [div_lt_div_iff₀ (exp_pos _) hpos] at ha_exp
    linarith
  have hmax_ge : max (max (C₁ + 4) C₂) 600 * a ≤ P := by nlinarith
  have hC1_le : C₁ * log P + 4 ≤ P := by
    have h4a : 4 ≤ 4 * a := by linarith
    calc C₁ * log P + 4 ≤ C₁ * a + 4 * a := add_le_add (mul_le_mul_of_nonneg_left hlogP hC₁) h4a
      _ = (C₁ + 4) * a := by ring
      _ ≤ max (max (C₁ + 4) C₂) 600 * a :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) ha0.le
      _ ≤ P := hmax_ge
  have hC2_le : C₂ * log P ≤ 3 * P := by
    calc C₂ * log P ≤ C₂ * a := mul_le_mul_of_nonneg_left hlogP hC₂
      _ ≤ max (max (C₁ + 4) C₂) 600 * a :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) ha0.le
      _ ≤ P := hmax_ge
      _ ≤ 3 * P := by linarith
  have h600 : 600 * a ≤ P := by
    calc 600 * a ≤ max (max (C₁ + 4) C₂) 600 * a :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ha0.le
      _ ≤ P := hmax_ge
  have hB_le : B * (a + 1) ^ 22 * P ^ (-(2 : ℝ)) < a := by
    have hP_m2 : P ^ (-(2 : ℝ)) ≤ exp (-(2 / 3) * a) := by
      have h2a : exp (2 / 3 * a) ≤ P ^ 2 := by
        have : exp (2 / 3 * a) = exp (a / 3) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [this]; exact pow_le_pow_left₀ (exp_pos _).le hP1 2
      rw [rpow_neg hP0.le, Real.rpow_two,
        show -(2 / 3 : ℝ) * a = -(2 / 3 * a) by ring, Real.exp_neg]
      exact inv_anti₀ (exp_pos _) h2a
    have ha1_le : (a + 1) ^ 22 ≤ 2 ^ 22 * a ^ 22 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 22
    have h3 : B * 2 ^ 22 * (a ^ 22 * exp (-(2 / 3) * a)) < 1 := by
      have hpos : 0 < B * 2 ^ 22 + 1 := by positivity
      rw [lt_div_iff₀ hpos] at hs2
      have hnn : 0 ≤ a ^ 22 * exp (-(2 / 3) * a) := by positivity
      nlinarith
    calc B * (a + 1) ^ 22 * P ^ (-(2 : ℝ))
        ≤ B * (2 ^ 22 * a ^ 22) * exp (-(2 / 3) * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha1_le hB) hP_m2 (rpow_nonneg hP0.le _) (by positivity)
      _ = B * 2 ^ 22 * (a ^ 22 * exp (-(2 / 3) * a)) := by ring
      _ < 1 := h3
      _ < a := by linarith
  exact ⟨hC1_le, hC2_le, h600, hB_le⟩

set_option maxHeartbeats 3600000 in
/-- **Lemma `centralspacev4:hot` for the constructed family (`paper.txt` lines 10820–10968)**:
for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, minimum strip width `K_strip ≥ 0`,
decay exponent `H > 0`, and polynomial moment order `q ≥ 0`, choosing the fixed hot cut
`K_h = max K_strip (20 + 200 * (H + 10))` (`x_h = xof Ps innerC0 (K_h * log Ps)`) gives for all
sufficiently large `β` the full `centralspacev4:local` witness (`Pr, R, Ps, lamS, lamA, φS, φA, ψA`)
PLUS `DirectHyp` at `Ps` PLUS for BOTH normalized real central columns `φ ∈ {φS, φA}`:
1. `1 ≤ x_h ≤ 3/2`;
2. **`centralspacev4:hotpoint`**: for all `x ≥ x_h`,
   `‖ouRep φ.2 x‖ ≤ N_h(a) (1 + x)^{1/4}`,
   `‖ouRep φ.1 x‖ ≤ N_h(a) Ps^{-H} (1 + x)^{1/2}`,
   `‖ouRepD φ.1 x‖ ≤ N_h(a) Ps^{-H} (1 + x)^{-1/2}`, and
   `‖ouRep φ.1 x‖ + ‖ouRepD φ.1 x‖ ≤ 2 N_h(a) Ps^{-H} (1 + x)^{1/2}`;
3. **`centralspacev4:hottempderivative`**: for all `x ≥ x_h`,
   `‖ouRepD φ.2 x‖ ≤ N_h(a) (|lam| + Ps^{-H}) (1 + x)^{-1/2}`;
4. **Gaussian-weighted hot fuel, derivative, reaction, and squared-derivative moments** of order `q`
   on `(x_h, ∞)` bounded by `C_{q} N_h(a) Ps^{-H}` (resp. squared bounds for `u'²`, `v'²`). -/
theorem centralspacev4_hot_family (hF : ColdFamily K K') {ν N₀ r K_strip Hexp q : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (_hK_strip : 0 ≤ K_strip)
    (hHexp : 0 < Hexp) (hq : 0 ≤ q) :
    ∃ (K_h C_h N_mode N_D KA KN Cq : ℝ),
      K_strip ≤ K_h ∧ 20 ≤ K_h ∧ 0 ≤ C_h ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KA ∧ 0 ≤ KN ∧ 0 < Cq ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
          (Ps lamS lamA : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          -- Profile, scale, `DirectHyp`, eigenvalues, and `centralspacev4:local` bounds
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ (mZero K K' β ν).2.2.2.1 ∧ 0 < Ps ∧
          DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
          IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))
            (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))) R ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧ |lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ 1 / 2 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
            (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
          star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
          rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖)
              (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
          |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * Pr.μ ∧
          |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
          2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤
            12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps ∧
          |lamA| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
          1 / (12 * ((mZero K K' β ν).2.2.2.1 + 1)) ≤
            ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ∧
          ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
          star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
          ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
          (∀ g, rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
            ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
          ‖ψA‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
          -- Local mode & form-norm bounds from `centralspacev4:local` on `|η| ≤ K_h log Ps`
          (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)‖ +
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22) ∧
          (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)‖ +
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22) ∧
          formNormSq ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          -- Cut location `1 ≤ x_h ≤ 3 / 2`
          1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
          xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
          -- Lemma `centralspacev4:hot` pointwise & derivative bounds for BOTH `φS` and `φA`
          (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ +
              ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lamS| + Ps ^ (-Hexp)) *
                (1 + x) ^ (-(1 / 2 : ℝ))) ∧
          (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ +
              ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp) * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
              C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lamA| + Ps ^ (-Hexp)) *
                (1 + x) ^ (-(1 / 2 : ℝ))) ∧
          -- Gaussian-weighted hot fuel, derivative, reaction, and squared-derivative moments of order `q`
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              (Pr.E x * ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖))
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                (Pr.E x * ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
              20 * 3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              (Pr.F x * ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖))
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                (Pr.F x * ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) ≤
              20 * 3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              (Pr.E x * ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖))
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                (Pr.E x * ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
              20 * 3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              (Pr.F x * ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖))
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                (Pr.F x * ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) ≤
              20 * 3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  set K_h : ℝ := max K_strip (20 + 200 * (Hexp + 10))
  have hKh_strip : K_strip ≤ K_h := le_max_left _ _
  have hKh_ge : 20 + 200 * (Hexp + 10) ≤ K_h := le_max_right _ _
  have hKh_20 : 20 ≤ K_h := by linarith
  have hKh0 : 0 ≤ K_h := by linarith
  obtain ⟨_, _, N_mode, N_D, KA, KN, -, -, hNmode0, hND0, hKA0, hKN0, β₁, hloc⟩ :=
    centralspacev4_local_family hF hν1 hν2 hN₀ hr0 hr hKh0
  obtain ⟨Cq, hCq0, β₂, hdir⟩ := directHyp_at_Ps_family hF
  obtain ⟨β₃, hasymp⟩ := hot_f_eventually_ge_one hF hν1 hν2
  obtain ⟨β₄, hcore⟩ := core_facts hF
  obtain ⟨β₅, hZ⟩ := mZero_spec hF
  obtain ⟨β₆, hasm⟩ := asm_facts hF
  set N_col : ℝ := max KN 1
  have hNcol0 : 0 ≤ N_col := by positivity
  set C_h : ℝ := 4 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) + 400 * N_mode + 400
  have hCh0 : 0 ≤ C_h := by positivity
  set B_thr : ℝ := 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D)) +
    200 * (2 * N_mode + 1))
  obtain ⟨A₀, hA₀⟩ := hot_scale_thresholds (C₁ := 2 * K_h) (C₂ := 400 * (Hexp + 10)) (B := B_thr)
    (by positivity) (by positivity) (by positivity)
  set A_need : ℝ := max (max A₀ (2 * (q + 2))) 800
  refine ⟨K_h, C_h, N_mode, N_D, KA, KN, Cq, hKh_strip, hKh_20, hCh0, hNmode0, hND0, hKA0, hKN0,
    hCq0, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (Real.exp A_need)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0,
    _, hξ, HR, hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, hPis_φS,
    hlamA_μ, hlamA_lt, hra_Ps, hlamA_le1, hφA_eig, hφA0, hφA_lo, hφA_hi, hφA_star, hψA1, hψAP,
    hψAn, -, -, -, -, hφS_modes, hφA_modes, hφS_f1, hφS_f2, hφA_f1, hφA_f2⟩ := hloc β hβ₁
  have hDir0 := hdir β hβ₂ ν hν1 hν2 Ps hξ
  have hDir : DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hF_eq : (fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) = Pr.F := (funext hPF).symm
    have hμ_eq : famMu K K' ν β = Pr.μ := hPμ.symm
    rw [hPE, ← hμ_eq, ← hF_eq]; exact hDir0
  have hf_inf : ∃ c₀ > 0, ∀ᶠ x in atTop, c₀ ≤ asmF K K' β ν (mZero K K' β ν) x := hasymp β hβ₃
  obtain ⟨-, hla, -, -, -, -, hμpos, hμle, -⟩ := hcore β hβ₄ ν hνI
  obtain ⟨hy, hG⟩ := hZ β hβ₅ ν hνI
  have hAsm := hasm β hβ₆ ν hνI _ hy hG
  have ha_need : A_need ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ha_need)
  have haq : 2 * (q + 2) ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ha_need)
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  have hμa4 : 4 * Pr.μ ≤ (mZero K K' β ν).2.2.2.1 := by rw [hPμ]; exact hAsm.hμ.2
  have hμ1 : Pr.μ ≤ 1 := by
    rw [hPμ]
    have h4 : (mZero K K' β ν).2.2.2.1 / 2 ≤ (mZero K K' β ν).2.2.2.1 / (2 * ν) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by linarith only [hν2])
    have h3 : ((mZero K K' β ν).2.2.2.1 / 2) ^ 3 / 6 ≤ exp ((mZero K K' β ν).2.2.2.1 / 2) := by
      have := Real.pow_div_factorial_le_exp (x := (mZero K K' β ν).2.2.2.1 / 2) (by positivity) 3
      norm_num [Nat.factorial] at this ⊢; linarith only [this]
    have hexp : ((mZero K K' β ν).2.2.2.1 / 2) ^ 3 / 6 ≤ exp ((mZero K K' β ν).2.2.2.1 / (2 * ν)) :=
      h3.trans (exp_le_exp.mpr h4)
    have hsa : √((mZero K K' β ν).2.2.2.1) ≤ (mZero K K' β ν).2.2.2.1 := by
      rw [Real.sqrt_le_left ha.le]; nlinarith only [ha800]
    have hE : exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν))) ≤
        1 / (((mZero K K' β ν).2.2.2.1 / 2) ^ 3 / 6) := by
      rw [exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hexp
    have h5 : 12 * (mZero K K' β ν).2.2.2.1 * √((mZero K K' β ν).2.2.2.1) *
        exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν))) ≤
        12 * (mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 *
          (1 / (((mZero K K' β ν).2.2.2.1 / 2) ^ 3 / 6)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsa (by positivity)) hE (exp_pos _).le (by positivity)
    have h6 : 12 * (mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 *
        (1 / (((mZero K K' β ν).2.2.2.1 / 2) ^ 3 / 6)) = 576 / (mZero K K' β ν).2.2.2.1 := by
      field_simp [ha.ne']; ring
    have h7 : 576 / (mZero K K' β ν).2.2.2.1 ≤ 1 := by rw [div_le_one ha]; linarith only [ha800]
    exact (hμle.trans h5).trans (by rw [h6]; exact h7)
  obtain ⟨hP_log, hP_exp, hP_a, hB_lt⟩ := hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Ps hDir.hPa.1 hDir.hPa.2
  have hP_small : 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) +
      200 * (2 * N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 + 1)) *
      Ps ^ (-(Hexp + 2)) < (mZero K K' β ν).2.2.2.1 := by
    have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
    have hp17 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    have hp0 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := one_le_pow₀ ha1
    have hP1 : 1 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
    have hPr : Ps ^ (-(Hexp + 2)) ≤ Ps ^ (-(2 : ℝ)) :=
      rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHexp])
    have hcoeff : 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D) *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) +
        200 * (2 * N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 + 1)) ≤
        B_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
      have hc : 0 ≤ 2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hp17 hc
      have heq : 40 * 32 * (2 * (2 * 120 ^ 5 * 10 ^ 6 * (2 * N_col + 2 * N_D)) *
          ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 +
          200 * (2 * N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 +
            ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)) =
          B_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
        simp only [B_thr]; ring
      linarith only [h1, hp0, heq]
    exact (mul_le_mul hcoeff hPr (rpow_nonneg hPs0.le _) (by positivity)).trans_lt hB_lt
  have hlogPs0 : 0 ≤ Real.log Ps := Real.log_nonneg (by linarith only [P_large hDir.ha hDir.hPa.1])
  have hxh_mem : |K_h * Real.log Ps| ≤ K_h * Real.log Ps := by
    rw [abs_of_nonneg (mul_nonneg hKh0 hlogPs0)]
  have hφS_xh : ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (K_h * Real.log Ps))‖ ≤
      N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
    have h := hφS_modes (K_h * Real.log Ps) hxh_mem
    linarith only [h, norm_nonneg (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (K_h * Real.log Ps))),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (K_h * Real.log Ps)) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (K_h * Real.log Ps)) / (Ps : ℂ))]
  have hφA_xh : ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (K_h * Real.log Ps))‖ ≤
      N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
    have h := hφA_modes (K_h * Real.log Ps) hxh_mem
    linarith only [h, norm_nonneg (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (K_h * Real.log Ps))),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (K_h * Real.log Ps)) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (K_h * Real.log Ps)) / (Ps : ℂ))]
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      N_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [hφS_norm]
    have h1 : (1 : ℝ) ≤ N_col := le_max_right KN 1
    have h2 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := one_le_pow₀ (by linarith only [ha800])
    nlinarith only [h1, h2]
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      N_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
    hφA_hi.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  obtain ⟨hxh1, hxh2, hS_pt, hS_mu, hS_mu', hS_mEu, hS_mFv, -, -⟩ :=
    centralspacev4_hot_column_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc hμ0 hμ1 hμa4 hlamS_le1
      hNcol0 hND0 hNmode0 hHexp.le hq haq hKh_ge hP_log hP_exp hP_a hP_small hf_inf
      φS hφS_eig hφS_star hφS_nle hφS_f1 hφS_f2 hφS_xh
  obtain ⟨-, -, hA_pt, hA_mu, hA_mu', hA_mEu, hA_mFv, -, -⟩ :=
    centralspacev4_hot_column_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc hμ0 hμ1 hμa4 hlamA_le1
      hNcol0 hND0 hNmode0 hHexp.le hq haq hKh_ge hP_log hP_exp hP_a hP_small hf_inf
      φA hφA_eig hφA_star hφA_nle hφA_f1 hφA_f2 hφA_xh
  -- Convert `|(ouRep ...).re|` to `‖ouRep ...‖` in the moment integrals (since `star φ = φ`)
  have hS1_re := ouRep_re_of_star ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φS.2).1⟩
    (congrArg Prod.fst hφS_star)
  have hS2_re := ouRep_re_of_star ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φS.2).2⟩
    (congrArg Prod.snd hφS_star)
  have hA1_re := ouRep_re_of_star ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩
    (congrArg Prod.fst hφA_star)
  have hA2_re := ouRep_re_of_star ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φA.2).2⟩
    (congrArg Prod.snd hφA_star)
  have hcongr_mom : ∀ {f₁ f₂ : ℝ → ℝ} {M : ℝ},
      (∀ x ∈ Ioi (xof Ps innerC0 (K_h * Real.log Ps)), f₁ x = f₂ x) →
      IntegrableOn f₁ (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
        ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)), f₁ x ≤ M →
      IntegrableOn f₂ (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
        ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)), f₂ x ≤ M := by
    intro f₁ f₂ M heq ⟨hI, hle⟩
    refine ⟨hI.congr_fun heq measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi heq]; exact hle
  refine ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir,
    HR, hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, hPis_φS, hlamA_μ, hlamA_lt,
    hra_Ps, hlamA_le1, hφA_eig, hφA0, hφA_lo, hφA_hi, hφA_star, hψA1, hψAP, hψAn, hφS_modes,
    hφA_modes, hφS_f1, hφS_f2, hφA_f1, hφA_f2, hxh1, hxh2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p1, p2, p3, p4, p5⟩ := hS_pt x hx
    exact ⟨p1, p2, p3, p4.trans_eq (by ring), p5⟩
  · intro x hx
    obtain ⟨p1, p2, p3, p4, p5⟩ := hA_pt x hx
    exact ⟨p1, p2, p3, p4.trans_eq (by ring), p5⟩
  · exact hcongr_mom (fun x hx => by rw [(hS1_re.1 x (by linarith only [hxh1, mem_Ioi.mp hx])).2])
      ⟨hS_mu.1, hS_mu.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hS1_re.2 x (by linarith only [hxh1, mem_Ioi.mp hx])).2.2])
      ⟨hS_mu'.1, hS_mu'.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hS1_re.1 x (by linarith only [hxh1, mem_Ioi.mp hx])).2])
      ⟨hS_mEu.1, hS_mEu.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hS2_re.1 x (by linarith only [hxh1, mem_Ioi.mp hx])).2])
      ⟨hS_mFv.1, hS_mFv.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hA1_re.1 x (by linarith only [hxh1, mem_Ioi.mp hx])).2])
      ⟨hA_mu.1, hA_mu.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hA1_re.2 x (by linarith only [hxh1, mem_Ioi.mp hx])).2.2])
      ⟨hA_mu'.1, hA_mu'.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hA1_re.1 x (by linarith only [hxh1, mem_Ioi.mp hx])).2])
      ⟨hA_mEu.1, hA_mEu.2.trans_eq (by ring)⟩
  · exact hcongr_mom (fun x hx => by rw [(hA2_re.1 x (by linarith only [hxh1, mem_Ioi.mp hx])).2])
      ⟨hA_mFv.1, hA_mFv.2.trans_eq (by ring)⟩

end HotFamily

end ThermoBlowup.CentralSp
