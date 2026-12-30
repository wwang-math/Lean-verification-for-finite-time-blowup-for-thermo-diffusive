/-
Copyright (c) 2026. All rights reserved.

# Track W, File 5: Lemma `driftsourcev4:fuel`

Full formalization for the constructed family (`ColdFamily K K'`) of **Lemma `driftsourcev4:fuel`**
(paper lines 16217–16380, equations `driftsourcev4:fuelpoint`, `driftsourcev4:mass`,
`driftsourcev4:hottail`):
* `robin_ibp_inhom`, `weak_of_strong_robin_inhom`, `low_green_solution_inhom`: Green representation
  for `LowNative` with an inhomogeneous Robin boundary condition `DR (-Z) = θ' R (-Z) + b`.
* `wronskian_cold_inhom`, `cold_robin_inhom_bound`, `low_robin_inhom_decomp`: inhomogeneous cold
  Wronskian identity on `[0, x_c]` combined with `FLAnnulusRatio.fl_free_ratio`, yielding the
  exact physical Robin decomposition at `x_c` without assuming the source vanishes on `[0, x_c]`.
* `low_phys_kernel_strip`, `low_phys_kernel_tail`: physical-gauge kernel bounds
  `exp(gβ (x(η)² - x(y)²)) ‖N.green Z η y‖` on `[-Z, Z]` and `[Z, ηX N 2]` (covering `[x_c, 2]`),
  assembled directly from `low_native_core`, `LowAgmon.low_hot`, and `LowAgmon.low_far_clamp`.
* `fuel_hot_tail_comparison`: positive-supersolution scalar Kato comparison on `[2, ∞)` via the
  strictly positive conjugated problem `V(x) = U(x) / (1 + x)²` (so `κ_new ≥ a > 0`), using
  `WeakGauge.w0_supersolution`, `WeakGauge.wG_supersolution`, `ComplexComparison.complex_interval_comparison`,
  and `CutIdent.exists_small_of_integrableOn`.
* `driftsourcev4_fuel_at`, `driftsourcev4_fuel_family`: splitting `g = g₀ + g₁` with a continuous
  ramp `χ_h` at `x_h` (`1` on `[0, x_h]`, `0` on `[x_h + 1/P, ∞)`), obtaining all four assertions
  of Lemma `driftsourcev4:fuel` (`‖Y‖_X ≤ N(a)`, `sup_{I_M} |Y| ≤ N(a) / P`,
  `∫₀² E |Y| ≤ N(a)`, and `|Y(x)| ≤ P^{-A} (1 + x)²` for `x ≥ 2`) uniformly on `|z| = ρ a`.
-/
import ThermoBlowup.R10Defs
import ThermoBlowup.WeakGauge
import ThermoBlowup.ComplexComparison
import ThermoBlowup.LowAgmon1
import ThermoBlowup.BurnLowLocalFam
import ThermoBlowup.FLAnnulusRatio

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Interval

namespace ThermoBlowup.Wave2

open ThermoBlowup ThermoBlowup.R10
open SectorGreen SectorGreen.Robin SectorGreen.LowNative CutIdent GreenIdent LowAgmon

/-! ### Section 1: Inhomogeneous Robin Green identity for `LowNative` -/

section InhomGreen

private theorem robin_ibp_inhom (P : Problem) {p : P.S.H} {Dp f : ℝ → ℂ} {θ' b : ℂ}
    (hflux : ∀ t, P.S.L ≤ t → Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = θ' * bv p + b) (v : P.S.H) {X : ℝ} (hX : P.S.L ≤ X) :
    (∫ r in P.S.L..X, Dp r * (dw v : ℝ → ℂ) r) +
        (∫ r in P.S.L..X, (P.W r * rep p r - f r) * rep v r) =
      Dp X * rep v X - (θ' * bv p + b) * bv v := by
  set L := P.S.L with hL
  set Dm : ℝ → ℂ := fun t => Dp L + ∫ r in L..t, (P.W r * rep p r - f r) with hDm
  have hDmc : ContinuousOn Dm (Icc L X) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' (hloc X hX)
      (by rw [uIcc_of_le hX]; exact left_mem_Icc.mpr hX)
    rwa [uIcc_of_le hX] at this
  have hpr := SectorGreen.prod_rule (m := Dm) (m' := fun r => P.W r * rep p r - f r) (G := rep v)
    (w := (dw v : ℝ → ℂ)) hX
    (fun r _ => by simp only [hDm, intervalIntegral.integral_same, add_zero])
    (fun r _ => by rw [rep_L]; rfl)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp (hloc X hX))
    (integrableOn_dw (dw v) X) hDmc ((continuousOn_rep v).mono fun r hr => hr.1)
  have hrv : IntervalIntegrable (fun r => (P.W r * rep p r - f r) * rep v r) volume L X := by
    refine IntervalIntegrable.mul_continuousOn (hloc X hX) ?_
    rw [uIcc_of_le hX]; exact (continuousOn_rep v).mono fun r hr => hr.1
  have hd : IntervalIntegrable (fun r => Dm r * (dw v : ℝ → ℂ) r) volume L X :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
      (integrableOn_dw (dw v) X)).continuousOn_mul (by rw [uIcc_of_le hX]; exact hDmc)
  have e : ∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r = ∫ r in L..X, Dm r * (dw v : ℝ → ℂ) r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hX] at hr
    simp only [hflux r hr.1, hDm]
  rw [e]
  have s1 := intervalIntegral.integral_add hrv hd
  have hDmL : Dm L = Dp L := by simp only [hDm, intervalIntegral.integral_same, add_zero]
  have hDmX : Dp X = Dm X := by simp only [hDm]; exact hflux X hX
  have hrepL : rep v L = bv v := rep_L v
  linear_combination hpr - s1 - rep v L * hDmL - rep v L * hrobin -
    (θ' * bv p + b) * hrepL - rep v X * hDmX

private theorem weak_of_strong_robin_inhom (P : Problem) {p : P.S.H} (hpV : p ∈ P.S.V)
    {Dp f : ℝ → ℂ} {θ' b : ℂ} (hD : (dw p : ℝ → ℂ) =ᵐ[P.S.μ₁] Dp)
    (hflux : ∀ t, P.S.L ≤ t → Dp t = Dp P.S.L + ∫ r in P.S.L..t, (P.W r * rep p r - f r))
    (hloc : ∀ t, P.S.L ≤ t →
      IntervalIntegrable (fun r => P.W r * rep p r - f r) volume P.S.L t)
    (hrobin : Dp P.S.L = θ' * bv p + b) (hf : MemLp f 2 P.S.μ₁) :
    ∀ v ∈ P.S.V, bform P p v = (∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁) +
      ((P.θ - θ') * bv p - b) * bv v := by
  intro v hv
  set L := P.S.L with hL
  have hmD : MemLp Dp 2 P.S.μ₁ := (Lp.memLp (dw p)).ae_eq hD
  have hmv : MemLp (rep v) 2 P.S.μ₁ := (memLp_fn_μ₁ (fn v)).ae_eq (fn_ae_rep hv)
  have i1 : IntegrableOn (fun t => Dp t * (dw v : ℝ → ℂ) t) (Ioi L) :=
    hmD.integrable_mul (Lp.memLp (dw v))
  have i2 : IntegrableOn (fun t => P.W t * (rep p t * rep v t)) (Ioi L) := by
    have h := P.integrable_W_mul (conjLp (fn p)) (fn v)
    refine (h.congr ?_ : Integrable _ P.S.μ₁)
    filter_upwards [μ₁_ac.ae_le (conjLp_ae (fn p)), fn_ae_rep hpV, fn_ae_rep hv] with t h1 h2 h3
    rw [h1, Complex.conj_conj, h2, h3]
  have i3 : IntegrableOn (fun t => f t * rep v t) (Ioi L) := hf.integrable_mul hmv
  have i4 : IntegrableOn (fun t => Dp t * rep v t) (Ioi L) := hmD.integrable_mul hmv
  have hibp : ∀ X, L ≤ X → (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v) - ((P.θ - θ') * bv p - b) * bv v = Dp X * rep v X := by
    intro X hLX
    have h := robin_ibp_inhom P hflux hloc hrobin v hLX
    have j2 : IntervalIntegrable (fun r => P.W r * (rep p r * rep v r)) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hLX).mpr (i2.mono_set Ioc_subset_Ioi_self)
    have j3 : IntervalIntegrable (fun r => f r * rep v r) volume L X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hLX).mpr (i3.mono_set Ioc_subset_Ioi_self)
    have e : ∫ r in L..X, (P.W r * rep p r - f r) * rep v r =
        (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) := by
      rw [← intervalIntegral.integral_sub j2 j3]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [e] at h
    linear_combination h
  set c := ((P.θ - θ') * bv p - b) * bv v with hc
  set Λ := (∫ t in Ioi L, Dp t * (dw v : ℝ → ℂ) t) + (∫ t in Ioi L, P.W t * (rep p t * rep v t)) -
    (∫ t in Ioi L, f t * rep v t) + P.θ * (bv p * bv v) - c with hΛ
  have hlim : Tendsto (fun X => (∫ r in L..X, Dp r * (dw v : ℝ → ℂ) r) +
      (∫ r in L..X, P.W r * (rep p r * rep v r)) - (∫ r in L..X, f r * rep v r) +
        P.θ * (bv p * bv v) - c) atTop (𝓝 Λ) :=
    (((((intervalIntegral_tendsto_integral_Ioi L i1 tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi L i2 tendsto_id)).sub
        (intervalIntegral_tendsto_integral_Ioi L i3 tendsto_id)).add tendsto_const_nhds).sub
          tendsto_const_nhds)
  have hΛ0 : Λ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Λ‖ / 2 := by positivity
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim) (‖Λ‖ / 2) hpos
    obtain ⟨X, hX1, -, hX3⟩ := exists_small_of_integrableOn i4 (ε := ‖Λ‖ / 4)
      (by positivity) (max X₁ L)
    have hXL : L ≤ X := (le_max_right X₁ L).trans hX1
    have h1 := hX₁ X ((le_max_left _ _).trans hX1)
    rw [dist_eq_norm, hibp X hXL] at h1
    have h2 : ‖Λ‖ ≤ ‖Dp X * rep v X - Λ‖ + ‖Dp X * rep v X‖ := by
      calc ‖Λ‖ = ‖-(Dp X * rep v X - Λ) + Dp X * rep v X‖ := by congr 1; ring
        _ ≤ ‖-(Dp X * rep v X - Λ)‖ + ‖Dp X * rep v X‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    linarith
  have e1 : ∫ t in Ioi L, Dp t * (dw v : ℝ → ℂ) t =
      ∫ t, (dw p : ℝ → ℂ) t * (dw v : ℝ → ℂ) t ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [hD] with t ht; rw [ht]
  have e2 : ∫ t in Ioi L, P.W t * (rep p t * rep v t) =
      ∫ t, P.W t * ((fn p : ℝ → ℂ) t * (fn v : ℝ → ℂ) t) ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [fn_ae_rep hpV, fn_ae_rep hv] with t h1 h2; rw [h1, h2]
  have e3 : ∫ t in Ioi L, f t * rep v t = ∫ t, f t * (fn v : ℝ → ℂ) t ∂P.S.μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [fn_ae_rep hv] with t h1; rw [h1]
  rw [hΛ, e1, e2, e3] at hΛ0
  unfold bform
  linear_combination hΛ0

/-- **Inhomogeneous-Robin Green identity for `LowNative`**: if `R` solves `-R'' + W R = s`
in strong form on `[-Z, ∞)` with `DR (-Z) = θ' * R (-Z) + b`, then for every `η ≥ -Z`,
`R η = ∫_{-Z}^∞ N.green Z η t * s t dt + ((N.θc - θ') * R (-Z) - b) * N.green Z η (-Z)`. -/
theorem low_green_solution_inhom (N : LowNative) {Z : ℝ} {R DR s : ℝ → ℂ} {θ' b : ℂ}
    (hR2 : MemLp R 2 (N.robin Z).μ₂) (hDR2 : MemLp DR 2 (N.robin Z).μ₁)
    (hftc : ∀ t, -Z ≤ t → R t = R (-Z) + ∫ r in (-Z)..t, DR r)
    (hflux : ∀ t, -Z ≤ t → DR t = DR (-Z) + ∫ r in (-Z)..t, (N.W r * R r - s r))
    (hloc : ∀ t, -Z ≤ t → IntervalIntegrable (fun r => N.W r * R r - s r) volume (-Z) t)
    (hrobin : DR (-Z) = θ' * R (-Z) + b) (hs : MemLp s 2 (N.robin Z).μ₁)
    {η : ℝ} (hη : -Z ≤ η) :
    R η = (∫ t in Ioi (-Z), N.green Z η t * s t) +
      ((N.θc - θ') * R (-Z) - b) * N.green Z η (-Z) := by
  set p : (N.robin Z).H := trip (hDR2.toLp _) (hR2.toLp _) (R (-Z)) with hp
  have hrep : ∀ t, -Z ≤ t → rep p t = R t := by
    intro t ht
    rw [rep, hp, dw_mk, bv_mk, intervalIntegral_congr_μ₁ hDR2.coeFn_toLp le_rfl ht]
    exact (hftc t ht).symm
  have hpV : p ∈ (N.robin Z).V := by
    refine mem_V_of_ae ?_
    have h1 : ((fn p : Lp ℂ 2 (N.robin Z).μ₂) : ℝ → ℂ) =ᵐ[(N.robin Z).μ₁] R := by
      rw [hp, fn_mk]; exact μ₁_ac.ae_le hR2.coeFn_toLp
    filter_upwards [h1, ae_gt_L (S := N.robin Z)] with t ht1 ht3
    rw [ht1, hrep t ht3.le]
  have hw := weak_of_strong_robin_inhom (N.prob Z) hpV (Dp := DR) (f := s) (θ' := θ') (b := b)
    hDR2.coeFn_toLp
    (fun t ht => by
      have ht' : -Z ≤ t := ht
      show DR t = DR (-Z) + ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - s r)
      have heq : ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - s r) =
          ∫ r in (-Z)..t, (N.W r * R r - s r) :=
        intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le ht'] at hr
          exact congrArg (fun x => N.W r * x - s r) (hrep r hr.1)
      rw [heq]; exact hflux t ht')
    (fun t ht => by
      have ht' : -Z ≤ t := ht
      refine (hloc t ht').congr fun r hr => ?_
      rw [uIoc_of_le ht] at hr
      exact congrArg (fun x => N.W r * x - s r) (hrep r hr.1.le).symm)
    hrobin hs
  have hk := kernel_rep_gen (N.prob Z) (p := p) (f := s)
    (c₁ := 0) (c₂ := ((N.prob Z).θ - θ') * @bv (N.prob Z).S p - b)
    (y₀ := (N.prob Z).S.L) le_rfl
    (fun v hv => by rw [hw v hv]; ring) hη hpV
  have hrep' : @rep (N.prob Z).S p η = R η := hrep η hη
  have hbv : @bv (N.prob Z).S p = R (-Z) := rfl
  rw [hrep', hbv] at hk
  change R η = (∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁) +
    (((N.prob Z).θ - θ') * R (-Z) - b) * (N.prob Z).kernel η (N.prob Z).S.L
  simpa only [zero_mul, add_zero] using hk

end InhomGreen

/-! ### Section 2: Inhomogeneous cold Wronskian and exact Robin decomposition -/

section ColdInhom

/-- **Inhomogeneous weighted Wronskian identity on `[0, X]`**: if `y` solves
`ν y'' - a x y' - (lam + E) y = -g` (`y'(0) = 0`) and `H` solves the free homogeneous equation
`ν H'' - a x H' - lam H = 0` (`H'(0) = 0`), then
`e^{-a X²/(2 ν)} (y(X) H'(X) - y'(X) H(X)) = ν⁻¹ ∫₀^X e^{-a x²/(2 ν)} (g(x) - E(x) y(x)) H(x) dx`. -/
theorem wronskian_cold_inhom {ν a X : ℝ} (hν : 0 < ν) (hX : 0 ≤ X)
    {y y₁ H H₁ g : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ}
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x - g x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hgc : ContinuousOn g (Icc 0 X)) (hneu : y₁ 0 = 0)
    (hH : ∀ x ∈ Ioo 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + ((0 : ℝ) : ℂ)) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X)) (hneuH : H₁ 0 = 0) :
    (Real.exp (-(a * X ^ 2 / (2 * ν))) : ℂ) * (y X * H₁ X - y₁ X * H X) =
      ∫ x in (0 : ℝ)..X, (ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
        ((g x - (E x : ℂ) * y x) * H x) := by
  set Ω : ℝ → ℂ := fun x =>
    (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) * (y x * H₁ x - y₁ x * H x) with hΩ
  set Ω' : ℝ → ℂ := fun x =>
    (ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) * ((g x - (E x : ℂ) * y x) * H x)
    with hΩ'
  have hΩd : ∀ x ∈ Ioo 0 X, HasDerivAt Ω (Ω' x) x := by
    intro x hx
    have he : HasDerivAt (fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ))
        ((Real.exp (-(a * x ^ 2 / (2 * ν))) * (-(a * x / ν)) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * x / ν)) x := by
        have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * ν) |>.neg
        convert this using 1; field_simp; ring
      exact h1.exp.ofReal_comp
    have := he.mul (((hy x hx).mul (hH₁ x hx)).sub ((hy₁ x hx).mul (hH x hx)))
    refine this.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [hΩ', Pi.mul_apply, Pi.sub_apply]
    push_cast; field_simp; ring
  have hΩc : ContinuousOn Ω (Icc 0 X) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn).mul
      ((hyc.mul hH₁c).sub (hy₁c.mul hHc))
  have hΩ'c : ContinuousOn Ω' (Icc 0 X) :=
    (continuousOn_const.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn)).mul
      ((hgc.sub ((Complex.continuous_ofReal.comp_continuousOn hEc).mul hyc)).mul hHc)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hX hΩc
    (fun x hx => (hΩd x hx).hasDerivWithinAt) (hΩ'c.intervalIntegrable_of_Icc hX)
  have hΩ0 : Ω 0 = 0 := by simp [hΩ, hneu, hneuH]
  rw [hΩ0, sub_zero] at hFTC
  exact hFTC.symm

/-- **Inhomogeneous cold Robin bound from the free ratio**: given
`|H(x)| ≤ R_H e^{-a(X² - x²)/(2 ν)} |H(X)|` on `[0, X]` (`H(X) ≠ 0`),
`‖y'(X) - (H'(X)/H(X)) y(X)‖ ≤ ν⁻¹ R_H ∫₀^X (‖g(x)‖ + E(x) ‖y(x)‖) dx`. -/
theorem cold_robin_inhom_bound {ν a X RH : ℝ} (hν : 0 < ν) (hX : 0 ≤ X) (_hRH : 0 ≤ RH)
    {y y₁ H H₁ g : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ}
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x - g x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hE0 : ∀ x ∈ Icc 0 X, 0 ≤ E x)
    (hgc : ContinuousOn g (Icc 0 X)) (hneu : y₁ 0 = 0)
    (hH : ∀ x ∈ Ioo 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + ((0 : ℝ) : ℂ)) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X)) (hneuH : H₁ 0 = 0)
    (hHX : H X ≠ 0)
    (hratio : ∀ x ∈ Icc 0 X,
      ‖H x‖ ≤ RH * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * ‖H X‖) :
    ‖y₁ X - H₁ X / H X * y X‖ ≤
      ν⁻¹ * RH * ∫ x in (0 : ℝ)..X, (‖g x‖ + E x * ‖y x‖) := by
  have hW := wronskian_cold_inhom hν hX hy hy₁ hyc hy₁c hEc hgc hneu hH hH₁ hHc hH₁c hneuH
  have hexpX : Real.exp (-(a * X ^ 2 / (2 * ν))) > 0 := Real.exp_pos _
  have hHpos : 0 < ‖H X‖ := norm_pos_iff.mpr hHX
  -- `‖e^{-aX²/(2ν)} H(X)‖ * ‖y₁(X) - (H₁(X)/H(X)) y(X)‖ = ‖Ω(X)‖`
  have hLHS : ‖(Real.exp (-(a * X ^ 2 / (2 * ν))) : ℂ) * (y X * H₁ X - y₁ X * H X)‖ =
      Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖H X‖ * ‖y₁ X - H₁ X / H X * y X‖ := by
    have e : y X * H₁ X - y₁ X * H X = -(H X * (y₁ X - H₁ X / H X * y X)) := by
      field_simp [hHX]; ring
    rw [e, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hexpX]; ring
  have hInt_cont : ContinuousOn (fun x => ‖g x‖ + E x * ‖y x‖) (Icc 0 X) :=
    hgc.norm.add (hEc.mul hyc.norm)
  have hInt_norm : ‖∫ x in (0 : ℝ)..X, (ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
        ((g x - (E x : ℂ) * y x) * H x)‖ ≤
      ∫ x in (0 : ℝ)..X,
        (Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖H X‖ * (ν⁻¹ * RH)) * (‖g x‖ + E x * ‖y x‖) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hX
      (f := fun x => (ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
        ((g x - (E x : ℂ) * y x) * H x))
    refine h1.trans (intervalIntegral.integral_mono_on hX ?_ ?_ fun x hx => ?_)
    · exact (((continuousOn_const.mul ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (by fun_prop))).continuousOn)).mul
        ((hgc.sub ((Complex.continuous_ofReal.comp_continuousOn hEc).mul hyc)).mul hHc)).norm
        ).intervalIntegrable_of_Icc hX
    · exact (continuousOn_const.mul hInt_cont).intervalIntegrable_of_Icc hX
    · rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hν, abs_of_pos (Real.exp_pos _)]
      have hsub : ‖g x - (E x : ℂ) * y x‖ ≤ ‖g x‖ + E x * ‖y x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE0 x hx)]
      have hexp_mul : Real.exp (-(a * x ^ 2 / (2 * ν))) *
          Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) = Real.exp (-(a * X ^ 2 / (2 * ν))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hHr := hratio x hx
      calc ν⁻¹ * Real.exp (-(a * x ^ 2 / (2 * ν))) * (‖g x - (E x : ℂ) * y x‖ * ‖H x‖)
          ≤ ν⁻¹ * Real.exp (-(a * x ^ 2 / (2 * ν))) *
              ((‖g x‖ + E x * ‖y x‖) *
                (RH * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * ‖H X‖)) := by
            have hnn : 0 ≤ ‖g x‖ + E x * ‖y x‖ :=
              add_nonneg (norm_nonneg _) (mul_nonneg (hE0 x hx) (norm_nonneg _))
            gcongr
        _ = (Real.exp (-(a * x ^ 2 / (2 * ν))) *
              Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν)))) *
              ‖H X‖ * (ν⁻¹ * RH) * (‖g x‖ + E x * ‖y x‖) := by ring
        _ = (Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖H X‖ * (ν⁻¹ * RH)) *
              (‖g x‖ + E x * ‖y x‖) := by rw [hexp_mul]
  rw [intervalIntegral.integral_const_mul] at hInt_norm
  have hcomb : Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖H X‖ * ‖y₁ X - H₁ X / H X * y X‖ ≤
      Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖H X‖ *
        (ν⁻¹ * RH * ∫ x in (0 : ℝ)..X, (‖g x‖ + E x * ‖y x‖)) := by
    rw [← hLHS, hW]; linarith
  have hpos : 0 < Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖H X‖ := mul_pos hexpX hHpos
  exact le_of_mul_le_mul_left hcomb hpos

/-- Exact algebraic decomposition of `lowDEta (-Z)` at `x_c = N.xx (-Z)` relative to any
prescribed cold log-derivative `H_ν`:
`lowDEta (-Z) = θ' * lowWEta (-Z) + b`, with `θ' = (H_ν - 2 gβ x_c) / P` and
`b = e^{-gβ x_c²} (Y'(x_c) - H_ν Y(x_c)) / P`. -/
lemma low_robin_inhom_decomp {a ν : ℝ} (ha : 0 < a) (N : LowNative) (u : Lp ℂ 2 (ouMeasure a))
    (Z : ℝ) (Hν : ℂ) :
    lowDEta ha ν N u (-Z) =
      ((Hν - ((2 * gβ a ν * N.xx (-Z) : ℝ) : ℂ)) / (N.P : ℂ)) * lowWEta ha ν N u (-Z) +
      ((Real.exp (-(gβ a ν * N.xx (-Z) ^ 2)) : ℂ) *
        (ouRepD ha u (N.xx (-Z)) - Hν * ouRep ha u (N.xx (-Z))) / (N.P : ℂ)) := by
  unfold lowDEta flatD lowWEta flatW
  have hP : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  field_simp; ring

end ColdInhom

/-! ### Section 3: Physical-gauge low-native kernel bounds on `[x_c, 2]` -/

section PhysKernel

/-- Physical-gauge kernel bound on the strip `η ∈ [-Z, Z]` (`t ∈ [-Z, Z]`):
for `2 a Z ≤ P`, `e^{gβ (x(η)² - x(t)²)} ‖N.green Z η t‖ ≤ e² · 12 C_tr Z`. -/
lemma low_phys_kernel_strip {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    {η t : ℝ} (hη : η ∈ Icc (-Z) Z) (ht : t ∈ Icc (-Z) Z) :
    Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z η t‖ ≤
      Real.exp 2 * (12 * N.Ctr * Z) := by
  have hP := N.hP
  have hν0 := N.ν_pos
  have hν1 := N.hν1
  have ha0 := N.a_pos
  have hZ := hc.Z_pos
  have hC := N.Ctr_pos
  have hgβ0 : 0 ≤ gβ N.a N.ν := by unfold gβ; positivity
  have hgβ2 : gβ N.a N.ν ≤ N.a / 2 := by
    unfold gβ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hxc := xx_nonneg_of_cut hc hη.1
  have hxt := xx_nonneg_of_cut hc ht.1
  have hxη3 : N.xx η ≤ 3 / 2 := by
    have h1 := hc.hZP; have h2 := neg_abs_le N.c₀
    have : (η - N.c₀) / N.P ≤ 1 / 2 := by rw [div_le_iff₀ hP]; linarith [hη.2]
    unfold LowNative.xx; linarith
  have hxt3 : N.xx t ≤ 3 / 2 := by
    have h1 := hc.hZP; have h2 := neg_abs_le N.c₀
    have : (t - N.c₀) / N.P ≤ 1 / 2 := by rw [div_le_iff₀ hP]; linarith [ht.2]
    unfold LowNative.xx; linarith
  have hexp : gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2) ≤ 2 := by
    rcases le_or_gt η t with hle | hgt
    · have := N.xx_mono hle
      have : N.xx η ^ 2 - N.xx t ^ 2 ≤ 0 := by nlinarith
      nlinarith
    · have hd : N.xx η - N.xx t = (η - t) / N.P := by unfold LowNative.xx; ring
      have hd1 : (η - t) / N.P ≤ 2 * Z / N.P :=
        div_le_div_of_nonneg_right (by linarith [hη.2, ht.1]) hP.le
      have hsq : N.xx η ^ 2 - N.xx t ^ 2 ≤ 3 * (2 * Z / N.P) := by
        have e : N.xx η ^ 2 - N.xx t ^ 2 = (N.xx η - N.xx t) * (N.xx η + N.xx t) := by ring
        rw [e, hd]
        have h0 : 0 ≤ (η - t) / N.P := div_nonneg (by linarith) hP.le
        calc (η - t) / N.P * (N.xx η + N.xx t) ≤ (2 * Z / N.P) * 3 :=
              mul_le_mul hd1 (by linarith) (by linarith) (by positivity)
          _ = 3 * (2 * Z / N.P) := by ring
      have h0 : 0 ≤ N.xx η ^ 2 - N.xx t ^ 2 := by
        have := N.xx_mono hgt.le; nlinarith
      calc gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)
          ≤ N.a / 2 * (3 * (2 * Z / N.P)) := mul_le_mul hgβ2 hsq h0 (by positivity)
        _ = 3 / 2 * (2 * N.a * Z / N.P) := by ring
        _ ≤ 3 / 2 * 1 := by
            have : 2 * N.a * Z / N.P ≤ 1 := by rw [div_le_one hP]; exact haZ
            nlinarith
        _ ≤ 2 := by norm_num
  have hG : ‖N.green Z η t‖ ≤ 12 * N.Ctr * Z := by
    have h := low_native_core hc hη.1 (hη.2.trans hc.ZH) ht.1 (ht.2.trans hc.ZH)
    have hl1 := hc.ell_le hη.1
    have hl2 := hc.ell_le ht.1
    have h01 := one_le_ell0 N.h η
    have h02 := one_le_ell0 N.h t
    have hsq : √(ell0 N.h η * ell0 N.h t) ≤ 2 * Z := by
      calc √(ell0 N.h η * ell0 N.h t) ≤ √((2 * Z) * (2 * Z)) :=
            Real.sqrt_le_sqrt (mul_le_mul hl1 hl2 (by linarith) (by linarith))
        _ = 2 * Z := Real.sqrt_mul_self (by linarith)
    calc ‖N.green Z η t‖ ≤ 6 * N.Ctr * √(ell0 N.h η * ell0 N.h t) := h
      _ ≤ 6 * N.Ctr * (2 * Z) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 12 * N.Ctr * Z := by ring
  exact mul_le_mul (Real.exp_le_exp.mpr hexp) hG (norm_nonneg _) (Real.exp_pos _).le

/-- Physical-gauge exponential tail bound on `[Z, ηX N 2]` (i.e. `x ∈ [x_+, 2]`) when `N.ch = 1/9`
(so `γ N = 1/6`), `2 a Z ≤ P`, `192 a ≤ P`, and `|c₀| ≤ P / 8`:
`e^{gβ (x(η)² - x(t)²)} ‖N.green Z η t‖ ≤ 2000 * N.Ctr * Z * exp(-(1 / 24) * (η - Z))`. -/
lemma low_phys_kernel_tail {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (hch : N.ch = 1 / 9)
    (haZ : 2 * N.a * Z ≤ N.P) (haP : 192 * N.a ≤ N.P) (hc0P : |N.c₀| ≤ N.P / 8)
    {η t : ℝ} (hη1 : Z ≤ η) (hη2 : η ≤ ηX N 2) (ht : t ∈ Icc (-Z) Z) :
    Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z η t‖ ≤
      2000 * N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))) := by
  have hP := N.hP
  have hν0 := N.ν_pos
  have hν1 := N.hν1
  have ha0 := N.a_pos
  have hZ := hc.Z_pos
  have hZpos : 0 < Z := by linarith
  have hC := N.Ctr_pos
  have hC1 : 1 ≤ N.Ctr := by
    unfold LowNative.Ctr; have : 0 ≤ 4 / N.ch := div_nonneg (by norm_num) N.hch.le; linarith
  have hγ : γ N = 1 / 6 := by
    unfold γ
    rw [hch, Real.sqrt_div (by norm_num), Real.sqrt_one,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hgβ0 : 0 ≤ gβ N.a N.ν := by unfold gβ; positivity
  have hgβ2 : gβ N.a N.ν ≤ N.a / 2 := by
    unfold gβ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hηL : -Z ≤ η := by linarith
  have hxη0 := xx_nonneg_of_cut hc hηL
  have hxt0 := xx_nonneg_of_cut hc ht.1
  have hxη2 : N.xx η ≤ 2 := (xx_le_iff N).mpr hη2
  have hxt2 : N.xx t ≤ 2 := N.xx_le_two (ht.2.trans hc.ZH)
  have htyZ : ty N t ≤ Z := by
    unfold ty; exact max_le (by have := hc.hZh; have := le_abs_self N.h; linarith) ht.2
  have he2 : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  rcases le_or_gt η N.H with hηH | hηH
  · -- Case 1: `Z ≤ η ≤ N.H` via `LowAgmon.low_hot`
    have hηty : ty N t ≤ η := htyZ.trans hη1
    have hG := low_hot hc ht.1 ht.2 hηty hηH
    have hl := hc.ell_le ht.1
    have hsqrt : √(864 * ell0 N.h t) ≤ 42 * Z := by
      calc √(864 * ell0 N.h t) ≤ √(864 * (2 * Z)) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ √((42 * Z) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 42 * Z := Real.sqrt_sq (by linarith)
    have hgexp : gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2) ≤ 2 + 1 / 24 * (η - ty N t) := by
      have hd : N.xx η - N.xx t = (η - t) / N.P := by unfold LowNative.xx; ring
      have hηt : 0 ≤ η - t := by linarith [ht.2]
      have hsq : N.xx η ^ 2 - N.xx t ^ 2 ≤ 4 * ((η - t) / N.P) := by
        have e : N.xx η ^ 2 - N.xx t ^ 2 = (N.xx η - N.xx t) * (N.xx η + N.xx t) := by ring
        rw [e, hd]
        have h0 : 0 ≤ (η - t) / N.P := div_nonneg hηt hP.le
        calc (η - t) / N.P * (N.xx η + N.xx t) ≤ (η - t) / N.P * 4 :=
              mul_le_mul_of_nonneg_left (by linarith) h0
          _ = 4 * ((η - t) / N.P) := by ring
      have h0 : 0 ≤ N.xx η ^ 2 - N.xx t ^ 2 := by
        have := N.xx_mono (show t ≤ η by linarith [ht.2]); nlinarith
      have htyt : ty N t - t ≤ 2 * Z := by
        unfold ty; have := hc.hZh; have := le_abs_self N.h
        rcases le_total N.h t with h | h
        · rw [max_eq_right h]; linarith [ht.1]
        · rw [max_eq_left h]; linarith [ht.1]
      have h2aP : 2 * N.a / N.P ≤ 1 / 24 := by rw [div_le_iff₀ hP]; linarith
      have h2aZ : 2 * N.a / N.P * (2 * Z) ≤ 2 := by
        rw [show 2 * N.a / N.P * (2 * Z) = 2 * (2 * N.a * Z / N.P) by ring]
        have : 2 * N.a * Z / N.P ≤ 1 := by rw [div_le_one hP]; exact haZ
        linarith
      calc gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)
          ≤ N.a / 2 * (4 * ((η - t) / N.P)) := mul_le_mul hgβ2 hsq h0 (by positivity)
        _ = 2 * N.a / N.P * (ty N t - t) + 2 * N.a / N.P * (η - ty N t) := by ring
        _ ≤ 2 * N.a / N.P * (2 * Z) + 1 / 24 * (η - ty N t) :=
            add_le_add (mul_le_mul_of_nonneg_left htyt (by positivity))
              (mul_le_mul_of_nonneg_right h2aP (by linarith))
        _ ≤ 2 + 1 / 24 * (η - ty N t) := by linarith
    have hexp_comb : Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) *
        Real.exp (-(γ N * (η - ty N t))) ≤ Real.exp 2 * Real.exp (-(1 / 24 * (η - Z))) := by
      rw [← Real.exp_add, ← Real.exp_add, hγ]
      refine Real.exp_le_exp.mpr ?_
      linarith [hηty, htyZ, hη1]
    calc Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z η t‖
        ≤ Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) *
            (N.Ctr * (42 * Z) * Real.exp (-(γ N * (η - ty N t)))) := by
          refine mul_le_mul_of_nonneg_left (hG.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC.le)
            (Real.exp_pos _).le
      _ = N.Ctr * (42 * Z) * (Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) *
            Real.exp (-(γ N * (η - ty N t)))) := by ring
      _ ≤ N.Ctr * (42 * Z) * (Real.exp 2 * Real.exp (-(1 / 24 * (η - Z)))) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
      _ ≤ 2000 * N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))) := by
          have h1 : 42 * Real.exp 2 ≤ 2000 := by linarith
          have heq : N.Ctr * (42 * Z) * (Real.exp 2 * Real.exp (-(1 / 24 * (η - Z)))) =
              (42 * Real.exp 2) * (N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z)))) := by ring
          rw [heq]
          calc (42 * Real.exp 2) * (N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))))
              ≤ 2000 * (N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z)))) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2000 * N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))) := by ring
  · -- Case 2: `N.H < η ≤ ηX N 2` via `LowAgmon.low_far_clamp`
    have hG := low_far_clamp hc ht.1 ht.2 hηH.le
    rw [max_eq_left hxη2] at hG
    simp only [show (2 : ℝ) ^ 2 - 4 = 0 by norm_num, mul_zero, neg_zero, Real.exp_zero,
      mul_one] at hG
    have hHt : N.P / 2 ≤ N.H - ty N t := by
      have := hc.hZP; unfold LowNative.H; linarith
    have hηZ_le : η - Z ≤ 9 / 8 * N.P := by
      have h1 : η ≤ N.c₀ + N.P := by
        have : ηX N 2 = N.c₀ + N.P := by unfold ηX; ring
        linarith
      have h2 := le_abs_self N.c₀
      linarith
    have hgexp : gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2) ≤ 2 * N.a := by
      have hsq : N.xx η ^ 2 - N.xx t ^ 2 ≤ 4 := by nlinarith
      calc gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2) ≤ gβ N.a N.ν * 4 :=
            mul_le_mul_of_nonneg_left hsq hgβ0
        _ ≤ N.a / 2 * 4 := by linarith
        _ = 2 * N.a := by ring
    have hexp_bal : gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2) - γ N * (N.H - ty N t) ≤
        -(1 / 24 * (η - Z)) - N.P / 48 := by
      rw [hγ]
      have : 2 * N.a ≤ N.P / 96 := by linarith
      have : 1 / 24 * (η - Z) ≤ 3 / 64 * N.P := by linarith
      linarith
    -- `√(1728 C_tr · 2Z / κ) ≤ √(1728 · 8 C_tr Z P / a) ≤ 120 √(C_tr Z) √P`
    have hκ : 1 / N.κ = 4 * N.P / N.a := by unfold LowNative.κ; field_simp
    have hpre : √(1728 * N.Ctr * ell0 N.h t / N.κ) ≤ 12 * N.Ctr * Z * √N.P := by
      have hl := hc.ell_le ht.1
      have ha1 : 1 ≤ N.a := by linarith [N.ha]
      have h1 : 1728 * N.Ctr * ell0 N.h t / N.κ ≤ 144 * (N.Ctr * Z) ^ 2 * N.P := by
        rw [div_eq_mul_inv, show N.κ⁻¹ = 1 / N.κ by rw [one_div], hκ]
        have hPa : 4 * N.P / N.a ≤ 4 * N.P / 400 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) N.ha
        have h400 : 1728 * N.Ctr * ell0 N.h t * (4 * N.P / 400) ≤
            144 * (N.Ctr * Z) ^ 2 * N.P := by
          have h1 : 1 ≤ N.Ctr * Z :=
            le_trans (by norm_num) (mul_le_mul hC1 hZ.le (by norm_num) (by linarith))
          have hcz : N.Ctr * Z ≤ (N.Ctr * Z) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (mul_nonneg hC.le hZpos.le) h1
          have h3 : 1728 * N.Ctr * ell0 N.h t ≤ 1728 * N.Ctr * (2 * Z) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
          have h5 : 0 ≤ 4 * N.P / 400 := by positivity
          calc 1728 * N.Ctr * ell0 N.h t * (4 * N.P / 400)
              ≤ 1728 * N.Ctr * (2 * Z) * (4 * N.P / 400) := mul_le_mul_of_nonneg_right h3 h5
            _ = (1728 * 2 * 4 / 400) * (N.Ctr * Z) * N.P := by ring
            _ ≤ 144 * (N.Ctr * Z) ^ 2 * N.P := by
                have hc : (1728 * 2 * 4 / 400 : ℝ) ≤ 144 := by norm_num
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hc hcz (mul_nonneg hC.le hZpos.le) (by norm_num)) hP.le
        exact (mul_le_mul_of_nonneg_left hPa (by have := one_le_ell0 N.h t; positivity)).trans h400
      calc √(1728 * N.Ctr * ell0 N.h t / N.κ)
          ≤ √((12 * N.Ctr * Z * √N.P) ^ 2) := by
            apply Real.sqrt_le_sqrt
            rw [mul_pow, Real.sq_sqrt hP.le]
            linarith
        _ = 12 * N.Ctr * Z * √N.P := Real.sqrt_sq (by positivity)
    -- `√P * exp (-P / 48) ≤ 10`
    have hPexp : √N.P * Real.exp (-(N.P / 48)) ≤ 10 := by
      have h1 := Real.add_one_le_exp (N.P / 48)
      have hPbig : 76800 ≤ N.P := by linarith [N.ha]
      have hsqP : √N.P ≤ N.P / 48 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    calc Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z η t‖
        ≤ Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) *
            (12 * N.Ctr * Z * √N.P * Real.exp (-(γ N * (N.H - ty N t)))) := by
          refine mul_le_mul_of_nonneg_left (hG.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = 12 * N.Ctr * Z * √N.P *
            Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2) - γ N * (N.H - ty N t)) := by
          rw [show Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) *
              (12 * N.Ctr * Z * √N.P * Real.exp (-(γ N * (N.H - ty N t)))) =
              12 * N.Ctr * Z * √N.P *
                (Real.exp (gβ N.a N.ν * (N.xx η ^ 2 - N.xx t ^ 2)) *
                  Real.exp (-(γ N * (N.H - ty N t)))) by ring,
            ← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ 12 * N.Ctr * Z * √N.P * Real.exp (-(1 / 24 * (η - Z)) - N.P / 48) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bal) (by positivity)
      _ = 12 * N.Ctr * Z * (√N.P * Real.exp (-(N.P / 48))) * Real.exp (-(1 / 24 * (η - Z))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 12 * N.Ctr * Z * 10 * Real.exp (-(1 / 24 * (η - Z))) := by gcongr
      _ ≤ 2000 * N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))) := by
          have heq : 12 * N.Ctr * Z * 10 * Real.exp (-(1 / 24 * (η - Z))) =
              120 * (N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z)))) := by ring
          rw [heq]
          calc 120 * (N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))))
              ≤ 2000 * (N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z)))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 2000 * N.Ctr * Z * Real.exp (-(1 / 24 * (η - Z))) := by ring

end PhysKernel

/-! ### Section 4: Positive-supersolution hot-tail comparison (`driftsourcev4:hottail`) -/

section HotTailComparison

/-- **Hot-tail scalar Kato comparison on `[2, ∞)`**:
for a classical fuel resolvent solution `z u - T u = G` (`G =ᵐ g`, `g` continuous on `[0, ∞)`,
`u ∈ ouDomain ha`) with `a ≥ 3`, `1/2 ≤ ν ≤ 1`, `0 ≤ μ ≤ a/32`, `-(a/32) ≤ z.re`, `0 ≤ E`,
`‖ouRep ha u 2‖ ≤ M₂`, and `‖g x‖ ≤ Mf * (1 + x)²` for all `x ≥ 2`:
`‖ouRep ha u x‖ ≤ max (M₂ / 9) (Mf / a) * (1 + x)²` for ALL `x ≥ 2`.

Proved by conjugating `V(x) = U(x) / (1 + x)²`, which shifts the zero-order coefficient to
`κ_new = odeOp ν (a ·) (z.re - μ + E) w₀ / w₀ ≥ a > 0` (`WeakGauge.w0_supersolution`), and
applying `ComplexComparison.complex_interval_comparison` with supersolution
`M + ε · expSq (3a/8) / (1 + x)²` on `[2, R_k]` (`R_k → ∞` from `exists_small_of_integrableOn`). -/
theorem fuel_hot_tail_comparison {a ν μ M₂ Mf : ℝ} (ha : 0 < a) (ha3 : 3 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ32 : μ ≤ a / 32)
    {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f)
    (hE0 : ∀ x, 0 ≤ E x)
    (u : ouDomain ha) {z : ℂ} (hzre : -(a / 32) ≤ z.re)
    {G : Lp ℂ 2 (ouMeasure a)} {g : ℝ → ℂ}
    (hu : z • (u : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2 Vm u = G)
    (hg_cont : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    (hM₂ : 0 ≤ M₂) (_hMf : 0 ≤ Mf)
    (hU2 : ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 2‖ ≤ M₂)
    (hg_bd : ∀ x ≥ 2, ‖g x‖ ≤ Mf * (1 + x) ^ 2) :
    ∀ x ≥ 2, ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ≤
      max (M₂ / 9) (Mf / a) * (1 + x) ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have ha1 : 1 ≤ a := by linarith
  set U : ℝ → ℂ := ouRep ha (u : Lp ℂ 2 (ouMeasure a)) with hUd
  set U' : ℝ → ℂ := ouRepD ha u with hU'd
  set w₀ : ℝ → ℝ := fun x => (1 + x) ^ 2 with hw₀d
  set wG : ℝ → ℝ := expSq (3 * a / 8) with hwGd
  set M : ℝ := max (M₂ / 9) (Mf / a) with hMd
  have hM0 : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ M₂ / 9) (le_max_left _ _)
  have hM_M2 : M₂ / 9 ≤ M := le_max_left _ _
  have hM_Mf : Mf / a ≤ M := le_max_right _ _
  -- Classical ODE for `U` on `(0, ∞)`
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hU_deriv : ∀ x, 0 < x → HasDerivAt U (U' x) x := fun x hx => hdom.2.2.1 x hx
  have hU'_deriv : ∀ x, 0 < x →
      HasDerivAt U' ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * U' x +
        (z - (μ : ℂ) + (E x : ℂ)) * U x - g x)) x := fun x hx =>
    fuel_sol_classical_loc ha hν1 hν2 hVm hVc u hu
      (hg_cont.mono fun t ht => ht.1) hGg hx (lt_add_one x)
  -- Conjugated function `V = U / w₀` and conjugated operator coefficients on `Ioi 1`
  set V : ℝ → ℂ := fun x => U x / (w₀ x : ℂ) with hVd
  set bNew : ℝ → ℝ := fun x => a * x - 4 * ν / (1 + x) with hbNew
  set κNew : ℝ → ℝ := fun x =>
    (-2 * ν + 2 * a * x * (1 + x) + (z.re - μ + E x) * (1 + x) ^ 2) / (1 + x) ^ 2 with hκNew
  have hw0_pos : ∀ x > (1 : ℝ), 0 < w₀ x := fun x hx => by
    simp only [hw₀d]; positivity
  have hw0_d1 : ∀ x, HasDerivAt w₀ (2 * (1 + x)) x := fun x => by
    have := ((hasDerivAt_id x).const_add 1).pow 2
    exact this.congr_deriv (by simp)
  have hw0_d2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 x := fun x => by
    have := ((hasDerivAt_id x).const_add 1).const_mul 2
    exact this.congr_deriv (by ring)
  -- First and second derivatives of `V` on `Ioi 1`
  set V' : ℝ → ℂ := fun x => (U' x * (w₀ x : ℂ) - U x * ((2 * (1 + x) : ℝ) : ℂ)) /
      ((w₀ x : ℂ) ^ 2) with hV'd
  have hV_d1 : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt V (V' x) x := by
    intro x hx
    have hpos : (w₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw0_pos x hx).ne'
    exact (hU_deriv x (by linarith [hx.out])).div (hw0_d1 x).ofReal_comp hpos
  have hV_d2 : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivAt (deriv V)
        (((((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * U' x + (z - (μ : ℂ) + (E x : ℂ)) * U x - g x)) *
            (w₀ x : ℂ) - U x * (2 : ℂ)) * (w₀ x : ℂ) -
          (U' x * (w₀ x : ℂ) - U x * ((2 * (1 + x) : ℝ) : ℂ)) * ((4 * (1 + x) : ℝ) : ℂ))
          / ((w₀ x : ℂ) ^ 3)) x := by
    intro x hx
    have hpos : (w₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw0_pos x hx).ne'
    have hev : deriv V =ᶠ[𝓝 x] V' := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hV_d1 t ht).deriv
    have hnum : HasDerivAt (fun t => U' t * (w₀ t : ℂ) - U t * ((2 * (1 + t) : ℝ) : ℂ))
        (((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * U' x + (z - (μ : ℂ) + (E x : ℂ)) * U x - g x)) *
          (w₀ x : ℂ) - U x * (2 : ℂ)) x := by
      have h1 := (hU'_deriv x (by linarith [hx.out])).mul (hw0_d1 x).ofReal_comp
      have h2 := (hU_deriv x (by linarith [hx.out])).mul (hw0_d2 x).ofReal_comp
      refine (h1.sub h2).congr_deriv ?_; push_cast; ring
    have hden : HasDerivAt (fun t => (w₀ t : ℂ) ^ 2)
        ((2 : ℂ) * (w₀ x : ℂ) * ((2 * (1 + x) : ℝ) : ℂ)) x := by
      have := (hw0_d1 x).ofReal_comp.pow 2
      exact this.congr_deriv (by simp)
    have hq := hnum.div hden (pow_ne_zero 2 hpos)
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    have hw_ne : ((w₀ x : ℂ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hpos)
    push_cast; field_simp [hpos]; ring
  -- Conjugated complex operator identity: `odeOpC ν bNew κNew (fun _ => z.im) V x = g x / w₀ x`
  have hV_op : ∀ x ∈ Ioi (1 : ℝ),
      odeOpC ν bNew κNew (fun _ => z.im) V x = g x / (w₀ x : ℂ) := by
    intro x hx
    have hx1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.out]
    have hx1c : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast hx1
    have hpos : (w₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw0_pos x hx).ne'
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    unfold odeOpC
    rw [(hV_d1 x hx).deriv, (hV_d2 x hx).deriv]
    simp only [hVd, hV'd, hbNew, hκNew, hw₀d]
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
    have hre_add : (z.re : ℂ) + (z.im : ℂ) * I - (μ : ℂ) + (E x : ℂ) = z - (μ : ℂ) + (E x : ℂ) := by
      rw [hz_eq]
    push_cast
    rw [show (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * I from hz_eq.symm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    field_simp [hνc, hx1c]
    ring
  -- Integrability of `‖U x‖² / wG(x)²` on `Ioi 0` for the right-endpoint sequence `R_k → ∞`
  have hint_tail : IntegrableOn (fun x => ‖U x‖ ^ 2 / wG x ^ 2) (Ioi 0) := by
    have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      (u : Lp ℂ 2 (ouMeasure a)))).mp (Lp.memLp (u : Lp ℂ 2 (ouMeasure a)))
    have hsqU : Integrable (fun x => ‖U x‖ ^ 2) (ouMeasure a) :=
      hsq.congr ((ouRep_spec ha hform).2.1.mono fun x hx => by dsimp only; rw [hx, hUd])
    have hI := integrableOn_ouW_mul ha hsqU
    have hwGc : ContinuousOn (fun x => wG x ^ 2) (Ioi 0) :=
      ((Real.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => 3 * a / 8 * x ^ 2)).pow 2).continuousOn
    have hmeas : AEStronglyMeasurable (fun x => ‖U x‖ ^ 2 / wG x ^ 2)
        (volume.restrict (Ioi 0)) :=
      (((ouRep_spec ha hform).1.mono Ioi_subset_Ici_self).norm.pow 2 |>.div hwGc
        fun x _ => pow_ne_zero 2 (expSq_pos _ _).ne').aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hI hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun x _ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hinv : (wG x ^ 2)⁻¹ ≤ ouW a x := by
      simp only [hwGd, expSq, ouW, sq, ← Real.exp_add, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  -- Main comparison for any `x₀ ≥ 2` and any `ε > 0`
  intro x₀ hx₀
  have hV_le : ∀ ε > 0, ‖V x₀‖ ≤ M + ε * (wG x₀ / w₀ x₀) := by
    intro ε hε
    have hint_tailC : IntegrableOn (fun x => ((‖U x‖ ^ 2 / wG x ^ 2 : ℝ) : ℂ)) (Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hint_tail
    obtain ⟨R, hRge, -, hRsm⟩ := CutIdent.exists_small_of_integrableOn hint_tailC
      (ε := ε ^ 2) (by positivity) (max 2 x₀)
    have h2R : 2 ≤ R := (le_max_left 2 x₀).trans hRge
    have hx₀R : x₀ ≤ R := (le_max_right 2 x₀).trans hRge
    have hR1 : 1 < R := by linarith
    set Ω : ℝ → ℝ := fun x => M + ε * (wG x / w₀ x) with hΩd
    have hΩ_d1 : ∀ x ∈ Ioi (1 : ℝ),
        HasDerivAt Ω (ε * (((3 * a / 4 * x) * wG x * w₀ x - wG x * (2 * (1 + x))) /
          w₀ x ^ 2)) x := by
      intro x hx
      have hwGd1 : HasDerivAt wG (3 * a / 4 * x * wG x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (3 * a / 8)).exp
        exact this.congr_deriv (by simp only [hwGd, expSq]; ring)
      exact ((hwGd1.div (hw0_d1 x) (hw0_pos x hx).ne').const_mul ε).const_add M
    have hΩ_d2 : ∀ x ∈ Ioi (1 : ℝ),
        HasDerivAt (deriv Ω)
          (ε * (((((3 * a / 4 + (3 * a / 4 * x) ^ 2) * wG x) * w₀ x - wG x * 2) * w₀ x -
            ((3 * a / 4 * x * wG x) * w₀ x - wG x * (2 * (1 + x))) * (4 * (1 + x))) /
            w₀ x ^ 3)) x := by
      intro x hx
      have hpos : w₀ x ≠ 0 := (hw0_pos x hx).ne'
      have hev : deriv Ω =ᶠ[𝓝 x]
          fun t => ε * (((3 * a / 4 * t) * wG t * w₀ t - wG t * (2 * (1 + t))) / w₀ t ^ 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        exact (hΩ_d1 t ht).deriv
      have hwGd1 : HasDerivAt wG (3 * a / 4 * x * wG x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (3 * a / 8)).exp
        exact this.congr_deriv (by simp only [hwGd, expSq]; ring)
      have hwG'd : HasDerivAt (fun t => 3 * a / 4 * t * wG t)
          ((3 * a / 4 + (3 * a / 4 * x) ^ 2) * wG x) x := by
        have h1 := ((hasDerivAt_id x).const_mul (3 * a / 4)).mul hwGd1
        exact h1.congr_deriv (by simp only [id_eq]; ring)
      have hnum : HasDerivAt (fun t => 3 * a / 4 * t * wG t * w₀ t - wG t * (2 * (1 + t)))
          (((3 * a / 4 + (3 * a / 4 * x) ^ 2) * wG x) * w₀ x - wG x * 2) x := by
        refine ((hwG'd.mul (hw0_d1 x)).sub (hwGd1.mul (hw0_d2 x))).congr_deriv ?_; ring
      have hden : HasDerivAt (fun t => w₀ t ^ 2) (2 * w₀ x * (2 * (1 + x))) x := by
        have := (hw0_d1 x).pow 2; exact this.congr_deriv (by simp)
      have hq := (hnum.div hden (pow_ne_zero 2 hpos)).const_mul ε
      refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
      field_simp [hpos]; ring
    have hΩ_op : ∀ x ∈ Ioo 2 R, Mf ≤ odeOp ν bNew κNew Ω x := by
      intro x hx
      have hx1 : x ∈ Ioi (1 : ℝ) := by show 1 < x; linarith [hx.1]
      have hx2 : 2 ≤ x := hx.1.le
      have h1x : (1 + x : ℝ) ≠ 0 := by linarith
      have hpos : 0 < w₀ x := hw0_pos x hx1
      have hw0_sup := w0_supersolution ha1 hν2 hx2 hzre hμ32 (hE0 x)
      have hwG_sup := wG_supersolution ha3 hν2 hx2 hzre hμ32 (hE0 x)
      rw [odeOp_expSq] at hwG_sup
      have hident : odeOp ν bNew κNew Ω x =
          (M * (-2 * ν + 2 * a * x * (1 + x) + (z.re - μ + E x) * (1 + x) ^ 2) +
           ε * ((-ν * (2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) +
              a * x * (2 * (3 * a / 8) * x) + (z.re - μ + E x)) * wG x)) / w₀ x := by
        unfold odeOp
        rw [(hΩ_d1 x hx1).deriv, (hΩ_d2 x hx1).deriv]
        simp only [hΩd, hbNew, hκNew, hw₀d]
        field_simp [h1x]; ring
      rw [hident]
      have hG_nonneg : 0 ≤ ε * ((-ν * (2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) +
          a * x * (2 * (3 * a / 8) * x) + (z.re - μ + E x)) * wG x) := by
        have h0 : 0 ≤ a * wG x := mul_nonneg ha.le (expSq_pos _ _).le
        have hge : a * wG x ≤ (-ν * (2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) +
            a * x * (2 * (3 * a / 8) * x) + (z.re - μ + E x)) * wG x := by
          convert hwG_sup using 1; simp only [hwGd]; ring
        exact mul_nonneg hε.le (h0.trans hge)
      have h1 : M * (a * w₀ x) ≤
          M * (-2 * ν + 2 * a * x * (1 + x) + (z.re - μ + E x) * (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left hw0_sup hM0
      have hMa : Mf ≤ M * a := by
        have := mul_le_mul_of_nonneg_right hM_Mf ha.le
        rwa [div_mul_cancel₀ _ ha.ne'] at this
      rw [le_div_iff₀ hpos]
      have : Mf * w₀ x ≤ M * (a * w₀ x) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hMa hpos.le
      linarith
    have hcomp := complex_interval_comparison (α := 2) (β := R) (d := ν) (b := bNew) (κ := κNew)
      (s := fun _ => z.im) (Ω := Ω) (U := V) (V := Ioi 1)
      hν0.le isOpen_Ioi (fun x hx => by show 1 < x; linarith [hx.1])
      (fun x hx => (hV_d1 x hx).differentiableAt)
      (fun x hx => (hV_d2 x (by show 1 < x; linarith [hx.1])).differentiableAt)
      (fun x hx => (hΩ_d1 x hx).differentiableAt)
      (fun x hx => (hΩ_d2 x (by show 1 < x; linarith [hx.1])).differentiableAt)
      (fun x hx => by
        have hw0 := w0_supersolution ha1 hν2 hx.1.le hzre hμ32 (hE0 x)
        have h1x_pos : 0 < 1 + x := by linarith [hx.1]
        have hpos : 0 < (1 + x) ^ 2 := by positivity
        have hnum : 0 < -2 * ν + 2 * a * x * (1 + x) + (z.re - μ + E x) * (1 + x) ^ 2 := by
          have : 0 < a * (1 + x) ^ 2 := mul_pos ha hpos; linarith
        exact div_pos hnum hpos)
      (fun x hx => by
        have hx1 : x ∈ Ioi (1 : ℝ) := by show 1 < x; linarith [hx.1]
        rw [hV_op x hx1, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hw0_pos x hx1)]
        have hgx : ‖g x‖ / w₀ x ≤ Mf := by
          rw [div_le_iff₀ (hw0_pos x hx1)]; exact hg_bd x hx.1.le
        exact hgx.trans (hΩ_op x hx))
      (by
        simp only [hVd, hΩd, hw₀d]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 + 2) ^ 2)]
        have h1 : ‖U 2‖ / (1 + 2 : ℝ) ^ 2 ≤ M₂ / 9 := by
          norm_num; exact div_le_div_of_nonneg_right hU2 (by norm_num)
        have h2 : 0 ≤ ε * (wG 2 / (1 + 2) ^ 2) := by
          have := expSq_pos (3 * a / 8) 2; positivity
        linarith)
      (by
        simp only [hVd, hΩd]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0_pos R hR1)]
        have hUR : ‖U R‖ ≤ ε * wG R := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hRsm
          have hsq : (‖U R‖ / wG R) ^ 2 ≤ ε ^ 2 := by rw [div_pow]; exact hRsm
          have hle : ‖U R‖ / wG R ≤ ε :=
            (sq_le_sq₀ (div_nonneg (norm_nonneg _) (expSq_pos _ _).le) hε.le).mp hsq
          exact (div_le_iff₀ (expSq_pos _ _)).mp hle
        have hdiv : ‖U R‖ / w₀ R ≤ ε * (wG R / w₀ R) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hUR (hw0_pos R hR1).le
        linarith)
    exact hcomp x₀ ⟨hx₀, hx₀R⟩
  have hVx₀ : ‖V x₀‖ ≤ M := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hpos : 0 < wG x₀ / w₀ x₀ := div_pos (expSq_pos _ _) (by simp only [hw₀d]; positivity)
    have h := hV_le (δ / (wG x₀ / w₀ x₀)) (div_pos hδ hpos)
    rwa [div_mul_cancel₀ _ hpos.ne'] at h
  have hpos0 : 0 < w₀ x₀ := by simp only [hw₀d]; positivity
  simp only [hVd] at hVx₀
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos0, div_le_iff₀ hpos0] at hVx₀
  exact hVx₀

end HotTailComparison

/-! ### Section 5: Fixed-parameter compact fuel source estimate (`driftsourcev4_fuel_at`) -/

section FuelAt

/-- Elementary Gaussian integral bound: for `a ≥ 2`, `∫₀^∞ e^{-a x² / 2} (1 + x) dx ≤ 10`. -/
private lemma integral_ouW_one_add_le {a : ℝ} (ha2 : 2 ≤ a) :
    IntegrableOn (fun x => ouW a x * (1 + x)) (Ioi (0 : ℝ)) ∧
      ∫ x in Ioi (0 : ℝ), ouW a x * (1 + x) ≤ 10 := by
  have ha0 : 0 < a := by linarith
  have hcont : Continuous (fun x => ouW a x * (1 + x)) :=
    (continuous_ouW a).mul (continuous_const.add continuous_id)
  have hI1 : IntegrableOn (fun x => ouW a x * (1 + x)) (Ioc 0 1) :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hexp : IntegrableOn (fun x : ℝ => (4 : ℝ) * Real.exp (-(1 / 2 * x))) (Ioi 1) := by
    have h := (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) (1 : ℝ)).const_mul 4
    exact IntegrableOn.congr_fun h (fun x _ => by congr 1; congr 1; ring) measurableSet_Ioi
  have hpt : ∀ x ∈ Ioi (1 : ℝ), ouW a x * (1 + x) ≤ 4 * Real.exp (-(1 / 2 * x)) := by
    intro x hx
    have hx1 : 1 < x := hx
    have h1 : 1 + x ≤ 2 * x := by linarith
    have h2 : x ≤ 2 * Real.exp (x / 2) := by
      have := Real.add_one_le_exp (x / 2); linarith
    have h3 : ouW a x ≤ Real.exp (-x) := by
      unfold ouW; apply Real.exp_le_exp.mpr
      have : x ≤ x ^ 2 := by nlinarith
      nlinarith
    calc ouW a x * (1 + x) ≤ Real.exp (-x) * (2 * x) :=
          mul_le_mul h3 h1 (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (-x) * (4 * Real.exp (x / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 4 * Real.exp (-(1 / 2 * x)) := by
          rw [mul_comm (Real.exp (-x)), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hI2 : IntegrableOn (fun x => ouW a x * (1 + x)) (Ioi 1) := by
    refine Integrable.mono' hexp hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ouW_pos a x).le (by linarith [hx.out]))]
    exact hpt x hx
  have hU : IntegrableOn (fun x => ouW a x * (1 + x)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hI1.union hI2
  refine ⟨hU, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
  have b1 : ∫ x in Ioc (0 : ℝ) 1, ouW a x * (1 + x) ≤ 2 := by
    have hfin : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by simp [Real.volume_Ioc]
    have h := setIntegral_mono_on hI1 (integrableOn_const hfin (C := (2 : ℝ))) measurableSet_Ioc
      fun x hx => by
        have h1 : ouW a x ≤ 1 := by
          unfold ouW; exact Real.exp_le_one_iff.mpr (by have := sq_nonneg x; nlinarith)
        nlinarith [ouW_pos a x, hx.1, hx.2]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1), smul_eq_mul] at h
    linarith
  have b2 : ∫ x in Ioi (1 : ℝ), ouW a x * (1 + x) ≤ 8 * Real.exp (-(1 / 2 : ℝ)) := by
    have h := setIntegral_mono_on hI2 hexp measurableSet_Ioi hpt
    have hval : ∫ x in Ioi (1 : ℝ), (4 : ℝ) * Real.exp (-(1 / 2 * x)) =
        8 * Real.exp (-(1 / 2 : ℝ)) := by
      have e : (fun x : ℝ => (4 : ℝ) * Real.exp (-(1 / 2 * x))) =
          fun x => 4 * Real.exp (-(1 / 2 : ℝ) * x) := funext fun x => by congr 2; ring
      rw [e, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0), mul_one]
      ring
    linarith
  have he : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-- Cold output mass and inhomogeneous cold Robin bound at `x_c = xof Ps innerC0 (-(Z + 1))`. -/
private lemma fuel_cold_robin_inhom {a ν Ps Z M₀ RH CΦ Ng : ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hPEc : Continuous Pr.E)
    {z : ℂ} (hPs : 0 < Ps) (hPs1 : 1 ≤ Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)))
    (hPsexp : Real.exp a ≤ Ps ^ 3)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hRH0 : 0 ≤ RH)
    (hratio : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(Z + 1))),
      ‖freeH ν a (z - Pr.μ - a) x‖ ≤
        RH * Real.exp (-(a * (xof Ps innerC0 (-(Z + 1)) ^ 2 - x ^ 2) / (2 * ν))) *
          ‖freeH ν a (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖)
    (hCΦ0 : 0 ≤ CΦ) (hNg0 : 0 ≤ Ng)
    {g g₀ : ℝ → ℂ} {G₀ : Lp ℂ 2 (ouMeasure a)} (u₀ : ouDomain ha)
    (hg_cont : ContinuousOn g (Ici 0)) (hg₀_cont : ContinuousOn g₀ (Ici 0))
    (hg₀_le : ∀ x, ‖g₀ x‖ ≤ ‖g x‖) (hg_L1 : ∫ x in (0 : ℝ)..2, ‖g x‖ ≤ Ng)
    (hG₀_eq : (G₀ : ℝ → ℂ) =ᵐ[ouMeasure a] g₀)
    (hres0 : z • (u₀ : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2 Pr.Vm u₀ = G₀)
    (hY₀_norm : ‖(u₀ : Lp ℂ 2 (ouMeasure a))‖ ≤ CΦ * Ng) :
    let xc := xof Ps innerC0 (-(Z + 1))
    let Hν := freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc
    (∫ x in (0 : ℝ)..xc, Pr.E x * ‖ouRep ha (u₀ : Lp ℂ 2 (ouMeasure a)) x‖ ≤ CΦ * Ng) ∧
    (‖ouRepD ha u₀ xc - Hν * ouRep ha (u₀ : Lp ℂ 2 (ouMeasure a)) xc‖ ≤
      ν⁻¹ * RH * (1 + CΦ) * Ng) ∧
    ‖Hν‖ ≤ M₀ + 2 * a := by
  intro xc Hν
  have hν0 : 0 < ν := by linarith
  have hVm : ∀ x, Pr.Vm.f x = Pr.μ - Pr.E x := fun _ => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  have hxc_half : 1 / 2 ≤ xc := by
    simp only [xc, xof]
    have h1 : -(Z + 1) - innerC0 ≥ -(Ps / 2) := by linarith [le_abs_self innerC0]
    have h2 : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs]; linarith
    linarith
  have hxc0 : 0 ≤ xc := by linarith
  have hxc1 : xc ≤ 1 := by
    simp only [xc, xof]
    have hc₀ := innerC0_bounds
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hc₀.1]) hPs.le
    linarith
  have hxc_lt_xZ : xc ≤ xof Ps innerC0 (-Z) := by
    simp only [xc, xof]
    have := div_le_div_of_nonneg_right (show -(Z + 1) - innerC0 ≤ -Z - innerC0 by linarith) hPs.le
    linarith
  set Y₀ : Lp ℂ 2 (ouMeasure a) := (u₀ : Lp ℂ 2 (ouMeasure a)) with hY₀d
  have hrep0 := ouRep_spec ha (mem_formDomain_of_ouDomain ha u₀)
  have hdom0 := ouRep_domain ha u₀
  -- Cold output mass `∫₀^{xc} E |Y₀| ≤ CΦ * Ng`
  have hcold_mass : ∫ x in (0 : ℝ)..xc, Pr.E x * ‖ouRep ha Y₀ x‖ ≤ CΦ * Ng := by
    have hY₀_cont : ContinuousOn (fun x => ‖ouRep ha Y₀ x‖) (Ici 0) := hrep0.1.norm
    set fY : ℝ → ℝ := fun x => ‖ouRep ha Y₀ (max x 0)‖ with hfYd
    have hfY_cont : Continuous fY :=
      hY₀_cont.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0
    have hE_cold : ∀ x ∈ Icc (0 : ℝ) xc, Pr.E x ≤ Ps ^ (-(30 : ℝ)) := fun x hx =>
      hcold x ⟨hx.1, hx.2.trans hxc_lt_xZ⟩
    have hcm := cold_output_mass hxc0 hPEc hfY_cont (continuous_ouW a) (ouW_pos a)
      (fun x _ => Pr.hE0 x) hE_cold
    have he1 : ∫ x in (0 : ℝ)..xc, Pr.E x * |fY x| = ∫ x in (0 : ℝ)..xc, Pr.E x * ‖ouRep ha Y₀ x‖ := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hxc0] at hx
      simp only [hfYd, max_eq_left hx.1, abs_of_nonneg (norm_nonneg _)]
    have he2 : ∫ x in (0 : ℝ)..xc, fY x ^ 2 * ouW a x ≤ ‖Y₀‖ ^ 2 := by
      rw [norm_sq_eq_integral Y₀, integral_ouMeasure, intervalIntegral.integral_of_le hxc0]
      have hI := integrableOn_ouW_mul ha
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Y₀)).mp (Lp.memLp Y₀))
      have hI_rep : IntegrableOn (fun x => ouW a x * ‖ouRep ha Y₀ x‖ ^ 2) (Ioi 0) := by
        refine hI.congr ((ouMeasure_ac a).ae_le ?_)
        filter_upwards [hrep0.2.1] with x hx
        rw [hx]
      have hcongr1 : ∫ x in Ioc (0 : ℝ) xc, fY x ^ 2 * ouW a x =
          ∫ x in Ioc (0 : ℝ) xc, ouW a x * ‖ouRep ha Y₀ x‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx => by
          simp only [hfYd, max_eq_left hx.1.le]; ring
      have hcongr2 : ∫ x in Ioi (0 : ℝ), ouW a x • ‖(Y₀ : ℝ → ℂ) x‖ ^ 2 =
          ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha Y₀ x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(ouMeasure_ac a).ae_le hrep0.2.1] with x hx
        rw [smul_eq_mul, hx]
      rw [hcongr1, hcongr2]
      exact setIntegral_mono_set hI_rep
        (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
        (Eventually.of_forall (fun _ hx => hx.1 : Ioc 0 xc ⊆ Ioi 0))
    have he3 : ∫ x in (0 : ℝ)..xc, (ouW a x)⁻¹ ≤ Ps ^ 3 := by
      have hle : ∫ x in (0 : ℝ)..xc, (ouW a x)⁻¹ ≤ ∫ _ in (0 : ℝ)..xc, Ps ^ 3 := by
        refine intervalIntegral.integral_mono_on hxc0
          (((continuous_ouW a).inv₀ fun x => (ouW_pos a x).ne').intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun x hx => ?_
        unfold ouW
        rw [← Real.exp_neg, neg_neg]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        have : a * x ^ 2 / 2 ≤ a := by nlinarith
        exact (Real.exp_le_exp.mpr this).trans hPsexp
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      nlinarith [pow_pos hPs 3]
    have hPs30 : (Ps ^ (-(30 : ℝ))) ^ 2 * Ps ^ 3 ≤ 1 := by
      have e : (Ps ^ (-(30 : ℝ))) ^ 2 * Ps ^ 3 = Ps ^ (-(57 : ℝ)) := by
        rw [← Real.rpow_natCast (Ps ^ (-(30 : ℝ))) 2, ← Real.rpow_mul hPs.le,
          ← Real.rpow_natCast Ps 3, ← Real.rpow_add hPs]; norm_num
      rw [e]
      exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    rw [he1] at hcm
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..xc, Pr.E x * ‖ouRep ha Y₀ x‖ :=
      intervalIntegral.integral_nonneg hxc0 fun x _ => mul_nonneg (Pr.hE0 x) (norm_nonneg _)
    have hsq : (∫ x in (0 : ℝ)..xc, Pr.E x * ‖ouRep ha Y₀ x‖) ^ 2 ≤ (CΦ * Ng) ^ 2 := by
      have hY₀_sq : ‖Y₀‖ ^ 2 ≤ (CΦ * Ng) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY₀_norm 2
      have h23 : (∫ x in (0 : ℝ)..xc, fY x ^ 2 * ouW a x) * ∫ x in (0 : ℝ)..xc, (ouW a x)⁻¹ ≤
          (CΦ * Ng) ^ 2 * Ps ^ 3 :=
        mul_le_mul (he2.trans hY₀_sq) he3
          (intervalIntegral.integral_nonneg hxc0 fun x _ => inv_nonneg.mpr (ouW_pos a x).le)
          (sq_nonneg _)
      calc (∫ x in (0 : ℝ)..xc, Pr.E x * ‖ouRep ha Y₀ x‖) ^ 2
          ≤ (Ps ^ (-(30 : ℝ))) ^ 2 * ((CΦ * Ng) ^ 2 * Ps ^ 3) :=
            hcm.trans (mul_le_mul_of_nonneg_left h23 (sq_nonneg _))
        _ = ((Ps ^ (-(30 : ℝ))) ^ 2 * Ps ^ 3) * (CΦ * Ng) ^ 2 := by ring
        _ ≤ 1 * (CΦ * Ng) ^ 2 := mul_le_mul_of_nonneg_right hPs30 (sq_nonneg _)
        _ = (CΦ * Ng) ^ 2 := one_mul _
    exact (sq_le_sq₀ hnn (by positivity)).mp hsq
  -- Cold inhomogeneous Robin bound at `xc`
  have hH_ne : freeH ν a (z - Pr.μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hHν_bd : ‖Hν‖ ≤ M₀ + 2 * a := by
    change ‖freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc‖ ≤ M₀ + 2 * a
    rw [freeH1_div_freeH hν0 hser]
    refine (norm_add_le _ _).trans (add_le_add hev ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ hν0]; nlinarith
  have hrob_inhom : ‖ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc‖ ≤
      ν⁻¹ * RH * (1 + CΦ) * Ng := by
    have hcr := cold_robin_inhom_bound (ν := ν) (a := a) (X := xc) (RH := RH)
      (y := ouRep ha Y₀) (y₁ := ouRepD ha u₀)
      (H := freeH ν a (z - Pr.μ - a)) (H₁ := freeH1 ν a (z - Pr.μ - a))
      (g := g₀) (E := Pr.E) (lam := z - Pr.μ)
      hν0 hxc0 hRH0
      (fun x hx => hdom0.2.2.1 x hx.1)
      (fun x hx => by
        have h := fuel_sol_classical_loc ha hν1 hν2 hVm hVc u₀ hres0
          (hg₀_cont.mono fun t ht => ht.1) hG₀_eq hx.1 (lt_add_one x)
        exact h.congr_deriv (by ring))
      (hrep0.1.mono Icc_subset_Ici_self)
      (hdom0.1.mono Icc_subset_Ici_self)
      hPEc.continuousOn (fun x _ => Pr.hE0 x)
      (hg₀_cont.mono Icc_subset_Ici_self) hdom0.2.1
      (fun x _ => freeH_hasDerivAt hν0 a _ x)
      (fun x _ => freeH_cold_form hν0 (z - Pr.μ) x)
      (continuous_freeH hν0 a _).continuousOn (continuous_freeH1 hν0 a _).continuousOn
      (freeH1_zero _ _ _) hH_ne hratio
    have hg0_int : ∫ x in (0 : ℝ)..xc, ‖g₀ x‖ ≤ Ng := by
      have h1 : ∫ x in (0 : ℝ)..xc, ‖g₀ x‖ ≤ ∫ x in (0 : ℝ)..xc, ‖g x‖ :=
        intervalIntegral.integral_mono_on hxc0
          ((hg₀_cont.mono Icc_subset_Ici_self).norm.intervalIntegrable_of_Icc hxc0)
          ((hg_cont.mono Icc_subset_Ici_self).norm.intervalIntegrable_of_Icc hxc0)
          fun x _ => hg₀_le x
      have h2 : ∫ x in (0 : ℝ)..xc, ‖g x‖ ≤ ∫ x in (0 : ℝ)..2, ‖g x‖ := by
        rw [intervalIntegral.integral_of_le hxc0, intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set
          ((hg_cont.mono Icc_subset_Ici_self).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun x => norm_nonneg _)
          (Eventually.of_forall (fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩ :
            Ioc 0 xc ⊆ Ioc 0 2))
      exact h1.trans (h2.trans hg_L1)
    have hsum : ∫ x in (0 : ℝ)..xc, (‖g₀ x‖ + Pr.E x * ‖ouRep ha Y₀ x‖) ≤ (1 + CΦ) * Ng := by
      have hi1 : IntervalIntegrable (fun x => ‖g₀ x‖) volume 0 xc :=
        (hg₀_cont.mono Icc_subset_Ici_self).norm.intervalIntegrable_of_Icc hxc0
      have hi2 : IntervalIntegrable (fun x => Pr.E x * ‖ouRep ha Y₀ x‖) volume 0 xc :=
        (hPEc.continuousOn.mul (hrep0.1.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc hxc0
      rw [intervalIntegral.integral_add hi1 hi2]
      linarith
    calc ‖ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc‖
        ≤ ν⁻¹ * RH * ∫ x in (0 : ℝ)..xc, (‖g₀ x‖ + Pr.E x * ‖ouRep ha Y₀ x‖) := hcr
      _ ≤ ν⁻¹ * RH * ((1 + CΦ) * Ng) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ν⁻¹ * RH * (1 + CΦ) * Ng := by ring
  exact ⟨hcold_mass, hrob_inhom, hHν_bd⟩

/-- Continuity of `t ↦ N.green Z η t` on `[-Z, Z]` for any `η ≥ -Z`. -/
private lemma low_green_continuous_right (N : LowNative) (Z η : ℝ) (hη : -Z ≤ η) :
    ContinuousOn (fun t => N.green Z η t) (Icc (-Z) Z) :=
  (N.low_green_continuous Z).comp (g := fun p : ℝ × ℝ => N.green Z p.1 p.2)
    (f := fun t : ℝ => (η, t))
    (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => Set.mk_mem_prod hη ht.1)

set_option maxHeartbeats 800000 in
/-- Master low-native physical-gauge Green bound for an atomic `N : LowNative` (no `burnlowNative`
unfolding in scope): given any kernel envelope `K` on `t ∈ [-Z₁, Z₁]`, yields
`‖ouRep ha u₀ (N.xx η)‖ ≤ (2 * Bsrc / Ps) * K`. -/
private lemma fuel_low_native_master {a ν Ps Z M₀ RH CΦ x_h Ng : ℝ}
    (Pr : CoupledProfile) (N : LowNative)
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hNa : N.a = a) (hNν : N.ν = ν) (hNP : N.P = Ps) (hNμ : N.μ = Pr.μ) (hNz : N.z = z)
    (hNθc : N.θc = ((a / (4 * Ps) : ℝ) : ℂ)) (hxx : N.xx = xof Ps innerC0) (hCtr : N.Ctr = 42)
    (hc : N.Cut (Z + 1)) (hq : ∀ η, -(Z + 1) ≤ η → N.q η = Pr.E (N.xx η) / (ν * N.P ^ 2))
    (hRH0 : 0 ≤ RH) (hCΦ0 : 0 ≤ CΦ) (hNg0 : 0 ≤ Ng)
    (hPbig : Real.exp 2 * (12 * 42 * (Z + 1)) * (a / (4 * Ps) + (M₀ + 4 * a) / Ps) ≤ 1 / 2)
    (hxh_le : x_h + 1 / Ps ≤ xof Ps innerC0 (Z + 1))
    {g g₀ : ℝ → ℂ} {G₀ : Lp ℂ 2 (ouMeasure a)} (u₀ : ouDomain ha)
    (hg_cont : ContinuousOn g (Ici 0)) (hg₀_cont : ContinuousOn g₀ (Ici 0))
    (hg₀_le : ∀ x, ‖g₀ x‖ ≤ ‖g x‖) (hg₀_zero : ∀ x ≥ x_h + 1 / Ps, g₀ x = 0)
    (hg_L1 : ∫ x in (0 : ℝ)..2, ‖g x‖ ≤ Ng)
    (hG₀_eq : (G₀ : ℝ → ℂ) =ᵐ[ouMeasure a] g₀)
    (hres0 : z • (u₀ : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2 Pr.Vm u₀ = G₀)
    {Hν : ℂ} (hHν_bd : ‖Hν‖ ≤ M₀ + 2 * a)
    (hrob_inhom : ‖ouRepD ha u₀ (xof Ps innerC0 (-(Z + 1))) -
      Hν * ouRep ha (u₀ : Lp ℂ 2 (ouMeasure a)) (xof Ps innerC0 (-(Z + 1)))‖ ≤
        ν⁻¹ * RH * (1 + CΦ) * Ng) :
    let Bsrc : ℝ := 2 * (1 + RH * (1 + CΦ)) * Ng
    ∀ {η K : ℝ}, -(Z + 1) ≤ η → 0 ≤ K →
      (∀ t ∈ Icc (-(Z + 1)) (Z + 1),
        Real.exp (gβ a ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green (Z + 1) η t‖ ≤ K) →
      ‖ouRep ha (u₀ : Lp ℂ 2 (ouMeasure a)) (N.xx η)‖ ≤ (2 * Bsrc / Ps) * K := by
  intro Bsrc
  have hν0 : 0 < ν := by linarith
  have hZ1pos : 0 < Z + 1 := by linarith
  set Z₁ : ℝ := Z + 1 with hZ₁d
  set Y₀ : Lp ℂ 2 (ouMeasure a) := (u₀ : Lp ℂ 2 (ouMeasure a)) with hY₀d
  set xc : ℝ := xof Ps innerC0 (-Z₁) with hxcd
  set xp : ℝ := xof Ps innerC0 Z₁ with hxpd
  have hxc_half : 1 / 2 ≤ xc := by simpa only [hxx, hxcd] using low_cut_xx_ge hc
  have hxc0 : 0 ≤ xc := by linarith
  have hxc1 : xc ≤ 1 := by
    simp only [hxcd, xof]
    have hc₀ := innerC0_bounds
    have : (-Z₁ - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hc₀.1]) hPs.le
    linarith
  have hxp_le : xp ≤ 3 / 2 := by
    simp only [hxpd, xof]
    have : (Z₁ - innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs]; linarith [neg_abs_le innerC0]
    linarith
  have hxc_le_xp : xc ≤ xp := by simpa only [hxx, hxcd, hxpd] using N.xx_mono (by linarith)
  have hxp_le_2 : xp ≤ 2 := by linarith
  have hNxc0 : 0 ≤ N.xx (-Z₁) := by rw [hxx]; exact hxc0
  set R := lowWEta ha ν N Y₀ with hRd
  set DR := lowDEta ha ν N Y₀ with hDRd
  set θ' : ℂ := (Hν - ((2 * gβ a ν * xc : ℝ) : ℂ)) / (Ps : ℂ) with hθ'd
  set b : ℂ := (Real.exp (-(gβ a ν * xc ^ 2)) : ℂ) *
      (ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc) / (Ps : ℂ) with hbd
  have hqV : ∀ η, -Z₁ ≤ η → N.q η = (N.μ - Pr.Vm.f (N.xx η)) / (ν * N.P ^ 2) := fun η hη => by
    rw [hq η hη, hNμ]; show _ = (Pr.μ - (Pr.μ - Pr.E (N.xx η))) / _; ring
  have hR2 := low_memLp_wEta (N := N) (Z := Z₁) ha hν0 hν2 Pr.Vm.bound hqV u₀ hNxc0
  have hDR2 := low_memLp_dEta (N := N) (Z := Z₁) ha hν0 hν2 u₀ hNxc0
  set g₀' : ℝ → ℂ := fun x => g₀ (max x 0) with hg₀'d
  have hg₀_meas' : Measurable g₀' :=
    (hg₀_cont.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0).measurable
  have hG₀' : (G₀ : ℝ → ℂ) =ᵐ[ouMeasure a] g₀' := by
    have h0 : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
      (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hG₀_eq, h0] with x hx1 hx0
    simp only [hg₀'d, max_eq_left hx0.le]; exact hx1
  have hg₀'_eq : ∀ x ≥ 0, g₀' x = g₀ x := fun x hx => by simp only [hg₀'d, max_eq_left hx]
  set s' := lowFEta a ν N g₀' with hs'd
  have hs2 := low_memLp_fEta (N := N) (Z := Z₁) ha hν0 hν2 hg₀_meas'
    ((Lp.memLp G₀).ae_eq hG₀') hNxc0
  have hfl := fun t (ht : -Z₁ ≤ t) => low_dEta_flux N ha hν1 hν2 Pr.Vm.f Pr.Vm.meas
    Pr.Vm.K0 Pr.Vm.bound hNa hNν hqV hNxc0 u₀ (by rw [hNz]; exact hres0) hG₀' ht
  have hrob_eq : DR (-Z₁) = θ' * R (-Z₁) + b := by
    simpa only [hRd, hDRd, hθ'd, hbd, hNP, hxx, hxcd] using low_robin_inhom_decomp ha N Y₀ Z₁ Hν
  have hθ_diff : ‖N.θc - θ'‖ ≤ a / (4 * Ps) + (M₀ + 4 * a) / Ps := by
    have hθc : ‖N.θc‖ = a / (4 * Ps) := by
      rw [hNθc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2g : 2 * gβ a ν * xc ≤ 2 * a := by
      unfold gβ
      have : a / (2 * ν) ≤ a := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have : 2 * (a / (4 * ν)) * xc = (a / (2 * ν)) * xc := by ring
      rw [this]; nlinarith
    have hθ'n : ‖θ'‖ ≤ (M₀ + 4 * a) / Ps := by
      rw [hθ'd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs]
      refine div_le_div_of_nonneg_right ?_ hPs.le
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold gβ; positivity)]
      linarith
    exact (norm_sub_le _ _).trans (by rw [hθc]; linarith)
  have hmaster : ∀ {η K : ℝ}, -Z₁ ≤ η → 0 ≤ K →
      (∀ t ∈ Icc (-Z₁) Z₁,
        Real.exp (gβ a ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z₁ η t‖ ≤ K) →
      ‖ouRep ha Y₀ (N.xx η)‖ ≤
        (K / Ps) * Bsrc + ‖N.θc - θ'‖ * K * ‖ouRep ha Y₀ xc‖ := by
    intro η K hη hK hKbd
    have hid := low_green_solution_inhom N (R := R) (DR := DR) (s := s') (θ' := θ') (b := b)
      hR2 hDR2 (fun t ht => low_wEta_ftc ha u₀ hNxc0 ht)
      (fun t ht => (hfl t ht).2) (fun t ht => (hfl t ht).1) hrob_eq hs2 hη
    have hY₀_eq : ouRep ha Y₀ (N.xx η) = (Real.exp (gβ a ν * N.xx η ^ 2) : ℂ) * R η := by
      simp only [hRd, lowWEta, flatW, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    have hY₀c_eq : ouRep ha Y₀ xc = (Real.exp (gβ a ν * xc ^ 2) : ℂ) * R (-Z₁) := by
      simp only [hRd, lowWEta, flatW, hxx, ← hxcd, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    set eη : ℝ := Real.exp (gβ a ν * N.xx η ^ 2) with heηd
    have heη0 : 0 < eη := Real.exp_pos _
    have hs'_zero : ∀ t > Z₁, s' t = 0 := by
      intro t ht
      have hxt : x_h + 1 / Ps ≤ N.xx t := hxh_le.trans (by simpa only [hxx] using N.xx_mono ht.le)
      have hxt0 : 0 ≤ N.xx t := hNxc0.trans (N.xx_mono (by linarith))
      simp only [hs'd, lowFEta, hg₀'_eq _ hxt0, hg₀_zero _ hxt, mul_zero, zero_div]
    have hInt_eq : ∫ t in Ioi (-Z₁), N.green Z₁ η t * s' t =
        ∫ t in Ioc (-Z₁) Z₁, N.green Z₁ η t * s' t := by
      have hsub : Ioi (-Z₁) = Ioc (-Z₁) Z₁ ∪ Ioi Z₁ := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      rw [hsub, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
      · have hzero : ∫ t in Ioi Z₁, N.green Z₁ η t * s' t = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hs'_zero t ht, mul_zero]
        rw [hzero, add_zero]
      · exact IntegrableOn.mono_set ((memLp_kernel_row (N.prob Z₁) hη).integrable_mul hs2)
          (show Ioc (-Z₁) Z₁ ⊆ Ioi (-Z₁) from fun _ hx => hx.1)
      · exact IntegrableOn.mono_set ((memLp_kernel_row (N.prob Z₁) hη).integrable_mul hs2)
          (Ioi_subset_Ioi (by rw [N.prob_L Z₁]; linarith [hZ1pos]))
    have hsrc_bd : eη * ‖∫ t in Ioi (-Z₁), N.green Z₁ η t * s' t‖ ≤
        (K / Ps) * (2 * Ng) := by
      rw [hInt_eq, ← intervalIntegral.integral_of_le (by linarith : -Z₁ ≤ Z₁)]
      have hInt_norm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (by linarith : -Z₁ ≤ Z₁) (f := fun t => N.green Z₁ η t * s' t)
      have hcont_t : ContinuousOn (fun t => ‖g₀ (N.xx t)‖) (Icc (-Z₁) Z₁) :=
        (hg₀_cont.comp (low_continuous_xx N).continuousOn
          fun t (ht : t ∈ Icc (-Z₁) Z₁) => hNxc0.trans (N.xx_mono ht.1)).norm
      have hcont_G : ContinuousOn (fun t => N.green Z₁ η t) (Icc (-Z₁) Z₁) :=
        low_green_continuous_right N Z₁ η hη
      have hcont_s : ContinuousOn s' (Icc (-Z₁) Z₁) := by
        have h1 : Continuous fun t : ℝ =>
            ((Real.exp (-(gβ a ν * N.xx t ^ 2)) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul ((low_continuous_xx N).pow 2)).neg)
        have h2 : ContinuousOn (fun t : ℝ => g₀' (N.xx t)) (Icc (-Z₁) Z₁) :=
          (hg₀_cont.comp (low_continuous_xx N).continuousOn
            fun t (ht : t ∈ Icc (-Z₁) Z₁) => hNxc0.trans (N.xx_mono ht.1)).congr
            fun t (ht : t ∈ Icc (-Z₁) Z₁) => hg₀'_eq _ (hNxc0.trans (N.xx_mono ht.1))
        exact (h1.continuousOn.mul h2).div_const _
      have hmono : eη * ∫ t in (-Z₁)..Z₁, ‖N.green Z₁ η t * s' t‖ ≤
          ∫ t in (-Z₁)..Z₁, (K / (ν * Ps ^ 2)) * ‖g₀ (N.xx t)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith [hZ1pos])
          ((continuousOn_const.mul (hcont_G.mul hcont_s).norm).intervalIntegrable_of_Icc
            (by linarith [hZ1pos]))
          ((continuousOn_const.mul hcont_t).intervalIntegrable_of_Icc (by linarith [hZ1pos]))
          fun t ht => ?_
        have hxt0 : 0 ≤ N.xx t := hNxc0.trans (N.xx_mono ht.1)
        have hsn : ‖s' t‖ = Real.exp (-(gβ a ν * N.xx t ^ 2)) * ‖g₀ (N.xx t)‖ / (ν * Ps ^ 2) := by
          simp only [hs'd, lowFEta, hNP, hg₀'_eq _ hxt0, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hν0,
            abs_of_pos (pow_pos hPs 2)]
        rw [norm_mul, hsn]
        have hexp_eq : eη * Real.exp (-(gβ a ν * N.xx t ^ 2)) =
            Real.exp (gβ a ν * (N.xx η ^ 2 - N.xx t ^ 2)) := by
          simp only [heηd, ← Real.exp_add]; congr 1; ring
        have hk := hKbd t ht
        calc eη * (‖N.green Z₁ η t‖ * (Real.exp (-(gβ a ν * N.xx t ^ 2)) * ‖g₀ (N.xx t)‖ / (ν * Ps ^ 2)))
            = (eη * Real.exp (-(gβ a ν * N.xx t ^ 2)) * ‖N.green Z₁ η t‖) *
                ‖g₀ (N.xx t)‖ / (ν * Ps ^ 2) := by ring
          _ = (Real.exp (gβ a ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z₁ η t‖) *
                ‖g₀ (N.xx t)‖ / (ν * Ps ^ 2) := by rw [hexp_eq]
          _ ≤ K * ‖g₀ (N.xx t)‖ / (ν * Ps ^ 2) := by gcongr
          _ = K / (ν * Ps ^ 2) * ‖g₀ (N.xx t)‖ := by ring
      rw [intervalIntegral.integral_const_mul] at hmono
      have hcv : ∫ t in (-Z₁)..Z₁, ‖g₀ (N.xx t)‖ = Ps * ∫ x in xc..xp, ‖g₀ x‖ := by
        rw [hxx]
        have h := intervalIntegral_xOf (fun x => ‖g₀ x‖) hPs innerC0 (-Z₁) Z₁
        simpa only [xOf, xof, hxcd, hxpd, smul_eq_mul] using h
      have hg0_strip : ∫ x in xc..xp, ‖g₀ x‖ ≤ Ng := by
        have h1 : ∫ x in xc..xp, ‖g₀ x‖ ≤ ∫ x in xc..xp, ‖g x‖ :=
          intervalIntegral.integral_mono_on hxc_le_xp
            ((hg₀_cont.mono fun x (hx : x ∈ Icc xc xp) => hxc0.trans hx.1).norm.intervalIntegrable_of_Icc hxc_le_xp)
            ((hg_cont.mono fun x (hx : x ∈ Icc xc xp) => hxc0.trans hx.1).norm.intervalIntegrable_of_Icc hxc_le_xp)
            fun x _ => hg₀_le x
        have h2 : ∫ x in xc..xp, ‖g x‖ ≤ ∫ x in (0 : ℝ)..2, ‖g x‖ := by
          rw [intervalIntegral.integral_of_le hxc_le_xp, intervalIntegral.integral_of_le (by norm_num)]
          exact setIntegral_mono_set
            ((hg_cont.mono Icc_subset_Ici_self).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (ae_of_all _ fun x => norm_nonneg _)
            (Eventually.of_forall (fun x hx => ⟨lt_of_le_of_lt hxc0 hx.1, hx.2.trans hxp_le_2⟩ :
              Ioc xc xp ⊆ Ioc 0 2))
        exact h1.trans (h2.trans hg_L1)
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      calc eη * ‖∫ t in (-Z₁)..Z₁, N.green Z₁ η t * s' t‖
          ≤ eη * ∫ t in (-Z₁)..Z₁, ‖N.green Z₁ η t * s' t‖ :=
            mul_le_mul_of_nonneg_left hInt_norm heη0.le
        _ ≤ K / (ν * Ps ^ 2) * (Ps * ∫ x in xc..xp, ‖g₀ x‖) := by rw [← hcv]; exact hmono
        _ = (K / Ps) * (ν⁻¹ * ∫ x in xc..xp, ‖g₀ x‖) := by field_simp
        _ ≤ (K / Ps) * (2 * Ng) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hνi hg0_strip
              (intervalIntegral.integral_nonneg hxc_le_xp fun _ _ => norm_nonneg _) (by norm_num)
    have hKc : Real.exp (gβ a ν * (N.xx η ^ 2 - xc ^ 2)) * ‖N.green Z₁ η (-Z₁)‖ ≤ K := by
      simpa only [hxx, ← hxcd] using hKbd (-Z₁) ⟨le_rfl, by linarith⟩
    have hbd_norm : eη * ‖((N.θc - θ') * R (-Z₁) - b) * N.green Z₁ η (-Z₁)‖ ≤
        ‖N.θc - θ'‖ * K * ‖ouRep ha Y₀ xc‖ + (K / Ps) * (2 * RH * (1 + CΦ) * Ng) := by
      have hexp_c : eη * Real.exp (-(gβ a ν * xc ^ 2)) =
          Real.exp (gβ a ν * (N.xx η ^ 2 - xc ^ 2)) := by
        simp only [heηd, ← Real.exp_add]; congr 1; ring
      have hterm1 : eη * (‖(N.θc - θ') * R (-Z₁)‖ * ‖N.green Z₁ η (-Z₁)‖) ≤
          ‖N.θc - θ'‖ * K * ‖ouRep ha Y₀ xc‖ := by
        rw [norm_mul]
        have hRc : ‖R (-Z₁)‖ = Real.exp (-(gβ a ν * xc ^ 2)) * ‖ouRep ha Y₀ xc‖ := by
          rw [hY₀c_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        rw [hRc]
        calc eη * (‖N.θc - θ'‖ * (Real.exp (-(gβ a ν * xc ^ 2)) * ‖ouRep ha Y₀ xc‖) *
              ‖N.green Z₁ η (-Z₁)‖)
            = ‖N.θc - θ'‖ * (Real.exp (gβ a ν * (N.xx η ^ 2 - xc ^ 2)) * ‖N.green Z₁ η (-Z₁)‖) *
                ‖ouRep ha Y₀ xc‖ := by rw [← hexp_c]; ring
          _ ≤ ‖N.θc - θ'‖ * K * ‖ouRep ha Y₀ xc‖ := by gcongr
      have hterm2 : eη * (‖b‖ * ‖N.green Z₁ η (-Z₁)‖) ≤
          (K / Ps) * (2 * RH * (1 + CΦ) * Ng) := by
        have hbn : ‖b‖ = Real.exp (-(gβ a ν * xc ^ 2)) *
            ‖ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc‖ / Ps := by
          rw [hbd, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hPs]
        have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
        have hrob2 : ‖ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc‖ ≤ 2 * RH * (1 + CΦ) * Ng :=
          hrob_inhom.trans (by
            have : 0 ≤ RH * (1 + CΦ) * Ng := by positivity
            calc ν⁻¹ * RH * (1 + CΦ) * Ng = ν⁻¹ * (RH * (1 + CΦ) * Ng) := by ring
              _ ≤ 2 * (RH * (1 + CΦ) * Ng) := mul_le_mul_of_nonneg_right hνi this
              _ = 2 * RH * (1 + CΦ) * Ng := by ring)
        rw [hbn]
        calc eη * (Real.exp (-(gβ a ν * xc ^ 2)) * ‖ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc‖ / Ps *
              ‖N.green Z₁ η (-Z₁)‖)
            = (Real.exp (gβ a ν * (N.xx η ^ 2 - xc ^ 2)) * ‖N.green Z₁ η (-Z₁)‖) / Ps *
                ‖ouRepD ha u₀ xc - Hν * ouRep ha Y₀ xc‖ := by rw [← hexp_c]; ring
          _ ≤ (K / Ps) * (2 * RH * (1 + CΦ) * Ng) := by gcongr
      calc eη * ‖((N.θc - θ') * R (-Z₁) - b) * N.green Z₁ η (-Z₁)‖
          = eη * (‖(N.θc - θ') * R (-Z₁) - b‖ * ‖N.green Z₁ η (-Z₁)‖) := by rw [norm_mul]
        _ ≤ eη * ((‖(N.θc - θ') * R (-Z₁)‖ + ‖b‖) * ‖N.green Z₁ η (-Z₁)‖) := by
            gcongr; exact norm_sub_le _ _
        _ = eη * (‖(N.θc - θ') * R (-Z₁)‖ * ‖N.green Z₁ η (-Z₁)‖) +
              eη * (‖b‖ * ‖N.green Z₁ η (-Z₁)‖) := by ring
        _ ≤ ‖N.θc - θ'‖ * K * ‖ouRep ha Y₀ xc‖ + (K / Ps) * (2 * RH * (1 + CΦ) * Ng) :=
            add_le_add hterm1 hterm2
    rw [hY₀_eq, hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heη0]
    have htri := mul_le_mul_of_nonneg_left
      (norm_add_le (∫ t in Ioi (-Z₁), N.green Z₁ η t * s' t)
        (((N.θc - θ') * R (-Z₁) - b) * N.green Z₁ η (-Z₁))) heη0.le
    have hB_eq : 2 * Ng + 2 * RH * (1 + CΦ) * Ng = Bsrc := by simp only [Bsrc]; ring
    have hsum_eq : (K / Ps) * (2 * Ng) + (K / Ps) * (2 * RH * (1 + CΦ) * Ng) = (K / Ps) * Bsrc := by
      rw [← mul_add, hB_eq]
    linarith [htri, hsrc_bd, hbd_norm, hsum_eq]
  set K₀ : ℝ := Real.exp 2 * (12 * 42 * Z₁) with hK₀d
  have hK₀_pos : 0 < K₀ := by positivity
  have hθK₀ : ‖N.θc - θ'‖ * K₀ ≤ 1 / 2 := by
    calc ‖N.θc - θ'‖ * K₀
        ≤ (a / (4 * Ps) + (M₀ + 4 * a) / Ps) * K₀ :=
          mul_le_mul_of_nonneg_right hθ_diff hK₀_pos.le
      _ = Real.exp 2 * (12 * 42 * (Z + 1)) * (a / (4 * Ps) + (M₀ + 4 * a) / Ps) := by
          simp only [hK₀d, hZ₁d]; ring
      _ ≤ 1 / 2 := hPbig
  have hY₀_xc : ‖ouRep ha Y₀ xc‖ ≤ 2 * (K₀ / Ps) * Bsrc := by
    have hm := hmaster (η := -Z₁) (K := K₀) le_rfl hK₀_pos.le fun t ht => by
      have h := low_phys_kernel_strip hc (by rw [hNa, hNP]; exact haZ) ⟨le_rfl, by linarith⟩ ht
      rwa [hNa, hNν, hCtr] at h
    rw [hxx, ← hxcd] at hm
    have hle : ‖N.θc - θ'‖ * K₀ * ‖ouRep ha Y₀ xc‖ ≤ (1 / 2) * ‖ouRep ha Y₀ xc‖ :=
      mul_le_mul_of_nonneg_right hθK₀ (norm_nonneg _)
    linarith
  have hθY₀_xc : ‖N.θc - θ'‖ * ‖ouRep ha Y₀ xc‖ ≤ Bsrc / Ps := by
    have h1 : ‖N.θc - θ'‖ * K₀ * ‖ouRep ha Y₀ xc‖ ≤ (1 / 2) * (2 * (K₀ / Ps) * Bsrc) :=
      mul_le_mul hθK₀ hY₀_xc (norm_nonneg _) (by norm_num)
    have h2 : K₀ * (‖N.θc - θ'‖ * ‖ouRep ha Y₀ xc‖) ≤ K₀ * (Bsrc / Ps) := by
      convert h1 using 1 <;> ring
    exact le_of_mul_le_mul_left h2 hK₀_pos
  intro η K hη hK hKbd
  have hm := hmaster hη hK hKbd
  have h2 : ‖N.θc - θ'‖ * K * ‖ouRep ha Y₀ xc‖ ≤ (Bsrc / Ps) * K := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hθY₀_xc hK
  calc ‖ouRep ha Y₀ (N.xx η)‖ ≤ (K / Ps) * Bsrc + (Bsrc / Ps) * K := by linarith
    _ = (2 * Bsrc / Ps) * K := by ring

set_option maxHeartbeats 1200000 in
/-- **Fixed-parameter Lemma `driftsourcev4:fuel`** (atomic free `a : ℝ` for fast elaboration):
splits `g = g₀ + g₁` via a continuous ramp `χ_h` at `x_h` (`1` on `[0, x_h]`, `0` on
`[x_h + 1/Ps, ∞)`) and proves the four quantitative bounds on `Y = Φ z g_Lp`:
1. `‖Y‖_X ≤ CΦ * Ng`
2. For all `η ∈ [-Z - 1, Z + 1]`,
   `‖ouRep ha Y (xof Ps innerC0 η)‖ ≤ 8064 * (Z + 1) * Bsrc / Ps + 4 * Crow * Ps ^ 3 * Mtail`
3. `∫₀² E(x) ‖ouRep ha Y x‖ dx ≤ CΦ * Ng + (16128 * (Z + 1) ^ 2 + 4032000 * (Z + 1)) * Bsrc + 8 * Crow * Ps ^ 5 * Mtail`
4. For all `x ≥ 2`,
   `‖ouRep ha Y x‖ ≤ (168000 * (Z + 1) * Bsrc / Ps * exp(-(Ps / 48)) + (Crow + 1) * Ps ^ 3 * Mtail) * (1 + x) ^ 2`,
where `Bsrc = 2 * (1 + RH * (1 + CΦ)) * Ng`. -/
private theorem driftsourcev4_fuel_at {a ν Ps Z M₀ RH CΦ Crow x_h Ng Mtail : ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha400 : 400 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hPEc : Continuous Pr.E) (hEmax : ∀ x, Pr.E x ≤ Ps ^ 2)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzs : ‖z‖ ≤ a / 32)
    (hPs : 0 < Ps) (hPs1 : 1 ≤ Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps) (haP : 192 * a ≤ Ps) (hc0P : |innerC0| ≤ Ps / 8)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)))
    (hPsexp : Real.exp a ≤ Ps ^ 3)
    (_hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hRH0 : 0 ≤ RH)
    (hratio : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(Z + 1))),
      ‖freeH ν a (z - Pr.μ - a) x‖ ≤
        RH * Real.exp (-(a * (xof Ps innerC0 (-(Z + 1)) ^ 2 - x ^ 2) / (2 * ν))) *
          ‖freeH ν a (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖)
    (hCΦ0 : 0 ≤ CΦ) (hΦ_op : ‖Φ z‖ ≤ CΦ)
    (hCrow0 : 0 ≤ Crow)
    (hrow : ∀ g : Lp ℂ 2 (ouMeasure a), ∀ x ≥ 0, ‖conjRep ha (Φ z g) x‖ ≤ Crow * ‖g‖)
    (hPbig : Real.exp 2 * (12 * 42 * (Z + 1)) * (a / (4 * Ps) + (M₀ + 4 * a) / Ps) ≤ 1 / 2)
    (_hxh0 : 0 ≤ x_h) (hxh_le : x_h + 1 / Ps ≤ xof Ps innerC0 (Z + 1))
    (hNg0 : 0 ≤ Ng) (hMtail0 : 0 ≤ Mtail)
    {g : ℝ → ℂ} {g_Lp : Lp ℂ 2 (ouMeasure a)}
    (hg_cont : ContinuousOn g (Ici 0)) (hGg : (g_Lp : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    (hg_L2 : ‖g_Lp‖ ≤ Ng) (hg_L1 : ∫ x in (0 : ℝ)..2, ‖g x‖ ≤ Ng)
    (hg_tail : ∀ x ≥ x_h, ‖g x‖ ≤ Mtail * (1 + x) ^ (1 / 2 : ℝ)) :
    let Bsrc : ℝ := 2 * (1 + RH * (1 + CΦ)) * Ng
    ‖Φ z g_Lp‖ ≤ CΦ * Ng ∧
    (∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      ‖ouRep ha (Φ z g_Lp) (xof Ps innerC0 η)‖ ≤
        8064 * (Z + 1) * Bsrc / Ps + 4 * Crow * Ps ^ 3 * Mtail) ∧
    (∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha (Φ z g_Lp) x‖) ≤
      CΦ * Ng + (16128 * (Z + 1) ^ 2 + 4032000 * (Z + 1)) * Bsrc +
        8 * Crow * Ps ^ 5 * Mtail ∧
    (∀ x ≥ 2,
      ‖ouRep ha (Φ z g_Lp) x‖ ≤
        (168000 * (Z + 1) * Bsrc / Ps * Real.exp (-(Ps / 48)) +
          (Crow + 1) * Ps ^ 3 * Mtail) * (1 + x) ^ 2) := by
  intro Bsrc
  have hν0 : 0 < ν := by linarith
  have hBsrc0 : 0 ≤ Bsrc := by positivity
  have hZ1pos : 0 < Z + 1 := by linarith
  have hVm : ∀ x, Pr.Vm.f x = Pr.μ - Pr.E x := fun _ => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  -- Step 1: Continuous ramp split `g = g₀ + g₁` at `x_h`
  set χ : ℝ → ℝ := fun x => SectorGreen.clampR 0 1 ((x_h + 1 / Ps - x) * Ps) with hχd
  have hχ_cont : Continuous χ :=
    (SectorGreen.continuous_clampR 0 1).comp (by fun_prop)
  have hχ_ge : ∀ x, 0 ≤ χ x := fun x => clampR_ge 0 1 _
  have hχ_le : ∀ x, χ x ≤ 1 := fun x => clampR_le (by norm_num : (0 : ℝ) ≤ 1)
  have hχ_one : ∀ x ≤ x_h, χ x = 1 := fun x hx => by
    simp only [hχd]
    refine clampR_hi (by norm_num) ?_
    have : 1 / Ps ≤ x_h + 1 / Ps - x := by linarith
    calc (1 : ℝ) = (1 / Ps) * Ps := by field_simp
      _ ≤ (x_h + 1 / Ps - x) * Ps := mul_le_mul_of_nonneg_right this hPs.le
  have hχ_zero : ∀ x ≥ x_h + 1 / Ps, χ x = 0 := fun x hx => by
    simp only [hχd]
    refine clampR_lo (by norm_num) ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hPs.le
  set g₀ : ℝ → ℂ := fun x => (χ x : ℂ) * g x with hg₀d
  set g₁ : ℝ → ℂ := fun x => ((1 - χ x : ℝ) : ℂ) * g x with hg₁d
  have hg₀_cont : ContinuousOn g₀ (Ici 0) :=
    (Complex.continuous_ofReal.comp hχ_cont).continuousOn.mul hg_cont
  have hg₁_cont : ContinuousOn g₁ (Ici 0) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub hχ_cont)).continuousOn.mul hg_cont
  have hg₀_le : ∀ x, ‖g₀ x‖ ≤ ‖g x‖ := fun x => by
    simp only [hg₀d, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_ge x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le x)
  have hg₁_le : ∀ x, ‖g₁ x‖ ≤ ‖g x‖ := fun x => by
    simp only [hg₁d, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 1 - χ x by linarith [hχ_le x])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ_ge x])
  have hg_mem : MemLp g 2 (ouMeasure a) := (Lp.memLp g_Lp).ae_eq hGg
  have hg₀_meas : AEStronglyMeasurable g₀ (ouMeasure a) :=
    ((Complex.continuous_ofReal.comp hχ_cont).aestronglyMeasurable).mul hg_mem.aestronglyMeasurable
  have hg₁_meas : AEStronglyMeasurable g₁ (ouMeasure a) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hχ_cont)).aestronglyMeasurable).mul
      hg_mem.aestronglyMeasurable
  have hg₀_mem : MemLp g₀ 2 (ouMeasure a) :=
    hg_mem.mono hg₀_meas (ae_of_all _ hg₀_le)
  have hg₁_mem : MemLp g₁ 2 (ouMeasure a) :=
    hg_mem.mono hg₁_meas (ae_of_all _ hg₁_le)
  set G₀ : Lp ℂ 2 (ouMeasure a) := hg₀_mem.toLp g₀ with hG₀d
  set G₁ : Lp ℂ 2 (ouMeasure a) := hg₁_mem.toLp g₁ with hG₁d
  have hG_add : G₀ + G₁ = g_Lp := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add G₀ G₁, hg₀_mem.coeFn_toLp, hg₁_mem.coeFn_toLp, hGg]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
    simp only [hg₀d, hg₁d]; push_cast; ring
  have hG₀_norm : ‖G₀‖ ≤ Ng := by
    have hle : ‖G₀‖ ≤ ‖g_Lp‖ := by
      have h1 : ∫ x, ‖(G₀ : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) ≤
          ∫ x, ‖(g_Lp : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) := by
        refine integral_mono_ae
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G₀)).mp (Lp.memLp G₀))
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g_Lp)).mp (Lp.memLp g_Lp)) ?_
        filter_upwards [hg₀_mem.coeFn_toLp, hGg] with x hx1 hx2
        rw [hx1, hx2]; exact pow_le_pow_left₀ (norm_nonneg _) (hg₀_le x) 2
      rw [← norm_sq_eq_integral G₀, ← norm_sq_eq_integral g_Lp] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
    exact hle.trans hg_L2
  -- Pointwise bound on `g₁` for ALL `x ≥ 0`
  have hg₁_pt : ∀ x ≥ 0, ‖g₁ x‖ ≤ Mtail * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    rcases le_or_gt x x_h with hle | hgt
    · have : g₁ x = 0 := by simp only [hg₁d, hχ_one x hle, sub_self, Complex.ofReal_zero, zero_mul]
      rw [this, norm_zero]
      exact mul_nonneg hMtail0 (Real.rpow_nonneg (by linarith) _)
    · exact (hg₁_le x).trans (hg_tail x hgt.le)
  -- `L²(ouMeasure a)` bound `‖G₁‖ ≤ 4 * Mtail`
  have hG₁_norm : ‖G₁‖ ≤ 4 * Mtail := by
    obtain ⟨hIntW, hWle⟩ := integral_ouW_one_add_le (a := a) (by linarith)
    have hsq : ‖G₁‖ ^ 2 ≤ 10 * Mtail ^ 2 := by
      rw [norm_sq_eq_integral G₁, integral_ouMeasure]
      have h1 : IntegrableOn (fun x => ouW a x * ‖(G₁ : ℝ → ℂ) x‖ ^ 2) (Ioi 0) := by
        have := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G₁)).mp (Lp.memLp G₁)
        exact integrableOn_ouW_mul ha this
      have hle : ∫ x in Ioi (0 : ℝ), ouW a x • ‖(G₁ : ℝ → ℂ) x‖ ^ 2 ≤
          ∫ x in Ioi (0 : ℝ), Mtail ^ 2 * (ouW a x * (1 + x)) := by
        refine integral_mono_ae (h1.congr (ae_of_all _ fun x => (smul_eq_mul _ _).symm))
          (hIntW.const_mul (Mtail ^ 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          (ouMeasure_ac a).ae_le hg₁_mem.coeFn_toLp] with x hx hxG
        rw [smul_eq_mul, hxG]
        have hx0 : 0 ≤ x := hx.out.le
        have h1x : 0 ≤ 1 + x := by linarith
        have h2 : ‖g₁ x‖ ^ 2 ≤ Mtail ^ 2 * (1 + x) := by
          have hp := hg₁_pt x hx0
          calc ‖g₁ x‖ ^ 2 ≤ (Mtail * (1 + x) ^ (1 / 2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hp 2
            _ = Mtail ^ 2 * ((1 + x) ^ (1 / 2 : ℝ)) ^ 2 := by ring
            _ = Mtail ^ 2 * (1 + x) := by
                rw [← Real.rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h1x]
                norm_num
        calc ouW a x * ‖g₁ x‖ ^ 2 ≤ ouW a x * (Mtail ^ 2 * (1 + x)) :=
              mul_le_mul_of_nonneg_left h2 (ouW_pos a x).le
          _ = Mtail ^ 2 * (ouW a x * (1 + x)) := by ring
      rw [integral_const_mul] at hle
      have : Mtail ^ 2 * ∫ x in Ioi (0 : ℝ), ouW a x * (1 + x) ≤ Mtail ^ 2 * 10 :=
        mul_le_mul_of_nonneg_left hWle (sq_nonneg _)
      linarith
    have : ‖G₁‖ ^ 2 ≤ (4 * Mtail) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp this
  -- Split resolvent solution `Y = Y₀ + Y₁`
  set Y : Lp ℂ 2 (ouMeasure a) := Φ z g_Lp with hYd
  set Y₀ : Lp ℂ 2 (ouMeasure a) := Φ z G₀ with hY₀d
  set Y₁ : Lp ℂ 2 (ouMeasure a) := Φ z G₁ with hY₁d
  have hY_add : Y = Y₀ + Y₁ := by rw [hYd, hY₀d, hY₁d, ← map_add, hG_add]
  set uY : ouDomain ha := ⟨Y, HΦ.mem z hzΦ g_Lp⟩ with huYd
  set u₀ : ouDomain ha := ⟨Y₀, HΦ.mem z hzΦ G₀⟩ with hu₀d
  set u₁ : ouDomain ha := ⟨Y₁, HΦ.mem z hzΦ G₁⟩ with hu₁d
  have hY_rep_add : ∀ x ≥ 0, ouRep ha Y x = ouRep ha Y₀ x + ouRep ha Y₁ x := fun x hx => by
    rw [hY_add]
    exact ouRep_add_of_mem ha (mem_formDomain_of_ouDomain ha u₀) (mem_formDomain_of_ouDomain ha u₁)
      (by rw [← hY_add]; exact mem_formDomain_of_ouDomain ha uY) hx
  have hY_norm : ‖Y‖ ≤ CΦ * Ng :=
    ((Φ z).le_opNorm g_Lp).trans (mul_le_mul hΦ_op hg_L2 (norm_nonneg _) hCΦ0)
  have hY₀_norm : ‖Y₀‖ ≤ CΦ * Ng :=
    ((Φ z).le_opNorm G₀).trans (mul_le_mul hΦ_op hG₀_norm (norm_nonneg _) hCΦ0)
  -- Step 2: Set up `burnlowNative` opaquely and cut geometry (`Z₁ = Z + 1`)
  set Z₁ : ℝ := Z + 1 with hZ₁d
  obtain ⟨N, hNd⟩ : ∃ N : LowNative,
      N = burnlowNative (a := a) Pr (Z := Z) z ha400 hν1 hν2 hμ0 hμ1 hzs hPs hZP hhot := ⟨_, rfl⟩
  have hNa : N.a = a := by rw [hNd]; rfl
  have hNν : N.ν = ν := by rw [hNd]; rfl
  have hNP : N.P = Ps := by rw [hNd]; rfl
  have hNc0 : N.c₀ = innerC0 := by rw [hNd]; rfl
  have hNμ : N.μ = Pr.μ := by rw [hNd]; rfl
  have hNz : N.z = z := by rw [hNd]; rfl
  have hNθc : N.θc = ((a / (4 * Ps) : ℝ) : ℂ) := by rw [hNd]; rfl
  have hxx : N.xx = xof Ps innerC0 := by rw [hNd]; rfl
  have hCtr : N.Ctr = 42 := by rw [hNd]; show 6 + 4 / (1 / 9 : ℝ) = 42; norm_num
  have hch : N.ch = 1 / 9 := by rw [hNd]; rfl
  have hc : N.Cut Z₁ := by
    rw [hNd]
    refine ⟨?_, ?_⟩
    · show |(20 : ℝ)| + 2 < Z + 1
      rw [abs_of_pos (by norm_num)]; linarith
    · show Z + 1 + |innerC0| ≤ Ps / 2
      linarith
  have hq : ∀ η, -Z₁ ≤ η → N.q η = Pr.E (N.xx η) / (ν * N.P ^ 2) := by
    rw [hNd]; intro η hη
    show Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) η = _
    rw [lowRamp_zero (by linarith), mul_zero, add_zero]; rfl
  set xc : ℝ := xof Ps innerC0 (-Z₁) with hxcd
  set xp : ℝ := xof Ps innerC0 Z₁ with hxpd
  have hxc_half : 1 / 2 ≤ xc := by simpa only [hxx, hxcd] using low_cut_xx_ge hc
  have hxc0 : 0 ≤ xc := by linarith
  have hxc1 : xc ≤ 1 := by
    simp only [hxcd, xof]
    have hc₀ := innerC0_bounds
    have : (-Z₁ - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hc₀.1]) hPs.le
    linarith
  have hxc_lt_xZ : xc ≤ xof Ps innerC0 (-Z) := by
    simp only [hxcd, xof]
    have := div_le_div_of_nonneg_right (show -Z₁ - innerC0 ≤ -Z - innerC0 by linarith) hPs.le
    linarith
  have hxp_le : xp ≤ 3 / 2 := by
    simp only [hxpd, xof]
    have : (Z₁ - innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs]; linarith [neg_abs_le innerC0]
    linarith
  have hxc_le_xp : xc ≤ xp := by simpa only [hxx, hxcd, hxpd] using N.xx_mono (by linarith)
  have hxp_le_2 : xp ≤ 2 := by linarith
  -- Steps 3–4: Cold output mass and inhomogeneous cold Robin bound via `fuel_cold_robin_inhom`
  set Hν : ℂ := freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc with hHνd
  have hres0 : z • (u₀ : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2 Pr.Vm u₀ = G₀ :=
    HΦ.right z hzΦ G₀
  have hrep0 := ouRep_spec ha (mem_formDomain_of_ouDomain ha u₀)
  obtain ⟨hcold_mass, hrob_inhom, hHν_bd⟩ := fuel_cold_robin_inhom Pr ha hν1 hν2 hPEc hPs hPs1 hZ
    hZP hcold hPsexp hser hev hRH0 hratio hCΦ0 hNg0 u₀ hg_cont hg₀_cont hg₀_le hg_L1
    hg₀_mem.coeFn_toLp hres0 hY₀_norm
  -- Steps 5–6: Master low-native bound via `fuel_low_native_master`
  have hg₀_zero : ∀ x ≥ x_h + 1 / Ps, g₀ x = 0 := fun x hx => by
    simp only [hg₀d, hχ_zero x hx, Complex.ofReal_zero, zero_mul]
  have hY₀_gen : ∀ {η K : ℝ}, -Z₁ ≤ η → 0 ≤ K →
      (∀ t ∈ Icc (-Z₁) Z₁,
        Real.exp (gβ a ν * (N.xx η ^ 2 - N.xx t ^ 2)) * ‖N.green Z₁ η t‖ ≤ K) →
      ‖ouRep ha Y₀ (N.xx η)‖ ≤ (2 * Bsrc / Ps) * K :=
    fuel_low_native_master Pr N ha hν1 hν2 hPs hZ hZP haZ hNa hNν hNP hNμ hNz hNθc hxx hCtr hc hq
      hRH0 hCΦ0 hNg0 hPbig hxh_le u₀ hg_cont hg₀_cont hg₀_le hg₀_zero hg_L1 hg₀_mem.coeFn_toLp
      hres0 hHν_bd hrob_inhom
  set K₀ : ℝ := Real.exp 2 * (12 * 42 * Z₁) with hK₀d
  have hK₀_pos : 0 < K₀ := by positivity
  -- Step 7: Instantiate `Y₀` on `[-Z₁, Z₁]` (strip) and `[Z₁, ηX N 2]` (tail to `x = 2`)
  have he2_le : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_le_mul h1 h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hY₀_strip : ∀ η ∈ Icc (-Z₁) Z₁,
      ‖ouRep ha Y₀ (xof Ps innerC0 η)‖ ≤ 8064 * Z₁ * Bsrc / Ps := by
    intro η hη
    have h1 := hY₀_gen hη.1 hK₀_pos.le fun t ht => by
      have h := low_phys_kernel_strip hc (by rw [hNa, hNP]; exact haZ) hη ht
      rwa [hNa, hNν, hCtr] at h
    have hK₀_le : K₀ ≤ 4032 * Z₁ := by
      simp only [hK₀d]
      calc Real.exp 2 * (12 * 42 * Z₁) ≤ 8 * (12 * 42 * Z₁) :=
            mul_le_mul_of_nonneg_right he2_le (by positivity)
        _ = 4032 * Z₁ := by ring
    rw [← hxx]
    calc ‖ouRep ha Y₀ (N.xx η)‖ ≤ (2 * Bsrc / Ps) * K₀ := h1
      _ ≤ (2 * Bsrc / Ps) * (4032 * Z₁) := mul_le_mul_of_nonneg_left hK₀_le (by positivity)
      _ = 8064 * Z₁ * Bsrc / Ps := by ring
  have hY₀_tail : ∀ x ∈ Icc xp 2,
      ‖ouRep ha Y₀ x‖ ≤ (168000 * Z₁ * Bsrc / Ps) * Real.exp (-(Ps / 24 * (x - xp))) := by
    intro x hx
    set η : ℝ := ηX N x with hηd
    have hxxη : N.xx η = x := xx_ηX N x
    have hη1 : Z₁ ≤ η := by
      rw [← ηX_xx N Z₁]; exact ηX_mono N (by simpa only [hxx, hxpd] using hx.1)
    have hη2 : η ≤ ηX N 2 := ηX_mono N hx.2
    have hη_sub : η - Z₁ = Ps * (x - xp) := by
      have : x - xp = (η - Z₁) / Ps := by
        rw [← hxxη, hxx, hxpd]; unfold xof; ring
      rw [this]; field_simp
    have h1 := hY₀_gen (K := 2000 * 42 * Z₁ * Real.exp (-(1 / 24 * (η - Z₁))))
      (by linarith [hZ1pos] : -Z₁ ≤ η) (by positivity) fun t ht => by
      have h := low_phys_kernel_tail hc hch (by rw [hNa, hNP]; exact haZ)
        (by rw [hNa, hNP]; exact haP) (by rw [hNc0, hNP]; exact hc0P) hη1 hη2 ht
      rwa [hNa, hNν, hCtr] at h
    rw [hxxη, hη_sub] at h1
    calc ‖ouRep ha Y₀ x‖
        ≤ (2 * Bsrc / Ps) * (2000 * 42 * Z₁ * Real.exp (-(1 / 24 * (Ps * (x - xp))))) := h1
      _ = (168000 * Z₁ * Bsrc / Ps) * Real.exp (-(Ps / 24 * (x - xp))) := by
          rw [show -(1 / 24 * (Ps * (x - xp))) = -(Ps / 24 * (x - xp)) by ring]; ring
  have hY₀_at2 : ‖ouRep ha Y₀ 2‖ ≤ (168000 * Z₁ * Bsrc / Ps) * Real.exp (-(Ps / 48)) := by
    have h := hY₀_tail 2 ⟨hxp_le_2, le_rfl⟩
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have h1 : Ps / 24 * (1 / 2) ≤ Ps / 24 * (2 - xp) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hY₀_mass_mid : ∫ x in xc..2, Pr.E x * ‖ouRep ha Y₀ x‖ ≤
      (16128 * Z₁ ^ 2 + 4032000 * Z₁) * Bsrc := by
    have hcontE : ContinuousOn (fun x => Pr.E x * ‖ouRep ha Y₀ x‖) (Icc xc 2) :=
      (hPEc.continuousOn.mul (hrep0.1.mono fun x (hx : x ∈ Icc xc 2) => hxc0.trans hx.1).norm)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcontE.mono (Icc_subset_Icc le_rfl hxp_le_2)).intervalIntegrable_of_Icc hxc_le_xp)
      ((hcontE.mono (Icc_subset_Icc hxc_le_xp le_rfl)).intervalIntegrable_of_Icc hxp_le_2)]
    -- Part A: `[xc, xp]`
    have hA : ∫ x in xc..xp, Pr.E x * ‖ouRep ha Y₀ x‖ ≤ 16128 * Z₁ ^ 2 * Bsrc := by
      have hlen : xp - xc = 2 * Z₁ / Ps := by simp only [hxcd, hxpd, xof]; ring
      have hle : ∫ x in xc..xp, Pr.E x * ‖ouRep ha Y₀ x‖ ≤
          ∫ _ in xc..xp, Ps ^ 2 * (8064 * Z₁ * Bsrc / Ps) := by
        refine intervalIntegral.integral_mono_on hxc_le_xp
          ((hcontE.mono (Icc_subset_Icc le_rfl hxp_le_2)).intervalIntegrable_of_Icc hxc_le_xp)
          (continuous_const.intervalIntegrable _ _) fun x hx => ?_
        set η := ηX N x
        have hη_mem : η ∈ Icc (-Z₁) Z₁ := by
          refine ⟨?_, ?_⟩
          · rw [← ηX_xx N (-Z₁)]; exact ηX_mono N (by simpa only [hxx, hxcd] using hx.1)
          · rw [← ηX_xx N Z₁]; exact ηX_mono N (by simpa only [hxx, hxpd] using hx.2)
        have hxη : xof Ps innerC0 η = x := by rw [← hxx]; exact xx_ηX N x
        have hY := hY₀_strip η hη_mem
        rw [hxη] at hY
        exact mul_le_mul (hEmax x) hY (norm_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hle
      have heq : 2 * Z₁ / Ps * (Ps ^ 2 * (8064 * Z₁ * Bsrc / Ps)) = 16128 * Z₁ ^ 2 * Bsrc := by
        field_simp; ring
      linarith
    -- Part B: `[xp, 2]`
    have hB : ∫ x in xp..2, Pr.E x * ‖ouRep ha Y₀ x‖ ≤ 4032000 * Z₁ * Bsrc := by
      have hle : ∫ x in xp..2, Pr.E x * ‖ouRep ha Y₀ x‖ ≤
          ∫ x in xp..2, (168000 * Z₁ * Bsrc * Ps) * Real.exp (-(Ps / 24) * (x - xp)) := by
        refine intervalIntegral.integral_mono_on hxp_le_2
          ((hcontE.mono (Icc_subset_Icc hxc_le_xp le_rfl)).intervalIntegrable_of_Icc hxp_le_2)
          ((by fun_prop : Continuous fun x =>
            (168000 * Z₁ * Bsrc * Ps) * Real.exp (-(Ps / 24) * (x - xp))).intervalIntegrable _ _)
          fun x hx => ?_
        have hY := hY₀_tail x hx
        have := mul_le_mul (hEmax x) hY (norm_nonneg _) (by positivity)
        have heq : Ps ^ 2 * ((168000 * Z₁ * Bsrc / Ps) * Real.exp (-(Ps / 24 * (x - xp)))) =
            (168000 * Z₁ * Bsrc * Ps) * Real.exp (-(Ps / 24) * (x - xp)) := by
          have : -(Ps / 24 * (x - xp)) = -(Ps / 24) * (x - xp) := by ring
          rw [this]; field_simp
        linarith
      rw [intervalIntegral.integral_const_mul] at hle
      have htail_int := exp_tail_integral (k := Ps / 24) (xp := xp) (X := 2) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left htail_int
        (show 0 ≤ 168000 * Z₁ * Bsrc * Ps by positivity)
      have heq : 168000 * Z₁ * Bsrc * Ps * (1 / (Ps / 24)) = 4032000 * Z₁ * Bsrc := by
        field_simp; ring
      linarith
    linarith
  have hY₀_mass : ∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha Y₀ x‖ ≤
      CΦ * Ng + (16128 * Z₁ ^ 2 + 4032000 * Z₁) * Bsrc := by
    have hcontE : ContinuousOn (fun x => Pr.E x * ‖ouRep ha Y₀ x‖) (Icc 0 2) :=
      hPEc.continuousOn.mul (hrep0.1.mono Icc_subset_Ici_self).norm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcontE.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hxc0)
      ((hcontE.mono (Icc_subset_Icc hxc0 le_rfl)).intervalIntegrable_of_Icc (by linarith))]
    linarith
  have hY₀_hottail : ∀ x ≥ 2,
      ‖ouRep ha Y₀ x‖ ≤ (168000 * Z₁ * Bsrc / Ps * Real.exp (-(Ps / 48))) * (1 + x) ^ 2 := by
    have hzre : -(a / 32) ≤ z.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm z)).1; linarith
    have hcomp := fuel_hot_tail_comparison ha (by linarith) hν1 hν2 (by linarith) hVm hVc Pr.hE0 u₀
      hzre hres0 hg₀_cont hg₀_mem.coeFn_toLp (by positivity) le_rfl hY₀_at2 fun x hx => by
      have hgx : g₀ x = 0 := by
        simp only [hg₀d, hχ_zero x (by linarith), Complex.ofReal_zero, zero_mul]
      rw [hgx, norm_zero, zero_mul]
    intro x hx
    have h := hcomp x hx
    have hmax : max ((168000 * Z₁ * Bsrc / Ps * Real.exp (-(Ps / 48))) / 9) (0 / a) ≤
        168000 * Z₁ * Bsrc / Ps * Real.exp (-(Ps / 48)) := by
      rw [zero_div]; exact max_le (by linarith [show 0 ≤ 168000 * Z₁ * Bsrc / Ps * Real.exp (-(Ps / 48)) by positivity])
        (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  -- Step 8: Estimates for `Y₁ = Φ z G₁`
  have hY₁_02 : ∀ x ∈ Icc (0 : ℝ) 2, ‖ouRep ha Y₁ x‖ ≤ 4 * Crow * Ps ^ 3 * Mtail := by
    intro x hx
    rw [norm_ouRep_eq_conj ha Y₁ x]
    have hcr := hrow G₁ x hx.1
    have hexp : Real.exp (a * x ^ 2 / 4) ≤ Ps ^ 3 := by
      have hx2 : x ^ 2 ≤ 4 := by
        rw [sq]; exact (mul_le_mul hx.2 hx.2 hx.1 (by norm_num)).trans (by norm_num)
      have hax : a * x ^ 2 / 4 ≤ a := by
        have := mul_le_mul_of_nonneg_left hx2 ha.le; linarith
      exact (Real.exp_le_exp.mpr hax).trans hPsexp
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha Y₁ x‖
        ≤ Ps ^ 3 * (Crow * (4 * Mtail)) :=
          mul_le_mul hexp (hcr.trans (mul_le_mul_of_nonneg_left hG₁_norm hCrow0))
            (norm_nonneg _) (by positivity)
      _ = 4 * Crow * Ps ^ 3 * Mtail := by ring
  have hY₁_mass : ∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha Y₁ x‖ ≤ 8 * Crow * Ps ^ 5 * Mtail := by
    have hrep1 := ouRep_spec ha (mem_formDomain_of_ouDomain ha u₁)
    have hle : ∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha Y₁ x‖ ≤
        ∫ _ in (0 : ℝ)..2, Ps ^ 2 * (4 * Crow * Ps ^ 3 * Mtail) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hPEc.continuousOn.mul (hrep1.1.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc
          (by norm_num))
        (continuous_const.intervalIntegrable _ _) fun x hx =>
        mul_le_mul (hEmax x) (hY₁_02 x hx) (norm_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  have hY₁_hottail : ∀ x ≥ 2, ‖ouRep ha Y₁ x‖ ≤ ((Crow + 1) * Ps ^ 3 * Mtail) * (1 + x) ^ 2 := by
    have hzre : -(a / 32) ≤ z.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm z)).1; linarith
    have hres1 : z • (u₁ : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2 Pr.Vm u₁ = G₁ :=
      HΦ.right z hzΦ G₁
    have hM₂_0 : 0 ≤ 4 * Crow * Ps ^ 3 * Mtail :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCrow0) (pow_nonneg hPs.le 3)) hMtail0
    have hcomp := fuel_hot_tail_comparison ha (by linarith) hν1 hν2 (by linarith) hVm hVc Pr.hE0 u₁
      hzre hres1 hg₁_cont hg₁_mem.coeFn_toLp hM₂_0 hMtail0
      (hY₁_02 2 ⟨by norm_num, le_rfl⟩) fun x hx => by
      have hp := hg₁_pt x (by linarith)
      have h1x : 1 ≤ 1 + x := by linarith
      have hrp : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
        rw [← Real.rpow_natCast (1 + x) 2]
        exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      exact hp.trans (mul_le_mul_of_nonneg_left hrp hMtail0)
    intro x hx
    have h := hcomp x hx
    have hPs3 : 1 ≤ Ps ^ 3 := one_le_pow₀ hPs1
    have hmax : max (4 * Crow * Ps ^ 3 * Mtail / 9) (Mtail / a) ≤ (Crow + 1) * Ps ^ 3 * Mtail := by
      have h0 : 0 ≤ Crow * Ps ^ 3 * Mtail := mul_nonneg (mul_nonneg hCrow0 (pow_nonneg hPs.le 3)) hMtail0
      have h0' : 0 ≤ Ps ^ 3 * Mtail := mul_nonneg (pow_nonneg hPs.le 3) hMtail0
      refine max_le (by linarith) ?_
      have hMa : Mtail / a ≤ Mtail := div_le_self hMtail0 (by linarith)
      have h1 : Mtail ≤ Ps ^ 3 * Mtail := le_mul_of_one_le_left hMtail0 hPs3
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  -- Step 9: Combine `Y = Y₀ + Y₁`
  refine ⟨hY_norm, ?_, ?_, ?_⟩
  · intro η hη
    have hx0 : 0 ≤ xof Ps innerC0 η := hxc0.trans (by simpa only [hxx, hxcd] using N.xx_mono hη.1)
    have hx2 : xof Ps innerC0 η ≤ 2 :=
      le_trans (by simpa only [hxx, hxpd] using N.xx_mono hη.2) hxp_le_2
    rw [hY_rep_add _ hx0]
    exact (norm_add_le _ _).trans (add_le_add (hY₀_strip η hη) (hY₁_02 _ ⟨hx0, hx2⟩))
  · have hrepY := ouRep_spec ha (mem_formDomain_of_ouDomain ha uY)
    have hrep1 := ouRep_spec ha (mem_formDomain_of_ouDomain ha u₁)
    have hi0 : IntervalIntegrable (fun x => Pr.E x * ‖ouRep ha Y₀ x‖) volume 0 2 :=
      (hPEc.continuousOn.mul (hrep0.1.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc
        (by norm_num)
    have hi1 : IntervalIntegrable (fun x => Pr.E x * ‖ouRep ha Y₁ x‖) volume 0 2 :=
      (hPEc.continuousOn.mul (hrep1.1.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc
        (by norm_num)
    have hle : ∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha Y x‖ ≤
        ∫ x in (0 : ℝ)..2, (Pr.E x * ‖ouRep ha Y₀ x‖ + Pr.E x * ‖ouRep ha Y₁ x‖) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hPEc.continuousOn.mul (hrepY.1.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc
          (by norm_num))
        (hi0.add hi1)
        fun x hx => by
          rw [hY_rep_add x hx.1, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Pr.hE0 x)
    rw [intervalIntegral.integral_add hi0 hi1] at hle
    linarith
  · intro x hx
    rw [hY_rep_add x (by linarith)]
    calc ‖ouRep ha Y₀ x + ouRep ha Y₁ x‖
        ≤ ‖ouRep ha Y₀ x‖ + ‖ouRep ha Y₁ x‖ := norm_add_le _ _
      _ ≤ (168000 * Z₁ * Bsrc / Ps * Real.exp (-(Ps / 48))) * (1 + x) ^ 2 +
            ((Crow + 1) * Ps ^ 3 * Mtail) * (1 + x) ^ 2 :=
          add_le_add (hY₀_hottail x hx) (hY₁_hottail x hx)
      _ = _ := by ring

end FuelAt

/-! ### Section 6: Full family theorem (`driftsourcev4_fuel_family`) -/

section FuelFamily

/-- Elementary polynomial-vs-exponential domination: for any `C ≥ 0` and `D ≥ 0`, there is `L₁ ≥ 1`
such that for all `L ≥ L₁`, `C * (3 * L) ^ D ≤ Real.exp L / 2`. -/
private lemma rpow_three_mul_le_half_exp {C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L ≥ L₁, C * (3 * L) ^ D ≤ Real.exp L / 2 := by
  set n : ℕ := Nat.ceil D
  have hDn : D ≤ (n : ℝ) := Nat.le_ceil D
  refine ⟨max 1 (2 * C * 3 ^ n * ((n + 1).factorial : ℝ)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 2 * C * 3 ^ n * ((n + 1).factorial : ℝ) ≤ L := (le_max_right _ _).trans hL
  have h3L1 : 1 ≤ 3 * L := by linarith
  have hpow : (3 * L) ^ D ≤ (3 * L) ^ n := by
    rw [← Real.rpow_natCast (3 * L) n]
    exact Real.rpow_le_rpow_of_exponent_le h3L1 hDn
  have hexp := Real.pow_div_factorial_le_exp L (by linarith) (n + 1)
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hpow_le : L ^ (n + 1) ≤ ((n + 1).factorial : ℝ) * Real.exp L := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp
  have hLpos : 0 < L := by linarith
  have h1 : 2 * C * (3 * L) ^ n * L ≤ Real.exp L * L := by
    calc 2 * C * (3 * L) ^ n * L
        = 2 * C * 3 ^ n * L ^ (n + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 2 * C * 3 ^ n * (((n + 1).factorial : ℝ) * Real.exp L) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 * C * 3 ^ n * ((n + 1).factorial : ℝ)) * Real.exp L := by ring
      _ ≤ L * Real.exp L := mul_le_mul_of_nonneg_right hL2 (Real.exp_pos _).le
      _ = Real.exp L * L := by ring
  have h2 : 2 * C * (3 * L) ^ n ≤ Real.exp L := le_of_mul_le_mul_right h1 hLpos
  have h3 : C * (3 * L) ^ D ≤ C * (3 * L) ^ n := mul_le_mul_of_nonneg_left hpow hC
  linarith

/-- Elementary super-exponential domination: for any `C ≥ 0`, `D ≥ 0`, `A ≥ 0`, there is `L₁ ≥ 1`
such that for all `L ≥ L₁`,
`C * (3 * L) ^ D * Real.exp (-(Real.exp L / 48)) ≤ Real.exp (-(A * L)) / 2`. -/
private lemma rpow_superexp_le_half_exp {C D A : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L ≥ L₁,
      C * (3 * L) ^ D * Real.exp (-(Real.exp L / 48)) ≤ Real.exp (-(A * L)) / 2 := by
  obtain ⟨L₀, hL₀1, hL₀⟩ := rpow_three_mul_le_half_exp hC hD
  refine ⟨max L₀ (96 * (A + 1)), le_trans hL₀1 (le_max_left _ _), fun L hL => ?_⟩
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  have hLA : 96 * (A + 1) ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := hL₀1.trans hL0
  have hexp2 := Real.pow_div_factorial_le_exp L (by linarith) 2
  norm_num [Nat.factorial] at hexp2
  have hExpL : (A + 1) * L ≤ Real.exp L / 48 := by
    have : (A + 1) * L ≤ L ^ 2 / 96 := by nlinarith
    linarith
  have hdom := hL₀ L hL0
  have hneg : Real.exp (-(Real.exp L / 48)) ≤ Real.exp (-((A + 1) * L)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc C * (3 * L) ^ D * Real.exp (-(Real.exp L / 48))
      ≤ (Real.exp L / 2) * Real.exp (-((A + 1) * L)) :=
        mul_le_mul hdom hneg (Real.exp_pos _).le (by positivity)
    _ = Real.exp (L + -((A + 1) * L)) / 2 := by rw [Real.exp_add]; ring
    _ = Real.exp (-(A * L)) / 2 := by congr 2; ring

set_option maxHeartbeats 2000000 in
/-- **Lemma `driftsourcev4:fuel` for the constructed family (`ColdFamily K K'`)** (paper lines
16217–16380, equations `driftsourcev4:fuelpoint`, `driftsourcev4:mass`, `driftsourcev4:hottail`):

Fix `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32`, observation width `M ≥ 0`, prescribed hot-tail exponent
`A ≥ 0`, and input parameters `(C_g, D_g, K_h, H, C_H, D_H)` with `H ≥ A + 6` (covering the
central spatial estimates `‖g_u‖_X ≤ C_g a^{D_g}`, `∫₀² |g_u| ≤ C_g a^{D_g}`, and
`|g_u(x)| ≤ C_H a^{D_H} P^{-H} (1 + x)^{1/2}` on `x ≥ x_h = x(K_h log P)` from Track C).

Then there exist `C_out ≥ 0`, `D_out ≥ 0`, and `β₀` such that for every `β ≥ β₀`, with the actual
coupled profile `Pr`, scale `Ps = P(ξ_m)`, and fuel resolvent `Φ`, uniformly on `|z| = ρ a` and
for every continuous `g : ℝ → ℂ` with `Lp` class `g_Lp` satisfying the input bounds, `Y = Φ z g_Lp`
satisfies all four assertions of Lemma `driftsourcev4:fuel`:
1. `‖Y‖_X ≤ C_out * a ^ D_out`
2. `∀ x ∈ obsStrip Ps M, ‖ouRep ha Y x‖ ≤ C_out * a ^ D_out / Ps` (`driftsourcev4:fuelpoint`)
3. `∫ x in 0..2, Pr.E x * ‖ouRep ha Y x‖ ≤ C_out * a ^ D_out` (`driftsourcev4:mass`)
4. `∀ x ≥ 2, ‖ouRep ha Y x‖ ≤ Ps ^ (-A) * (1 + x) ^ 2` (`driftsourcev4:hottail`). -/
theorem driftsourcev4_fuel_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν ρ M A Cg Dg Kh H CH DH : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hCg : 0 ≤ Cg) (hDg : 0 ≤ Dg) (hKh : 0 ≤ Kh)
    (hH : A + 6 ≤ H) (hCH : 0 ≤ CH) (hDH : 0 ≤ DH) :
    ∃ Cout Dout : ℝ, 0 ≤ Cout ∧ 0 ≤ Dout ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ) (_ : 0 < Ps),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
          ∀ (g : ℝ → ℂ) (g_Lp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
            ContinuousOn g (Ici 0) →
            (g_Lp : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] g →
            ‖g_Lp‖ ≤ Cg * (mZero K K' β ν).2.2.2.1 ^ Dg →
            (∫ x in (0 : ℝ)..2, ‖g x‖) ≤ Cg * (mZero K K' β ν).2.2.2.1 ^ Dg →
            (∀ x ≥ xof Ps innerC0 (Kh * Real.log Ps),
              ‖g x‖ ≤ CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) →
            ‖Φ z g_Lp‖ ≤ Cout * (mZero K K' β ν).2.2.2.1 ^ Dout ∧
            (∀ x ∈ obsStrip Ps M,
              ‖ouRep ha (Φ z g_Lp) x‖ ≤ Cout * (mZero K K' β ν).2.2.2.1 ^ Dout / Ps) ∧
            (∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha (Φ z g_Lp) x‖) ≤
              Cout * (mZero K K' β ν).2.2.2.1 ^ Dout ∧
            (∀ x ≥ 2, ‖ouRep ha (Φ z g_Lp) x‖ ≤ Ps ^ (-A) * (1 + x) ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ :=
    lowAnnulus_facts (ρ := 1) (B := 3 / 2) (by norm_num) le_rfl le_rfl
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ (3 / 2)) (isCompact_lowAnnulusCl ρ (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  have hM₀0 : 0 ≤ M₀ := by linarith
  obtain ⟨A₁, CrR, DR, hA₁, hCrR, hDR, hflr⟩ :=
    fl_free_ratio (ν := ν) (ρ := ρ) (B := 3 / 2) hν0 hρ0 (by linarith)
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨C₀, hC₀, β₂, hdat⟩ := hdata KN le_rfl
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  -- Fixed constants (`C₁`, `c₁`, `CΦ`, `Crow`, `KW`, `B0`, `Cout`, `Dout`)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = C₁ + 12 * (1 + C₁) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  obtain ⟨CΦ, hCΦ⟩ : ∃ CΦ : ℝ, CΦ = c₁ / ρ := ⟨_, rfl⟩
  have hCΦ0 : 0 ≤ CΦ := by rw [hCΦ]; positivity
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (2 * C₁ + 19 * (1 + C₁)) * (1 + 1 / ρ) := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  obtain ⟨KW, hKW⟩ : ∃ KW : ℝ, KW = KN + M + Kh + 30 := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; linarith
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 * (1 + CrR * (1 + CΦ)) * Cg := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  obtain ⟨Dout, hDout⟩ : ∃ Dout : ℝ, Dout = DR + Dg + 2 := ⟨_, rfl⟩
  have hDout0 : 0 ≤ Dout := by rw [hDout]; positivity
  obtain ⟨Cout, hCout⟩ : ∃ Cout : ℝ,
      Cout = CΦ * Cg + (16128 * (KW + 1) ^ 2 + 4032000 * (KW + 1)) * B₀ + 8 * Cr + 1 := ⟨_, rfl⟩
  have hCout0 : 0 ≤ Cout := by rw [hCout]; positivity
  -- Thresholds for exponential domination in `L = Real.log Ps`
  obtain ⟨L_Y1, hLY1_1, hLY1⟩ := rpow_three_mul_le_half_exp
    (C := (8 * Cr + Cr + 1) * CH) (D := DH) (by positivity) hDH
  obtain ⟨L_Y0, hLY0_1, hLY0⟩ := rpow_superexp_le_half_exp
    (C := 168000 * (KW + 1) * B₀) (D := DR + Dg + 1) (A := A) (by positivity) (by positivity) hA
  obtain ⟨L_poly, hLpoly⟩ : ∃ L_poly : ℝ,
      L_poly = max (max 1 (6 * 3000 * (KW + 1) * (2 * M₀ + 23)))
        (max (max L_Y1 L_Y0) (max (A₀ + A₁) 600)) := ⟨_, rfl⟩
  refine ⟨Cout, Dout, hCout0, hDout0,
    max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp L_poly), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : L_poly ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ha, Pr, Γ, Φ, -, hPE, hPμ, hPμ0, hPF, hPEc, -, -, -, HΦ, -, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, -, hhot, -, -,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, Hc, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]; rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hcz) (by positivity)
    linarith
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  -- Extract atomic scale quantities
  obtain ⟨Ps, hPsd⟩ : ∃ Ps : ℝ, Ps = asmP K K' β ν (mZero K K' β ν) ξm := ⟨_, rfl⟩
  rw [← hPsd] at hPs0 hβP ha3 hPstar hhot hcold hPup
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hlogPs : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = Real.log Ps := ⟨_, rfl⟩
  have hL_ge : L_poly ≤ L := by rw [hLd]; linarith
  have hL1 : 1 ≤ L := le_trans (by rw [hLpoly]; exact (le_max_left _ _).trans (le_max_left _ _)) hL_ge
  have hLp : 6 * 3000 * (KW + 1) * (2 * M₀ + 23) ≤ L :=
    le_trans (by rw [hLpoly]; exact (le_max_right _ _).trans (le_max_left _ _)) hL_ge
  have hL_Y1 : L_Y1 ≤ L :=
    le_trans (by rw [hLpoly]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL_ge
  have hL_Y0 : L_Y0 ≤ L :=
    le_trans (by rw [hLpoly]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hL_ge
  have hL_A : A₀ + A₁ ≤ L :=
    le_trans (by rw [hLpoly]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hL_ge
  have hL_600 : 600 ≤ L :=
    le_trans (by rw [hLpoly]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hL_ge
  have hPsL : Ps = Real.exp L := by rw [hLd, Real.exp_log hPs0]
  have hLa : L ≤ (mZero K K' β ν).2.2.2.1 := by rw [hLd]; exact log_le_a_of_Pstar ha400 hPs0 hPup
  have haA₀ : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA₁ : A₁ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha3L : (mZero K K' β ν).2.2.2.1 ≤ 3 * L := by rw [hLd]; exact ha3
  -- `Z = KW * L` and arithmetic thresholds
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = KW * L := ⟨_, rfl⟩
  have hpoly := burnlow_poly_arith hKW0 hM₀0 hL1 hLp
  rw [← hPsL] at hpoly
  have hbig : 3000 * (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) ≤ Ps := by
    refine le_trans ?_ hpoly
    rw [hZd]; have : 7 * (mZero K K' β ν).2.2.2.1 ≤ 21 * L := by linarith
    gcongr
  have hZ23 : 23 ≤ Z := by
    rw [hZd, hKW]
    have : 30 ≤ KN + M + Kh + 30 := by linarith
    have : 30 * 1 ≤ (KN + M + Kh + 30) * L := mul_le_mul this hL1 zero_le_one (by linarith)
    linarith
  have hM7_ge : 2802 ≤ 2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2 := by linarith
  have hPs_lb : 3000 * (Z + 1) * 2802 ≤ Ps := by
    have : 3000 * (Z + 1) * 2802 ≤ 3000 * (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) :=
      mul_le_mul_of_nonneg_left hM7_ge (by linarith)
    exact this.trans hbig
  have hPs1 : 1 ≤ Ps := by linarith
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  have hZP : Z + 3 + |innerC0| ≤ Ps / 2 := by linarith
  have haZ : 2 * (mZero K K' β ν).2.2.2.1 * (Z + 1) ≤ Ps := by
    have h1 : 2 * (mZero K K' β ν).2.2.2.1 ≤ 2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2 := by linarith
    have h2 : (Z + 1) * (2 * (mZero K K' β ν).2.2.2.1) ≤
        (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 1 * ((Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2)) ≤
        3000 * ((Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by linarith) (by linarith))
    linarith
  have haP : 192 * (mZero K K' β ν).2.2.2.1 ≤ Ps := by
    have h1 : 192 * (mZero K K' β ν).2.2.2.1 ≤
        2 * (mZero K K' β ν).2.2.2.1 * (Z + 1) := by
      have : (96 : ℝ) ≤ Z + 1 := by
        rw [hZd, hKW]
        have : 30 * 600 ≤ (KN + M + Kh + 30) * L :=
          mul_le_mul (by linarith) hL_600 (by norm_num) (by linarith)
        linarith
      have : 2 * (mZero K K' β ν).2.2.2.1 * 96 ≤ 2 * (mZero K K' β ν).2.2.2.1 * (Z + 1) :=
        mul_le_mul_of_nonneg_left this (by linarith)
      linarith
    exact h1.trans haZ
  have hc0P : |innerC0| ≤ Ps / 8 := by linarith
  have hPsexp : Real.exp (mZero K K' β ν).2.2.2.1 ≤ Ps ^ 3 := by
    calc Real.exp (mZero K K' β ν).2.2.2.1 ≤ Real.exp (3 * L) := Real.exp_le_exp.mpr ha3L
      _ = (Real.exp L) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ = Ps ^ 3 := by rw [hPsL]
  have hPbig : Real.exp 2 * (12 * 42 * (Z + 1)) *
      ((mZero K K' β ν).2.2.2.1 / (4 * Ps) + (M₀ + 4 * (mZero K K' β ν).2.2.2.1) / Ps) ≤ 1 / 2 := by
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      exact (mul_le_mul h1 h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    have hnum : (mZero K K' β ν).2.2.2.1 / (4 * Ps) + (M₀ + 4 * (mZero K K' β ν).2.2.2.1) / Ps ≤
        (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) / Ps := by
      rw [show (mZero K K' β ν).2.2.2.1 / (4 * Ps) = ((mZero K K' β ν).2.2.2.1 / 4) / Ps by rw [div_div],
        ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hPs0.le
    have h1 : Real.exp 2 * (12 * 42 * (Z + 1)) *
        ((mZero K K' β ν).2.2.2.1 / (4 * Ps) + (M₀ + 4 * (mZero K K' β ν).2.2.2.1) / Ps) ≤
        8 * (12 * 42 * (Z + 1)) * ((2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) / Ps) := by
      gcongr
    have h2 : 8 * (12 * 42 * (Z + 1)) * ((2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) / Ps) ≤
        1 / 2 := by
      -- Wait: `8 * 12 * 42 = 4032`, while `hbig` has `3000`! Let's bound `(Z + 1) * (2M₀ + 7a + 2) / Ps`
      -- using `L ≥ 600` (`e^L / L² ≥ ...`)! Even simpler: in `burnlow_poly_arith`, we get `L^2 ≤ e^L / ...`:
      -- wait, `8 * 12 * 42 * (Z + 1) * (a/4 + M₀ + 4a) ≤ 4032 * (Z + 1) * (2 M₀ + 7 a + 2)` and `hbig`
      -- gives `3000 * ... ≤ Ps`. We just need `8064 * (Z + 1) * (2 M₀ + 7 a + 2) ≤ Ps`!
      -- Wait: `(Z + 1) * (2 M₀ + 7 a + 2) ≤ (KW + 1) * L * (2 M₀ + 23 L) ≤ (KW + 1) * (2 M₀ + 23) * L^2`.
      -- And by `L ≥ 6 * 3000 * (KW + 1) * (2 M₀ + 23)`, `L^3 / 6 ≤ e^L = Ps`, so
      -- `3000 * (KW + 1) * (2 M₀ + 23) * L^2 ≤ L^3 / 6 ≤ Ps`!
      -- In fact `L^4 / 24 ≤ e^L = Ps` and `L ≥ 600` gives `25 * (L^3 / 6) ≤ L^4 / 24 ≤ Ps`, so
      -- `25 * 3000 * (Z + 1) * (2 M₀ + 7 a + 2) ≤ Ps`!!
      have hL4 := Real.pow_div_factorial_le_exp L (by linarith) 4
      norm_num [Nat.factorial] at hL4
      rw [← hPsL] at hL4
      have hZ_le : Z + 1 ≤ (KW + 1) * L := by rw [hZd]; linarith
      have hM_le : 2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2 ≤ (2 * M₀ + 23) * L := by
        have h1 : 2 * M₀ * 1 ≤ 2 * M₀ * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
        linarith
      have hprod : (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) ≤
          ((KW + 1) * (2 * M₀ + 23)) * L ^ 2 := by
        have := mul_le_mul hZ_le hM_le (by positivity) (by positivity)
        linarith
      have hL3 : 8 * (12 * 42) * ((KW + 1) * (2 * M₀ + 23)) * L ^ 2 ≤ Ps / 2 := by
        have h1' : 6 * 3000 * ((KW + 1) * (2 * M₀ + 23)) ≤ L := by linarith
        have h2' : 8 * (12 * 42) * ((KW + 1) * (2 * M₀ + 23)) * L ^ 2 ≤ L ^ 3 := by
          have hcoef : 8 * (12 * 42) * ((KW + 1) * (2 * M₀ + 23)) ≤ L := by
            have : 0 ≤ (KW + 1) * (2 * M₀ + 23) := by positivity
            linarith
          have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg L)
          linarith [show L * L ^ 2 = L ^ 3 by ring]
        have h3' : L ^ 3 ≤ L ^ 4 / 48 := by
          have hL0 : 0 ≤ L ^ 3 := pow_nonneg (by linarith) 3
          have := mul_le_mul_of_nonneg_left (show (48 : ℝ) ≤ L by linarith) hL0
          linarith [show L ^ 3 * L = L ^ 4 by ring]
        linarith
      rw [show 8 * (12 * 42 * (Z + 1)) * ((2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) / Ps) =
          (8 * (12 * 42) * ((Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2))) / Ps by ring,
        div_le_iff₀ hPs0]
      have := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 8 * (12 * 42))
      linarith
    exact h1.trans h2
  -- Profile upper bound `Pr.E x ≤ Ps ^ 2`
  have hEmax : ∀ x, Pr.E x ≤ Ps ^ 2 := fun x => by
    rw [hPE]; unfold profE
    have hw : asmW K K' β ν (mZero K K' β ν) (max x 0) ≤
        asmW K K' β ν (mZero K K' β ν) ξm := hmax _ (le_max_right x 0)
    have hPs2 : Ps ^ 2 = 2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
      rw [hPsd]; unfold asmP
      rw [Real.sq_sqrt (by positivity)]
    have h1 : Real.exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) ≤
        Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) := Real.exp_le_exp.mpr hw
    have h2 : Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) ≤
        2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
      rw [le_div_iff₀ hν0]
      exact (mul_le_mul_of_nonneg_left hν2.le (Real.exp_pos _).le).trans
        (by linarith [Real.exp_pos (asmW K K' β ν (mZero K K' β ν) ξm)])
    linarith
  have hhot' : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := fun η hη => by
    have hx : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have : -(1 : ℝ) ≤ (η - innerC0) / Ps := by rw [le_div_iff₀ hPs0]; linarith [hη.1, hc₀.2]
      linarith
    rw [hPE, profE_xof hx]; exact hhot η hη
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    refine hcold x ⟨hx.1, hx.2.trans ?_⟩
    unfold xof
    have : KN * L ≤ Z := by
      rw [hZd, hKW]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have := div_le_div_of_nonneg_right
      (show -Z - innerC0 ≤ -(KN * Real.log Ps) - innerC0 by rw [← hLd]; linarith) hPs0.le
    linarith
  have hxh0 : 0 ≤ xof Ps innerC0 (Kh * Real.log Ps) := by
    unfold xof
    have : -(1 : ℝ) ≤ (Kh * Real.log Ps - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0, ← hLd]
      have : 0 ≤ Kh * L := mul_nonneg hKh (by linarith)
      linarith [hc₀.2]
    linarith
  have hxh_le : xof Ps innerC0 (Kh * Real.log Ps) + 1 / Ps ≤ xof Ps innerC0 (Z + 1) := by
    unfold xof
    rw [← hLd]
    have h1 : Kh * L + 1 ≤ Z + 1 := by
      rw [hZd, hKW]
      have := mul_le_mul_of_nonneg_right (show Kh ≤ KN + M + Kh + 30 by linarith) (by linarith : 0 ≤ L)
      linarith
    have h2 : (Kh * L - innerC0) / Ps + 1 / Ps = (Kh * L + 1 - innerC0) / Ps := by ring
    have h3 : (Kh * L + 1 - innerC0) / Ps ≤ (Z + 1 - innerC0) / Ps :=
      div_le_div_of_nonneg_right (by linarith) hPs0.le
    linarith
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x; show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  refine ⟨ha, Pr, Φ, Ps, hPs0, hPE, hPμ, hPF, HΦ, ⟨ξm, hξm, hmax, hPsd⟩,
    fun z hz g g_Lp hg_cont hGg hg_L2 hg_L1 hg_tail => ?_⟩
  -- Point `z` on `|z| = ρ a`
  have hzpos : 0 < ‖z‖ := by rw [hz]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzs : ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 32 := by
    rw [hz]
    have := mul_le_mul_of_nonneg_right hρ1 ha.le
    linarith
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1; linarith
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le Hc Pr.Vm hVm hz16 hz0
  have hΦeq := fuel_resolvent_eq Hc Pr.Vm hVm HΦ hzΦ hz0 hz16
  have hΦ_op : ‖Φ z‖ ≤ CΦ := by
    have h1 : ‖Φ z‖ ≤ c₁ / (ρ * (mZero K K' β ν).2.2.2.1) := by
      refine (fuel_opNorm_le Hc Pr.Vm hVm HΦ hzΦ hz0 hz16).trans ?_
      rw [hz, hc₁]
      exact div_le_div_of_nonneg_right (add_le_add hPf' (mul_le_mul_of_nonneg_left hr
        (by norm_num))) (by positivity)
    refine h1.trans ?_
    rw [hCΦ, div_le_div_iff₀ (by positivity) hρ0]
    have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hc₁0 hρ0.le)
    linarith
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  -- Free cold data at `b = z / (2 a)`
  set b := z / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) with hbd
  have hbz : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = z := by
    have ha0c : ((mZero K K' β ν).2.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [hbd]; field_simp
  have hbn : ‖b‖ = ρ / 2 := by
    rw [hbd, norm_div, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat]; field_simp
  have hb_open : b ∈ lowAnnulus ρ (3 / 2) := by
    refine ⟨?_, by rw [hbn]; linarith, by rw [hbn]; linarith⟩
    have := (abs_le.mp (Complex.abs_re_le_norm b)).1
    rw [hbn] at this; linarith
  have hb_cl : b ∈ lowAnnulusCl ρ (3 / 2) := lowAnnulus_subset ρ (3 / 2) hb_open
  obtain ⟨hV, -⟩ := hout (mZero K K' β ν).2.2.2.1 haA₀ b hb_cl Pr.μ ⟨hμ0, hPμ0.2⟩
  have hxc_half : 1 / 2 ≤ xof Ps innerC0 (-(Z + 1)) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hxc_le1 : xof Ps innerC0 (-(Z + 1)) ≤ 1 := by
    unfold xof
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hc₀.1]) hPs0.le
    linarith
  obtain ⟨hser0, -, hev0, -⟩ := hV _ hxc_half
  have hzb : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b - (mZero K K' β ν).2.2.2.1 - Pr.μ =
      z - Pr.μ - (mZero K K' β ν).2.2.2.1 := by rw [hbz]; ring
  rw [hzb] at hser0 hev0
  have hratio_at : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(Z + 1))),
      ‖freeH ν (mZero K K' β ν).2.2.2.1 (z - Pr.μ - (mZero K K' β ν).2.2.2.1) x‖ ≤
        CrR * (mZero K K' β ν).2.2.2.1 ^ DR *
          Real.exp (-((mZero K K' β ν).2.2.2.1 * (xof Ps innerC0 (-(Z + 1)) ^ 2 - x ^ 2) / (2 * ν))) *
          ‖freeH ν (mZero K K' β ν).2.2.2.1 (z - Pr.μ - (mZero K K' β ν).2.2.2.1)
            (xof Ps innerC0 (-(Z + 1)))‖ := fun x hx => by
    have h := hflr (mZero K K' β ν).2.2.2.1 haA₁ Pr.μ ⟨hμ0, hμ1⟩ b hb_open
      (xof Ps innerC0 (-(Z + 1))) ⟨hxc_half, hxc_le1⟩ x hx
    have hzb' : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b - Pr.μ - (mZero K K' β ν).2.2.2.1 =
        z - Pr.μ - (mZero K K' β ν).2.2.2.1 := by rw [hbz]
    rwa [hzb'] at h
  -- Global fuel row bound `‖conjRep ha (Φ z g') x‖ ≤ Cr * ‖g'‖` for ALL `x ≥ 0`
  have hrow : ∀ g' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), ∀ x ≥ 0,
      ‖conjRep ha (Φ z g') x‖ ≤ Cr * ‖g'‖ := by
    intro g' x hx0
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := Hc.fuel_kernel_row hz0 hz16 hx0
    have hf := fuel_row_arith ha hzpos hC₁0 (by linarith : (0 : ℝ) ≤ 1 + C₁) (norm_nonneg k₁)
      (norm_nonneg k₂) (hk₁.trans (by gcongr)) (hk₂.trans (by gcongr))
    have e : conjRep ha (Φ z g') x = inner ℂ (k₁ + k₂) g' := by
      rw [hΦeq, add_apply, smul_apply]; exact hkg g'
    have hCr_le : (2 * C₁ + 19 * (1 + C₁)) *
        (1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) +
          Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / ‖z‖) ≤ Cr := by
      rw [hCr, hz]
      have hsA : Real.sqrt (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 := by
        calc Real.sqrt (mZero K K' β ν).2.2.2.1
            ≤ Real.sqrt ((mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1) :=
              Real.sqrt_le_sqrt (by
                have := mul_le_mul_of_nonneg_left ha1 ha.le; linarith)
          _ = (mZero K K' β ν).2.2.2.1 := Real.sqrt_mul_self ha.le
      have hssA : Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) ≤ (mZero K K' β ν).2.2.2.1 :=
        (Real.sqrt_le_sqrt hsA).trans hsA
      have h1 : 1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (pow_pos ha 3)))]
        exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ ha1))
      have h2 : Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / (ρ * (mZero K K' β ν).2.2.2.1) ≤
          1 / ρ := by
        rw [div_le_div_iff₀ (by positivity) hρ0]
        have := mul_le_mul_of_nonneg_left hssA hρ0.le; linarith
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [e]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_add_le k₁ k₂).trans (hf.trans hCr_le)) (norm_nonneg _))
  -- Apply `driftsourcev4_fuel_at`!
  have hat := driftsourcev4_fuel_at (a := (mZero K K' β ν).2.2.2.1)
    (ν := ν) (Ps := Ps) (Z := Z) (M₀ := M₀)
    (RH := CrR * (mZero K K' β ν).2.2.2.1 ^ DR) (CΦ := CΦ) (Crow := Cr)
    (x_h := xof Ps innerC0 (Kh * Real.log Ps))
    (Ng := Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)
    (Mtail := CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H))
    Pr ha ha400 hν1 hν2.le hμ0 hμ1 hPEc hEmax HΦ hzΦ hzs hPs0 hPs1 hZ23 hZP haZ haP hc0P
    hhot' hcold' hPsexp hM₀0 hser0 hev0 (by positivity) hratio_at hCΦ0 hΦ_op hCr0 hrow hPbig
    hxh0 hxh_le (by positivity) (by positivity) hg_cont hGg hg_L2 hg_L1 hg_tail
  obtain ⟨hY_L2, hY_strip, hY_mass, hY_hottail⟩ := hat
  -- Compare `Bsrc`, `Z + 1`, and `Mtail` against `Cout * a^Dout` and `Ps ^ (-A)`
  have ha_ge1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 := ha1
  have hZ1_le : Z + 1 ≤ (KW + 1) * (mZero K K' β ν).2.2.2.1 := by
    rw [hZd]
    have := mul_le_mul_of_nonneg_left hLa hKW0
    linarith
  have hBsrc_le : 2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
      (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg) ≤ B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) := by
    have h1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 ^ DR := Real.one_le_rpow ha_ge1 hDR
    have h2 : 1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ) ≤
        (1 + CrR * (1 + CΦ)) * (mZero K K' β ν).2.2.2.1 ^ DR := by linarith
    have h3 : (mZero K K' β ν).2.2.2.1 ^ DR * (mZero K K' β ν).2.2.2.1 ^ Dg =
        (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) := (Real.rpow_add ha DR Dg).symm
    calc 2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
          (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)
        ≤ 2 * ((1 + CrR * (1 + CΦ)) * (mZero K K' β ν).2.2.2.1 ^ DR) *
            (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg) := by gcongr
      _ = B₀ * ((mZero K K' β ν).2.2.2.1 ^ DR * (mZero K K' β ν).2.2.2.1 ^ Dg) := by
            rw [hB₀]; ring
      _ = B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) := by rw [h3]
  have ha_pow_mono : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q →
      (mZero K K' β ν).2.2.2.1 ^ p ≤ (mZero K K' β ν).2.2.2.1 ^ q := fun _ hpq =>
    Real.rpow_le_rpow_of_exponent_le ha_ge1 hpq
  have ha_Dout_ge1 : 1 ≤ (mZero K K' β ν).2.2.2.1 ^ Dout := Real.one_le_rpow ha_ge1 hDout0
  -- Tail domination for `Mtail` (`Y₁` contribution): `(8 Cr + Cr + 1) * CH * a^DH ≤ Ps / 2`
  have hY1_pre : (8 * Cr + Cr + 1) * CH * (mZero K K' β ν).2.2.2.1 ^ DH ≤ Ps / 2 := by
    have h1 := hLY1 L hL_Y1
    have h2 : (mZero K K' β ν).2.2.2.1 ^ DH ≤ (3 * L) ^ DH :=
      Real.rpow_le_rpow ha.le ha3L hDH
    rw [hPsL]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have hY1_strip_le : 4 * Cr * Ps ^ 3 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H)) ≤
      1 / Ps := by
    have h1 : 4 * Cr * CH * (mZero K K' β ν).2.2.2.1 ^ DH ≤ Ps / 2 := by
      have : 4 * Cr * CH ≤ (8 * Cr + Cr + 1) * CH :=
        mul_le_mul_of_nonneg_right (by linarith) hCH
      exact (mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ha.le _)).trans hY1_pre
    have hpow : Ps * Ps ^ 3 * Ps ^ (-H) ≤ 1 / Ps := by
      have heq : Ps * Ps ^ 3 * Ps ^ (-H) = Ps ^ (1 + 3 + -H) := by
        rw [Real.rpow_add hPs0, Real.rpow_add hPs0, Real.rpow_one,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hinvPs : (1 : ℝ) / Ps = Ps ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
      rw [heq, hinvPs]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith)
    calc 4 * Cr * Ps ^ 3 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H))
        = (4 * Cr * CH * (mZero K K' β ν).2.2.2.1 ^ DH) * (Ps ^ 3 * Ps ^ (-H)) := by ring
      _ ≤ (Ps / 2) * (Ps ^ 3 * Ps ^ (-H)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Ps * Ps ^ 3 * Ps ^ (-H)) / 2 := by ring
      _ ≤ (1 / Ps) / 2 := div_le_div_of_nonneg_right hpow (by norm_num)
      _ ≤ 1 / Ps := by linarith [show (0 : ℝ) ≤ 1 / Ps by positivity]
  have hY1_mass_le : 8 * Cr * Ps ^ 5 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H)) ≤ 1 := by
    have h1 : 8 * Cr * CH * (mZero K K' β ν).2.2.2.1 ^ DH ≤ Ps / 2 := by
      have : 8 * Cr * CH ≤ (8 * Cr + Cr + 1) * CH :=
        mul_le_mul_of_nonneg_right (by linarith) hCH
      exact (mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ha.le _)).trans hY1_pre
    have hpow : Ps * Ps ^ 5 * Ps ^ (-H) ≤ 1 := by
      have heq : Ps * Ps ^ 5 * Ps ^ (-H) = Ps ^ (1 + 5 + -H) := by
        rw [Real.rpow_add hPs0, Real.rpow_add hPs0, Real.rpow_one,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc Ps * Ps ^ 5 * Ps ^ (-H) = Ps ^ (1 + 5 + -H) := heq
        _ ≤ Ps ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith)
        _ = 1 := Real.rpow_zero Ps
    calc 8 * Cr * Ps ^ 5 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H))
        = (8 * Cr * CH * (mZero K K' β ν).2.2.2.1 ^ DH) * (Ps ^ 5 * Ps ^ (-H)) := by ring
      _ ≤ (Ps / 2) * (Ps ^ 5 * Ps ^ (-H)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Ps * Ps ^ 5 * Ps ^ (-H)) / 2 := by ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hpow (by norm_num)
      _ ≤ 1 := by norm_num
  have hY1_tail_le : (Cr + 1) * Ps ^ 3 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H)) ≤
      Ps ^ (-A) / 2 := by
    have h1 : (Cr + 1) * CH * (mZero K K' β ν).2.2.2.1 ^ DH ≤ Ps / 2 := by
      have : (Cr + 1) * CH ≤ (8 * Cr + Cr + 1) * CH :=
        mul_le_mul_of_nonneg_right (by linarith) hCH
      exact (mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ha.le _)).trans hY1_pre
    have hpow : Ps * Ps ^ 3 * Ps ^ (-H) ≤ Ps ^ (-A) := by
      have heq : Ps * Ps ^ 3 * Ps ^ (-H) = Ps ^ (1 + 3 + -H) := by
        rw [Real.rpow_add hPs0, Real.rpow_add hPs0, Real.rpow_one,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith)
    calc (Cr + 1) * Ps ^ 3 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H))
        = ((Cr + 1) * CH * (mZero K K' β ν).2.2.2.1 ^ DH) * (Ps ^ 3 * Ps ^ (-H)) := by ring
      _ ≤ (Ps / 2) * (Ps ^ 3 * Ps ^ (-H)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Ps * Ps ^ 3 * Ps ^ (-H)) / 2 := by ring
      _ ≤ Ps ^ (-A) / 2 := div_le_div_of_nonneg_right hpow (by norm_num)
  have hY0_tail_le : 168000 * (Z + 1) *
      (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
        (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) / Ps * Real.exp (-(Ps / 48)) ≤
      Ps ^ (-A) / 2 := by
    have h1 := hLY0 L hL_Y0
    have h2 : (mZero K K' β ν).2.2.2.1 ^ (DR + Dg + 1) ≤ (3 * L) ^ (DR + Dg + 1) :=
      Real.rpow_le_rpow ha.le ha3L (by positivity)
    have h3 : (mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) =
        (mZero K K' β ν).2.2.2.1 ^ (DR + Dg + 1) := by
      rw [Real.rpow_add ha (DR + Dg) 1, Real.rpow_one, mul_comm]
    have hPsA : Real.exp (-(A * L)) = Ps ^ (-A) := by
      rw [hPsL, Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]; congr 1; ring
    have hdiv1 : 168000 * (Z + 1) *
        (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
          (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) / Ps ≤
        168000 * (Z + 1) *
        (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
          (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) :=
      div_le_self (by positivity) hPs1
    calc 168000 * (Z + 1) *
          (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
            (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) / Ps * Real.exp (-(Ps / 48))
        ≤ 168000 * (Z + 1) *
          (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
            (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) * Real.exp (-(Ps / 48)) :=
          mul_le_mul_of_nonneg_right hdiv1 (Real.exp_pos _).le
      _ ≤ 168000 * ((KW + 1) * (mZero K K' β ν).2.2.2.1) *
          (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) * Real.exp (-(Ps / 48)) := by gcongr
      _ = 168000 * (KW + 1) * B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg + 1) *
            Real.exp (-(Real.exp L / 48)) := by rw [← hPsL, ← h3]; ring
      _ ≤ 168000 * (KW + 1) * B₀ * (3 * L) ^ (DR + Dg + 1) * Real.exp (-(Real.exp L / 48)) := by
            gcongr
      _ ≤ Real.exp (-(A * L)) / 2 := h1
      _ = Ps ^ (-A) / 2 := by rw [hPsA]
  -- Assemble all four assertions of Lemma `driftsourcev4:fuel`
  have ha_pow1 : (mZero K K' β ν).2.2.2.1 ^ Dg ≤ (mZero K K' β ν).2.2.2.1 ^ Dout :=
    ha_pow_mono hDg (by rw [hDout]; linarith)
  have ha_pow2 : (mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) ≤
      (mZero K K' β ν).2.2.2.1 ^ Dout := by
    have heq : (mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) =
        (mZero K K' β ν).2.2.2.1 ^ (1 + (DR + Dg)) := by
      rw [Real.rpow_add ha 1 (DR + Dg), Real.rpow_one]
    rw [heq]
    exact ha_pow_mono (by positivity) (by rw [hDout]; linarith)
  have ha_pow3 : (mZero K K' β ν).2.2.2.1 ^ 2 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) ≤
      (mZero K K' β ν).2.2.2.1 ^ Dout := by
    have heq : (mZero K K' β ν).2.2.2.1 ^ 2 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg) =
        (mZero K K' β ν).2.2.2.1 ^ (2 + (DR + Dg)) := by
      rw [Real.rpow_add ha 2 (DR + Dg), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [heq]
    exact ha_pow_mono (by positivity) (by rw [hDout]; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `‖Y‖_X ≤ Cout * a^Dout`
    calc ‖Φ z g_Lp‖ ≤ CΦ * (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg) := hY_L2
      _ ≤ CΦ * Cg * (mZero K K' β ν).2.2.2.1 ^ Dout := by
          rw [mul_assoc]; gcongr
      _ ≤ Cout * (mZero K K' β ν).2.2.2.1 ^ Dout := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha.le _)
          rw [hCout]
          have : 0 ≤ (16128 * (KW + 1) ^ 2 + 4032000 * (KW + 1)) * B₀ + 8 * Cr + 1 := by positivity
          linarith
  · -- (2) `∀ x ∈ obsStrip Ps M, ‖ouRep ha Y x‖ ≤ Cout * a^Dout / Ps`
    intro x hx
    obtain ⟨_, η, hη, rfl⟩ := (mem_obsStrip_iff_eta hPs0).mp hx
    have hη_mem : η ∈ Icc (-(Z + 1)) (Z + 1) := by
      have h1 : M * L ≤ Z := by
        rw [hZd, hKW]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [← hLd] at hη
      exact ⟨by linarith [(abs_le.mp hη).1], by linarith [(abs_le.mp hη).2]⟩
    have h1 := hY_strip η hη_mem
    have h2 : 8064 * (Z + 1) * (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
        (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) ≤
        8064 * (KW + 1) * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout := by
      calc 8064 * (Z + 1) * (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
            (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg))
          ≤ 8064 * ((KW + 1) * (mZero K K' β ν).2.2.2.1) *
            (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by gcongr
        _ = 8064 * (KW + 1) * B₀ *
            ((mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by ring
        _ ≤ 8064 * (KW + 1) * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout := by gcongr
    have h3 : 8064 * (KW + 1) * B₀ + 1 ≤ Cout := by
      rw [hCout]
      have h1' : 0 ≤ CΦ * Cg := by positivity
      have h2' : 0 ≤ 16128 * (KW + 1) ^ 2 * B₀ := by positivity
      have h3' : 0 ≤ 8 * Cr := by positivity
      have h4' : 8064 * (KW + 1) * B₀ ≤ 4032000 * (KW + 1) * B₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) hB₀0
      linarith
    calc ‖ouRep ha (Φ z g_Lp) (xof Ps innerC0 η)‖
        ≤ 8064 * (Z + 1) * (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
            (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) / Ps +
          4 * Cr * Ps ^ 3 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H)) := h1
      _ ≤ 8064 * (KW + 1) * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout / Ps + 1 / Ps :=
          add_le_add (div_le_div_of_nonneg_right h2 hPs0.le) hY1_strip_le
      _ ≤ (8064 * (KW + 1) * B₀ + 1) * (mZero K K' β ν).2.2.2.1 ^ Dout / Ps := by
          rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hPs0.le; linarith
      _ ≤ Cout * (mZero K K' β ν).2.2.2.1 ^ Dout / Ps := by gcongr
  · -- (3) `∫₀² E |Y| ≤ Cout * a^Dout`
    have hZ1_sq : (Z + 1) ^ 2 ≤ ((KW + 1) * (mZero K K' β ν).2.2.2.1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hZ1_le 2
    have hmid : (16128 * (Z + 1) ^ 2 + 4032000 * (Z + 1)) *
        (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
          (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) ≤
        (16128 * (KW + 1) ^ 2 + 4032000 * (KW + 1)) * B₀ *
          (mZero K K' β ν).2.2.2.1 ^ Dout := by
      have h1 : 16128 * (Z + 1) ^ 2 * (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) ≤
          16128 * (KW + 1) ^ 2 * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout := by
        calc 16128 * (Z + 1) ^ 2 * (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg))
            ≤ 16128 * ((KW + 1) * (mZero K K' β ν).2.2.2.1) ^ 2 *
                (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by gcongr
          _ = 16128 * (KW + 1) ^ 2 * B₀ *
                ((mZero K K' β ν).2.2.2.1 ^ 2 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by ring
          _ ≤ 16128 * (KW + 1) ^ 2 * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout := by gcongr
      have h2 : 4032000 * (Z + 1) * (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) ≤
          4032000 * (KW + 1) * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout := by
        calc 4032000 * (Z + 1) * (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg))
            ≤ 4032000 * ((KW + 1) * (mZero K K' β ν).2.2.2.1) *
                (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by gcongr
          _ = 4032000 * (KW + 1) * B₀ *
                ((mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by ring
          _ ≤ 4032000 * (KW + 1) * B₀ * (mZero K K' β ν).2.2.2.1 ^ Dout := by gcongr
      calc (16128 * (Z + 1) ^ 2 + 4032000 * (Z + 1)) *
            (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
              (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg))
          ≤ (16128 * (Z + 1) ^ 2 + 4032000 * (Z + 1)) *
              (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by gcongr
        _ = 16128 * (Z + 1) ^ 2 * (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) +
              4032000 * (Z + 1) * (B₀ * (mZero K K' β ν).2.2.2.1 ^ (DR + Dg)) := by ring
        _ ≤ _ := by linarith
    have hfirst : CΦ * (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg) ≤
        CΦ * Cg * (mZero K K' β ν).2.2.2.1 ^ Dout := by rw [mul_assoc]; gcongr
    have hlast : (1 : ℝ) ≤ (8 * Cr + 1) * (mZero K K' β ν).2.2.2.1 ^ Dout := by
      have : 1 * 1 ≤ (8 * Cr + 1) * (mZero K K' β ν).2.2.2.1 ^ Dout :=
        mul_le_mul (by linarith) ha_Dout_ge1 zero_le_one (by linarith)
      linarith
    calc ∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha (Φ z g_Lp) x‖
        ≤ CΦ * (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg) +
            (16128 * (Z + 1) ^ 2 + 4032000 * (Z + 1)) *
              (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
                (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) +
            8 * Cr * Ps ^ 5 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H)) := hY_mass
      _ ≤ CΦ * Cg * (mZero K K' β ν).2.2.2.1 ^ Dout +
            (16128 * (KW + 1) ^ 2 + 4032000 * (KW + 1)) * B₀ *
              (mZero K K' β ν).2.2.2.1 ^ Dout +
            (8 * Cr + 1) * (mZero K K' β ν).2.2.2.1 ^ Dout := by
            linarith [hY1_mass_le]
      _ = Cout * (mZero K K' β ν).2.2.2.1 ^ Dout := by rw [hCout]; ring
  · -- (4) `∀ x ≥ 2, ‖ouRep ha Y x‖ ≤ Ps ^ (-A) * (1 + x)^2`
    intro x hx
    calc ‖ouRep ha (Φ z g_Lp) x‖
        ≤ (168000 * (Z + 1) *
            (2 * (1 + CrR * (mZero K K' β ν).2.2.2.1 ^ DR * (1 + CΦ)) *
              (Cg * (mZero K K' β ν).2.2.2.1 ^ Dg)) / Ps * Real.exp (-(Ps / 48)) +
            (Cr + 1) * Ps ^ 3 * (CH * (mZero K K' β ν).2.2.2.1 ^ DH * Ps ^ (-H))) *
          (1 + x) ^ 2 := hY_hottail x hx
      _ ≤ (Ps ^ (-A) / 2 + Ps ^ (-A) / 2) * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right (add_le_add hY0_tail_le hY1_tail_le) (sq_nonneg _)
      _ = Ps ^ (-A) * (1 + x) ^ 2 := by ring

end FuelFamily

end ThermoBlowup.Wave2

