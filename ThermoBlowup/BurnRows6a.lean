/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 6a: Prepared Rows on the Polynomial Transition Band (`preinterv4:transition`)

This file proves **Theorem `preinterv4:transition`** (paper lines 13933–13958) for the constructed
family (`hF : ColdFamily K K'`), completing the entire `preinterv4` suite (joining
`preinterv4:ambient` in `BurnRows6a2.lean` and `preinterv4:pin` + `preinterv4:sector` in
`BurnRows6a3.lean`).

## Architecture

1. **Section 1 (`TransAmpCore`)**:
   * `phi_conjRep_point_bound`: pointwise bound `‖conjRep ha (Φ z f) x‖ ≤ 64 ‖z‖^{-3/4} ‖f‖`
     on `(thermalData ha).Good z` (exact analogue of `SpecChain5.kOp_point_bound` for `Φ z`).
   * `l2_on_subinterval_le`: for `w ∈ formDomain ha` and `[x₀, x₁] ⊆ (0, 1 + 1/(2a)]`,
     `∫_{x₀}^{x₁} ‖ouRep ha w x‖² ≤ 3 P ‖w‖²` (canceling `1/√P` in `‖R z g‖ ≤ N(a)/√P`!).
   * `ode_bootstrap_clean`: clean polynomial wrapper around `BurnRows6a1.ode_l2_interval_bootstrap`
     for `h = c_h / a` with `c_h = 1 / (64 (4 A_* + 2))`.
   * `trans_core_and_adj_amp_at`: pointwise core + cold/hot adjoining amplitude bound
     `‖ouRep ha (R z g).1 x‖, ‖ouRep ha (R z g).2 x‖ ≤ C_amp a^{D_N + 6}` on
     `[x(-Z) - h_end, x(Z) + h_end]`:
     - Core `[x(-Z), x(Z)]`: Schur elimination (`prepared_elim_eq_sector`) + `kOp_point_bound` +
       `phi_conjRep_point_bound` + `burntransitionv4_scalar_family` + `TransRedW3` inverse.
     - Cold adjoining `[x(-Z) - h_end, x(-Z)]`: `ode_bootstrap_clean` on `v` first (using
       `E ≤ P_s^{-40}`, `F ≤ 1`, coarse `‖u‖ ≤ M_c P^8`), then on `u` (using `E, F ≤ 1` and `v`).
     - Hot adjoining `[x(Z), x(Z) + h_end]`: `u` via `preinter_step2_sector` (`‖u‖ ≤ M_bar P^{-H-2}`),
       then `ode_bootstrap_clean` on `v` (using `E ≤ 4 P²`, `F ≤ 1`).
2. **Section 2 (`PreInterTransFamily`)**:
   * `preinterv4_transition_family` (**Theorem `preinterv4:transition`**):
     - feeds `trans_core_and_adj_amp_at` + `SpecChain6.interresv4_theorem_family` into
       `BurnRows6a2.pre_pin_core_point` + `pre_pin_profile_family` on the wider transition strip
       `Re z ≥ -c_strip a`, `M_w a ≤ ‖z‖ ≤ 4 A_* a²`;
     - subtracts the central contribution via `BurnRows3.prelowv4_theorem_family` +
       `BurnRows6a3.cauchyRes_pinProj_out_bounds` to obtain unprojected, centrally reduced (`Q_c g`),
       and filtered `(W_z, k_z, v_z)` bounds;
     - applies Banach-valued Cauchy differentiation (`BurnRows4.filtered_cauchy_deriv_bounds` +
       `BurnRows5b.closedBall_subset_transOpen` + `trans_cauchy_factor_le`) to establish
       `‖∂_z^j W_z‖_{Y₀} + |∂_z^j k_z| + |∂_z^j v_z| ≤ N(a) / (P R^j)` for `j = 0, 1, 2` on
       `Re z ≥ -(c_strip / 2) a`, `B a ≤ ‖z‖ ≤ A_* a²`.
-/
import ThermoBlowup.BurnRows6a3
import ThermoBlowup.BurnRows5b
import ThermoBlowup.SpecChain6

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat Interval

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.AgmonScalar ThermoBlowup.SectorFrame ThermoBlowup.GreenIdent
  ThermoBlowup.SpecChain ThermoBlowup.R10

/-! ### Section 1: Transition core and `c/a`-adjoining amplitude bounds -/

section TransAmpCore

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Pointwise bound on `conjRep ha (Φ z g) x` on `(thermalData ha).Good z`:
exact companion to `SpecChain5.kOp_point_bound` for `Φ z` itself. -/
lemma phi_conjRep_point_bound (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (_hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hΓ : (thermalData ha).Good z)
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (g : 𝓗) :
    Φ z g ∈ formDomain ha ∧
    ∀ x, 0 ≤ x → ‖conjRep ha (Φ z g) x‖ ≤ 64 * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖g‖ := by
  have hRpos : 0 < ‖z‖ := hΓ.pos
  have hμa : Pr.μ ≤ a := by linarith only [hμ1, ha1]
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by
    show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let D : ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := hμa }
  have hD : D.Good z := hΓ
  have hΦeq : Φ z = D.inv z := by
    refine ContinuousLinearMap.ext fun f => ?_
    let u1 : ouDomain ha := ⟨Φ z f, HΦ.mem z hzΦ f⟩
    let u2 : ouDomain ha := ⟨D.inv z f, ScalarData.inv_mem hD f⟩
    have h1 : z • (u1 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1 = f :=
      HΦ.right z hzΦ f
    have h2 : z • (u2 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2 = f :=
      ScalarData.inv_eq hD f
    have hsub : z • ((u1 - u2 : ouDomain ha) : 𝓗) -
        commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u1 - u2) = 0 := by
      rw [commonOp_sub, Submodule.coe_sub, smul_sub]
      calc (z • (u1 : 𝓗) - z • (u2 : 𝓗)) -
            (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1 -
              commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2)
          = (z • (u1 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u1) -
              (z • (u2 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u2) := by
            abel
        _ = 0 := by rw [h1, h2, sub_self]
    exact sub_eq_zero.mp (ScalarData.inj hD (u1 - u2) hsub)
  have hR34_4 := rpow_neg_three_fourths_pow_four hRpos
  refine ⟨mem_formDomain_of_ouDomain ha ⟨Φ z g, HΦ.mem z hzΦ g⟩, fun x hx => ?_⟩
  rw [hΦeq]
  obtain ⟨hk4, hrep, -, -⟩ := ScalarData.row_spec hD hx
  rw [hrep g]
  have hk64 : ‖D.row z x‖ ≤ 64 * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
    have h4 : ‖D.row z x‖ ^ 4 ≤ (64 * ‖z‖ ^ (-(3 / 4 : ℝ))) ^ 4 := by
      rw [mul_pow, hR34_4]
      refine hk4.trans (le_of_eq ?_)
      ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk64 (norm_nonneg g))

/-- Gaussian `L²` weight lower bound on `[x₀, x₁] ⊆ (0, 1 + 1/(2a)]`:
`∫_{x₀}^{x₁} ‖ouRep ha w x‖² ≤ 3 P ‖w‖²`. -/
lemma l2_on_subinterval_le (ha : 0 < a) (ha1 : 1 ≤ a) {P x₀ x₁ : ℝ}
    (hP0 : 0 < P) (hP_exp : Real.exp (a / 2) ≤ P)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁) (hx₁ : x₁ ≤ 1 + 1 / (2 * a))
    {w : 𝓗} (hw : w ∈ formDomain ha) :
    ∫ x in x₀..x₁, ‖ouRep ha w x‖ ^ 2 ≤ 3 * P * ‖w‖ ^ 2 := by
  have hsub : Ioc x₀ x₁ ⊆ Ioi (0 : ℝ) := fun x hxm => lt_of_lt_of_le hx₀ hxm.1.le
  have hwc : ContinuousOn (fun x => ‖ouRep ha w x‖ ^ 2) (Icc x₀ x₁) :=
    ((ouRep_spec ha hw).1.mono (show Icc x₀ x₁ ⊆ Ici (0 : ℝ) from fun x hxm => (hx₀.trans_le hxm.1).le)).norm.pow 2
  have hI_loc : IntegrableOn (fun x => ‖ouRep ha w x‖ ^ 2) (Ioc x₀ x₁) :=
    (hwc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hI_w : IntegrableOn (fun x => ouW a x * ‖ouRep ha w x‖ ^ 2) (Ioi 0) :=
    integrableOn_sq_of_memLp ha ((Lp.memLp w).ae_eq (ouRep_spec ha hw).2.1)
  have hpt : ∀ x ∈ Ioc x₀ x₁,
      ‖ouRep ha w x‖ ^ 2 ≤ (3 * P) * (ouW a x * ‖ouRep ha w x‖ ^ 2) := fun x hxm => by
    have hx_pos : 0 ≤ x := (hx₀.trans_le hxm.1.le).le
    have hx_le : x ≤ 1 + 1 / (2 * a) := hxm.2.trans hx₁
    have hxsq : a * x ^ 2 / 2 ≤ a / 2 + 1 := by
      have h1 : x ^ 2 ≤ (1 + 1 / (2 * a)) ^ 2 := pow_le_pow_left₀ hx_pos hx_le 2
      have h2 : a * (1 + 1 / (2 * a)) ^ 2 / 2 = a / 2 + 1 / 2 + 1 / (8 * a) := by
        field_simp [ha.ne']; ring
      have h3 : 1 / (8 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
      nlinarith only [h1, h2, h3, ha]
    have hou_lo : Real.exp (-1) * Real.exp (-(a / 2)) ≤ ouW a x := by
      unfold ouW
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hxsq])
    have hexp_P : P⁻¹ ≤ Real.exp (-(a / 2)) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hP_exp
    have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h1_le : 1 ≤ 3 * P * ouW a x := by
      have hinv : 1 ≤ 3 * Real.exp (-1) := by
        rw [Real.exp_neg]
        have := mul_le_mul_of_nonneg_right he1 (inv_nonneg.mpr (Real.exp_pos 1).le)
        rwa [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at this
      calc (1 : ℝ) = 1 * (P * P⁻¹) := by field_simp [hP0.ne']
        _ ≤ (3 * Real.exp (-1)) * (P * Real.exp (-(a / 2))) :=
            mul_le_mul hinv (mul_le_mul_of_nonneg_left hexp_P hP0.le) (by positivity) (by positivity)
        _ = 3 * P * (Real.exp (-1) * Real.exp (-(a / 2))) := by ring
        _ ≤ 3 * P * ouW a x := mul_le_mul_of_nonneg_left hou_lo (by positivity)
    calc ‖ouRep ha w x‖ ^ 2 = 1 * ‖ouRep ha w x‖ ^ 2 := (one_mul _).symm
      _ ≤ (3 * P * ouW a x) * ‖ouRep ha w x‖ ^ 2 := mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
      _ = (3 * P) * (ouW a x * ‖ouRep ha w x‖ ^ 2) := by ring
  have hnorm_eq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha w x‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 := norm_sq_eq_integral_ouRep ha hw
    rw [integral_ouMeasure_real] at h1
    exact h1.symm
  rw [intervalIntegral.integral_of_le hx]
  calc ∫ x in Ioc x₀ x₁, ‖ouRep ha w x‖ ^ 2
      ≤ ∫ x in Ioc x₀ x₁, (3 * P) * (ouW a x * ‖ouRep ha w x‖ ^ 2) :=
        setIntegral_mono_on hI_loc ((hI_w.mono_set hsub).const_mul _) measurableSet_Ioc hpt
    _ = (3 * P) * ∫ x in Ioc x₀ x₁, ouW a x * ‖ouRep ha w x‖ ^ 2 := integral_const_mul _ _
    _ ≤ (3 * P) * ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha w x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hI_w (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
            (Eventually.of_forall hsub)) (by positivity)
    _ = 3 * P * ‖w‖ ^ 2 := by rw [hnorm_eq]

/-- Clean polynomial wrapper around `BurnRows6a1.ode_l2_interval_bootstrap` for intervals of length
`h = c_h / a` with `c_h = 1 / (64 * (4 * Astar + 2))` and `B₁ ≤ 4 a`, `B₂ ≤ (8 Astar + 4) a²`:
gives `‖w x‖ ≤ (75 / √c_h + 3) * L_amp * a + M_f` whenever `∫_{x₀}^{x₁} ‖w‖² ≤ 3 L_amp²`. -/
lemma ode_bootstrap_clean {a Astar x₀ x₁ B₁ B₂ M_f L_amp : ℝ}
    {w w' w'' : ℝ → ℂ}
    (ha1 : 1 ≤ a) (hAstar : 0 < Astar)
    (hB10 : 0 ≤ B₁) (hB20 : 0 ≤ B₂) (hMf0 : 0 ≤ M_f) (hL0 : 0 ≤ L_amp)
    (hB1 : B₁ ≤ 4 * a) (hB2 : B₂ ≤ (8 * Astar + 4) * a ^ 2)
    (hlen : x₁ - x₀ = 1 / (64 * (4 * Astar + 2)) / a)
    (hwc : ContinuousOn w (Icc x₀ x₁)) (hw'c : ContinuousOn w' (Icc x₀ x₁))
    (hwd : ∀ x ∈ Icc x₀ x₁, HasDerivAt w (w' x) x)
    (hw'd : ∀ x ∈ Ioo x₀ x₁, HasDerivAt w' (w'' x) x)
    (hode : ∀ x ∈ Ioo x₀ x₁, ‖w'' x‖ ≤ B₁ * ‖w' x‖ + B₂ * ‖w x‖ + M_f)
    (hint : ∫ x in x₀..x₁, ‖w x‖ ^ 2 ≤ 3 * L_amp ^ 2) :
    ∀ x ∈ Icc x₀ x₁,
      ‖w x‖ ≤ (75 / Real.sqrt (1 / (64 * (4 * Astar + 2))) + 3) * L_amp * a + M_f := by
  have ha : 0 < a := by linarith only [ha1]
  let c_h : ℝ := 1 / (64 * (4 * Astar + 2))
  have hch0 : 0 < c_h := by dsimp only [c_h]; positivity
  have hch1 : c_h ≤ 1 / 128 := by
    dsimp only [c_h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hAstar]
  have hh_eq : x₁ - x₀ = c_h / a := hlen
  have hh0 : 0 < c_h / a := div_pos hch0 ha
  have hx : x₀ < x₁ := by linarith only [hh_eq, hh0]
  have hB2h : B₂ * (c_h / a) ≤ a / 32 := by
    have h1 : (8 * Astar + 4) * a ^ 2 * (c_h / a) = a / 32 := by
      dsimp only [c_h]; field_simp [ha.ne', (show 4 * Astar + 2 ≠ 0 by linarith only [hAstar])]; ring
    calc B₂ * (c_h / a) ≤ ((8 * Astar + 4) * a ^ 2) * (c_h / a) :=
          mul_le_mul_of_nonneg_right hB2 hh0.le
      _ = a / 32 := h1
  have hsm : 2 * (x₁ - x₀) * (B₁ + B₂ * (x₁ - x₀)) ≤ 1 / 2 := by
    rw [hh_eq]
    have h1 : B₁ + B₂ * (c_h / a) ≤ 5 * a := by linarith only [hB1, hB2h, ha]
    have h2 : 2 * (c_h / a) ≤ 1 / (64 * a) := by
      rw [mul_div_assoc', div_le_div_iff₀ ha (by positivity)]
      have : 128 * c_h ≤ 1 := by linarith only [hch1]
      nlinarith only [this, ha]
    calc 2 * (c_h / a) * (B₁ + B₂ * (c_h / a))
        ≤ (1 / (64 * a)) * (5 * a) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 5 / 64 := by field_simp [ha.ne']
      _ ≤ 1 / 2 := by norm_num
  have hboot := ode_l2_interval_bootstrap hx hB10 hB20 hMf0 (by positivity)
    hwc hw'c hwd hw'd hode hsm hint
  intro x hxm
  have hwx := (hboot x hxm).2
  rw [hh_eq] at hwx
  have hsq3 : Real.sqrt (3 * (3 * L_amp ^ 2)) = 3 * L_amp := by
    rw [show 3 * (3 * L_amp ^ 2) = (3 * L_amp) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsh_eq : Real.sqrt (c_h / a) = Real.sqrt c_h / Real.sqrt a := Real.sqrt_div hch0.le a
  have hsh0 : 0 < Real.sqrt (c_h / a) := Real.sqrt_pos.mpr hh0
  have hsch0 : 0 < Real.sqrt c_h := Real.sqrt_pos.mpr hch0
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsa_le_a : Real.sqrt a ≤ a := by
    rw [Real.sqrt_le_left ha.le]; nlinarith only [ha1]
  have hsch1 : Real.sqrt c_h ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hch1])
  have ht1 : Real.sqrt (3 * (3 * L_amp ^ 2) / (c_h / a)) ≤ (3 / Real.sqrt c_h) * L_amp * a := by
    rw [Real.sqrt_div (by positivity), hsq3, hsh_eq]
    calc 3 * L_amp / (Real.sqrt c_h / Real.sqrt a)
        = (3 / Real.sqrt c_h) * L_amp * Real.sqrt a := by field_simp [hsch0.ne', hsa0.ne']
      _ ≤ (3 / Real.sqrt c_h) * L_amp * a :=
          mul_le_mul_of_nonneg_left hsa_le_a (by positivity)
  have ht2 : (c_h / a) * (2 * (12 / ((c_h / a) * Real.sqrt (c_h / a)) +
        2 * B₂ * Real.sqrt (c_h / a)) * Real.sqrt (3 * (3 * L_amp ^ 2))) ≤
      (72 / Real.sqrt c_h + 3) * L_amp * a := by
    rw [hsq3]
    have hfac : (c_h / a) * (2 * (12 / ((c_h / a) * Real.sqrt (c_h / a)) +
          2 * B₂ * Real.sqrt (c_h / a))) =
        24 / Real.sqrt (c_h / a) + 4 * (B₂ * (c_h / a)) * Real.sqrt (c_h / a) := by
      field_simp [hh0.ne', hsh0.ne']; ring
    have ha_div_sa : a / Real.sqrt a = Real.sqrt a := by
      rw [div_eq_iff hsa0.ne', Real.mul_self_sqrt ha.le]
    have hfac_le : 24 / Real.sqrt (c_h / a) + 4 * (B₂ * (c_h / a)) * Real.sqrt (c_h / a) ≤
        (24 / Real.sqrt c_h + 1) * a := by
      rw [hsh_eq]
      have hp1 : 24 / (Real.sqrt c_h / Real.sqrt a) ≤ (24 / Real.sqrt c_h) * a := by
        calc 24 / (Real.sqrt c_h / Real.sqrt a)
            = (24 / Real.sqrt c_h) * Real.sqrt a := by field_simp [hsch0.ne', hsa0.ne']
          _ ≤ (24 / Real.sqrt c_h) * a := mul_le_mul_of_nonneg_left hsa_le_a (by positivity)
      have hp2 : 4 * (B₂ * (c_h / a)) * (Real.sqrt c_h / Real.sqrt a) ≤ a := by
        calc 4 * (B₂ * (c_h / a)) * (Real.sqrt c_h / Real.sqrt a)
            ≤ 4 * (a / 32) * (1 / Real.sqrt a) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB2h (by norm_num))
                (div_le_div_of_nonneg_right hsch1 hsa0.le) (by positivity) (by positivity)
          _ = (1 / 8) * (a / Real.sqrt a) := by ring
          _ = (1 / 8) * Real.sqrt a := by rw [ha_div_sa]
          _ ≤ 1 * a := mul_le_mul (by norm_num) hsa_le_a hsa0.le zero_le_one
          _ = a := one_mul a
      linarith only [hp1, hp2, show (24 / Real.sqrt c_h + 1) * a = (24 / Real.sqrt c_h) * a + a by ring]
    calc (c_h / a) * (2 * (12 / ((c_h / a) * Real.sqrt (c_h / a)) +
            2 * B₂ * Real.sqrt (c_h / a)) * (3 * L_amp))
        = ((c_h / a) * (2 * (12 / ((c_h / a) * Real.sqrt (c_h / a)) +
            2 * B₂ * Real.sqrt (c_h / a)))) * (3 * L_amp) := by ring
      _ = (24 / Real.sqrt (c_h / a) + 4 * (B₂ * (c_h / a)) * Real.sqrt (c_h / a)) * (3 * L_amp) := by
          rw [hfac]
      _ ≤ ((24 / Real.sqrt c_h + 1) * a) * (3 * L_amp) :=
          mul_le_mul_of_nonneg_right hfac_le (by positivity)
      _ = (72 / Real.sqrt c_h + 3) * L_amp * a := by ring
  have ht3 : (c_h / a) * (4 * (c_h / a) * M_f) ≤ M_f := by
    have h4 : 4 * (c_h / a) ^ 2 ≤ 1 := by
      have hca : c_h / a ≤ 1 / 4 := (div_le_self hch0.le ha1).trans (by linarith only [hch1])
      nlinarith only [hca, hh0]
    calc (c_h / a) * (4 * (c_h / a) * M_f) = (4 * (c_h / a) ^ 2) * M_f := by ring
      _ ≤ 1 * M_f := mul_le_mul_of_nonneg_right h4 hMf0
      _ = M_f := one_mul M_f
  have hexp : (c_h / a) * (2 * (12 / ((c_h / a) * Real.sqrt (c_h / a)) +
        2 * B₂ * Real.sqrt (c_h / a)) * Real.sqrt (3 * (3 * L_amp ^ 2)) + 4 * (c_h / a) * M_f) =
      (c_h / a) * (2 * (12 / ((c_h / a) * Real.sqrt (c_h / a)) +
        2 * B₂ * Real.sqrt (c_h / a)) * Real.sqrt (3 * (3 * L_amp ^ 2))) +
      (c_h / a) * (4 * (c_h / a) * M_f) := by ring
  rw [hexp] at hwx
  linarith only [hwx, ht1, ht2, ht3,
    show (75 / Real.sqrt c_h + 3) * L_amp * a + M_f =
      (3 / Real.sqrt c_h) * L_amp * a + (72 / Real.sqrt c_h + 3) * L_amp * a + M_f by ring]

set_option maxHeartbeats 1600000 in
/-- **Pointwise core + `c/a`-adjoining local amplitude on the wider transition strip**:
combining `prepared_elim_eq_sector` + `kOp_point_bound` + `phi_conjRep_point_bound` +
`burntransitionv4_scalar` + `TransRedW3` on `[x(-Z), x(Z)]` with `ode_bootstrap_clean` on
`[x(-Z) - h_end, x(-Z)]` and `[x(Z), x(Z) + h_end]`. -/
theorem trans_core_and_adj_amp_at (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {P Ps s Z Astar H J Kg C_N D_N C_ir C_sc C_inv : ℝ} {z : ℂ}
    (hP_eq : P = Pstar a)
    (hP12 : (10 : ℝ) ^ 12 ≤ P) (hPs12 : (10 : ℝ) ^ 12 ≤ Ps)
    (hP_Ps1 : P ≤ 2 * Ps) (hP_Ps2 : Ps ≤ 2 * P)
    (hP_exp : Real.exp (a / 2) ≤ P) (haP : a ≤ P / 1000)
    (hAstar : 0 < Astar) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J)
    (hCN0 : 0 ≤ C_N) (_hDN0 : 0 ≤ D_N) (hCir0 : 0 ≤ C_ir) (hCsc0 : 0 ≤ C_sc) (hCinv0 : 0 ≤ C_inv)
    (hΓ : (thermalData ha).Good z)
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (huS : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hinvS : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ C_inv * a ^ 2)
    (hR_norm : ‖R z‖ ≤ 2 * C_ir * (a + 1) ^ 3)
    (hz10a : 10 * a ≤ ‖z‖) (hzhi : ‖z‖ ≤ 4 * Astar * a ^ 2)
    (hzsec : -(11 / 20 * ‖z‖) ≤ z.re) (hzP : ‖z‖ ≤ P) (hzre : -(P / 4) ≤ z.re)
    (hZ10 : 10 ≤ Z)
    (hs1 : 1 ≤ s) (hs_Kg : xof P innerC0 (Kg * Real.log P) ≤ s)
    (hs_xh : s + 1 / P ≤ xof Ps innerC0 Z) (hxh_74 : xof Ps innerC0 Z + 1 / P ≤ 7 / 4)
    (hxc_lo : 3 / 4 ≤ xof Ps innerC0 (-Z)) (_hxh_hi : xof Ps innerC0 Z ≤ 5 / 4)
    (hxc_g : 1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z))
    (hxh_adj : xof Ps innerC0 Z + 1 / (4 * a) ≤ 1 + 1 / (2 * a))
    (hxc_adj : 1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z) - 1 / (4 * a))
    (hE_glob : ∀ x > 0, Pr.E x ≤ 4 * P ^ 2)
    (hF_glob : ∀ x > 0, Pr.F x ≤ 16 * P ^ 3)
    (hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2)
    (hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))))
    (hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20))
    (hE_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(40 : ℝ)))
    (hcold_EF : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - 1 / (4 * a)) (xof Ps innerC0 (-Z)),
      Pr.E x ≤ 1 ∧ Pr.F x ≤ 1)
    (hhot_EF : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + 1 / (4 * a)),
      Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1)
    (hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (xof Ps innerC0 Z - 1 / P - s))) ≤ P ^ (-H - 20))
    (hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20))
    (hRtot_i : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0))
    (hRtot : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x ≤ 3 * Ps)
    (hr_out : ∀ x, 0 < x → x ∉ Ico (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) → ν⁻¹ * Pr.F x ≤ 1)
    (hlocr : ∀ h' : 𝓗, ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h')) x‖ +
      ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h'))) x‖ ≤ C_sc * a ^ 3 * ‖h'‖)
    {g : 𝓗 × 𝓗} (hg : R10.PreparedLow P H J Kg (C_N * a ^ D_N) g) :
    let c_h := 1 / (64 * (4 * Astar + 2))
    let C_amb := 16 * C_ir * C_N
    let C_ord := C_amb + C_N
    let C_mc := 20 * C_ord
    let C_bar := 4001 * C_mc + 4000 * (4 : ℝ) ^ J * C_N
    let K_b := (75 / Real.sqrt c_h + 3) * C_amb
    let C_vc := K_b + 2 * C_mc + C_N
    let C_uc := K_b + 2 * C_vc + 2 * C_N
    let C_vh := K_b + 8 * C_bar + C_N
    let C_core := (896 + 8000 * C_sc * C_inv) * C_N
    let C_amp := max (max C_uc C_vc) (max C_vh (max C_core C_bar))
    ‖R z g‖ ≤ C_amb * a ^ (D_N + 3) / Real.sqrt P ∧
    ∀ x ∈ Icc (xof Ps innerC0 (-Z) - c_h / a) (xof Ps innerC0 Z + c_h / a),
      ‖ouRep ha (R z g).1 x‖ ≤ C_amp * a ^ (D_N + 6) ∧
      ‖ouRep ha (R z g).2 x‖ ≤ C_amp * a ^ (D_N + 6) := by
  intro c_h C_amb C_ord C_mc C_bar K_b C_vc C_uc C_vh C_core C_amp
  have hP0 : 0 < P := by linarith only [hP12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs0 : 0 < Ps := by linarith only [hPs12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  have hRpos : 0 < ‖z‖ := by linarith only [hz10a, ha]
  have hR1 : 1 ≤ ‖z‖ := by linarith only [hz10a, ha1]
  have hsqP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hsqP1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP1
  have hch0 : 0 < c_h := by dsimp only [c_h]; positivity
  have hch14 : c_h / a ≤ 1 / (4 * a) := by
    have hch128 : c_h ≤ 1 / 4 := by
      dsimp only [c_h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hAstar]
    rw [div_le_div_iff₀ ha (by positivity)]; nlinarith only [hch128, ha]
  have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    exact (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  let N_g : ℝ := C_N * a ^ D_N
  have hNg0 : 0 ≤ N_g := by dsimp only [N_g]; positivity
  have hpow_le : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → a ^ e₁ ≤ a ^ e₂ := fun h =>
    Real.rpow_le_rpow_of_exponent_le ha1 h
  have ha_pow_add : ∀ k : ℕ, a ^ D_N * a ^ k = a ^ (D_N + (k : ℝ)) := fun k => by
    rw [Real.rpow_add ha, Real.rpow_natCast]
  have hC_amb0 : 0 ≤ C_amb := by dsimp only [C_amb]; positivity
  have hC_ord0 : 0 ≤ C_ord := by dsimp only [C_ord]; linarith only [hC_amb0, hCN0]
  have hC_mc0 : 0 ≤ C_mc := by dsimp only [C_mc]; positivity
  have h4J0 : 0 ≤ (4 : ℝ) ^ J := Real.rpow_nonneg (by norm_num) J
  have hC_bar0 : 0 ≤ C_bar := by dsimp only [C_bar]; positivity
  have hK_b0 : 0 ≤ K_b := by dsimp only [K_b]; positivity
  have hC_vc0 : 0 ≤ C_vc := by dsimp only [C_vc]; linarith only [hK_b0, hC_mc0, hCN0]
  have hC_uc0 : 0 ≤ C_uc := by dsimp only [C_uc]; linarith only [hK_b0, hC_vc0, hCN0]
  have hC_vh0 : 0 ≤ C_vh := by dsimp only [C_vh]; linarith only [hK_b0, hC_bar0, hCN0]
  have hC_core0 : 0 ≤ C_core := by dsimp only [C_core]; positivity
  -- 1. Ambient gain `‖R z g‖ ≤ C_amb a^{D_N + 3} / √P`
  have hg_norm : ‖g‖ ≤ N_g / Real.sqrt P := by
    rw [Prod.norm_def]; exact max_le hg.hnorm_fst hg.hnorm_snd
  have hRzg_amb : ‖R z g‖ ≤ C_amb * a ^ (D_N + 3) / Real.sqrt P := by
    have ha13 : (a + 1) ^ 3 ≤ 8 * a ^ 3 := by
      have : a + 1 ≤ 2 * a := by linarith only [ha1]
      calc (a + 1) ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = 8 * a ^ 3 := by ring
    have hR16 : ‖R z‖ ≤ 16 * C_ir * a ^ 3 := by
      calc ‖R z‖ ≤ 2 * C_ir * (a + 1) ^ 3 := hR_norm
        _ ≤ 2 * C_ir * (8 * a ^ 3) := mul_le_mul_of_nonneg_left ha13 (by positivity)
        _ = 16 * C_ir * a ^ 3 := by ring
    calc ‖R z g‖ ≤ ‖R z‖ * ‖g‖ := (R z).le_opNorm g
      _ ≤ (16 * C_ir * a ^ 3) * (C_N * a ^ D_N / Real.sqrt P) :=
          mul_le_mul hR16 hg_norm (norm_nonneg g) (by positivity)
      _ = (16 * C_ir * C_N) * (a ^ D_N * a ^ 3) / Real.sqrt P := by ring
      _ = C_amb * a ^ (D_N + 3) / Real.sqrt P := by
          dsimp only [C_amb]; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← ha_pow_add 3]
  refine ⟨hRzg_amb, ?_⟩
  -- 2. Core local bound on `[x(-Z), x(Z)]` via Schur elimination + `kOp_point_bound` + `phi_conjRep_point_bound`
  let x₁ : ℝ := xof Ps innerC0 (-Z)
  let x₂ : ℝ := xof Ps innerC0 Z
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith only [hxc_lo]
  have hx₁_le_x₂ : x₁ ≤ x₂ := by
    dsimp only [x₁, x₂]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
  have hx₂_le_g : x₂ ≤ 1 + 1 / (2 * a) := by
    have : (0 : ℝ) < 1 / (4 * a) := by positivity
    dsimp only [x₂]; linarith only [hxh_adj, this]
  obtain ⟨hΦn, hΓn, hKn, hΓrow, hKrow, _⟩ :=
    kOp_point_bound Pr ha ha1 hν1 hν2.le hμ0 hμ1 HΓ HΦ hΓ hzΓ hzΦ
  have hΦrow1 := phi_conjRep_point_bound Pr ha ha1 hν1 hν2.le hμ0 hμ1 HΦ hΓ hzΦ g.1
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by linarith only [hμ1, hz10a, ha1]
  let v₀ : 𝓗 := Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1))
  let W_sc : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
  let h_r : 𝓗 := W_sc (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀)
  have helim := prepared_elim_eq_sector Pr ha hν1 hν2.le hν0 hΓ HΓ HΦ HR hzΓ hzΦ hzR huS
    (fun f => frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz f) g
  have hR34_le1 : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
  have hexp_core : ∀ x ∈ Icc (0 : ℝ) (1 + 1 / (2 * a)),
      Real.exp (a * x ^ 2 / 4) ≤ 2 * Real.sqrt P := fun x hx => by
    have h1 : x ^ 2 ≤ (1 + 1 / (2 * a)) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    have h2 : a * (1 + 1 / (2 * a)) ^ 2 / 4 = a / 4 + 1 / 4 + 1 / (16 * a) := by
      field_simp [ha.ne']; ring
    have h3 : 1 / (16 * a) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
    have h4 : a * x ^ 2 / 4 ≤ a / 4 + 1 / 2 := by nlinarith only [h1, h2, h3, ha]
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
      exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le_two hsq
    have hea4 : Real.exp (a / 4) ≤ Real.sqrt P := by
      rw [← Real.sqrt_sq (Real.exp_pos (a / 4)).le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * (a / 4) = a / 2 := by push_cast; ring
      rw [this]; exact Real.sqrt_le_sqrt hP_exp
    calc Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a / 4 + 1 / 2) := Real.exp_le_exp.mpr h4
      _ = Real.exp (1 / 2) * Real.exp (a / 4) := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.sqrt P := mul_le_mul he12 hea4 (Real.exp_pos _).le zero_le_two
  have hΦ_pt : ∀ x ∈ Icc (0 : ℝ) (1 + 1 / (2 * a)), ‖ouRep ha (Φ z g.1) x‖ ≤ 128 * N_g := fun x hx => by
    rw [ouRep_eq_conjRep ha (Φ z g.1) x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 := (hΦrow1.2 x hx.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left hR34_le1 (by norm_num))
      hg.hnorm_fst (norm_nonneg _) (by positivity))
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (Φ z g.1) x‖
        ≤ (2 * Real.sqrt P) * (64 * 1 * (N_g / Real.sqrt P)) :=
          mul_le_mul (hexp_core x hx) h1 (norm_nonneg _) (by positivity)
      _ = 128 * N_g := by field_simp [hsqP0.ne']; ring
  have hmΓ2 : Γ z g.2 ∈ formDomain ha := (hΓrow g.2).1
  have hmΓ1 : Γ z g.1 ∈ formDomain ha := (hΓrow g.1).1
  have hmBΦ : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) ∈ formDomain ha := by
    rw [← frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz g.1]; exact (hKrow g.1).1
  have hv₀_dom : v₀ ∈ formDomain ha :=
    add_mem_formDomain ha hmΓ2 (smul_mem_formDomain ha _ (sub_mem_formDomain' ha hmΓ1 hmBΦ))
  have hv₀_pt : ∀ x ∈ Icc (0 : ℝ) (1 + 1 / (2 * a)), ‖ouRep ha v₀ x‖ ≤ 896 * N_g := fun x hx => by
    have hsubm : Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1) ∈ formDomain ha :=
      sub_mem_formDomain' ha hmΓ1 hmBΦ
    have hsm : ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) ∈ formDomain ha :=
      smul_mem_formDomain ha _ hsubm
    have hv₀_rep : ouRep ha v₀ x = ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) *
        (ouRep ha (Γ z g.1) x - ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x) := by
      dsimp only [v₀]
      rw [ouRep_add_of_mem ha hmΓ2 hsm (add_mem_formDomain ha hmΓ2 hsm) hx.1,
        ouRep_smul_of_mem ha _ hsubm hsm hx.1,
        ouRep_sub_of_mem' ha hmΓ1 hmBΦ hsubm hx.1]
    have hΓ2x : ‖ouRep ha (Γ z g.2) x‖ ≤ 128 * N_g := by
      rw [ouRep_eq_conjRep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 := ((hΓrow g.2).2 x hx.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left hR34_le1 (by norm_num))
        hg.hnorm_snd (norm_nonneg _) (by positivity))
      calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (Γ z g.2) x‖
          ≤ (2 * Real.sqrt P) * (64 * 1 * (N_g / Real.sqrt P)) :=
            mul_le_mul (hexp_core x hx) h1 (norm_nonneg _) (by positivity)
        _ = 128 * N_g := by field_simp [hsqP0.ne']; ring
    have hΓ1x : ‖ouRep ha (Γ z g.1) x‖ ≤ 128 * N_g := by
      rw [ouRep_eq_conjRep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 := ((hΓrow g.1).2 x hx.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left hR34_le1 (by norm_num))
        hg.hnorm_fst (norm_nonneg _) (by positivity))
      calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (Γ z g.1) x‖
          ≤ (2 * Real.sqrt P) * (64 * 1 * (N_g / Real.sqrt P)) :=
            mul_le_mul (hexp_core x hx) h1 (norm_nonneg _) (by positivity)
        _ = 128 * N_g := by field_simp [hsqP0.ne']; ring
    have hBΦx : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x‖ ≤ 256 * N_g := by
      rw [← frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz g.1,
        ouRep_eq_conjRep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 := ((hKrow g.1).2 x hx.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left hR34_le1 (by norm_num))
        hg.hnorm_fst (norm_nonneg _) (by positivity))
      calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (Γ z (g.1 - Pr.ME.op (Φ z g.1))) x‖
          ≤ (2 * Real.sqrt P) * (128 * 1 * (N_g / Real.sqrt P)) :=
            mul_le_mul (hexp_core x hx) h1 (norm_nonneg _) (by positivity)
        _ = 256 * N_g := by field_simp [hsqP0.ne']; ring
    rw [hv₀_rep]
    have htri : ‖ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) *
          (ouRep ha (Γ z g.1) x - ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x)‖ ≤
        ‖ouRep ha (Γ z g.2) x‖ + ‖(ν : ℂ)⁻¹‖ *
          (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    have hsub : ‖(ν : ℂ)⁻¹‖ *
        (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)) x‖) ≤
        2 * (128 * N_g + 256 * N_g) :=
      mul_le_mul hνi (add_le_add hΓ1x hBΦx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
    linarith only [htri, hΓ2x, hsub]
  -- Weighted reaction norm `‖√r v₀‖ ≤ 8000 * a * N_g`
  have hv₀_n : ‖v₀‖ ≤ 160 * N_g := by
    have hΓ2n : ‖Γ z g.2‖ ≤ 16 * N_g := by
      calc ‖Γ z g.2‖ ≤ ‖Γ z‖ * ‖g.2‖ := (Γ z).le_opNorm g.2
        _ ≤ (16 / ‖z‖) * (N_g / Real.sqrt P) := mul_le_mul hΓn hg.hnorm_snd (norm_nonneg _) (by positivity)
        _ ≤ 16 * N_g := by
            have h1 : 16 / ‖z‖ ≤ 16 := div_le_self (by norm_num) hR1
            have h2 : N_g / Real.sqrt P ≤ N_g := div_le_self hNg0 hsqP1
            exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    have hΓ1n : ‖Γ z g.1‖ ≤ 16 * N_g := by
      calc ‖Γ z g.1‖ ≤ ‖Γ z‖ * ‖g.1‖ := (Γ z).le_opNorm g.1
        _ ≤ (16 / ‖z‖) * (N_g / Real.sqrt P) := mul_le_mul hΓn hg.hnorm_fst (norm_nonneg _) (by positivity)
        _ ≤ 16 * N_g := by
            have h1 : 16 / ‖z‖ ≤ 16 := div_le_self (by norm_num) hR1
            have h2 : N_g / Real.sqrt P ≤ N_g := div_le_self hNg0 hsqP1
            exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    have hBΦn : ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)‖ ≤ 56 * N_g := by
      rw [← frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hΓ hzΓ hzΦ hμ0 hμz g.1]
      calc ‖Γ z (g.1 - Pr.ME.op (Φ z g.1))‖ ≤ 56 / ‖z‖ * ‖g.1‖ := hKn g.1
        _ ≤ 56 * (N_g / Real.sqrt P) :=
            mul_le_mul (div_le_self (by norm_num) hR1) hg.hnorm_fst (norm_nonneg _) (by norm_num)
        _ ≤ 56 * N_g := mul_le_mul_of_nonneg_left (div_le_self hNg0 hsqP1) (by norm_num)
    dsimp only [v₀]
    have htri : ‖Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1))‖ ≤
        ‖Γ z g.2‖ + ‖(ν : ℂ)⁻¹‖ * (‖Γ z g.1‖ + ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g.1)‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    have hsub := mul_le_mul hνi (add_le_add hΓ1n hBΦn) (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
    linarith only [htri, hΓ2n, hsub]
  have hSrv₀ : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ ≤ 8000 * a * N_g := by
    have hsq_eq : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) := by
      rw [show ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀ =
            mulOp (Pr.Sr hν0).f (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound v₀ from rfl,
        norm_sq_mulOp_ouRep ha (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound hv₀_dom,
        integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      show ouW a x * (Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 * ‖ouRep ha v₀ x‖ ^ 2) = _
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
    have hI_all : IntegrableOn (fun x => ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)) (Ioi 0) := by
      have h1 := integrableOn_sq_of_memLp ha (Lp.memLp (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀))
      refine h1.congr ?_
      filter_upwards [(ouMeasure_ac a).ae_le ((Pr.Sr hν0).op_ae v₀),
        (ouMeasure_ac a).ae_le (ouRep_spec ha hv₀_dom).2.1] with x h1 h2
      rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      show ouW a x * (Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 * ‖ouRep ha v₀ x‖ ^ 2) = _
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
    have hsub : Ico x₁ x₂ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hx₁_pos hx.1
    have hsplit : ∫ x in Ioi (0 : ℝ), ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) =
        (∫ x in Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)) +
          ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) := by
      have hun : Ico x₁ x₂ ∪ (Ioi (0 : ℝ) \ Ico x₁ x₂) = Ioi (0 : ℝ) := union_sdiff_cancel hsub
      conv_lhs => rw [← hun]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Ico)
        (hI_all.mono_set hsub) (hI_all.mono_set sdiff_subset)
    have hpart1 : ∫ x in Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤
        24 * Real.exp 1 * Real.sqrt a * (896 * N_g) ^ 2 := by
      have hpt : ∀ x ∈ Ico x₁ x₂,
          ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤
            ((4 * Real.exp 1 * Real.sqrt a / P) * (896 * N_g) ^ 2) * (ν⁻¹ * Pr.F x) := fun x hx => by
        have hou : ouW a x ≤ 4 * Real.exp 1 * Real.sqrt a / P := by
          rw [hP_eq]; exact ouW_le_sqrt_a_div_Pstar ha1 (hxc_g.trans hx.1)
        have hv : ‖ouRep ha v₀ x‖ ≤ 896 * N_g :=
          hv₀_pt x ⟨(hx₁_pos.trans_le hx.1).le, hx.2.le.trans hx₂_le_g⟩
        have hF0 : 0 ≤ ν⁻¹ * Pr.F x := mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)
        calc ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)
            = (ouW a x * ‖ouRep ha v₀ x‖ ^ 2) * (ν⁻¹ * Pr.F x) := by ring
          _ ≤ ((4 * Real.exp 1 * Real.sqrt a / P) * (896 * N_g) ^ 2) * (ν⁻¹ * Pr.F x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hou (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)) hF0
      calc ∫ x in Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)
          ≤ ∫ x in Ico x₁ x₂,
              ((4 * Real.exp 1 * Real.sqrt a / P) * (896 * N_g) ^ 2) * (ν⁻¹ * Pr.F x) :=
            setIntegral_mono_on (hI_all.mono_set hsub) ((hRtot_i.mono_set hsub).const_mul _) measurableSet_Ico hpt
        _ = ((4 * Real.exp 1 * Real.sqrt a / P) * (896 * N_g) ^ 2) * ∫ x in Ico x₁ x₂, ν⁻¹ * Pr.F x :=
            integral_const_mul _ _
        _ ≤ ((4 * Real.exp 1 * Real.sqrt a / P) * (896 * N_g) ^ 2) * ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hRtot_i
              (ae_of_all _ fun x => mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
              (Eventually.of_forall hsub)) (by positivity)
        _ ≤ ((4 * Real.exp 1 * Real.sqrt a / P) * (896 * N_g) ^ 2) * (6 * P) :=
            mul_le_mul_of_nonneg_left (hRtot.trans (by linarith only [hP_Ps2])) (by positivity)
        _ = 24 * Real.exp 1 * Real.sqrt a * (896 * N_g) ^ 2 := by field_simp [hP0.ne']; ring
    have hpart2 : ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤
        (160 * N_g) ^ 2 := by
      have hIv : IntegrableOn (fun x => ouW a x * ‖ouRep ha v₀ x‖ ^ 2) (Ioi 0) :=
        integrableOn_sq_of_memLp ha ((Lp.memLp v₀).ae_eq (ouRep_spec ha hv₀_dom).2.1)
      have hpt : ∀ x ∈ Ioi (0 : ℝ) \ Ico x₁ x₂,
          ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) ≤ ouW a x * ‖ouRep ha v₀ x‖ ^ 2 := fun x hx => by
        have h1 : (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 ≤ 1 * ‖ouRep ha v₀ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hr_out x hx.1 hx.2) (sq_nonneg _)
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (ouW_pos a x).le
      have hnorm_eq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha v₀ x‖ ^ 2 = ‖v₀‖ ^ 2 := by
        have h1 := norm_sq_eq_integral_ouRep ha hv₀_dom
        rw [integral_ouMeasure_real] at h1; exact h1.symm
      calc ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ((ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2)
          ≤ ∫ x in Ioi (0 : ℝ) \ Ico x₁ x₂, ouW a x * ‖ouRep ha v₀ x‖ ^ 2 :=
            setIntegral_mono_on (hI_all.mono_set sdiff_subset) (hIv.mono_set sdiff_subset)
              (measurableSet_Ioi.diff measurableSet_Ico) hpt
        _ ≤ ∫ x in Ioi (0 : ℝ), ouW a x * ‖ouRep ha v₀ x‖ ^ 2 :=
            setIntegral_mono_set hIv
              (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
              (Eventually.of_forall sdiff_subset)
        _ = ‖v₀‖ ^ 2 := hnorm_eq
        _ ≤ (160 * N_g) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₀_n 2
    have hsq_le : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ ^ 2 ≤ (8000 * a * N_g) ^ 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have hsa_a2 : Real.sqrt a ≤ a ^ 2 := by
        have h1 : Real.sqrt a ≤ a := by rw [Real.sqrt_le_left ha.le]; nlinarith only [ha1]
        nlinarith only [h1, ha1]
      have h1a2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
      have hp1 : 24 * Real.exp 1 * Real.sqrt a * (896 * N_g) ^ 2 ≤ 72 * 896 ^ 2 * (a ^ 2 * N_g ^ 2) := by
        calc 24 * Real.exp 1 * Real.sqrt a * (896 * N_g) ^ 2
            ≤ 24 * 3 * a ^ 2 * (896 * N_g) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left he3 (by norm_num)) hsa_a2
                  (Real.sqrt_nonneg _) (by norm_num)) (sq_nonneg _)
          _ = 72 * 896 ^ 2 * (a ^ 2 * N_g ^ 2) := by ring
      have hp2 : (160 * N_g) ^ 2 ≤ 160 ^ 2 * (a ^ 2 * N_g ^ 2) := by
        have : 160 ^ 2 * N_g ^ 2 = (160 ^ 2 * N_g ^ 2) * 1 := by ring
        nlinarith only [h1a2, sq_nonneg N_g]
      have hnum : (72 * 896 ^ 2 + 160 ^ 2 : ℝ) ≤ 8000 ^ 2 := by norm_num
      have htot : (72 * 896 ^ 2 + 160 ^ 2) * (a ^ 2 * N_g ^ 2) ≤ (8000 * a * N_g) ^ 2 := by
        have : (8000 * a * N_g) ^ 2 = 8000 ^ 2 * (a ^ 2 * N_g ^ 2) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
      rw [hsq_eq, hsplit]
      linarith only [hpart1, hpart2, hp1, hp2, htot,
        show (72 * 896 ^ 2 + 160 ^ 2) * (a ^ 2 * N_g ^ 2) =
          72 * 896 ^ 2 * (a ^ 2 * N_g ^ 2) + 160 ^ 2 * (a ^ 2 * N_g ^ 2) by ring]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq_le
  have hh_norm : ‖h_r‖ ≤ 8000 * C_inv * a ^ 3 * N_g := by
    dsimp only [h_r, W_sc]
    calc ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀)‖
        ≤ ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ *
            ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_inv * a ^ 2) * (8000 * a * N_g) := mul_le_mul hinvS hSrv₀ (norm_nonneg _) (by positivity)
      _ = 8000 * C_inv * a ^ 3 * N_g := by ring
  have hcore_bd : ∀ x ∈ Icc x₁ x₂,
      ‖ouRep ha (R z g).1 x‖ ≤ C_core * a ^ (D_N + 6) ∧
      ‖ouRep ha (R z g).2 x‖ ≤ C_core * a ^ (D_N + 6) := fun x hx => by
    have hx_g : x ∈ Icc (0 : ℝ) (1 + 1 / (2 * a)) := ⟨(hx₁_pos.trans_le hx.1).le, hx.2.trans hx₂_le_g⟩
    have hm1 : Φ z g.1 ∈ formDomain ha := hΦrow1.1
    have hm2 : Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hm3 : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r)) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, frameOp_mem_ouDomain ha hΓ ν Pr.μ ⟨_, HΦ.mem z hzΦ _⟩⟩
    have hloc := hlocr h_r x hx
    have hcol_le : C_sc * a ^ 3 * ‖h_r‖ ≤ 8000 * C_sc * C_inv * C_N * a ^ (D_N + 6) := by
      calc C_sc * a ^ 3 * ‖h_r‖ ≤ C_sc * a ^ 3 * (8000 * C_inv * a ^ 3 * (C_N * a ^ D_N)) :=
            mul_le_mul_of_nonneg_left hh_norm (by positivity)
        _ = 8000 * C_sc * C_inv * C_N * (a ^ D_N * a ^ 6) := by ring
        _ = 8000 * C_sc * C_inv * C_N * a ^ (D_N + 6) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ← ha_pow_add 6]
    have ha6 : a ^ D_N ≤ a ^ (D_N + 6) := hpow_le (by linarith)
    have hNg_6 : N_g ≤ C_N * a ^ (D_N + 6) := mul_le_mul_of_nonneg_left ha6 hCN0
    have hΦrh : ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r)) x‖ ≤
        8000 * C_sc * C_inv * C_N * a ^ (D_N + 6) :=
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hloc).trans hcol_le
    have hBΦrh : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
          (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r))) x‖ ≤
        8000 * C_sc * C_inv * C_N * a ^ (D_N + 6) :=
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hloc).trans hcol_le
    have hν1_le : ‖(ν : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hν2.le
    constructor
    · rw [helim.1, ouRep_sub_of_mem' ha hm1 (smul_mem_formDomain ha (ν : ℂ) hm2)
          (sub_mem_formDomain' ha hm1 (smul_mem_formDomain ha (ν : ℂ) hm2)) hx_g.1,
        ouRep_smul_of_mem ha (ν : ℂ) hm2 (smul_mem_formDomain ha (ν : ℂ) hm2) hx_g.1]
      have htri : ‖ouRep ha (Φ z g.1) x - (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r)) x‖ ≤
          ‖ouRep ha (Φ z g.1) x‖ + ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r)) x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have h2 := mul_le_mul hν1_le hΦrh (norm_nonneg _) zero_le_one
      rw [one_mul] at h2
      have h1 := (hΦ_pt x hx_g).trans (mul_le_mul_of_nonneg_left hNg_6 (by norm_num))
      dsimp only [C_core]
      nlinarith only [htri, h1, h2, hCN0, Real.rpow_nonneg ha.le (D_N + 6)]
    · rw [helim.2, ouRep_add_of_mem ha hv₀_dom hm3 (add_mem_formDomain ha hv₀_dom hm3) hx_g.1]
      have htri := norm_add_le (ouRep ha v₀ x)
        (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h_r))) x)
      have h1 := (hv₀_pt x hx_g).trans (mul_le_mul_of_nonneg_left hNg_6 (by norm_num))
      dsimp only [C_core]
      linarith only [htri, h1, hBΦrh,
        show (896 + 8000 * C_sc * C_inv) * C_N * a ^ (D_N + 6) =
          896 * (C_N * a ^ (D_N + 6)) + 8000 * C_sc * C_inv * C_N * a ^ (D_N + 6) by ring]
  -- 3. Coarse `[0, 3]` bound + hot barrier (`preinter_step2_sector`) + classical ODE
  let U : (ouDomain ha).prod (ouDomain ha) := ⟨R z g, HR.mem z hzR g⟩
  have hU_eq : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g :=
    HR.right z hzR g
  have hU_dom : R10.pairFormDomain ha (R z g) := R10.pairFormDomain.of_ouDomain U.2
  obtain ⟨gu, gv, hguc, hgvc, hgu_ae, hgv_ae, hg3, hgu_tail_raw⟩ := hg.exists_rep
  let M_ord : ℝ := C_ord * a ^ (D_N + 3)
  let M_c : ℝ := C_mc * a ^ (D_N + 3)
  let M_bar : ℝ := C_bar * a ^ (D_N + 3)
  have hU_amb1 : ‖R z g‖ ≤ C_amb * a ^ (D_N + 3) :=
    hRzg_amb.trans (div_le_self (by positivity) hsqP1)
  have hU1n : ‖(U : 𝓗 × 𝓗).1‖ ≤ M_ord := by
    have h1 : ‖(U : 𝓗 × 𝓗).1‖ ≤ C_amb * a ^ (D_N + 3) := (norm_fst_le (R z g)).trans hU_amb1
    dsimp only [M_ord, C_ord]; nlinarith only [h1, hCN0, Real.rpow_nonneg ha.le (D_N + 3)]
  have hU2n : ‖(U : 𝓗 × 𝓗).2‖ ≤ M_ord := by
    have h1 : ‖(U : 𝓗 × 𝓗).2‖ ≤ C_amb * a ^ (D_N + 3) := (norm_snd_le (R z g)).trans hU_amb1
    dsimp only [M_ord, C_ord]; nlinarith only [h1, hCN0, Real.rpow_nonneg ha.le (D_N + 3)]
  have hNg_3 : N_g ≤ C_N * a ^ (D_N + 3) := mul_le_mul_of_nonneg_left (hpow_le (by linarith)) hCN0
  have hg1n : ‖g.1‖ ≤ M_ord := by
    have h1 := (hg.hnorm_fst.trans (div_le_self hNg0 hsqP1)).trans hNg_3
    dsimp only [M_ord, C_ord]; nlinarith only [h1, hC_amb0, Real.rpow_nonneg ha.le (D_N + 3)]
  have hg2n : ‖g.2‖ ≤ M_ord := by
    have h1 := (hg.hnorm_snd.trans (div_le_self hNg0 hsqP1)).trans hNg_3
    dsimp only [M_ord, C_ord]; nlinarith only [h1, hC_amb0, Real.rpow_nonneg ha.le (D_N + 3)]
  have hcoarse_raw := coarse_bound_on_three Pr ha ha1 hν1 hν2.le hν0 hμ0 hμ1 hP1 hP_exp
    (by linarith only [haP, hP0]) (by dsimp only [M_ord]; positivity) hzP hE_glob hF_glob U hU_eq
    hU1n hU2n hg1n hg2n
  have hcoarse : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (R z g).1 x‖ ≤ M_c * P ^ 8 ∧ ‖ouRep ha (R z g).2 x‖ ≤ M_c * P ^ 8 := fun x hx => by
    have h1 := hcoarse_raw x hx
    have heq : 20 * P ^ 8 * M_ord = M_c * P ^ 8 := by dsimp only [M_c, C_mc, M_ord]; ring
    rwa [heq] at h1
  have hgu_tail : ∀ x, s ≤ x → ‖gu x‖ ≤ (C_N * a ^ (D_N + 3)) * P ^ (-H) * (1 + x) ^ J := fun x hx => by
    have h1 := hgu_tail_raw x (by linarith only [hs1, hx]) (hs_Kg.trans hx)
    refine h1.trans ?_
    have h0 : 0 ≤ P ^ (-H) * (1 + x) ^ J :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (by linarith only [hs1, hx]) _)
    calc N_g * P ^ (-H) * (1 + x) ^ J = N_g * (P ^ (-H) * (1 + x) ^ J) := by ring
      _ ≤ (C_N * a ^ (D_N + 3)) * (P ^ (-H) * (1 + x) ^ J) := mul_le_mul_of_nonneg_right hNg_3 h0
      _ = (C_N * a ^ (D_N + 3)) * P ^ (-H) * (1 + x) ^ J := by ring
  obtain ⟨hbar_sub, _, _⟩ := preinter_step2_sector Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc
    hP12 haP hH6 hJ0 (by positivity) (by dsimp only [M_ord]; positivity) (by dsimp only [M_c]; positivity)
    hzP hzsec hz10a hzre hs1 hs_xh hxh_74 hE_s3 hF_s3 hF_74 hexp_xh hexp_end
    U hU_eq hguc hgvc hgu_ae hgv_ae hgu_tail hU2n hcoarse
  have hMbar_eq : 4001 * M_c + 4000 * (4 : ℝ) ^ J * (C_N * a ^ (D_N + 3)) = M_bar := by
    dsimp only [M_bar, C_bar, M_c]; ring
  rw [hMbar_eq] at hbar_sub
  obtain ⟨hu_d, hv_d, hu'_d, hv'_d⟩ :=
    coupled_res_classical Pr ha hν1 hν2 hν0 hEc hFc U hU_eq hguc hgvc hgu_ae hgv_ae
  -- Shared `L²` bound on any `[y₀, y₁] ⊆ (0, 1 + 1/(2a)]`
  let L_amp : ℝ := C_amb * a ^ (D_N + 3)
  have hLamp0 : 0 ≤ L_amp := by dsimp only [L_amp]; positivity
  have hL2_u : ∀ y₀ y₁ : ℝ, 0 < y₀ → y₀ ≤ y₁ → y₁ ≤ 1 + 1 / (2 * a) →
      ∫ x in y₀..y₁, ‖ouRep ha (R z g).1 x‖ ^ 2 ≤ 3 * L_amp ^ 2 := fun y₀ y₁ hy₀ hy hy₁ => by
    have h1 := l2_on_subinterval_le ha ha1 hP0 hP_exp hy₀ hy hy₁ hU_dom.1
    have hu_n : ‖(R z g).1‖ ≤ L_amp / Real.sqrt P :=
      (le_max_left ‖(R z g).1‖ ‖(R z g).2‖).trans (by rw [← Prod.norm_def]; exact hRzg_amb)
    calc ∫ x in y₀..y₁, ‖ouRep ha (R z g).1 x‖ ^ 2 ≤ 3 * P * ‖(R z g).1‖ ^ 2 := h1
      _ ≤ 3 * P * (L_amp / Real.sqrt P) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_n 2) (by positivity)
      _ = 3 * L_amp ^ 2 := by rw [div_pow, Real.sq_sqrt hP0.le]; field_simp [hP0.ne']
  have hL2_v : ∀ y₀ y₁ : ℝ, 0 < y₀ → y₀ ≤ y₁ → y₁ ≤ 1 + 1 / (2 * a) →
      ∫ x in y₀..y₁, ‖ouRep ha (R z g).2 x‖ ^ 2 ≤ 3 * L_amp ^ 2 := fun y₀ y₁ hy₀ hy hy₁ => by
    have h1 := l2_on_subinterval_le ha ha1 hP0 hP_exp hy₀ hy hy₁ hU_dom.2
    have hv_n : ‖(R z g).2‖ ≤ L_amp / Real.sqrt P :=
      (le_max_right ‖(R z g).1‖ ‖(R z g).2‖).trans (by rw [← Prod.norm_def]; exact hRzg_amb)
    calc ∫ x in y₀..y₁, ‖ouRep ha (R z g).2 x‖ ^ 2 ≤ 3 * P * ‖(R z g).2‖ ^ 2 := h1
      _ ≤ 3 * P * (L_amp / Real.sqrt P) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_n 2) (by positivity)
      _ = 3 * L_amp ^ 2 := by rw [div_pow, Real.sq_sqrt hP0.le]; field_simp [hP0.ne']
  have ha_pow4 : a ^ (D_N + 3) * a = a ^ (D_N + 4) := by
    conv_rhs => rw [show D_N + 4 = (D_N + 3) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
  have ha34 : a ^ (D_N + 3) ≤ a ^ (D_N + 4) := hpow_le (by linarith)
  have ha04 : a ^ D_N ≤ a ^ (D_N + 4) := hpow_le (by linarith)
  have ha46 : a ^ (D_N + 4) ≤ a ^ (D_N + 6) := hpow_le (by linarith)
  have ha36 : a ^ (D_N + 3) ≤ a ^ (D_N + 6) := hpow_le (by linarith)
  have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
  -- 4. Cold adjoining interval `[x₁ - c_h / a, x₁]`: bootstrap `v` first, then `u`
  let x_cl : ℝ := x₁ - c_h / a
  have hxcl_pos : 0 < x_cl := by dsimp only [x_cl, x₁]; linarith only [hxc_adj, hch14, h12a]
  have hxcl_le : x_cl ≤ x₁ := by dsimp only [x_cl]; linarith only [div_pos hch0 ha]
  have hx₁_le2 : x₁ ≤ 2 := by linarith only [hx₁_le_x₂, hx₂_le_g, h12a]
  have hxcl_sub_EF : Icc x_cl x₁ ⊆ Icc (xof Ps innerC0 (-Z) - 1 / (4 * a)) (xof Ps innerC0 (-Z)) :=
    fun x hx => ⟨by dsimp only [x_cl, x₁] at hx; linarith only [hx.1, hch14], hx.2⟩
  have hxcl_sub_3 : Icc x_cl x₁ ⊆ Icc (0 : ℝ) 3 := fun x hx =>
    ⟨(hxcl_pos.trans_le hx.1).le, hx.2.trans (by linarith only [hx₁_le2])⟩
  have hPs40_P8 : Ps ^ (-(40 : ℝ)) * P ^ 8 ≤ 1 := by
    have hP8 : P ^ 8 ≤ (2 * Ps) ^ 8 := pow_le_pow_left₀ hP0.le hP_Ps1 8
    have h1 : Ps ^ (-(40 : ℝ)) * Ps ^ 8 = Ps ^ (-(32 : ℝ)) := by
      rw [← Real.rpow_natCast Ps 8, ← Real.rpow_add hPs0]; congr 1; norm_num
    have h2 : Ps ^ (-(32 : ℝ)) ≤ 1 / Ps := by
      calc Ps ^ (-(32 : ℝ)) ≤ Ps ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
        _ = 1 / Ps := by rw [Real.rpow_neg_one, one_div]
    calc Ps ^ (-(40 : ℝ)) * P ^ 8 ≤ Ps ^ (-(40 : ℝ)) * (256 * Ps ^ 8) :=
          mul_le_mul_of_nonneg_left (hP8.trans_eq (by ring)) (Real.rpow_nonneg hPs0.le _)
      _ = 256 * (Ps ^ (-(40 : ℝ)) * Ps ^ 8) := by ring
      _ = 256 * Ps ^ (-(32 : ℝ)) := by rw [h1]
      _ ≤ 256 * (1 / Ps) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 256 / Ps := by ring
      _ ≤ 1 := (div_le_one hPs0).mpr (by linarith only [hPs12])
  have hv_cold : ∀ x ∈ Icc x_cl x₁, ‖ouRep ha (R z g).2 x‖ ≤ C_vc * a ^ (D_N + 4) := by
    have hboot := ode_bootstrap_clean (a := a) (Astar := Astar) (x₀ := x_cl) (x₁ := x₁)
      (B₁ := 2 * a) (B₂ := 4 * Astar * a ^ 2 + 2) (M_f := 2 * M_c + N_g) (L_amp := L_amp)
      ha1 hAstar (by positivity) (by positivity) (by dsimp only [M_c]; positivity) hLamp0
      (by linarith only [ha]) (by nlinarith only [ha1, hAstar])
      (by dsimp only [x_cl, c_h]; ring)
      (fun x hx => (hv_d x (hxcl_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hv'_d x (hxcl_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hv_d x (hxcl_pos.trans_le hx.1))
      (fun x hx => hv'_d x (hxcl_pos.trans hx.1))
      (fun x hx => by
        have hxm : x ∈ Icc x_cl x₁ := ⟨hx.1.le, hx.2.le⟩
        have hx0 : 0 < x := hxcl_pos.trans hx.1
        have hx2 : x ≤ 2 := hxm.2.trans hx₁_le2
        have hEx := hE_cold x ⟨hx0, hxm.2⟩
        have hFx := (hcold_EF x (hxcl_sub_EF hxm)).2
        have hu_c := (hcoarse x (hxcl_sub_3 hxm)).1
        have hgv_c := (hg3 x (hxcl_sub_3 hxm)).2
        have h1 : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x‖ ≤
            2 * a * ‖ouRepD ha (U : 𝓗 × 𝓗).2 x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hx0.le)]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hx2, ha]) (norm_nonneg _)
        have h2 : ‖z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤
            (4 * Astar * a ^ 2 + 2) * ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
          have hνF : ν⁻¹ * Pr.F x ≤ 2 := by
            have hν2' : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
            calc ν⁻¹ * Pr.F x ≤ 2 * 1 := mul_le_mul hν2' hFx (Pr.hF0 x) zero_le_two
              _ = 2 := mul_one 2
          nlinarith only [hzhi, hνF, norm_nonneg (ouRep ha (U : 𝓗 × 𝓗).2 x)]
        have h3 : ‖((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ 2 * M_c := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 x))]
          have hν2' : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
          calc ν⁻¹ * Pr.E x * ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖
              ≤ (2 * Ps ^ (-(40 : ℝ))) * (M_c * P ^ 8) :=
                mul_le_mul (mul_le_mul hν2' hEx (Pr.hE0 x) zero_le_two) hu_c (norm_nonneg _) (by positivity)
            _ = (2 * M_c) * (Ps ^ (-(40 : ℝ)) * P ^ 8) := by ring
            _ ≤ (2 * M_c) * 1 := mul_le_mul_of_nonneg_left hPs40_P8 (by dsimp only [M_c]; positivity)
            _ = 2 * M_c := mul_one _
        have hrearr : ((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x +
            z * ouRep ha (U : 𝓗 × 𝓗).2 x -
            ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x -
            ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x - gv x =
            ((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x +
            (z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x) -
            ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x - gv x := by ring
        rw [hrearr]
        have htri : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x +
              (z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x) -
              ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x - gv x‖ ≤
            ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x‖ +
            ‖z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x‖ +
            ‖((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x‖ + ‖gv x‖ :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        linarith only [htri, h1, h2, h3, hgv_c])
      (hL2_v x_cl x₁ hxcl_pos hxcl_le (hx₁_le_x₂.trans hx₂_le_g))
    intro x hxm
    have h1 := hboot x hxm
    have ht1 : (75 / Real.sqrt c_h + 3) * L_amp * a = K_b * a ^ (D_N + 4) := by
      dsimp only [K_b, L_amp]; rw [← ha_pow4]; ring
    have ht2 : 2 * M_c ≤ 2 * C_mc * a ^ (D_N + 4) := by
      dsimp only [M_c]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ha34 (by positivity)
    have ht3 : N_g ≤ C_N * a ^ (D_N + 4) := mul_le_mul_of_nonneg_left ha04 hCN0
    dsimp only [C_vc]
    linarith only [h1, ht1, ht2, ht3,
      show (K_b + 2 * C_mc + C_N) * a ^ (D_N + 4) =
        K_b * a ^ (D_N + 4) + 2 * C_mc * a ^ (D_N + 4) + C_N * a ^ (D_N + 4) by ring]
  have hu_cold : ∀ x ∈ Icc x_cl x₁, ‖ouRep ha (R z g).1 x‖ ≤ C_uc * a ^ (D_N + 4) := by
    have hboot := ode_bootstrap_clean (a := a) (Astar := Astar) (x₀ := x_cl) (x₁ := x₁)
      (B₁ := 4 * a) (B₂ := 8 * Astar * a ^ 2 + 4)
      (M_f := 2 * (C_vc * a ^ (D_N + 4)) + 2 * N_g) (L_amp := L_amp)
      ha1 hAstar (by positivity) (by positivity) (by positivity) hLamp0
      le_rfl (by nlinarith only [ha1, hAstar])
      (by dsimp only [x_cl, c_h]; ring)
      (fun x hx => (hu_d x (hxcl_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hu'_d x (hxcl_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hu_d x (hxcl_pos.trans_le hx.1))
      (fun x hx => hu'_d x (hxcl_pos.trans hx.1))
      (fun x hx => by
        have hxm : x ∈ Icc x_cl x₁ := ⟨hx.1.le, hx.2.le⟩
        have hx0 : 0 < x := hxcl_pos.trans hx.1
        have hx2 : x ≤ 2 := hxm.2.trans hx₁_le2
        obtain ⟨hEx, hFx⟩ := hcold_EF x (hxcl_sub_EF hxm)
        have hv_c := hv_cold x hxm
        have hgu_c := (hg3 x (hxcl_sub_3 hxm)).1
        rw [norm_mul]
        have htri : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).1 x +
              (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * ouRep ha (U : 𝓗 × 𝓗).1 x +
              (Pr.F x : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x - gu x‖ ≤
            ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).1 x‖ +
            ‖(z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * ouRep ha (U : 𝓗 × 𝓗).1 x‖ +
            ‖(Pr.F x : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x‖ + ‖gu x‖ :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        have h1 : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).1 x‖ ≤
            2 * a * ‖ouRepD ha (U : 𝓗 × 𝓗).1 x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hx0.le)]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hx2, ha]) (norm_nonneg _)
        have h2 : ‖(z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤
            (4 * Astar * a ^ 2 + 2) * ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ := by
          rw [norm_mul]
          have hc : ‖z - (Pr.μ : ℂ) + (Pr.E x : ℂ)‖ ≤ 4 * Astar * a ^ 2 + 2 := by
            have hct := (norm_add_le (z - (Pr.μ : ℂ)) (Pr.E x : ℂ)).trans
              (add_le_add (norm_sub_le z (Pr.μ : ℂ)) le_rfl)
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hμ0, abs_of_nonneg (Pr.hE0 x)] at hct
            linarith only [hct, hzhi, hμ1, hEx]
          exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        have h3 : ‖(Pr.F x : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ C_vc * a ^ (D_N + 4) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 x)]
          calc Pr.F x * ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ 1 * (C_vc * a ^ (D_N + 4)) :=
                mul_le_mul hFx hv_c (norm_nonneg _) zero_le_one
            _ = C_vc * a ^ (D_N + 4) := one_mul _
        have hinner : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).1 x +
              (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * ouRep ha (U : 𝓗 × 𝓗).1 x +
              (Pr.F x : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x - gu x‖ ≤
            2 * a * ‖ouRepD ha (U : 𝓗 × 𝓗).1 x‖ +
            (4 * Astar * a ^ 2 + 2) * ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ +
            C_vc * a ^ (D_N + 4) + N_g := by linarith only [htri, h1, h2, h3, hgu_c]
        calc ‖(ν : ℂ)⁻¹‖ * ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).1 x +
              (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * ouRep ha (U : 𝓗 × 𝓗).1 x +
              (Pr.F x : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x - gu x‖
            ≤ 2 * (2 * a * ‖ouRepD ha (U : 𝓗 × 𝓗).1 x‖ +
                (4 * Astar * a ^ 2 + 2) * ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ +
                C_vc * a ^ (D_N + 4) + N_g) := mul_le_mul hνi hinner (norm_nonneg _) zero_le_two
          _ = 4 * a * ‖ouRepD ha (U : 𝓗 × 𝓗).1 x‖ +
              (8 * Astar * a ^ 2 + 4) * ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ +
              (2 * (C_vc * a ^ (D_N + 4)) + 2 * N_g) := by ring)
      (hL2_u x_cl x₁ hxcl_pos hxcl_le (hx₁_le_x₂.trans hx₂_le_g))
    intro x hxm
    have h1 := hboot x hxm
    have ht1 : (75 / Real.sqrt c_h + 3) * L_amp * a = K_b * a ^ (D_N + 4) := by
      dsimp only [K_b, L_amp]; rw [← ha_pow4]; ring
    have ht3 : 2 * N_g ≤ 2 * C_N * a ^ (D_N + 4) := by
      have := mul_le_mul_of_nonneg_left ha04 hCN0; dsimp only [N_g]; linarith only [this]
    dsimp only [C_uc]
    linarith only [h1, ht1, ht3,
      show (K_b + 2 * C_vc + 2 * C_N) * a ^ (D_N + 4) =
        K_b * a ^ (D_N + 4) + 2 * (C_vc * a ^ (D_N + 4)) + 2 * C_N * a ^ (D_N + 4) by ring]
  -- 5. Hot adjoining interval `[x₂, x₂ + c_h / a]`: `u` from `hbar_sub`, bootstrap `v`
  let x_hr : ℝ := x₂ + c_h / a
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx₁_le_x₂
  have hx₂_le_hr : x₂ ≤ x_hr := by dsimp only [x_hr]; linarith only [div_pos hch0 ha]
  have hxhr_g : x_hr ≤ 1 + 1 / (2 * a) := by dsimp only [x_hr, x₂]; linarith only [hxh_adj, hch14]
  have hxhr_le2 : x_hr ≤ 2 := by linarith only [hxhr_g, h12a]
  have hxhr_sub_EF : Icc x₂ x_hr ⊆ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + 1 / (4 * a)) :=
    fun x hx => ⟨hx.1, by dsimp only [x_hr, x₂] at hx; linarith only [hx.2, hch14]⟩
  have hxhr_sub_bar : Icc x₂ x_hr ⊆ Icc (xof Ps innerC0 Z - 1 / P) (9 / 4) := fun x hx =>
    ⟨by dsimp only [x₂] at hx; linarith only [hx.1, show (0 : ℝ) < 1 / P by positivity],
     by linarith only [hx.2, hxhr_le2]⟩
  have hxhr_sub_3 : Icc x₂ x_hr ⊆ Icc (0 : ℝ) 3 := fun x hx =>
    ⟨(hx₂_pos.trans_le hx.1).le, hx.2.trans (by linarith only [hxhr_le2])⟩
  have hu_hot : ∀ x ∈ Icc x₂ x_hr, ‖ouRep ha (R z g).1 x‖ ≤ M_bar * P ^ (-H - 2) := fun x hx =>
    hbar_sub x (hxhr_sub_bar hx)
  have hP2_H : P ^ 2 * P ^ (-H - 2) ≤ 1 := by
    rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by push_cast; linarith only [hH6])
  have hv_hot : ∀ x ∈ Icc x₂ x_hr, ‖ouRep ha (R z g).2 x‖ ≤ C_vh * a ^ (D_N + 4) := by
    have hboot := ode_bootstrap_clean (a := a) (Astar := Astar) (x₀ := x₂) (x₁ := x_hr)
      (B₁ := 2 * a) (B₂ := 4 * Astar * a ^ 2 + 2) (M_f := 8 * M_bar + N_g) (L_amp := L_amp)
      ha1 hAstar (by positivity) (by positivity) (by dsimp only [M_bar]; positivity) hLamp0
      (by linarith only [ha]) (by nlinarith only [ha1, hAstar])
      (by dsimp only [x_hr, c_h]; ring)
      (fun x hx => (hv_d x (hx₂_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hv'_d x (hx₂_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hv_d x (hx₂_pos.trans_le hx.1))
      (fun x hx => hv'_d x (hx₂_pos.trans hx.1))
      (fun x hx => by
        have hxm : x ∈ Icc x₂ x_hr := ⟨hx.1.le, hx.2.le⟩
        have hx0 : 0 < x := hx₂_pos.trans hx.1
        have hx2 : x ≤ 2 := hxm.2.trans hxhr_le2
        have hEx := hE_glob x hx0
        have hFx := (hhot_EF x (hxhr_sub_EF hxm)).2
        have hu_h := hu_hot x hxm
        have hgv_c := (hg3 x (hxhr_sub_3 hxm)).2
        have h1 : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x‖ ≤
            2 * a * ‖ouRepD ha (U : 𝓗 × 𝓗).2 x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hx0.le)]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hx2, ha]) (norm_nonneg _)
        have h2 : ‖z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤
            (4 * Astar * a ^ 2 + 2) * ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
          have hνF : ν⁻¹ * Pr.F x ≤ 2 := by
            have hν2' : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
            calc ν⁻¹ * Pr.F x ≤ 2 * 1 := mul_le_mul hν2' hFx (Pr.hF0 x) zero_le_two
              _ = 2 := mul_one 2
          nlinarith only [hzhi, hνF, norm_nonneg (ouRep ha (U : 𝓗 × 𝓗).2 x)]
        have h3 : ‖((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ 8 * M_bar := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 x))]
          have hν2' : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
          calc ν⁻¹ * Pr.E x * ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖
              ≤ (2 * (4 * P ^ 2)) * (M_bar * P ^ (-H - 2)) :=
                mul_le_mul (mul_le_mul hν2' hEx (Pr.hE0 x) zero_le_two) hu_h (norm_nonneg _) (by positivity)
            _ = (8 * M_bar) * (P ^ 2 * P ^ (-H - 2)) := by ring
            _ ≤ (8 * M_bar) * 1 := mul_le_mul_of_nonneg_left hP2_H (by dsimp only [M_bar]; positivity)
            _ = 8 * M_bar := mul_one _
        have hrearr : ((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x +
            z * ouRep ha (U : 𝓗 × 𝓗).2 x -
            ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x -
            ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x - gv x =
            ((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x +
            (z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x) -
            ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x - gv x := by ring
        rw [hrearr]
        have htri : ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x +
              (z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x) -
              ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x - gv x‖ ≤
            ‖((a * x : ℝ) : ℂ) * ouRepD ha (U : 𝓗 × 𝓗).2 x‖ +
            ‖z * ouRep ha (U : 𝓗 × 𝓗).2 x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).2 x‖ +
            ‖((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (U : 𝓗 × 𝓗).1 x‖ + ‖gv x‖ :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        linarith only [htri, h1, h2, h3, hgv_c])
      (hL2_v x₂ x_hr hx₂_pos hx₂_le_hr hxhr_g)
    intro x hxm
    have h1 := hboot x hxm
    have ht1 : (75 / Real.sqrt c_h + 3) * L_amp * a = K_b * a ^ (D_N + 4) := by
      dsimp only [K_b, L_amp]; rw [← ha_pow4]; ring
    have ht2 : 8 * M_bar ≤ 8 * C_bar * a ^ (D_N + 4) := by
      dsimp only [M_bar]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ha34 (by positivity)
    have ht3 : N_g ≤ C_N * a ^ (D_N + 4) := mul_le_mul_of_nonneg_left ha04 hCN0
    dsimp only [C_vh]
    linarith only [h1, ht1, ht2, ht3,
      show (K_b + 8 * C_bar + C_N) * a ^ (D_N + 4) =
        K_b * a ^ (D_N + 4) + 8 * C_bar * a ^ (D_N + 4) + C_N * a ^ (D_N + 4) by ring]
  -- 6. Glue cold adjoining + core + hot adjoining
  intro x hxm
  have hCuc : C_uc * a ^ (D_N + 4) ≤ C_amp * a ^ (D_N + 6) :=
    mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) ha46 (Real.rpow_nonneg ha.le _)
      (hC_uc0.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hCvc : C_vc * a ^ (D_N + 4) ≤ C_amp * a ^ (D_N + 6) :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) ha46 (Real.rpow_nonneg ha.le _)
      (hC_uc0.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hCvh : C_vh * a ^ (D_N + 4) ≤ C_amp * a ^ (D_N + 6) :=
    mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) ha46 (Real.rpow_nonneg ha.le _)
      (hC_uc0.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hCcore : C_core * a ^ (D_N + 6) ≤ C_amp * a ^ (D_N + 6) :=
    mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (Real.rpow_nonneg ha.le _)
  have hCbar : M_bar * P ^ (-H - 2) ≤ C_amp * a ^ (D_N + 6) := by
    have hP1' : P ^ (-H - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH6])
    calc M_bar * P ^ (-H - 2) ≤ M_bar * 1 := mul_le_mul_of_nonneg_left hP1' (by dsimp only [M_bar]; positivity)
      _ = C_bar * a ^ (D_N + 3) := by dsimp only [M_bar]; ring
      _ ≤ C_amp * a ^ (D_N + 6) :=
          mul_le_mul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
            ha36 (Real.rpow_nonneg ha.le _) (hC_uc0.trans ((le_max_left _ _).trans (le_max_left _ _)))
  rcases le_total x x₁ with h1 | h1
  · exact ⟨(hu_cold x ⟨hxm.1, h1⟩).trans hCuc, (hv_cold x ⟨hxm.1, h1⟩).trans hCvc⟩
  · rcases le_total x x₂ with h2 | h2
    · exact ⟨(hcore_bd x ⟨h1, h2⟩).1.trans hCcore, (hcore_bd x ⟨h1, h2⟩).2.trans hCcore⟩
    · exact ⟨(hu_hot x ⟨h2, hxm.2⟩).trans hCbar, (hv_hot x ⟨h2, hxm.2⟩).trans hCvh⟩

end TransAmpCore

/-! ### Section 2: Theorem `preinterv4:transition` for the constructed family -/

section PreInterTransFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper structure bundling β-independent constants for `preinterv4_transition_family`. -/
private structure PreTransConsts where
  M_w : ℝ
  B : ℝ
  c_d : ℝ
  C_cau : ℝ
  C_Qsup : ℝ
  C_QE : ℝ
  C_Q : ℝ
  C_pin : ℝ
  C_filt : ℝ
  D_Q : ℝ
  D_pin : ℝ
  D_filt : ℝ
  C_out : ℝ
  D_out : ℝ

set_option maxHeartbeats 3000000 in
/-- **Theorem `preinterv4:transition` for the constructed family** (paper lines 13933–13958):
for every `ColdFamily K K'`, `ν ∈ [1/2, 1)`, `0 < A_*`, `0 < c_strip ≤ 1/32`, `0 < ρ ≤ 1/4`,
observation width `M ≥ 0`, prepared parameters `H ≥ 6, J ≥ 0, Kg ≥ 0, C_N ≥ 0, D_N ≥ 0`, and
normalized pin weight `ω`, there exist fixed `B ≥ 1`, `C_out > 0`, `D_out ≥ 0`, `β₀` (uniform on
the prepared unit ball `R10.PreparedLow P H J Kg (C_N * a ^ D_N)`) such that for all `β ≥ β₀`,
on the transition band
`-(c_strip / 2 * a) ≤ z.re`, `B * a ≤ ‖z‖ ≤ A_* * a²`:
1. `z ∈ nonEig 𝓛` and `R z * Q_c = R z + cauchyRes R 0 (ρ a) z`;
2. **Unprojected & centrally reduced rows**:
   * `‖Q_p (R z g)‖_{Y₀} ≤ C_out * a ^ D_out / P` and `‖ℓ (R z g)‖ ≤ C_out * a ^ D_out / (P * ‖z‖)`;
   * `‖Q_p (R z (Q_c g))‖_{Y₀} ≤ C_out * a ^ D_out / P` and `‖ℓ (R z (Q_c g))‖ ≤ C_out * a ^ D_out / (P * ‖z‖)`;
3. **Filtered outputs `(W_z, k_z, v_z)` and spectral derivatives (`j = 0, 1, 2`)**:
   * `R10.pairFormDomain ha (iteratedDeriv j W_z z)` and
   * `‖∂_z^j W_z‖_{Y₀} + |∂_z^j k_z| + |∂_z^j v_z| ≤ C_out * a ^ D_out / (P * ‖z‖ ^ j)`. -/
theorem preinterv4_transition_family (hF : ColdFamily K K')
    {ν Astar c_strip ρ M H J Kg C_N D_N : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hAstar : 0 < Astar) (hc_pos : 0 < c_strip) (hc_le : c_strip ≤ 1 / 32)
    (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ B C_out D_out β₀ : ℝ, 1 ≤ B ∧ 0 < C_out ∧ 0 ≤ D_out ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
            Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (Ps : ℝ) (_ : 0 < Ps)
          (projS projA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn
            (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
            (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          sphere (0 : ℂ) (ρ * a) ⊆
            nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
          rieszP R 0 (ρ * a) = projS + projA ∧
          Module.finrank ℂ (LinearMap.range (projS :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (projA :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          (let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
            let Qc := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - rieszP R 0 (ρ * a)
            ∀ z : ℂ, -(c_strip / 2 * a) ≤ z.re → B * a ≤ ‖z‖ → ‖z‖ ≤ Astar * a ^ 2 →
              z ∈ nonEig 𝓛 ∧
              R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
                let fQ : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w (Qc g)
                let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                  fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (fQ w)
                let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (fQ w)
                let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (fQ w)
                (R10.pairFormDomain ha (R z g) ∧
                 R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
                   C_out * a ^ D_out / P ∧
                 ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
                   C_out * a ^ D_out / (P * ‖z‖)) ∧
                (R10.pairFormDomain ha (R z (Qc g)) ∧
                 R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤
                   C_out * a ^ D_out / P ∧
                 ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ ≤
                   C_out * a ^ D_out / (P * ‖z‖)) ∧
                (∀ j : ℕ, j ≤ 2 →
                  R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                  R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                    ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                    C_out * a ^ D_out / (P * ‖z‖ ^ j))) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- Upstream family results
  obtain ⟨K_Z, C_rel, C_pin_c, β_prof, hKZ1, hCrel0, hCpinc0, hprof_fam⟩ :=
    pre_pin_profile_family hF hν1 hν2 (M := max M 40) (by linarith [le_max_right M 40]) hH6 hKg0 hω hωs hd₀
  obtain ⟨M_sc, β_sc, C_sc, hMsc_576, hC_sc0, hsc_fam⟩ :=
    burntransitionv4_scalar_family hF hν1 hν2 hc_pos hc_le (Astar := 2 * Astar) (by linarith)
      (M := K_Z + 1) (by linarith)
  obtain ⟨M_tr, β_tr, _, C_inv, hMtr_pos, _, hC_inv0, htr_fam⟩ :=
    TransRedW.transv4_family_strip hF hν1 hν2 hc_pos (by linarith) (C₀ := 4 * Astar + 1) (by linarith)
  obtain ⟨M_ir, C_ir, β_ir, hMir_pos, hC_ir0, hir_fam⟩ :=
    interresv4_theorem_family hF hν1 hν2 hc_pos (by linarith)
  obtain ⟨β_tc, _, _, htc_fam⟩ := trans_column_family hF hν1 hν2 (C₀ := 1) one_pos
  obtain ⟨_, _, β_H1, hH1_fam⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  have hSρ_c : IsCompact (sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
  have hSρ_sub : ∀ ζ ∈ sphere (0 : ℂ) ρ, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    have hn : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
    have hre : -(1 / 32 : ℝ) < ζ.re := by
      have h1 := neg_abs_le ζ.re; have h2 := Complex.abs_re_le_norm ζ
      linarith only [h1, h2, hn, hρ32]
    refine ⟨hre, ?_, ?_, ?_⟩
    · intro h; rw [h, norm_zero] at hn; linarith only [hn, hρ0]
    · intro h; rw [h, norm_one] at hn; linarith only [hn, hρ32]
    · intro h; rw [h, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn; linarith only [hn, hρ32]
  obtain ⟨δ_low, C_Q_low, C_pin_low, D_low, _, _, hδ_low, hCQ_low, hCpin_low, hDlow_nn, _, _,
    β_low, hlow_fam⟩ :=
    prelowv4_theorem_family hF hν1 hν2 hSρ_c hSρ_sub hρ0 hρ32 hM0 hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  let C_low : ℝ := C_Q_low + C_pin_low
  have hClow_pos : 0 ≤ C_low := add_nonneg hCQ_low hCpin_low
  obtain ⟨C_Fa, _, β_ref, hCFa0, _, href_fam⟩ :=
    refCol_y0_pin_family hF (M₁ := max M 1) hν1 hν2.le (le_max_right M 1) hω hωs hd₀
  -- Large `a` ensuring `(4 A_* + 1) a^{14} ≤ P_s / 4` (giving `4 A_* a² ≤ P_s / 2 ≤ P` and `≤ P_s² / a^{12}`)
  let a_big_req : ℝ := max (2 ^ 18 * ((15 : ℕ)! : ℝ) * (4 * Astar + 1)) 1200
  obtain ⟨β_abig, habig_fam⟩ := family_a_mu_large hF a_big_req (μ₀ := 1) one_pos
  -- Build `PrePinParams` for the transition band
  let c_h : ℝ := 1 / (64 * (4 * Astar + 2))
  have hch0 : 0 < c_h := by dsimp only [c_h]; positivity
  let C_amb : ℝ := 16 * C_ir * C_N
  let C_ord : ℝ := C_amb + C_N
  let C_mc : ℝ := 20 * C_ord
  let C_bar : ℝ := 4001 * C_mc + 4000 * (4 : ℝ) ^ J * C_N
  let K_b : ℝ := (75 / Real.sqrt c_h + 3) * C_amb
  let C_vc : ℝ := K_b + 2 * C_mc + C_N
  let C_uc : ℝ := K_b + 2 * C_vc + 2 * C_N
  let C_vh : ℝ := K_b + 8 * C_bar + C_N
  let C_core : ℝ := (896 + 8000 * C_sc * C_inv) * C_N
  let C_amp : ℝ := max (max C_uc C_vc) (max C_vh (max C_core C_bar))
  have hC_amb0 : 0 ≤ C_amb := by dsimp only [C_amb]; positivity
  have hC_ord0 : 0 ≤ C_ord := by dsimp only [C_ord]; linarith only [hC_amb0, hCN0]
  have hC_mc0 : 0 ≤ C_mc := by dsimp only [C_mc]; positivity
  have hC_bar0 : 0 ≤ C_bar := by dsimp only [C_bar]; positivity
  have hK_b0 : 0 ≤ K_b := by dsimp only [K_b]; positivity
  have hC_vc0 : 0 ≤ C_vc := by dsimp only [C_vc]; linarith only [hK_b0, hC_mc0, hCN0]
  have hC_uc0 : 0 ≤ C_uc := by dsimp only [C_uc]; linarith only [hK_b0, hC_vc0, hCN0]
  have hC_amp0 : 0 ≤ C_amp := hC_uc0.trans ((le_max_left _ _).trans (le_max_left _ _))
  let cp : PrePinParams := {
    J := J, K_Z := K_Z, C_rel := C_rel, C_pin_c := C_pin_c,
    C_N := C_N, D_N := D_N,
    C_ord := C_amb, D_ord := D_N + 3,
    C_amp := C_amp, D_amp := D_N + 6,
    C_z := 4 * Astar * C_amp, D_z := D_N + 8,
    C_ep := C_amp / c_h, D_ep := D_N + 7,
    hJ0 := hJ0, hKZ1 := hKZ1, hCrel0 := hCrel0.le, hCpinc0 := hCpinc0,
    hCN0 := hCN0, hDN0 := hDN0,
    hCord0 := hC_amb0, hDord0 := by linarith only [hDN0],
    hCamp0 := hC_amp0, hDamp0 := by linarith only [hDN0],
    hCz0 := by positivity, hDz0 := by linarith only [hDN0],
    hCep0 := by positivity, hDep0 := by linarith only [hDN0] }
  -- Bundle opaque β-independent output constants
  obtain ⟨cs, hMw_eq, hB_eq, hcd_eq, hCcau_eq, hCQsup_eq, hCQE_eq, hCQ_eq, hCpin_eq, hCfilt_eq,
      hDQ_eq, hDpin_eq, hDfilt_eq, hCout_eq, hDout_eq⟩ : ∃ cs : PreTransConsts,
      cs.M_w = max (max M_sc (M_tr + 2)) M_ir ∧
      cs.B = 2 * max (max M_sc (M_tr + 2)) M_ir + 4 ∧
      cs.c_d = min (c_strip / 4) (min 1 Astar) ∧
      cs.C_cau = 2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2 ∧
      cs.C_Qsup = 2 * cp.Bst + 2 * ρ * C_low + 1 ∧
      cs.C_QE = cp.BE + 2 * ρ * C_low + 1 ∧
      cs.C_Q = (2 * cp.Bst + 2 * ρ * C_low + 1) + (cp.BE + 2 * ρ * C_low + 1) ∧
      cs.C_pin = 4 * Astar * cp.Bpin + 2 * ρ * C_low + 1 ∧
      cs.C_filt = ((2 * cp.Bst + 2 * ρ * C_low + 1) + (cp.BE + 2 * ρ * C_low + 1)) +
        (4 * C_Fa + 4) * (4 * Astar * cp.Bpin + 2 * ρ * C_low + 1) ∧
      cs.D_Q = max cp.Dpin (D_low + 1) ∧
      cs.D_pin = max (cp.Dpin + 2) (D_low + 1) ∧
      cs.D_filt = max (max cp.Dpin (D_low + 1)) (max (cp.Dpin + 2) (D_low + 1)) ∧
      cs.C_out = (2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2) *
        (((2 * cp.Bst + 2 * ρ * C_low + 1) + (cp.BE + 2 * ρ * C_low + 1)) +
          (4 * C_Fa + 4) * (4 * Astar * cp.Bpin + 2 * ρ * C_low + 1)) ∧
      cs.D_out = max (max cp.Dpin (D_low + 1)) (max (cp.Dpin + 2) (D_low + 1)) + 2 :=
    ⟨⟨max (max M_sc (M_tr + 2)) M_ir,
      2 * max (max M_sc (M_tr + 2)) M_ir + 4,
      min (c_strip / 4) (min 1 Astar),
      2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2,
      2 * cp.Bst + 2 * ρ * C_low + 1,
      cp.BE + 2 * ρ * C_low + 1,
      (2 * cp.Bst + 2 * ρ * C_low + 1) + (cp.BE + 2 * ρ * C_low + 1),
      4 * Astar * cp.Bpin + 2 * ρ * C_low + 1,
      ((2 * cp.Bst + 2 * ρ * C_low + 1) + (cp.BE + 2 * ρ * C_low + 1)) +
        (4 * C_Fa + 4) * (4 * Astar * cp.Bpin + 2 * ρ * C_low + 1),
      max cp.Dpin (D_low + 1),
      max (cp.Dpin + 2) (D_low + 1),
      max (max cp.Dpin (D_low + 1)) (max (cp.Dpin + 2) (D_low + 1)),
      (2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2) *
        (((2 * cp.Bst + 2 * ρ * C_low + 1) + (cp.BE + 2 * ρ * C_low + 1)) +
          (4 * C_Fa + 4) * (4 * Astar * cp.Bpin + 2 * ρ * C_low + 1)),
      max (max cp.Dpin (D_low + 1)) (max (cp.Dpin + 2) (D_low + 1)) + 2⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMw_ge576 : 576 ≤ cs.M_w := by rw [hMw_eq]; exact hMsc_576.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMw_geMsc : M_sc ≤ cs.M_w := by rw [hMw_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hMw_geMtr : M_tr + 2 ≤ cs.M_w := by rw [hMw_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hMw_geMir : M_ir ≤ cs.M_w := by rw [hMw_eq]; exact le_max_right _ _
  have hB_eq' : cs.B = 2 * cs.M_w + 4 := by rw [hB_eq, hMw_eq]
  have hB_ge1 : 1 ≤ cs.B := by linarith only [hB_eq', hMw_ge576]
  have hcd_pos : 0 < cs.c_d := by rw [hcd_eq]; exact lt_min (by positivity) (lt_min one_pos hAstar)
  have hCcau_ge2 : 2 ≤ cs.C_cau := by
    rw [hCcau_eq]
    have h1 : (1 : ℝ) ≤ (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2 :=
      one_le_pow₀ (le_max_left _ _)
    linarith only [h1]
  have hCQsup_pos : 0 < cs.C_Qsup := by
    rw [hCQsup_eq]; have := cp.Bst_nonneg; positivity
  have hCQE_pos : 0 < cs.C_QE := by
    rw [hCQE_eq]; have := cp.BE_nonneg; positivity
  have hCQ_eq' : cs.C_Q = cs.C_Qsup + cs.C_QE := by rw [hCQ_eq, hCQsup_eq, hCQE_eq]
  have hCpin_pos : 0 < cs.C_pin := by
    rw [hCpin_eq]; have := cp.Bpin_nonneg; positivity
  have hCfilt_eq' : cs.C_filt = cs.C_Q + (4 * C_Fa + 4) * cs.C_pin := by
    rw [hCfilt_eq, hCQ_eq, hCpin_eq]
  have hCfilt_pos : 0 < cs.C_filt := by rw [hCfilt_eq', hCQ_eq']; positivity
  have hCout_eq' : cs.C_out = cs.C_cau * cs.C_filt := by rw [hCout_eq, hCcau_eq, hCfilt_eq]
  have hCout_pos : 0 < cs.C_out := by rw [hCout_eq']; nlinarith only [hCcau_ge2, hCfilt_pos]
  have hDfilt_eq' : cs.D_filt = max cs.D_Q cs.D_pin := by rw [hDfilt_eq, hDQ_eq, hDpin_eq]
  have hDout_eq' : cs.D_out = cs.D_filt + 2 := by rw [hDout_eq, hDfilt_eq]
  have hDQ_nn : 0 ≤ cs.D_Q := by rw [hDQ_eq]; exact le_trans (by linarith only [hDlow_nn]) (le_max_right _ _)
  have hDpin_nn : 0 ≤ cs.D_pin := by rw [hDpin_eq]; exact le_trans (by linarith only [hDlow_nn]) (le_max_right _ _)
  have hDfilt_nn : 0 ≤ cs.D_filt := by rw [hDfilt_eq']; exact hDQ_nn.trans (le_max_left _ _)
  have hDout_nn : 0 ≤ cs.D_out := by linarith only [hDout_eq', hDfilt_nn]
  let β₀ : ℝ := max (max (max β_prof β_sc) (max β_tr β_ir))
    (max (max (max β_tc β_H1) (max β_Z β_R)) (max (max β_low β_ref) β_abig))
  refine ⟨cs.B, cs.C_out, cs.D_out, β₀, hB_ge1, hCout_pos, hDout_nn, fun β hβ => ?_⟩
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  have hβ_prof : β_prof ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_sc : β_sc ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_tr : β_tr ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_ir : β_ir ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_tc : β_tc ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_H1 : β_H1 ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_Z : β_Z ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_R : β_R ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_low : β_low ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_ref : β_ref ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_abig : β_abig ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  -- Instantiate all upstream families at `β`
  obtain ⟨ha, Ps, s, Z, ⟨ξm, hξm, hmax, hPsdef⟩,
    ha1, hP12, hPs12, hP_Ps1, hP_Ps2, hP_exp, haP, haPs,
    hZ10, hZPs, hZ_le, hZ_eq, hεrel_half,
    hs1, hs_Kg, hs_xh, hxh_74, hxc_lo, hxh_hi, hxc_gauss, hxc_adj, hxh_adj,
    hobs_sub40, hexp_xh, hexp_end, hrel, hW_den, hcold_Y1', hpin_sub,
    hFa_dom, hFa_rep1, hFa_rep2, hFa_cold, hFa_strip, hpin_den, hCpinc, hPr_facts⟩ :=
    hprof_fam β hβ_prof
  have hobs_sub : R10.obsStrip P M ⊆ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) :=
    (R10.obsStrip_mono (by linarith only [hP12]) (le_max_left M 40)).trans hobs_sub40
  obtain ⟨_, Pr, Γ, Φ, Ps_sc, _, hPE, hPμ, hPμI, hPF, HΓ, HΦ,
    ⟨ξm_sc, hξm_sc, hmax_sc, hPs_sc_def⟩, hsc_at⟩ := hsc_fam β hβ_sc
  obtain ⟨_, Pr_tr, Γ_tr, Φ_tr, Ps_tr, hPs_tr0, hPE_tr, hPμ_tr, _, hPF_tr, HΓ_tr, HΦ_tr,
    ⟨ξm_tr, hξm_tr, hmax_tr, hPs_tr_def⟩, _, htr_at⟩ := htr_fam β hβ_tr
  obtain ⟨_, Pr_ir, _, _, R_ir, Ps_ir, _, hPE_ir, hPμ_ir, _, hPF_ir, _, _, HR_ir,
    ⟨ξm_ir, hξm_ir, hmax_ir, hPs_ir_def⟩, hir_at⟩ := hir_fam β hβ_ir
  obtain ⟨_, Pr_tc, _, Ps_tc, _, _, _, _, hPF_tc, _,
    ⟨ξm_tc, hξm_tc, hmax_tc, hPs_tc_def⟩, hFi_tc, hFm_tc, _⟩ := htc_fam β hβ_tc
  obtain ⟨hy_box, hy_Gt⟩ := hZ_fam β hβ_Z ν hνI
  obtain ⟨Fa_facts, _⟩ := hR_fam β hβ_R ν hνI y hy_box hy_Gt
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1_fam β hβ_H1 ν hνI y hy_box hy_Gt
  obtain ⟨_, Pr_low, R_low, _, _, projS_low, projA_low, hPE_low, hPμ_low, hPF_low, HR_low,
    hS_low, _, _, _, hP_split_low, hrankS_low, hrankA_low, _, _, _, _, hlow_pts⟩ := hlow_fam β hβ_low
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpin_nz, _, _, _, _, hFa_y0_fn⟩ := href_fam β hβ_ref
  obtain ⟨ha_big, _, _⟩ := habig_fam β hβ_abig ν hνI
  -- Unify `Ps` across all upstream calls
  have hPs_unif : ∀ ξ' ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ') →
      asmP K K' β ν y ξ' = Ps := fun ξ' hξ' hmax' => by
    rw [hPsdef]; unfold asmP; rw [le_antisymm (hmax' ξm hξm) (hmax ξ' hξ')]
  have hPs_sc_eq : Ps_sc = Ps := hPs_sc_def.trans (hPs_unif ξm_sc hξm_sc hmax_sc)
  have hPs_ir_eq : Ps_ir = Ps := hPs_ir_def.trans (hPs_unif ξm_ir hξm_ir hmax_ir)
  have hPs_tc_eq : Ps_tc = Ps := hPs_tc_def.trans (hPs_unif ξm_tc hξm_tc hmax_tc)
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := hPs_unif ξ1 hξ1 hmax1
  rw [hPs_ξ1] at hcoldf
  -- Canonical coupled operator `𝓛` and resolvent `R` on `Pr`
  let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨R, HR, hRd, _, _⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  -- Identify `Pr_tr`, `Pr_ir`, `Pr_low`, `Pr_tc` with `Pr`
  have hPE_tr_eq : Pr_tr.E = Pr.E := hPE_tr.trans hPE.symm
  have hPμ_tr_eq : Pr_tr.μ = Pr.μ := hPμ_tr.trans hPμ.symm
  have hPF_tr_eq : Pr_tr.F = Pr.F := funext fun x => (hPF_tr x).trans (hPF x).symm
  have hV_tr_eq : Pr_tr.Vm.f = Pr.Vm.f := funext fun x => by
    show Pr_tr.μ - Pr_tr.E x = Pr.μ - Pr.E x; rw [hPE_tr_eq, hPμ_tr_eq]
  obtain ⟨_, hΦ_tr_eq⟩ := common_resolvent_eq ha hν1 hν2.le hV_tr_eq HΦ_tr HΦ
  have hPE_ir_eq : Pr_ir.E = Pr.E := hPE_ir.trans hPE.symm
  have hPμ_ir_eq : Pr_ir.μ = Pr.μ := hPμ_ir.trans hPμ.symm
  have hPF_ir_eq : Pr_ir.F = Pr.F := funext fun x => (hPF_ir x).trans (hPF x).symm
  obtain ⟨h𝓛_ir, hR_ir_eq⟩ :=
    coupled_resolvent_eq ha hν1 hν2.le hν0 hPE_ir_eq hPμ_ir_eq hPF_ir_eq HR_ir HR
  have hPE_low_eq : Pr_low.E = Pr.E := hPE_low.trans hPE.symm
  have hPμ_low_eq : Pr_low.μ = Pr.μ := hPμ_low.trans hPμ.symm
  have hPF_low_eq : Pr_low.F = Pr.F := funext fun x => (hPF_low x).trans (hPF x).symm
  obtain ⟨h𝓛_low, hR_low_eq⟩ :=
    coupled_resolvent_eq ha hν1 hν2.le hν0 hPE_low_eq hPμ_low_eq hPF_low_eq HR_low HR
  have hS_sub : sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 := fun w hw => by
    have := hS_low hw; rwa [h𝓛_low] at this
  have hρa_pos : 0 < ρ * a := mul_pos hρ0 ha
  let projC := rieszP R 0 (ρ * a)
  let Qc := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
  have hriesz_eq : projC = rieszP R_low 0 (ρ * a) := by
    show rieszP R 0 (ρ * a) = rieszP R_low 0 (ρ * a)
    unfold rieszP cInt; congr 1
    refine circleIntegral.integral_congr hρa_pos.le fun w hw => ?_
    rw [hR_low_eq w (hS_sub hw)]
  have hP_split : projC = projS_low + projA_low := hriesz_eq.trans hP_split_low
  -- Elementary scale facts & profile facts for `Pr`
  have hP0 : 0 < P := by linarith only [hP12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs0 : 0 < Ps := by linarith only [hPs12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  obtain ⟨hEc, hFc, hE_glob, hF_glob, hE_s3, hF_s3, hF_74, hE_cold, hE_core,
    hcold_EF, hhot_EF, hFa_hot⟩ := hPr_facts Pr hPE hPF
  -- `(4 A_* + 1) a^{14} ≤ Ps / 4` from `a ≥ 2^{18} * 15! * (4 A_* + 1)` and `exp(a/2) ≤ 2 Ps`
  have hA14_Ps : (4 * Astar + 1) * a ^ 14 ≤ Ps / 4 := by
    have ha_req : 2 ^ 18 * ((15 : ℕ)! : ℝ) * (4 * Astar + 1) ≤ a :=
      (le_max_left _ _).trans ha_big
    have hexp := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 15
    have h15 : (a / 2) ^ 15 / ((15 : ℕ)! : ℝ) = a ^ 15 / (2 ^ 15 * ((15 : ℕ)! : ℝ)) := by ring
    rw [h15, div_le_iff₀ (by positivity)] at hexp
    have ha15 : a ^ 15 ≤ 2 ^ 16 * ((15 : ℕ)! : ℝ) * Ps := by
      have h2Ps : Real.exp (a / 2) ≤ 2 * Ps := hP_exp.trans hP_Ps1
      calc a ^ 15 ≤ Real.exp (a / 2) * (2 ^ 15 * ((15 : ℕ)! : ℝ)) := hexp
        _ ≤ (2 * Ps) * (2 ^ 15 * ((15 : ℕ)! : ℝ)) := mul_le_mul_of_nonneg_right h2Ps (by positivity)
        _ = 2 ^ 16 * ((15 : ℕ)! : ℝ) * Ps := by ring
    have ha14 : (4 * Astar + 1) * a ^ 14 * a ≤ (Ps / 4) * a := by
      calc (4 * Astar + 1) * a ^ 14 * a = (4 * Astar + 1) * a ^ 15 := by ring
        _ ≤ (4 * Astar + 1) * (2 ^ 16 * ((15 : ℕ)! : ℝ) * Ps) :=
            mul_le_mul_of_nonneg_left ha15 (by positivity)
        _ = (Ps / 4) * (2 ^ 18 * ((15 : ℕ)! : ℝ) * (4 * Astar + 1)) := by ring
        _ ≤ (Ps / 4) * a := mul_le_mul_of_nonneg_left ha_req (by positivity)
    exact le_of_mul_le_mul_right ha14 ha
  have h4A_Ps2 : 4 * Astar * a ^ 2 ≤ Ps / 2 := by
    have h1 : a ^ 2 ≤ a ^ 14 := pow_le_pow_right₀ ha1 (by norm_num)
    have h2 : 4 * Astar * a ^ 2 ≤ (4 * Astar + 1) * a ^ 14 := by nlinarith only [h1, hAstar, pow_pos ha 2]
    linarith only [h2, hA14_Ps, hPs0]
  have h4A_Ps12 : 4 * Astar * a ^ 2 ≤ Ps ^ 2 / a ^ 12 := by
    rw [le_div_iff₀ (pow_pos ha 12)]
    have h1 : 4 * Astar * a ^ 2 * a ^ 12 ≤ (4 * Astar + 1) * a ^ 14 := by
      nlinarith only [pow_pos ha 14, hAstar]
    nlinarith only [h1, hA14_Ps, hPs1, hPs0]
  -- Core `[x(-Z), x(Z)] ⊆ obsStrip Ps_sc (K_Z + 1)`
  have hcore_in_obs : Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) ⊆ R10.obsStrip Ps_sc (K_Z + 1) := by
    rw [hPs_sc_eq]
    intro x hx
    have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
    have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
    have hlogPs : 2 ≤ Real.log Ps := by
      have h1 : Real.exp 2 ≤ Ps := by
        have h2 : Real.exp 2 ≤ 9 := by
          have : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le this 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        linarith only [h2, hPs12]
      exact (Real.le_log_iff_exp_le hPs0).mpr h1
    have hx_lo := hx.1; have hx_hi := hx.2; unfold xof at hx_lo hx_hi
    have h1 : -Z - innerC0 ≤ Ps * (x - 1) := by
      have := (div_le_iff₀ hPs0).mp (show (-Z - innerC0) / Ps ≤ x - 1 by linarith only [hx_lo])
      linarith only [this]
    have h2 : Ps * (x - 1) ≤ Z - innerC0 := by
      have := (le_div_iff₀ hPs0).mp (show x - 1 ≤ (Z - innerC0) / Ps by linarith only [hx_hi])
      linarith only [this]
    refine ⟨by linarith only [hxc_lo, hx.1], abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [hZ_eq] at h1; nlinarith only [h1, hc0_lo, hc0_hi, hlogPs]
    · rw [hZ_eq] at h2; nlinarith only [h2, hc0_lo, hc0_hi, hlogPs]
  -- Reaction total mass and outside-core bound `hr_out`
  have hRtot_i : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0) :=
    hFi_tc.congr_fun (fun x _ => by dsimp only; rw [hPF_tc x, hPF x]) measurableSet_Ioi
  have hRtot : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x ≤ 3 * Ps := by
    have heq : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x = ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr_tc.F x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [hPF x, hPF_tc x]
    rw [heq, ← hPs_tc_eq]; exact hFm_tc
  have hr_out : ∀ x, 0 < x → x ∉ Ico (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) → ν⁻¹ * Pr.F x ≤ 1 := by
    intro x hx0 hxnot
    have hν2' : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
    by_cases hlt : x < xof Ps innerC0 (-Z)
    · have hEx := hE_cold x ⟨hx0, hlt.le⟩
      have hlogPs : 10 ≤ Real.log Ps := by
        have h1 : Real.exp 10 ≤ Ps := by
          have : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have h10 := pow_le_pow_left₀ (Real.exp_pos 1).le this 10
          rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith only [h10, hPs12]
        exact (Real.le_log_iff_exp_le hPs0).mpr h1
      have hlogP10 : 10 ≤ Real.log P := by
        have h1 : Real.exp 10 ≤ P := by
          have : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have h10 := pow_le_pow_left₀ (Real.exp_pos 1).le this 10
          rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith only [h10, hP12]
        exact (Real.le_log_iff_exp_le hP0).mpr h1
      have hlogPs_le : Real.log Ps ≤ Real.log P + 1 := by
        have h1 := Real.log_le_log hPs0 hP_Ps2
        rw [Real.log_mul two_ne_zero hP0.ne'] at h1
        linarith only [h1, Real.log_two_lt_d9]
      have hx10_in : 1 + (-(10 * Real.log Ps) - innerC0) / Ps ∈ R10.obsStrip P (max M 40) := by
        have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
        have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
        have h1 : 10 * Real.log Ps ≤ 10 * Real.log P + 10 := by linarith only [hlogPs_le]
        have hpos_x : 0 ≤ 1 + (-(10 * Real.log Ps) - innerC0) / Ps := by
          have hlogPs_a : Real.log Ps ≤ 2 * a := by
            have h1' : Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) :=
              (hP_Ps2.trans (mul_le_mul_of_nonneg_left (Pstar_bounds ha1).2 zero_le_two)).trans_eq (by ring)
            have h2' := Real.log_le_log hPs0 h1'
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
              Real.log_mul (by norm_num) (Real.sqrt_pos.mpr ha).ne', Real.log_sqrt ha.le] at h2'
            have h8 : Real.log 8 ≤ 3 := by
              rw [show (8 : ℝ) = 2 * (2 * 2) by norm_num, Real.log_mul two_ne_zero (by norm_num),
                Real.log_mul two_ne_zero two_ne_zero]; linarith only [Real.log_two_lt_d9]
            have hlg_a : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha).trans (by linarith only [ha1])
            have ha1200 : 1200 ≤ a := (le_max_right _ _).trans ha_big
            linarith only [h2', h8, hlg_a, ha1200]
          have : -(1 / 2 : ℝ) ≤ (-(10 * Real.log Ps) - innerC0) / Ps := by
            rw [le_div_iff₀ hPs0]; nlinarith only [hlogPs_a, haPs, hc0_hi, hPs12]
          linarith only [this]
        refine ⟨hpos_x, abs_le.mpr ?_⟩
        have hM40 : 40 * Real.log P ≤ max M 40 * Real.log P :=
          mul_le_mul_of_nonneg_right (le_max_right M 40) (by linarith only [hlogP10])
        have hval : innerC0 + P * (1 + (-(10 * Real.log Ps) - innerC0) / Ps - 1) =
            innerC0 + (P / Ps) * (-(10 * Real.log Ps) - innerC0) := by ring
        rw [hval]
        have hPPs2 : P / Ps ≤ 2 := (div_le_iff₀ hPs0).mpr hP_Ps1
        have hPPs0 : 0 ≤ P / Ps := div_nonneg hP0.le hPs0.le
        have hterm_le : 0 ≤ 10 * Real.log Ps + innerC0 := by linarith only [hlogPs, hc0_lo]
        constructor
        · have hlow : -(2 * (10 * Real.log Ps + innerC0)) ≤ (P / Ps) * (-(10 * Real.log Ps) - innerC0) := by
            nlinarith only [hPPs2, hterm_le]
          linarith only [hlow, h1, hc0_lo, hc0_hi, hlogP10, hM40]
        · have hhi : (P / Ps) * (-(10 * Real.log Ps) - innerC0) ≤ 0 := by nlinarith only [hPPs0, hterm_le]
          linarith only [hhi, hc0_hi, hlogP10, hM40]
      have hxc_le_10 : xof Ps innerC0 (-Z) ≤ 1 + (-(10 * Real.log Ps) - innerC0) / Ps :=
        (hobs_sub40 hx10_in).1
      have hx_tr : x ∈ Icc (0 : ℝ) (1 + (-(10 * Real.log Ps) - innerC0) / Ps) :=
        ⟨hx0.le, hlt.le.trans hxc_le_10⟩
      obtain ⟨_, _, _, hfx⟩ := hcoldf x hx_tr
      rw [hf0] at hfx
      have hβ0 : 0 < β := Fa_facts.hβ
      have hβ_le_P : β ≤ P := by
        have h1 := (abs_le.mp Fa_facts.hPβ).1
        show β ≤ Pstar a
        nlinarith only [h1, ha_big, hβ0, le_max_right (2 ^ 18 * ((15 : ℕ)! : ℝ) * (4 * Astar + 1)) (1200 : ℝ)]
      have hβν_Ps : β * ν ≤ 2 * Ps := by
        nlinarith only [hβ_le_P, hP_Ps1, hν2, hβ0]
      have hFx_eq : Pr.F x = Pr.E x * asmF K K' β ν y x := by
        rw [hPF x, hPE, max_eq_left hx0.le]
      rw [hFx_eq]
      have hPs40 : Ps ^ (-(40 : ℝ)) ≤ 1 / Ps ^ 2 := by
        calc Ps ^ (-(40 : ℝ)) ≤ Ps ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
          _ = 1 / Ps ^ 2 := by
              rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hPs0.le, Real.rpow_natCast, one_div]
      calc ν⁻¹ * (Pr.E x * asmF K K' β ν y x)
          ≤ 2 * (Ps ^ (-(40 : ℝ)) * (2 * Ps)) :=
            mul_le_mul hν2' (mul_le_mul hEx (hfx.trans hβν_Ps) (Fa_facts.fpos x hx0.le).le (Real.rpow_nonneg hPs0.le _))
              (mul_nonneg (Pr.hE0 x) (Fa_facts.fpos x hx0.le).le) zero_le_two
        _ ≤ 2 * ((1 / Ps ^ 2) * (2 * Ps)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPs40 (by positivity)) zero_le_two
        _ = 4 / Ps := by field_simp [hPs0.ne']; ring
        _ ≤ 1 := (div_le_one hPs0).mpr (by linarith only [hPs12])
    · push Not at hlt
      have hge : xof Ps innerC0 Z ≤ x := by
        by_contra hlt2; push Not at hlt2; exact hxnot ⟨hlt, hlt2⟩
      have hP20 : P ^ (-H - 20) ≤ 1 / 2 := by
        calc P ^ (-H - 20) ≤ P ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
          _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
          _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos (by linarith only [hP12])
      have hFx_half : Pr.F x ≤ 1 / 2 := by
        rcases le_or_gt x 3 with hx3 | hx3
        · have hx_s3 : x ∈ Icc s 3 := ⟨by linarith only [hs_xh, hge, show (0 : ℝ) < 1 / P by positivity], hx3⟩
          have hxs_le : xof Ps innerC0 Z - 1 / P - s ≤ x - s := by
            linarith only [hge, show (0 : ℝ) < 1 / P by positivity]
          have he : Real.exp (-((1 / 100 : ℝ) * P * (x - s))) ≤ P ^ (-H - 20) :=
            (Real.exp_le_exp.mpr (by nlinarith only [hP0, hxs_le])).trans hexp_xh
          have hP3 : P ^ 3 * P ^ (-H - 20) ≤ 1 / 2 := by
            rw [← Real.rpow_natCast P 3, ← Real.rpow_add hP0]
            calc P ^ ((3 : ℕ) + (-H - 20)) ≤ P ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hP1 (by push_cast; linarith only [hH6])
              _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
              _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos (by linarith only [hP12])
          exact (hF_s3 x hx_s3).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans hP3)
        · exact (hF_74 x (by linarith only [hx3])).trans hP20
      calc ν⁻¹ * Pr.F x ≤ 2 * (1 / 2) := mul_le_mul hν2' hFx_half (Pr.hF0 x) zero_le_two
        _ = 1 := by norm_num
  -- Reference column `y0Norm` bound on `obsStrip P M`
  have hFa_y0_M : R10.y0Norm ha Pr P M Fa ≤ C_Fa * P := by
    have hM1 : R10.y0Norm ha Pr P (max M 1) Fa ≤ C_Fa * P := hFa_y0_fn Pr hPE
    unfold R10.y0Norm at hM1 ⊢
    have h1 := R10.stripSup_le (R10.stripSup_nonneg ha P (max M 1) Fa) fun x hx =>
      ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 (le_max_left M 1) hx),
       R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 (le_max_left M 1) hx)⟩
    linarith only [h1, hM1]
  have hFa_sup : R10.stripSup ha P M Fa ≤ C_Fa * P := by
    unfold R10.y0Norm at hFa_y0_M
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ :=
      mul_nonneg (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ))) (norm_nonneg _)
    linarith only [hFa_y0_M, hE0]
  have hFa_SE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
    unfold R10.y0Norm at hFa_y0_M
    linarith only [hFa_y0_M, R10.stripSup_nonneg ha P M Fa]
  -- Transfer low contour prepared bounds from `Pr_low, R_low` to `Pr, R`
  have hcontour : ∀ w ∈ sphere (0 : ℂ) (ρ * a),
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) ≤
          C_low * a ^ D_low / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ ≤
          C_low * a ^ D_low / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ C_low * a ^ D_low / P := by
    intro w hw g hg
    let ζ : ℂ := w / (a : ℂ)
    have hζ_mem : ζ ∈ sphere (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [ζ]
      rw [norm_div, mem_sphere_zero_iff_norm.mp hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_div_cancel_right₀ ρ ha.ne'
    have hζ_th : ζ ∈ Metric.thickening δ_low (sphere (0 : ℂ) ρ) :=
      Metric.self_subset_thickening hδ_low _ hζ_mem
    have haζ : (a : ℂ) * ζ = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
    obtain ⟨_, _, hsum⟩ := (hlow_pts g hg).1 ζ hζ_th
    rw [haζ, hR_low_eq w (hS_sub hw)] at hsum
    have hSE_eq : (Pr_low.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
      profile_SE_eq hPE_low_eq
    have hy0_eq : R10.y0Norm ha Pr_low P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) =
        R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) := by
      unfold R10.y0Norm; rw [hSE_eq]
    rw [hy0_eq] at hsum; unfold R10.y0Norm at hsum
    have hs0 := R10.stripSup_nonneg ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g))
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ :=
      mul_nonneg (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ))) (norm_nonneg _)
    have hp0 := norm_nonneg (R10.pinX ha ω P (asmW' K K' β ν y) (R w g))
    exact ⟨by linarith only [hsum, hE0, hp0], by linarith only [hsum, hs0, hp0],
      by linarith only [hsum, hs0, hE0]⟩
  -- Exponent inequalities
  have hpow_le : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → a ^ e₁ ≤ a ^ e₂ := fun h =>
    Real.rpow_le_rpow_of_exponent_le ha1 h
  have hpow_Dpin_Q : a ^ cp.Dpin ≤ a ^ cs.D_Q := hpow_le (by rw [hDQ_eq]; exact le_max_left _ _)
  have hpow_Dlow_Q : a ^ (D_low + 1) ≤ a ^ cs.D_Q := hpow_le (by rw [hDQ_eq]; exact le_max_right _ _)
  have hpow_Dpin2_pin : a ^ (cp.Dpin + 2) ≤ a ^ cs.D_pin := hpow_le (by rw [hDpin_eq]; exact le_max_left _ _)
  have hpow_Dlow_pin : a ^ (D_low + 1) ≤ a ^ cs.D_pin := hpow_le (by rw [hDpin_eq]; exact le_max_right _ _)
  have hpow_Q_f : a ^ cs.D_Q ≤ a ^ cs.D_filt := hpow_le (by rw [hDfilt_eq']; exact le_max_left _ _)
  have hpow_pin_f : a ^ cs.D_pin ≤ a ^ cs.D_filt := hpow_le (by rw [hDfilt_eq']; exact le_max_right _ _)
  have haDout_split : a ^ cs.D_filt * a ^ 2 = a ^ cs.D_out := by
    rw [hDout_eq', Real.rpow_add ha, Real.rpow_two]
  -- Core pointwise bounds on the wider transition strip `Re z ≥ -c_strip a`, `M_w a ≤ ‖z‖ ≤ 4 A_* a²`
  have hwider_core : ∀ z : ℂ, -(c_strip * a) ≤ z.re → cs.M_w * a ≤ ‖z‖ →
      ‖z‖ ≤ 4 * Astar * a ^ 2 →
      z ∈ nonEig 𝓛 ∧
      R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
        let U := R z g
        let UQ := R z (Qc g)
        let kf := R10.filterK ha ω P (asmW' K K' β ν y) z UQ
        let Wf := R10.filterW ha ω P (asmW' K K' β ν y) Fa z UQ
        let vf := R10.filterV ha ω P (asmW' K K' β ν y) z UQ
        (R10.pairFormDomain ha U ∧
         R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa U) ≤ cs.C_Q * a ^ cs.D_Q / P ∧
         ‖R10.pinX ha ω P (asmW' K K' β ν y) U‖ ≤ cs.C_pin * a ^ cs.D_pin / (P * ‖z‖)) ∧
        (R10.pairFormDomain ha UQ ∧
         R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa UQ) ≤ cs.C_Q * a ^ cs.D_Q / P ∧
         ‖R10.pinX ha ω P (asmW' K K' β ν y) UQ‖ ≤ cs.C_pin * a ^ cs.D_pin / (P * ‖z‖)) ∧
        (R10.stripSup ha P M Wf ≤ (cs.C_Qsup + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P ∧
         a ^ (-(1 / 4 : ℝ)) *
           ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Wf.1‖ ≤
             (cs.C_QE + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P ∧
         ‖kf‖ ≤ 2 * cs.C_pin * a ^ cs.D_filt / P ∧
         ‖vf‖ ≤ 2 * cs.C_pin * a ^ cs.D_filt / P) := by
    intro z hre hzlo hzhi
    have hz_ge_Msc : M_sc * a ≤ ‖z‖ := (mul_le_mul_of_nonneg_right hMw_geMsc ha.le).trans hzlo
    have hz_ge_Mir : M_ir * a ≤ ‖z‖ := (mul_le_mul_of_nonneg_right hMw_geMir ha.le).trans hzlo
    have hz_le_2A' : ‖z‖ ≤ 2 * (2 * Astar) * a ^ 2 := by linarith only [hzhi]
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hMw_ge576, hzlo, ha1]
    have ha_le_z : a ≤ ‖z‖ := by nlinarith only [hMw_ge576, hzlo, ha1]
    have hz10a : 10 * a ≤ ‖z‖ := by nlinarith only [hMw_ge576, hzlo, ha1]
    have hR_ge2 : 2 ≤ ‖z‖ := by nlinarith only [hz10a, ha1]
    have h2ρa_le : 2 * (ρ * a) ≤ ‖z‖ := by nlinarith only [hρ32, ha_le_z, ha1]
    have hzsec : -(11 / 20 * ‖z‖) ≤ z.re := by nlinarith only [hre, hc_le, hz10a, ha]
    have hzPs2 : ‖z‖ ≤ Ps / 2 := hzhi.trans h4A_Ps2
    have hzPs : ‖z‖ ≤ Ps := by linarith only [hzPs2, hPs0]
    have hzP : ‖z‖ ≤ P := by linarith only [hzPs2, hP_Ps2]
    have hzreP : -(P / 4) ≤ z.re := by nlinarith only [hre, hc_le, haP, hP0, ha]
    have hza_lo : M_tr * a ≤ ‖z - (a : ℂ)‖ := by
      have htri := norm_sub_norm_le z (a : ℂ)
      have haC : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      rw [haC] at htri
      have h1 : (M_tr + 2) * a ≤ ‖z‖ := (mul_le_mul_of_nonneg_right hMw_geMtr ha.le).trans hzlo
      linarith only [htri, h1, ha]
    have hza_hi : ‖z - (a : ℂ)‖ ≤ (4 * Astar + 1) * a ^ 2 := by
      have htri := norm_sub_le z (a : ℂ)
      have haC : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      rw [haC] at htri
      have ha_a2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [htri, hzhi, ha_a2]
    obtain ⟨hΓ, hzΓ, hzΦ, _, _, _, _, _, _, _, hlocr_sc, _⟩ := hsc_at z hre hz_ge_Msc hz_le_2A'
    obtain ⟨_, _, _, huS_conj, huS_tr, hinvS_conj1, hinvS_conj2⟩ := htr_at z hre hza_lo hza_hi
    obtain ⟨_, _, hzL_ir, _, hR_ir_norm⟩ := hir_at z hre hz_ge_Mir (by rw [hPs_ir_eq]; exact hzhi.trans h4A_Ps12)
    have hΓ_eq : Γ_tr z = Γ z := thermal_resolvent_eq ha HΓ_tr HΓ hzΓ
    have hΦ_eq : Φ_tr z = Φ z := hΦ_tr_eq z hzΦ
    have hschur_eq : schurOp (Pr_tr.Sr hν0) Pr_tr.ME (Γ_tr z) (Φ_tr z) =
        schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
      have hME_eq : (Pr_tr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.ME.op :=
        mult_op_eq hPE_tr_eq
      unfold schurOp; rw [profile_Sr_eq hν0 hPF_tr_eq, hME_eq, hΓ_eq, hΦ_eq]
    have huS : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) := by rwa [← hschur_eq]
    have hinvS : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ C_inv * a ^ 2 := by
      rw [← hschur_eq]
      exact (norm_ring_inverse_conjU (gaugeU (a := a) (c₀ := innerC0) hPs_tr0).symm _ huS_conj).trans
        (hinvS_conj1.trans hinvS_conj2)
    have hzR : z ∈ nonEig 𝓛 := by rwa [h𝓛_ir] at hzL_ir
    have hR_norm : ‖R z‖ ≤ 2 * C_ir * (a + 1) ^ 3 := by rwa [hR_ir_eq z hzR] at hR_ir_norm
    have hz_out : ρ * a < dist z 0 := by rw [dist_zero_right]; linarith only [h2ρa_le, hρa_pos]
    have hQc_eq : R z * Qc = R z + cauchyRes R 0 (ρ * a) z :=
      resolvent_mul_one_sub_rieszP_out HR hρa_pos hS_sub (hRd.continuousOn.mono hS_sub) hz_out hzR
    refine ⟨hzR, hQc_eq, fun g hg => ?_⟩
    -- 1. Core + `c/a`-adjoining amplitude bound (`trans_core_and_adj_amp_at`)
    have hlocr_core : ∀ h' : Lp ℂ 2 (ouMeasure a),
        ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
          ‖ouRep ha (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ +
          ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
            (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
            C_sc * a ^ 3 * ‖h'‖ := fun h' x hx => hlocr_sc h' x (hcore_in_obs hx)
    obtain ⟨hU_amb_P, hU_amp⟩ :=
      trans_core_and_adj_amp_at Pr ha ha1 hν1 hν2 hν0 hPμI.1 hPμI.2 hEc hFc HΓ HΦ HR
        rfl hP12 hPs12 hP_Ps1 hP_Ps2 hP_exp haP hAstar hH6 hJ0 hCN0 hDN0 hC_ir0.le hC_sc0.le hC_inv0.le
        hΓ hzΓ hzΦ hzR huS hinvS hR_norm hz10a hzhi hzsec hzP hzreP hZ10
        hs1 hs_Kg hs_xh hxh_74 hxc_lo hxh_hi hxc_gauss hxh_adj hxc_adj
        hE_glob hF_glob hE_s3 hF_s3 hF_74 hE_cold hcold_EF hhot_EF hexp_xh hexp_end
        hRtot_i hRtot hr_out hlocr_core hg
    -- 2. Apply `pre_pin_core_point` with `h_end = c_h / a` and `N_amp = C_amp * a ^ (D_N + 6)`
    have hhend0 : 0 < c_h / a := div_pos hch0 ha
    have hhend_a : c_h / a ≤ 1 / (4 * a) := by
      have hch14 : c_h ≤ 1 / 4 := by
        dsimp only [c_h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hAstar]
      rw [div_le_div_iff₀ ha (by positivity)]; nlinarith only [hch14, ha]
    have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
    have hxc_h : 1 / 2 ≤ xof Ps innerC0 (-Z) - c_h / a := by linarith only [hxc_adj, hhend_a, h12a]
    have hxh_h : xof Ps innerC0 Z + c_h / a ≤ 3 / 2 := by linarith only [hxh_adj, hhend_a, h12a]
    have hU_ord : ‖R z g‖ ≤ cp.C_ord * a ^ cp.D_ord :=
      hU_amb_P.trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr hP1))
    have hzN_le : ‖z‖ * (C_amp * a ^ (D_N + 6)) ≤ cp.C_z * a ^ cp.D_z := by
      show ‖z‖ * (C_amp * a ^ (D_N + 6)) ≤ (4 * Astar * C_amp) * a ^ (D_N + 8)
      calc ‖z‖ * (C_amp * a ^ (D_N + 6))
          ≤ (4 * Astar * a ^ 2) * (C_amp * a ^ (D_N + 6)) := mul_le_mul_of_nonneg_right hzhi (by positivity)
        _ = (4 * Astar * C_amp) * (a ^ (D_N + 6) * a ^ 2) := by ring
        _ = (4 * Astar * C_amp) * a ^ (D_N + 8) := by
            conv_rhs => rw [show D_N + 8 = (D_N + 6) + 2 by ring, Real.rpow_add ha, Real.rpow_two]
    have hep_le : (C_amp * a ^ (D_N + 6)) / (c_h / a) ≤ cp.C_ep * a ^ cp.D_ep := by
      show (C_amp * a ^ (D_N + 6)) / (c_h / a) ≤ (C_amp / c_h) * a ^ (D_N + 7)
      rw [div_div_eq_mul_div]
      conv_rhs => rw [show D_N + 7 = (D_N + 6) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
      have : C_amp * a ^ (D_N + 6) * a / c_h = C_amp / c_h * (a ^ (D_N + 6) * a) := by ring
      exact le_of_eq this
    obtain ⟨hU_dom, hU_Qsup0, hU_QE0, hU_pin0⟩ :=
      pre_pin_core_point cp Pr ha ha1 hν1 hν2 hν0 hPμI.1 hPμI.2 hEc hFc hPE hPF HR hzR
        rfl hP12 hPs12 hP_Ps1 hP_Ps2 hP_exp haP haPs hH6 hZ10 hZPs hZ_le
        hhend0 hhend_a (by positivity) le_rfl hzN_le hep_le hεrel_half
        hzsec hz10a hzP hzPs hzreP hs1 hs_Kg hs_xh hxh_74 hxc_lo hxh_hi hxc_gauss
        hxc_h hxh_h hobs_sub hE_glob hF_glob hE_s3 hF_s3 hF_74 hE_cold hE_core
        (fun x hx => hcold_EF x ⟨by linarith only [hx.1, hhend_a], hx.2⟩)
        (fun x hx => hhot_EF x ⟨hx.1, by linarith only [hx.2, hhend_a]⟩)
        hexp_xh hexp_end hrel hW_den hcold_Y1' hω hωs hpin_sub hFa_dom hFa_rep1 hFa_rep2
        hFa_cold hFa_strip hFa_hot hpin_den hCpinc hg hU_ord hU_amp
    -- Convert `hU_pin0` (`≤ Bpin a^Dpin / P`) to `≤ 4 A_* Bpin a^{Dpin + 2} / (P * ‖z‖)` using `‖z‖ ≤ 4 A_* a²`
    have hU_pin_z : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
        (4 * Astar * cp.Bpin) * a ^ (cp.Dpin + 2) / (P * ‖z‖) := by
      have h1 : 1 ≤ 4 * Astar * a ^ 2 / ‖z‖ := (one_le_div hz_pos).mpr hzhi
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖
          ≤ (cp.Bpin * a ^ cp.Dpin / P) * 1 := by rw [mul_one]; exact hU_pin0
        _ ≤ (cp.Bpin * a ^ cp.Dpin / P) * (4 * Astar * a ^ 2 / ‖z‖) :=
            mul_le_mul_of_nonneg_left h1 (by have := cp.Bpin_nonneg; positivity)
        _ = (4 * Astar * cp.Bpin) * (a ^ cp.Dpin * a ^ 2) / (P * ‖z‖) := by ring
        _ = (4 * Astar * cp.Bpin) * a ^ (cp.Dpin + 2) / (P * ‖z‖) := by
            rw [Real.rpow_add ha, Real.rpow_two]
    have hU_Qsup : R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
        2 * cp.Bst * a ^ cs.D_Q / P :=
      hU_Qsup0.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_Dpin_Q (by have := cp.Bst_nonneg; positivity)) hP0.le)
    have hU_QE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤
        cp.BE * a ^ cs.D_Q / P :=
      hU_QE0.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_Dpin_Q cp.BE_nonneg) hP0.le)
    have hU_Qy0 : R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
        cs.C_Q * a ^ cs.D_Q / P := by
      unfold R10.y0Norm
      have hle : 2 * cp.Bst + cp.BE ≤ cs.C_Q := by
        rw [hCQ_eq]
        have h2ρ : 0 ≤ 2 * ρ * C_low := by positivity
        linarith only [h2ρ]
      calc R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) +
            a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
                (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖
          ≤ (2 * cp.Bst + cp.BE) * a ^ cs.D_Q / P := by
            linarith only [hU_Qsup, hU_QE,
              show (2 * cp.Bst + cp.BE) * a ^ cs.D_Q / P =
                2 * cp.Bst * a ^ cs.D_Q / P + cp.BE * a ^ cs.D_Q / P by ring]
        _ ≤ cs.C_Q * a ^ cs.D_Q / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _)) hP0.le
    have hU_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
        cs.C_pin * a ^ cs.D_pin / (P * ‖z‖) := by
      have hle : 4 * Astar * cp.Bpin ≤ cs.C_pin := by
        rw [hCpin_eq]
        have h2ρ : 0 ≤ 2 * ρ * C_low := by positivity
        linarith only [h2ρ]
      exact hU_pin_z.trans (div_le_div_of_nonneg_right
        (mul_le_mul hle hpow_Dpin2_pin (Real.rpow_nonneg ha.le _) hCpin_pos.le) (by positivity))
    -- 3. Exterior Cauchy subtraction `cauchyRes R 0 (ρ a) z g`
    obtain ⟨hC_dom, hC_Qsup0, hC_QE0, _, hC_pin0⟩ :=
      cauchyRes_pinProj_out_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hρa_pos HR hS_sub
        (hRd.continuousOn.mono hS_sub) hFa_dom (by positivity) (by positivity) (by positivity)
        (fun w hw => (hcontour w hw g hg).1)
        (fun w hw => (hcontour w hw g hg).2.1)
        (fun w hw => (hcontour w hw g hg).2.2) h2ρa_le
    have hfac_a : 2 * (ρ * a) / ‖z‖ * (C_low * a ^ D_low / P) =
        (2 * ρ * C_low) * a ^ (D_low + 1) / (P * ‖z‖) := by
      rw [Real.rpow_add ha, Real.rpow_one]; ring
    have hC_pin_bd : ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)‖ ≤
        (2 * ρ * C_low) * a ^ cs.D_pin / (P * ‖z‖) := by
      rw [hfac_a] at hC_pin0
      exact hC_pin0.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_Dlow_pin (by positivity)) (by positivity))
    have hfac1 : 2 * (ρ * a) / ‖z‖ ≤ 2 * ρ := by
      calc 2 * (ρ * a) / ‖z‖ = 2 * ρ * (a / ‖z‖) := by ring
        _ ≤ 2 * ρ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hz_pos).mpr ha_le_z) (by positivity)
        _ = 2 * ρ := mul_one _
    have ha_Dlow_Q : a ^ D_low ≤ a ^ cs.D_Q := (hpow_le (by linarith)).trans hpow_Dlow_Q
    have hC_Qsup_bd : R10.stripSup ha P M
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)) ≤
        (2 * ρ * C_low) * a ^ cs.D_Q / P :=
      hC_Qsup0.trans (by
        calc 2 * (ρ * a) / ‖z‖ * (C_low * a ^ D_low / P)
            ≤ (2 * ρ) * (C_low * a ^ cs.D_Q / P) :=
              mul_le_mul hfac1 (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_Dlow_Q hClow_pos) hP0.le) (by positivity) (by positivity)
          _ = (2 * ρ * C_low) * a ^ cs.D_Q / P := by ring)
    have hC_QE_bd : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)).1‖ ≤
        (2 * ρ * C_low) * a ^ cs.D_Q / P :=
      hC_QE0.trans (by
        calc 2 * (ρ * a) / ‖z‖ * (C_low * a ^ D_low / P)
            ≤ (2 * ρ) * (C_low * a ^ cs.D_Q / P) :=
              mul_le_mul hfac1 (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_Dlow_Q hClow_pos) hP0.le) (by positivity) (by positivity)
          _ = (2 * ρ * C_low) * a ^ cs.D_Q / P := by ring)
    -- 4. Combine `R z (Qc g) = R z g + cauchyRes R 0 (ρ a) z g`
    have hUQ_eq : R z (Qc g) = R z g + cauchyRes R 0 (ρ * a) z g := by
      have := congrArg (fun T => T g) hQc_eq
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply] using this
    have hUQ_dom : R10.pairFormDomain ha (R z (Qc g)) := by rw [hUQ_eq]; exact hU_dom.add hC_dom
    have hQp_add : R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g)) =
        R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g) +
        R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g) := by
      rw [hUQ_eq]; unfold R10.pinProj
      rw [R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2, add_smul]; abel
    have hUQ_Qsup : R10.stripSup ha P M
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤ cs.C_Qsup * a ^ cs.D_Q / P := by
      rw [hQp_add]
      have htri : R10.stripSup ha P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g) +
              R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)) ≤
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) +
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)) :=
        R10.stripSup_add_le (M := M) hP0
          (hU_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (R z g))))
          (hC_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g))))
      have hle : (2 * cp.Bst + 2 * ρ * C_low) * a ^ cs.D_Q / P ≤ cs.C_Qsup * a ^ cs.D_Q / P := by
        rw [hCQsup_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha.le _)) hP0.le
      linarith only [htri, hU_Qsup, hC_Qsup_bd, hle,
        show (2 * cp.Bst + 2 * ρ * C_low) * a ^ cs.D_Q / P =
          2 * cp.Bst * a ^ cs.D_Q / P + (2 * ρ * C_low) * a ^ cs.D_Q / P by ring]
    have hUQ_QE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ ≤
        cs.C_QE * a ^ cs.D_Q / P := by
      rw [hQp_add, Prod.fst_add, map_add]
      have h1 := (mul_le_mul_of_nonneg_left
        (norm_add_le
          ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1)
          ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)).1))
        (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))).trans_eq (mul_add _ _ _)
      have hle : (cp.BE + 2 * ρ * C_low) * a ^ cs.D_Q / P ≤ cs.C_QE * a ^ cs.D_Q / P := by
        rw [hCQE_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha.le _)) hP0.le
      linarith only [h1, hU_QE, hC_QE_bd, hle,
        show (cp.BE + 2 * ρ * C_low) * a ^ cs.D_Q / P =
          cp.BE * a ^ cs.D_Q / P + (2 * ρ * C_low) * a ^ cs.D_Q / P by ring]
    have hUQ_Qy0 : R10.y0Norm ha Pr P M
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤ cs.C_Q * a ^ cs.D_Q / P := by
      unfold R10.y0Norm; rw [hCQ_eq']
      linarith only [hUQ_Qsup, hUQ_QE,
        show (cs.C_Qsup + cs.C_QE) * a ^ cs.D_Q / P =
          cs.C_Qsup * a ^ cs.D_Q / P + cs.C_QE * a ^ cs.D_Q / P by ring]
    have hUQ_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ ≤
        cs.C_pin * a ^ cs.D_pin / (P * ‖z‖) := by
      rw [hUQ_eq, R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2]
      have ht1 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
          (4 * Astar * cp.Bpin) * a ^ cs.D_pin / (P * ‖z‖) :=
        hU_pin_z.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_Dpin2_pin (by have := cp.Bpin_nonneg; positivity)) (by positivity))
      have hle : (4 * Astar * cp.Bpin + 2 * ρ * C_low) * a ^ cs.D_pin / (P * ‖z‖) ≤
          cs.C_pin * a ^ cs.D_pin / (P * ‖z‖) := by
        rw [hCpin_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha.le _)) (by positivity)
      linarith only [norm_add_le (R10.pinX ha ω P (asmW' K K' β ν y) (R z g))
        (R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)), ht1, hC_pin_bd, hle,
        show (4 * Astar * cp.Bpin + 2 * ρ * C_low) * a ^ cs.D_pin / (P * ‖z‖) =
          (4 * Astar * cp.Bpin) * a ^ cs.D_pin / (P * ‖z‖) +
          (2 * ρ * C_low) * a ^ cs.D_pin / (P * ‖z‖) by ring]
    -- 5. Filtered outputs `(Wf, kf, vf)` of `UQ = R z (Qc g)`
    have hzP_lo : (P + ‖z‖) / 2 ≤ ‖z + (P : ℂ)‖ := strip_shifted_norm_lower hP0 hzreP
    have hzP_ne : z + (P : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at hzP_lo; linarith only [hzP_lo, hP0, hz_pos]
    have hinv_zP : ‖z + (P : ℂ)‖⁻¹ ≤ 2 / (P + ‖z‖) := by
      calc ‖z + (P : ℂ)‖⁻¹ ≤ ((P + ‖z‖) / 2)⁻¹ := inv_anti₀ (by positivity) hzP_lo
        _ = 2 / (P + ‖z‖) := by field_simp
    have hPin_f : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ ≤
        cs.C_pin * a ^ cs.D_filt / (P * ‖z‖) :=
      hUQ_pin.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_pin_f hCpin_pos.le) (by positivity))
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc g))‖ ≤
        2 * cs.C_pin * a ^ cs.D_filt / P := by
      unfold R10.filterK
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_eq_mul_inv]
      calc P * ‖z + (P : ℂ)‖⁻¹ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖
          ≤ P * (2 / (P + ‖z‖)) * (cs.C_pin * a ^ cs.D_filt / (P * ‖z‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_zP hP0.le) hPin_f (norm_nonneg _) (by positivity)
        _ = (2 * cs.C_pin * a ^ cs.D_filt / P) * (P / ((P + ‖z‖) * ‖z‖)) := by
            field_simp [hP0.ne', hz_pos.ne']
        _ ≤ (2 * cs.C_pin * a ^ cs.D_filt / P) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hP0, hR_ge2])) (by positivity)
        _ = 2 * cs.C_pin * a ^ cs.D_filt / P := mul_one _
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Qc g))‖ ≤
        2 * cs.C_pin * a ^ cs.D_filt / P := by
      unfold R10.filterV R10.filterK
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_eq_mul_inv]
      calc ‖z‖ * (P * ‖z + (P : ℂ)‖⁻¹ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖)
          ≤ ‖z‖ * (P * (2 / (P + ‖z‖)) * (cs.C_pin * a ^ cs.D_filt / (P * ‖z‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_zP hP0.le) hPin_f (norm_nonneg _) (by positivity))
              (norm_nonneg z)
        _ = (2 * cs.C_pin * a ^ cs.D_filt / P) * (P / (P + ‖z‖)) := by field_simp [hP0.ne', hz_pos.ne']
        _ ≤ (2 * cs.C_pin * a ^ cs.D_filt / P) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith only [hz_pos])) (by positivity)
        _ = 2 * cs.C_pin * a ^ cs.D_filt / P := mul_one _
    have hcoeff_bd : ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ * (C_Fa * P) ≤
        2 * C_Fa * cs.C_pin * a ^ cs.D_filt / P := by
      rw [norm_mul, norm_div, div_eq_mul_inv]
      calc ‖z‖ * ‖z + (P : ℂ)‖⁻¹ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ * (C_Fa * P)
          ≤ ‖z‖ * (2 / (P + ‖z‖)) * (cs.C_pin * a ^ cs.D_filt / (P * ‖z‖)) * (C_Fa * P) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_zP (norm_nonneg z)) hPin_f
                (norm_nonneg _) (by positivity)) (by positivity)
        _ = (2 * C_Fa * cs.C_pin * a ^ cs.D_filt / P) * (P / (P + ‖z‖)) := by
            field_simp [hP0.ne', hz_pos.ne']
        _ ≤ (2 * C_Fa * cs.C_pin * a ^ cs.D_filt / P) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith only [hz_pos])) (by positivity)
        _ = 2 * C_Fa * cs.C_pin * a ^ cs.D_filt / P := mul_one _
    have hW_sup : R10.stripSup ha P M
        (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc g))) ≤
        (cs.C_Qsup + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P := by
      rw [R10.filterW_eq_pinProj_add hzP_ne]
      have htri : R10.stripSup ha P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g)) +
              ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) • Fa) ≤
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) +
          R10.stripSup ha P M (((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) • Fa) :=
        R10.stripSup_add_le (M := M) hP0
          (hUQ_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g)))))
          (hFa_dom.smul ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))))
      have hsm : R10.stripSup ha P M
            (((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) • Fa) ≤
          ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ *
            R10.stripSup ha P M Fa :=
        R10.stripSup_smul_le (M := M) hP0
          ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) hFa_dom
      have ht1 : R10.stripSup ha P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤ cs.C_Qsup * a ^ cs.D_filt / P :=
        hUQ_Qsup.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_Q_f hCQsup_pos.le) hP0.le)
      have ht2 := (mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)).trans hcoeff_bd
      linarith only [htri, hsm, ht1, ht2,
        show (cs.C_Qsup + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P =
          cs.C_Qsup * a ^ cs.D_filt / P + 2 * C_Fa * cs.C_pin * a ^ cs.D_filt / P by ring]
    have hW_SE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc g))).1‖ ≤
        (cs.C_QE + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P := by
      rw [R10.filterW_eq_pinProj_add hzP_ne, Prod.fst_add, Prod.smul_fst, map_add, map_smul]
      have h1 := norm_add_le
        ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1)
        (((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) •
          (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      rw [norm_smul] at h1
      have htri := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
      have ht1 : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ ≤ cs.C_QE * a ^ cs.D_filt / P :=
        hUQ_QE.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_Q_f hCQE_pos.le) hP0.le)
      have ht2 := (mul_le_mul_of_nonneg_left hFa_SE (norm_nonneg _)).trans hcoeff_bd
      linarith only [htri, ht1, ht2,
        show a ^ (-(1 / 4 : ℝ)) *
            (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ +
            ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) =
          a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ +
          ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ *
            (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) by ring,
        show (cs.C_QE + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P =
          cs.C_QE * a ^ cs.D_filt / P + 2 * C_Fa * cs.C_pin * a ^ cs.D_filt / P by ring]
    exact ⟨⟨hU_dom, hU_Qy0, hU_pin⟩, ⟨hUQ_dom, hUQ_Qy0, hUQ_pin⟩, hW_sup, hW_SE, hk_bd, hv_bd⟩
  -- Assemble the full theorem on the target transition band `Re z ≥ -(c_strip / 2) a`, `B a ≤ ‖z‖ ≤ A_* a²`
  refine ⟨ha, Pr, R, Ps, hPs0, projS_low, projA_low, hPE, hPμ, hPF, HR,
    ⟨ξm, hξm, hmax, hPsdef⟩, hS_sub, hP_split, hrankS_low, hrankA_low, hpin_nz, hFa_dom,
    fun z hre hzlo hzhi => ?_⟩
  have hre_wide : -(c_strip * a) ≤ z.re := by nlinarith only [hre, hc_pos, ha]
  have hzlo_wide : cs.M_w * a ≤ ‖z‖ := by
    rw [hB_eq'] at hzlo; nlinarith only [hzlo, hMw_ge576, ha]
  have hzhi_wide : ‖z‖ ≤ 4 * Astar * a ^ 2 := by nlinarith only [hzhi, hAstar, pow_pos ha 2]
  have hz_pos : 0 < ‖z‖ := by nlinarith only [hMw_ge576, hzlo_wide, ha1]
  obtain ⟨hzR, hQc_eq, hpts⟩ := hwider_core z hre_wide hzlo_wide hzhi_wide
  -- Open neighborhood `Uopen = transOpen (c_strip * a) (M_w * a) (4 * Astar * a ^ 2)`
  let Uopen : Set ℂ := transOpen (c_strip * a) (cs.M_w * a) (4 * Astar * a ^ 2)
  have hUopen : IsOpen Uopen := isOpen_transOpen _ _ _
  have hUn : Uopen ⊆ nonEig 𝓛 := fun w hw => (hwider_core w hw.1.le hw.2.1.le hw.2.2.le).1
  have hRdU : DifferentiableOn ℂ R Uopen := hRd.mono hUn
  have hPne : ∀ w ∈ Uopen, w + (P : ℂ) ≠ 0 := fun w hw h => by
    have hw_pos : 0 < ‖w‖ := by nlinarith only [hMw_ge576, hw.2.1, ha]
    have hreP4 : -(P / 4) ≤ w.re := by nlinarith only [hw.1, hc_le, haP, hP0, ha]
    have hden := strip_shifted_norm_lower hP0 hreP4
    rw [h, norm_zero] at hden; linarith only [hden, hP0, hw_pos]
  obtain ⟨hball0, _⟩ := closedBall_subset_transOpen ha1 hc_pos (by linarith only [hMw_ge576])
    hAstar hre (by rwa [hB_eq'] at hzlo) hzhi
  let rd : ℝ := cs.c_d * a
  have hrd : 0 < rd := mul_pos hcd_pos ha
  have hball : closedBall z rd ⊆ Uopen := by rwa [← hcd_eq] at hball0
  have hCQ_le_out : cs.C_Q * a ^ cs.D_Q ≤ cs.C_out * a ^ cs.D_out := by
    have h1 : cs.C_Q ≤ cs.C_out := by
      have hQ_f : cs.C_Q ≤ cs.C_filt := by rw [hCfilt_eq']; nlinarith only [hCFa0, hCpin_pos]
      have hf_o : cs.C_filt ≤ cs.C_out := by rw [hCout_eq']; nlinarith only [hCcau_ge2, hCfilt_pos]
      exact hQ_f.trans hf_o
    have h2 : a ^ cs.D_Q ≤ a ^ cs.D_out := hpow_Q_f.trans (hpow_le (by linarith only [hDout_eq']))
    exact mul_le_mul h1 h2 (Real.rpow_nonneg ha.le _) hCout_pos.le
  have hCpin_le_out : cs.C_pin * a ^ cs.D_pin ≤ cs.C_out * a ^ cs.D_out := by
    have h1 : cs.C_pin ≤ cs.C_out := by
      have hQ0 : 0 ≤ cs.C_Q := by rw [hCQ_eq']; positivity
      have hp_f : cs.C_pin ≤ cs.C_filt := by rw [hCfilt_eq']; nlinarith only [hQ0, hCFa0, hCpin_pos]
      have hf_o : cs.C_filt ≤ cs.C_out := by rw [hCout_eq']; nlinarith only [hCcau_ge2, hCfilt_pos]
      exact hp_f.trans hf_o
    have h2 : a ^ cs.D_pin ≤ a ^ cs.D_out := hpow_pin_f.trans (hpow_le (by linarith only [hDout_eq']))
    exact mul_le_mul h1 h2 (Real.rpow_nonneg ha.le _) hCout_pos.le
  refine ⟨hzR, hQc_eq, fun g hg => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, _, _, _, _⟩ := hpts g hg
  refine ⟨⟨h1, h2.trans (div_le_div_of_nonneg_right hCQ_le_out hP0.le),
      h3.trans (div_le_div_of_nonneg_right hCpin_le_out (by positivity))⟩,
    ⟨h4, h5.trans (div_le_div_of_nonneg_right hCQ_le_out hP0.le),
      h6.trans (div_le_div_of_nonneg_right hCpin_le_out (by positivity))⟩,
    fun j hj => ?_⟩
  obtain ⟨hWdom, _, _, _, _, _, hWsum⟩ :=
    filtered_cauchy_deriv_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hPne
      hFa_dom hball
      (B_Wsup := (cs.C_Qsup + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P)
      (B_WE := (cs.C_QE + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P)
      (B_k := 2 * cs.C_pin * a ^ cs.D_filt / P)
      (B_v := 2 * cs.C_pin * a ^ cs.D_filt / P)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun w hw => by
        have hwU := hball (sphere_subset_closedBall hw)
        exact ((hwider_core w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.1)
      (fun w hw => by
        have hwU := hball (sphere_subset_closedBall hw)
        exact ((hwider_core w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.2.1)
      (fun w hw => by
        have hwU := hball (sphere_subset_closedBall hw)
        exact ((hwider_core w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.2.2.1)
      (fun w hw => by
        have hwU := hball (sphere_subset_closedBall hw)
        exact ((hwider_core w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.2.2.2)
      j
  have hcau_fac : (j.factorial : ℝ) / rd ^ j ≤ cs.C_cau * a ^ 2 / ‖z‖ ^ j := by
    have h0 := trans_cauchy_factor_le ha1 hcd_pos hAstar hz_pos hzhi hj
    have hCcau' : cs.C_cau = 2 * (max 1 (Astar / cs.c_d)) ^ 2 := by rw [hCcau_eq, hcd_eq]
    rwa [← hCcau'] at h0
  have hBsum : (cs.C_Qsup + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P +
      (cs.C_QE + 2 * C_Fa * cs.C_pin) * a ^ cs.D_filt / P +
      2 * cs.C_pin * a ^ cs.D_filt / P + 2 * cs.C_pin * a ^ cs.D_filt / P =
      cs.C_filt * a ^ cs.D_filt / P := by
    rw [hCfilt_eq', hCQ_eq']; ring
  refine ⟨hWdom, ?_⟩
  rw [hBsum] at hWsum
  calc R10.y0Norm ha Pr P M (iteratedDeriv j (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Qc g))) z) +
        ‖iteratedDeriv j (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R w (Qc g))) z‖ +
        ‖iteratedDeriv j (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R w (Qc g))) z‖
      ≤ (j.factorial : ℝ) / rd ^ j * (cs.C_filt * a ^ cs.D_filt / P) := by
        linarith only [hWsum, show (j.factorial : ℝ) * (cs.C_filt * a ^ cs.D_filt / P) / rd ^ j =
          (j.factorial : ℝ) / rd ^ j * (cs.C_filt * a ^ cs.D_filt / P) by ring]
    _ ≤ (cs.C_cau * a ^ 2 / ‖z‖ ^ j) * (cs.C_filt * a ^ cs.D_filt / P) :=
        mul_le_mul_of_nonneg_right hcau_fac (by positivity)
    _ = (cs.C_cau * cs.C_filt) * (a ^ cs.D_filt * a ^ 2) / (P * ‖z‖ ^ j) := by ring
    _ = cs.C_out * a ^ cs.D_out / (P * ‖z‖ ^ j) := by rw [← hCout_eq', haDout_split]

end PreInterTransFamily

end ThermoBlowup.BurnRows
