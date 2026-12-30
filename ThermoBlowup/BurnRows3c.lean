/-
Copyright (c) 2026. All rights reserved.

# Pointwise Steps 2–5 Engine for Prepared Gain (`prelowv4:theorem`, `preinterv4:pin`)

Reusable pointwise Steps 2–5 engine for the coupled resolvent response `U = (u, v)` to a
prepared source `g = (g_u, g_v)` (paper lines 11668–11945 and 13684–13860):
1. `coarse_bound_on_three`: coarse polynomial-in-`P` pointwise bound on `[0, 3]` from the coupled
   resolvent equation, `fuel_energy_le`, `formNormSq_le_norm_sq_add_ouGen_sq`, and `conjRep_le_of_norm_form`.
2. `prelow_step2_hot_and_remote`: hot Kato barrier on `[s, 3]`, interior derivative bounds at
   `x_h` and on `[7/4, 2]`, and the remote Gaussian tail on `[2, ∞)` via `remote_hot_tail_ibp`.
3. `prelow_step3_and_4_point`: two-step weighted incoming derivatives at `x_c` and `x_h`, unit-length
   inner ODE derivative bounds, constant-sum integration `u + v = d₀ + O(1/Ps)`, Wronskian elimination
   of `d₀`, two-sided reduction of order `U = τ (h, -h) + O(1/Ps)`, comparison with `(τ/Ps) F_a`,
   and sharp local `Q_p U` and pin `ℓ U` bounds.
4. `prelow_step5_weighted_fuel`: weighted fuel output `a^{-1/4} ‖√E (Q_p U).1‖_X ≤ N / P` by
   splitting `(0, ∞)` into `(0, x_c]`, `(x_c, x_h]`, `(x_h, 2]`, and `(2, ∞)`.
-/
import ThermoBlowup.BurnRows3a
import ThermoBlowup.BurnRows2
import ThermoBlowup.RelFinal
import ThermoBlowup.CentralPinLimit

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Nat

namespace ThermoBlowup.BurnRows

/-! ### Section 1: Coarse bound on `[0, 3]` and Step 2 (hot Kato barrier + remote tail) -/

section CoarseAndStep2

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

private lemma ouRep_sub_mem (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) (huv : u - v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x := by
  have heq : u - v = u + (-1 : ℂ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  have h1 := ouRep_add_of_mem ha hu (smul_mem_formDomain ha (-1) hv) (by rwa [← heq]) hx
  have h2 := ouRep_smul_of_mem ha (-1 : ℂ) hv (smul_mem_formDomain ha (-1) hv) hx
  rw [← heq] at h1
  rw [h1, h2]; ring

/-- Operator norm bound for a multiplier `M : Mult` from a uniform pointwise bound on `(0, ∞)`. -/
lemma norm_mult_op_le_of_bound {B : ℝ} (hB : 0 ≤ B) (M : Mult)
    (hM : ∀ x > 0, |M.f x| ≤ B) (v : 𝓗) :
    ‖(M.op : 𝓗 →L[ℂ] 𝓗) v‖ ≤ B * ‖v‖ := by
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  have hae : ∀ᵐ x ∂(ouMeasure a), ‖((M.op v : 𝓗) : ℝ → ℂ) x‖ ≤
      ‖(((B : ℂ) • v : 𝓗) : ℝ → ℂ) x‖ := by
    filter_upwards [M.op_ae v, Lp.coeFn_smul (B : ℂ) v, hpos] with x h1 h2 hx0
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hM x hx0) (norm_nonneg _)
  have hle : ‖(M.op : 𝓗 →L[ℂ] 𝓗) v‖ ≤ ‖(B : ℂ) • v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)
  calc ‖(M.op : 𝓗 →L[ℂ] 𝓗) v‖ ≤ ‖(B : ℂ) • v‖ := hle
    _ = B * ‖v‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]

/-- Gaussian polynomial moment on `(0, ∞)` uniform in `a ≥ 1`:
`∫_{x > 0} ouW a x * (1 + x) ^ (2 * J) dx ≤ 3 * (⌈2 * J⌉₊)! * exp 2`. -/
lemma integrableOn_poly_ouW {J : ℝ} (ha1 : 1 ≤ a) (hJ : 0 ≤ J) :
    let n := Nat.ceil (2 * J)
    IntegrableOn (fun x : ℝ => ouW a x * (1 + x) ^ (2 * J)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), ouW a x * (1 + x) ^ (2 * J) ≤ 3 * (n ! : ℝ) * Real.exp 2 := by
  intro n
  have hn : 2 * J ≤ (n : ℝ) := Nat.le_ceil (2 * J)
  have hdom_int : IntegrableOn (fun x : ℝ => (3 * (n ! : ℝ) * Real.exp 2) * Real.exp (-x)) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (3 * (n ! : ℝ) * Real.exp 2))
      (fun x _ => by simp only [neg_one_mul]) measurableSet_Ioi
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ouW a x * (1 + x) ^ (2 * J) ≤
      (3 * (n ! : ℝ) * Real.exp 2) * Real.exp (-x) := by
    intro x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have h1x : 1 ≤ 1 + x := by linarith
    have hpow : (1 + x) ^ (2 * J) ≤ (1 + x) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1x hn
    have hpoly : (1 + x) ^ n ≤ 3 * (n ! : ℝ) * Real.exp x := by
      have h1 := Real.pow_div_factorial_le_exp (1 + x) (by linarith) n
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), Real.exp_add] at h1
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 + x) ^ n ≤ Real.exp 1 * Real.exp x * (n ! : ℝ) := h1
        _ ≤ 3 * Real.exp x * (n ! : ℝ) := by gcongr
        _ = 3 * (n ! : ℝ) * Real.exp x := by ring
    have hou : ouW a x ≤ Real.exp 2 * Real.exp (-(2 * x)) := by
      unfold ouW
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (x - 2) ^ 2 / 2 := by positivity
      have hax : x ^ 2 / 2 ≤ a * x ^ 2 / 2 := by
        have : 0 ≤ x ^ 2 / 2 := by positivity
        nlinarith only [ha1, this]
      linarith only [hsq, hax, show (x - 2) ^ 2 / 2 = x ^ 2 / 2 - 2 * x + 2 by ring]
    have hexp : Real.exp (-(2 * x)) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ouW a x * (1 + x) ^ (2 * J)
        ≤ (Real.exp 2 * Real.exp (-(2 * x))) * (3 * (n ! : ℝ) * Real.exp x) :=
          mul_le_mul hou (hpow.trans hpoly) (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = (3 * (n ! : ℝ) * Real.exp 2) * (Real.exp (-(2 * x)) * Real.exp x) := by ring
      _ = (3 * (n ! : ℝ) * Real.exp 2) * Real.exp (-x) := by rw [hexp]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ouW a x * (1 + x) ^ (2 * J))
      (volume.restrict (Ioi 0)) := by
    refine (continuous_ouW a).aestronglyMeasurable.mul ?_
    exact ((continuousOn_const.add continuousOn_id).rpow_const fun x _ =>
      Or.inr (by linarith)).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun x : ℝ => ouW a x * (1 + x) ^ (2 * J)) (Ioi 0) := by
    refine hdom_int.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos a x).le (Real.rpow_nonneg (by linarith) _))]
    exact hpt x hx
  refine ⟨hint, ?_⟩
  have hmono := setIntegral_mono_on hint hdom_int measurableSet_Ioi hpt
  have heval : ∫ x in Ioi (0 : ℝ), (3 * (n ! : ℝ) * Real.exp 2) * Real.exp (-x) =
      3 * (n ! : ℝ) * Real.exp 2 := by
    rw [integral_const_mul]
    have h1 : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
      have := integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
      simp only [neg_one_mul, neg_zero, Real.exp_zero, div_neg, div_one, neg_neg] at this
      exact this
    rw [h1, mul_one]
  linarith only [hmono, heval]

/-- **Coarse bound on `[0, 3]`** (Step 2a, paper lines 11669–11676):
for any coupled resolvent solution `U = (u, v) ∈ D(𝓛)` of `(z - 𝓛) U = g` with
`‖U.1‖, ‖U.2‖, ‖g.1‖, ‖g.2‖ ≤ M`, `‖z‖ ≤ P`, `exp (a / 2) ≤ P`, `a ≤ P`,
`Pr.E ≤ 4 P²`, `Pr.F ≤ 16 P³` on `(0, ∞)`, one has
`‖ouRep ha U.1 x‖ ≤ 20 * P ^ 8 * M` and `‖ouRep ha U.2 x‖ ≤ 20 * P ^ 8 * M`
for ALL `x ∈ [0, 3]`. -/
theorem coarse_bound_on_three (Pr : CoupledProfile) (ha : 0 < a) (_ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) (_hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {P M : ℝ} (hP1 : 1 ≤ P) (hP_exp : Real.exp (a / 2) ≤ P) (haP : a ≤ P) (hM0 : 0 ≤ M)
    {z : ℂ} (hzP : ‖z‖ ≤ P)
    (hE_bd : ∀ x > 0, Pr.E x ≤ 4 * P ^ 2)
    (hF_bd : ∀ x > 0, Pr.F x ≤ 16 * P ^ 3)
    (U : (ouDomain ha).prod (ouDomain ha)) {g : 𝓗 × 𝓗}
    (hU : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g)
    (hU1n : ‖(U : 𝓗 × 𝓗).1‖ ≤ M) (hU2n : ‖(U : 𝓗 × 𝓗).2‖ ≤ M)
    (hg1n : ‖g.1‖ ≤ M) (hg2n : ‖g.2‖ ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ 20 * P ^ 8 * M ∧
      ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ 20 * P ^ 8 * M := by
  set U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩
  set U2 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp U.2).2⟩
  have hf1 : (U1 : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha U1
  have hf2 : (U2 : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha U2
  have h1 := congrArg Prod.fst hU
  have h2 := congrArg Prod.snd hU
  simp only [coupledOp, blockOp, couplingOp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h1 h2
  -- Multiplier norms
  have hBm_n : ‖(Pr.Bm.op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗)‖ ≤ 16 * P ^ 3 * M := by
    refine (norm_mult_op_le_of_bound (B := 16 * P ^ 3) (by positivity) Pr.Bm (fun x hx => ?_) (U2 : 𝓗)).trans
      (mul_le_mul_of_nonneg_left hU2n (by positivity))
    show |-Pr.F x| ≤ 16 * P ^ 3
    rw [abs_neg, abs_of_nonneg (Pr.hF0 x)]; exact hF_bd x hx
  have hCm_n : ‖((Pr.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) (U1 : 𝓗)‖ ≤ 8 * P ^ 2 * M := by
    refine (norm_mult_op_le_of_bound (B := 8 * P ^ 2) (by positivity) (Pr.Cm hν0) (fun x hx => ?_) (U1 : 𝓗)).trans
      (mul_le_mul_of_nonneg_left hU1n (by positivity))
    show |ν⁻¹ * Pr.E x| ≤ 8 * P ^ 2
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 x))]
    have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
    calc ν⁻¹ * Pr.E x ≤ 2 * (4 * P ^ 2) := mul_le_mul hνi (hE_bd x hx) (Pr.hE0 x) zero_le_two
      _ = 8 * P ^ 2 := by ring
  have hRm_n : ‖((Pr.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗)‖ ≤ 32 * P ^ 3 * M := by
    refine (norm_mult_op_le_of_bound (B := 32 * P ^ 3) (by positivity) (Pr.Rm hν0) (fun x hx => ?_) (U2 : 𝓗)).trans
      (mul_le_mul_of_nonneg_left hU2n (by positivity))
    show |ν⁻¹ * Pr.F x| ≤ 32 * P ^ 3
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
    have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
    calc ν⁻¹ * Pr.F x ≤ 2 * (16 * P ^ 3) := mul_le_mul hνi (hF_bd x hx) (Pr.hF0 x) zero_le_two
      _ = 32 * P ^ 3 := by ring
  have hP0 : 0 < P := by linarith only [hP1]
  have hP2_P3 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP_P3 : P ≤ P ^ 3 := (pow_one P).symm.le.trans (pow_le_pow_right₀ hP1 (by norm_num))
  have h1_P3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  -- Form bound for `U1`
  have hD1 : formNormSq ha (U1 : 𝓗) ≤ 40 * P ^ 3 * M ^ 2 := by
    have heq1 : z • (U1 : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 =
        g.1 + Pr.Bm.op (U2 : 𝓗) := by
      linear_combination (norm := module) h1
    have hre := re_inner_neg_le_of_resolvent heq1
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ U1 hre
    have hEint_nn : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (U1 : 𝓗) x‖ ^ 2 ∂(ouMeasure a) :=
      integral_nonneg fun x => by
        have : Pr.μ - Pr.Vm.f x = Pr.E x := by show Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
        rw [this]; exact mul_nonneg (Pr.hE0 x) (sq_nonneg _)
    have hrhs : ‖g.1 + Pr.Bm.op (U2 : 𝓗)‖ ≤ 17 * P ^ 3 * M := by
      have htri := (norm_add_le g.1 (Pr.Bm.op (U2 : 𝓗))).trans (add_le_add hg1n hBm_n)
      have : M ≤ P ^ 3 * M := le_mul_of_one_le_left hM0 h1_P3
      linarith only [htri, this]
    have hre_z : |z.re| ≤ P := (Complex.abs_re_le_norm z).trans hzP
    have hcoeff : |z.re| + (1 - ν) * a / 2 + Pr.μ ≤ 3 * P ^ 3 := by
      have : (1 - ν) * a / 2 ≤ a := by nlinarith only [hν1, ha]
      linarith only [hre_z, this, haP, hμ1, hP_P3, h1_P3]
    have hterm1 : ‖(U1 : 𝓗)‖ * ‖g.1 + Pr.Bm.op (U2 : 𝓗)‖ ≤ 17 * P ^ 3 * M ^ 2 := by
      calc ‖(U1 : 𝓗)‖ * ‖g.1 + Pr.Bm.op (U2 : 𝓗)‖ ≤ M * (17 * P ^ 3 * M) :=
            mul_le_mul hU1n hrhs (norm_nonneg _) hM0
        _ = 17 * P ^ 3 * M ^ 2 := by ring
    have hterm2 : (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖(U1 : 𝓗)‖ ^ 2 ≤ 3 * P ^ 3 * M ^ 2 :=
      mul_le_mul hcoeff (pow_le_pow_left₀ (norm_nonneg _) hU1n 2) (sq_nonneg _) (by positivity)
    have hDnn := formNormSq_nonneg' ha (U1 : 𝓗)
    have hhalf : (1 / 2 : ℝ) * formNormSq ha (U1 : 𝓗) ≤ ν * formNormSq ha (U1 : 𝓗) :=
      mul_le_mul_of_nonneg_right hν1 hDnn
    linarith only [hen, hEint_nn, hterm1, hterm2, hhalf]
  -- Form bound for `U2`
  have hD2 : formNormSq ha (U2 : 𝓗) ≤ 1800 * P ^ 6 * M ^ 2 := by
    have hou2_eq : ouGen ha U2 =
        z • (U2 : 𝓗) - ((Pr.Cm hν0).op (U1 : 𝓗) + (Pr.Rm hν0).op (U2 : 𝓗)) - g.2 := by
      linear_combination (norm := module) (-1 : ℂ) • h2
    have hou2_n : ‖ouGen ha U2‖ ≤ 42 * P ^ 3 * M := by
      rw [hou2_eq]
      have htri : ‖z • (U2 : 𝓗) - ((Pr.Cm hν0).op (U1 : 𝓗) + (Pr.Rm hν0).op (U2 : 𝓗)) - g.2‖ ≤
          ‖z‖ * ‖(U2 : 𝓗)‖ + ‖((Pr.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) (U1 : 𝓗)‖ +
            ‖((Pr.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) (U2 : 𝓗)‖ + ‖g.2‖ := by
        have hA := norm_sub_le (z • (U2 : 𝓗) - ((Pr.Cm hν0).op (U1 : 𝓗) + (Pr.Rm hν0).op (U2 : 𝓗))) g.2
        have hB := norm_sub_le (z • (U2 : 𝓗)) ((Pr.Cm hν0).op (U1 : 𝓗) + (Pr.Rm hν0).op (U2 : 𝓗))
        have hC := norm_add_le ((Pr.Cm hν0).op (U1 : 𝓗)) ((Pr.Rm hν0).op (U2 : 𝓗))
        rw [norm_smul] at hB
        linarith only [hA, hB, hC]
      have hzu : ‖z‖ * ‖(U2 : 𝓗)‖ ≤ P * M := mul_le_mul hzP hU2n (norm_nonneg _) hP0.le
      have hPM : P * M ≤ P ^ 3 * M := mul_le_mul_of_nonneg_right hP_P3 hM0
      have hP2M : P ^ 2 * M ≤ P ^ 3 * M := mul_le_mul_of_nonneg_right hP2_P3 hM0
      have h1M : M ≤ P ^ 3 * M := le_mul_of_one_le_left hM0 h1_P3
      linarith only [htri, hzu, hCm_n, hRm_n, hg2n, hPM, hP2M, h1M]
    have hfs := formNormSq_le_norm_sq_add_ouGen_sq ha U2
    have hsq1 : ‖(U2 : 𝓗)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU2n 2
    have hsq2 : ‖ouGen ha U2‖ ^ 2 ≤ (42 * P ^ 3 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hou2_n 2
    have hM2 : M ^ 2 ≤ P ^ 6 * M ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg M) (one_le_pow₀ hP1)
    have h42 : (42 * P ^ 3 * M) ^ 2 = 1764 * P ^ 6 * M ^ 2 := by ring
    linarith only [hfs, hsq1, hsq2, hM2, h42, show 0 ≤ P ^ 6 * M ^ 2 by positivity]
  -- Pointwise Gaussian factor on `[0, 3]`
  intro x hx
  have hG : Real.exp (a * x ^ 2 / 4) ≤ P ^ 5 := by
    have hx2 : x ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
    have h1 : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (5 * (a / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hx2, ha])
    have h2 : Real.exp (5 * (a / 2)) = Real.exp (a / 2) ^ 5 := by
      rw [← Real.exp_nat_mul]; push_cast; rfl
    exact h1.trans (h2.le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hP_exp 5))
  have ha_P6 : a / 2 ≤ P ^ 6 := by
    have : P ≤ P ^ 6 := (pow_one P).symm.le.trans (pow_le_pow_right₀ hP1 (by norm_num))
    linarith only [ha, haP, this]
  have hP3_P6 : P ^ 3 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hconj_bound : ∀ (w : 𝓗), w ∈ formDomain ha → ‖w‖ ≤ M →
      formNormSq ha w ≤ 1800 * P ^ 6 * M ^ 2 → ‖conjRep ha w x‖ ≤ 20 * P ^ 3 * M := by
    intro w hwf hwn hwD
    have h1 := conjRep_le_of_norm_form ha hwf hM0 (by positivity) hwn hwD hx.1
    have hinner : 4 * M ^ 2 * (1800 * P ^ 6 * M ^ 2 + a / 2 * M ^ 2) ≤ ((20 * P ^ 3 * M) ^ 2) ^ 2 := by
      have hA : 1800 * P ^ 6 * M ^ 2 + a / 2 * M ^ 2 ≤ 1801 * P ^ 6 * M ^ 2 := by
        have := mul_le_mul_of_nonneg_right ha_P6 (sq_nonneg M)
        linarith only [this]
      have hB : 4 * M ^ 2 * (1800 * P ^ 6 * M ^ 2 + a / 2 * M ^ 2) ≤ 7204 * P ^ 6 * M ^ 4 := by
        have := mul_le_mul_of_nonneg_left hA (show 0 ≤ 4 * M ^ 2 by positivity)
        linarith only [this, show 4 * M ^ 2 * (1801 * P ^ 6 * M ^ 2) = 7204 * P ^ 6 * M ^ 4 by ring]
      have hC : ((20 * P ^ 3 * M) ^ 2) ^ 2 = 160000 * P ^ 12 * M ^ 4 := by ring
      have hP6_12 : P ^ 6 ≤ P ^ 12 := pow_le_pow_right₀ hP1 (by norm_num)
      have hM4 : 0 ≤ M ^ 4 := pow_nonneg hM0 4
      have := mul_le_mul_of_nonneg_right hP6_12 hM4
      linarith only [hB, hC, this, show 0 ≤ P ^ 6 * M ^ 4 by positivity]
    have h2 : Real.sqrt (Real.sqrt (4 * M ^ 2 * (1800 * P ^ 6 * M ^ 2 + a / 2 * M ^ 2))) ≤
        20 * P ^ 3 * M := by
      calc _ ≤ Real.sqrt (Real.sqrt (((20 * P ^ 3 * M) ^ 2) ^ 2)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hinner)
        _ = 20 * P ^ 3 * M := by
            rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact h1.trans h2
  have hD1' : formNormSq ha (U1 : 𝓗) ≤ 1800 * P ^ 6 * M ^ 2 := by
    have := mul_le_mul_of_nonneg_right hP3_P6 (sq_nonneg M)
    linarith only [hD1, this, show 0 ≤ P ^ 3 * M ^ 2 by positivity]
  constructor
  · rw [norm_ouRep_eq_exp_mul_conjRep ha (U1 : 𝓗) x]
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (U1 : 𝓗) x‖
        ≤ P ^ 5 * (20 * P ^ 3 * M) :=
          mul_le_mul hG (hconj_bound _ hf1 hU1n hD1') (norm_nonneg _) (by positivity)
      _ = 20 * P ^ 8 * M := by ring
  · rw [norm_ouRep_eq_exp_mul_conjRep ha (U2 : 𝓗) x]
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha (U2 : 𝓗) x‖
        ≤ P ^ 5 * (20 * P ^ 3 * M) :=
          mul_le_mul hG (hconj_bound _ hf2 hU2n hD2) (norm_nonneg _) (by positivity)
      _ = 20 * P ^ 8 * M := by ring

set_option maxHeartbeats 1500000 in
/-- **Step 2 of Theorem `prelowv4:theorem` (and Lemma `preinterv4:pin`)**:
hot Kato barrier on `[s, 3]`, interior derivative bounds at `x_h` and on `[7/4, 2]`, and
remote Gaussian weighted fuel tail on `[2, ∞)`. -/
theorem prelow_step2_hot_and_remote (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    {P H J N_g M_ord M_c s x_h : ℝ} {z : ℂ}
    (hP12 : (10 : ℝ) ^ 12 ≤ P) (haP : a ≤ P / 1000) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J)
    (hNg0 : 0 ≤ N_g) (_hMord0 : 0 ≤ M_ord) (hMc0 : 0 ≤ M_c)
    (hzP : ‖z‖ ≤ P) (hzre : -(P / 4) ≤ z.re)
    (hcoer : ((1 - ν) / 2) * a * (3 * a - 1) + z.re - Pr.μ ≥ a)
    (hs1 : 1 ≤ s) (hs_xh : s + 1 / P ≤ x_h) (hxh_74 : x_h + 1 / P ≤ 7 / 4)
    (hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2)
    (hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))))
    (hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20))
    (hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (x_h - 1 / P - s))) ≤ P ^ (-H - 20))
    (hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20))
    (U : (ouDomain ha).prod (ouDomain ha)) {g : 𝓗 × 𝓗}
    (hU : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g)
    {gu gv : ℝ → ℂ} (hguc : ContinuousOn gu (Ici 0)) (hgvc : ContinuousOn gv (Ici 0))
    (hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    (hgu_tail : ∀ x, s ≤ x → ‖gu x‖ ≤ N_g * P ^ (-H) * (1 + x) ^ J)
    (hU2n : ‖(U : 𝓗 × 𝓗).2‖ ≤ M_ord)
    (hcoarse : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ M_c * P ^ 8 ∧ ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ M_c * P ^ 8) :
    let u := ouRep ha (U : 𝓗 × 𝓗).1
    let u' := ouRepD ha (U : 𝓗 × 𝓗).1
    let M_bar := 4001 * M_c + 4000 * (4 : ℝ) ^ J * N_g
    let M_hd := M_bar + (4 : ℝ) ^ J * N_g + M_c
    let C_J := 3 * ((Nat.ceil (2 * J))! : ℝ) * Real.exp 2
    (∀ x ∈ Icc (x_h - 1 / P) (9 / 4), ‖u x‖ ≤ M_bar * P ^ (-H - 2)) ∧
    (‖u x_h‖ + P⁻¹ * ‖u' x_h‖ ≤ 60 * M_hd * P ^ (-H - 2)) ∧
    (∀ x ∈ Icc (7 / 4) 2, ‖u x‖ ≤ M_bar * P ^ (-H - 2) ∧ ‖u' x‖ ≤ 60 * M_hd * P ^ (-H - 1)) ∧
    ((a / 2) * (∫ x in Ioi (2 : ℝ), ouW a x * ‖u x‖ ^ 2) +
        (∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u x‖ ^ 2) ≤
      (400000 * M_hd ^ 2 + 2 * C_J * N_g ^ 2 + 2 * M_ord ^ 2) * P ^ (-(2 * H))) := by
  intro u u' M_bar M_hd C_J
  have hP0 : 0 < P := by linarith only [hP12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have h1P : (0 : ℝ) < 1 / P := by positivity
  have h4J0 : 0 ≤ (4 : ℝ) ^ J := Real.rpow_nonneg (by norm_num) J
  have hMbar0 : 0 ≤ M_bar := by simp only [M_bar]; positivity
  have hMhd0 : 0 ≤ M_hd := by simp only [M_hd]; linarith only [hMbar0, h4J0, hNg0, hMc0, mul_nonneg h4J0 hNg0]
  have hMbar_hd : M_bar ≤ M_hd := by simp only [M_hd]; linarith only [hMc0, mul_nonneg h4J0 hNg0]
  -- Classical coupled ODE on `(0, ∞)`
  obtain ⟨hu_d, hv_d, hu'_d, _⟩ :=
    coupled_res_classical Pr ha hν1 hν2 hν0 hEc hFc U hU hguc hgvc hgu_ae hgv_ae
  set v := ouRep ha (U : 𝓗 × 𝓗).2
  set u'' : ℝ → ℂ := fun x => (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x +
    (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * u x + (Pr.F x : ℂ) * v x - gu x)
  set F_u : ℝ → ℂ := fun x => gu x - (Pr.F x : ℂ) * v x
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  have hode_kato : ∀ x ∈ Ioo s 3,
      -(ν : ℂ) * u'' x + ((a * x : ℝ) : ℂ) * u' x +
        (((Pr.E x + z.re - Pr.μ : ℝ) : ℂ) + (z.im : ℂ) * I) * u x = F_u x := by
    intro x _
    have hzc : (((Pr.E x + z.re - Pr.μ : ℝ) : ℂ) + (z.im : ℂ) * I) =
        z - (Pr.μ : ℂ) + (Pr.E x : ℂ) := by
      have := (Complex.re_add_im z).symm
      push_cast; linear_combination -this
    rw [hzc]; simp only [u'', F_u]; field_simp [hνc]; ring
  -- Part 1: Hot Kato barrier on `[s, 3]`
  have hγ_sm : ν * (1 / 100 : ℝ) ^ 2 + a * 3 * (1 / 100 : ℝ) / P ≤ (1 / 2000 : ℝ) / 2 := by
    have haP' : a / P ≤ 1 / 1000 := (div_le_iff₀ hP0).mpr (by linarith only [haP])
    have e : a * 3 * (1 / 100 : ℝ) / P = (3 / 100 : ℝ) * (a / P) := by ring
    rw [e]; linarith only [hν2, haP']
  have hE_kato : ∀ x ∈ Ioo s 3, (1 / 2000 : ℝ) * P ^ 2 ≤ Pr.E x + z.re - Pr.μ := fun x hx => by
    have hE := (hE_s3 x ⟨hx.1.le, hx.2.le⟩).1
    have hzm : P / 4 + 1 ≤ P ^ 2 / 18000 := by nlinarith only [hP12]
    linarith only [hE, hzre, hμ1, hzm]
  set Mbl : ℝ := 4000 * M_c * P ^ 9
  set Mbr : ℝ := M_c * P ^ 8
  set Ms : ℝ := 4000 * (4 : ℝ) ^ J * N_g * P ^ (-H - 2)
  have hF_kato : ∀ x ∈ Ioo s 3,
      ‖F_u x‖ ≤ ((1 / 2000 : ℝ) / 2) * P ^ 2 *
        (Mbl * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + Ms) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hs1, hx.1]
    have hgu_b : ‖gu x‖ ≤ N_g * P ^ (-H) * (4 : ℝ) ^ J := by
      refine (hgu_tail x hx.1.le).trans ?_
      have h1x : (1 + x) ^ J ≤ (4 : ℝ) ^ J :=
        Real.rpow_le_rpow (by linarith only [hx0]) (by linarith only [hx.2]) hJ0
      exact mul_le_mul_of_nonneg_left h1x (by positivity)
    have hF_b : ‖(Pr.F x : ℂ) * v x‖ ≤ M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 x)]
      have h1 := hF_s3 x ⟨hx.1.le, hx.2.le⟩
      have h2 := (hcoarse x ⟨hx0, hx.2.le⟩).2
      calc Pr.F x * ‖v x‖
          ≤ (P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))) * (M_c * P ^ 8) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by ring
    have hP_pow : P ^ 2 * P ^ (-H - 2) = P ^ (-H) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
    have hrhs_eq : ((1 / 2000 : ℝ) / 2) * P ^ 2 *
        (Mbl * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + Ms) =
        M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + N_g * P ^ (-H) * (4 : ℝ) ^ J := by
      simp only [Mbl, Ms]
      calc ((1 / 2000 : ℝ) / 2) * P ^ 2 *
            (4000 * M_c * P ^ 9 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) +
              4000 * (4 : ℝ) ^ J * N_g * P ^ (-H - 2))
          = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) +
              N_g * (P ^ 2 * P ^ (-H - 2)) * (4 : ℝ) ^ J := by ring
        _ = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) +
              N_g * P ^ (-H) * (4 : ℝ) ^ J := by rw [hP_pow]
    rw [hrhs_eq]
    calc ‖F_u x‖ ≤ ‖gu x‖ + ‖(Pr.F x : ℂ) * v x‖ := norm_sub_le _ _
      _ ≤ N_g * P ^ (-H) * (4 : ℝ) ^ J + M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
          add_le_add hgu_b hF_b
      _ = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + N_g * P ^ (-H) * (4 : ℝ) ^ J := by
          ring
  have hs3 : s < 3 := by
    have h1P : (0 : ℝ) < 1 / P := by positivity
    linarith only [hs_xh, hxh_74, h1P]
  have hs_bd : ‖u s‖ ≤ Mbl := by
    have h1 := (hcoarse s ⟨by linarith only [hs1], hs3.le⟩).1
    have hP89 : P ^ 8 ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
    simp only [Mbl]; nlinarith only [h1, hP89, hMc0, pow_nonneg hP0.le 8]
  have hb_bd : ‖u 3‖ ≤ Mbr := (hcoarse 3 ⟨by norm_num, le_rfl⟩).1
  have hbar := hot_kato_barrier ha hν0 hP0 (by norm_num : (0 : ℝ) < 1 / 2000)
    (by norm_num : (0 : ℝ) < 1 / 100) (by linarith only [hs1]) hs3 (by positivity) (by positivity)
    (by positivity) hγ_sm hE_kato hu_d (fun x hx => hu'_d x (by linarith only [hs1, hx.1]))
    hode_kato hF_kato hs_bd hb_bd
  -- Simplify barrier on `[x_h - 1 / P, 9 / 4]`
  have hbar_sub : ∀ x ∈ Icc (x_h - 1 / P) (9 / 4), ‖u x‖ ≤ M_bar * P ^ (-H - 2) := by
    intro x hx
    have hx_s3 : x ∈ Icc s 3 := ⟨by linarith only [hs_xh, hx.1], by linarith only [hx.2]⟩
    have h1 := hbar x hx_s3
    have he1 : Real.exp (-((1 / 100 : ℝ) * P * (x - s))) ≤ P ^ (-H - 20) :=
      (Real.exp_le_exp.mpr (by nlinarith only [hP0, hx.1])).trans hexp_xh
    have he2 : Real.exp (-((1 / 100 : ℝ) * P * (3 - x))) ≤ P ^ (-H - 20) :=
      (Real.exp_le_exp.mpr (by nlinarith only [hP0, hx.2])).trans hexp_end
    have hP9 : P ^ 9 * P ^ (-H - 20) ≤ P ^ (-H - 2) := by
      rw [← Real.rpow_natCast P 9, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
    have hP8 : P ^ 8 * P ^ (-H - 20) ≤ P ^ (-H - 2) := by
      rw [← Real.rpow_natCast P 8, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
    have ht1 : Mbl * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) ≤ 4000 * M_c * P ^ (-H - 2) := by
      calc 4000 * M_c * P ^ 9 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))
          ≤ 4000 * M_c * P ^ 9 * P ^ (-H - 20) := mul_le_mul_of_nonneg_left he1 (by positivity)
        _ = 4000 * M_c * (P ^ 9 * P ^ (-H - 20)) := by ring
        _ ≤ 4000 * M_c * P ^ (-H - 2) := mul_le_mul_of_nonneg_left hP9 (by positivity)
    have ht2 : Mbr * Real.exp (-((1 / 100 : ℝ) * P * (3 - x))) ≤ M_c * P ^ (-H - 2) := by
      calc M_c * P ^ 8 * Real.exp (-((1 / 100 : ℝ) * P * (3 - x)))
          ≤ M_c * P ^ 8 * P ^ (-H - 20) := mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = M_c * (P ^ 8 * P ^ (-H - 20)) := by ring
        _ ≤ M_c * P ^ (-H - 2) := mul_le_mul_of_nonneg_left hP8 (by positivity)
    calc ‖u x‖ ≤ 4000 * M_c * P ^ (-H - 2) + M_c * P ^ (-H - 2) + Ms := by linarith only [h1, ht1, ht2]
      _ = M_bar * P ^ (-H - 2) := by simp only [M_bar, Ms]; ring
  -- Part 2: Interior ODE derivative bound on any `[x - 1/(2P), x + 1/(2P)] ⊆ [x_h - 1/P, 9/4]`
  have hderiv_sub : ∀ x ∈ Icc x_h 2, ‖u' x‖ ≤ 59 * M_hd * P ^ (-H - 1) := by
    intro x hx
    set a₀ := x - 1 / (2 * P)
    set b₀ := x + 1 / (2 * P)
    have hab : a₀ < b₀ := by simp only [a₀, b₀]; linarith only [show (0 : ℝ) < 1 / (2 * P) by positivity]
    have hlen : b₀ - a₀ = 1 / P := by simp only [a₀, b₀]; field_simp [hP0.ne']; ring
    have hsub_bar : Icc a₀ b₀ ⊆ Icc (x_h - 1 / P) (9 / 4) := fun t ht => by
      have h12P : 1 / (2 * P) ≤ 1 / P := by rw [div_le_div_iff₀ (by positivity) hP0]; linarith only [hP0]
      have h12P' : 1 / (2 * P) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hP12]
      exact ⟨by linarith only [hx.1, ht.1, h12P], by linarith only [hx.2, ht.2, h12P']⟩
    have hsub_s3 : Icc a₀ b₀ ⊆ Icc s 3 := fun t ht =>
      ⟨by linarith only [hs_xh, (hsub_bar ht).1], by linarith only [(hsub_bar ht).2]⟩
    have hsub_pos : ∀ t ∈ Icc a₀ b₀, 0 < t := fun t ht => by linarith only [hs1, (hsub_s3 ht).1]
    have hAL : (6 * a) * (b₀ - a₀) ≤ 1 / 2 := by
      rw [hlen, mul_one_div, div_le_iff₀ hP0]; linarith only [haP, hP0]
    have hu''c : ContinuousOn u'' (Icc a₀ b₀) := by
      have hsub0 : Icc a₀ b₀ ⊆ Ici 0 := fun t ht => (hsub_pos t ht).le
      have hcu : ContinuousOn u (Icc a₀ b₀) :=
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).1⟩)).1.mono hsub0
      have hcu' : ContinuousOn u' (Icc a₀ b₀) :=
        (ouRep_domain ha ⟨_, (Submodule.mem_prod.mp U.2).1⟩).1.mono hsub0
      have hcv : ContinuousOn v (Icc a₀ b₀) :=
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).1.mono hsub0
      refine continuousOn_const.mul ((((((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).continuousOn).mul hcu').add
        (((continuousOn_const.add (Complex.continuous_ofReal.comp hEc).continuousOn)).mul hcu)).add
        ((Complex.continuous_ofReal.comp hFc).continuousOn.mul hcv)).sub (hguc.mono hsub0))
    have hode_bd : ∀ t ∈ Icc a₀ b₀,
        ‖u'' t‖ ≤ (6 * a) * ‖u' t‖ + (12 * M_bar + 2 * (4 : ℝ) ^ J * N_g + 2 * M_c) * P ^ (-H) := by
      intro t ht
      have hts3 := hsub_s3 ht
      have ht0 : 0 ≤ t := (hsub_pos t ht).le
      have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0, inv_le_comm₀ hν0 two_pos]
        linarith only [hν1]
      have htri : ‖((a * t : ℝ) : ℂ) * u' t + (z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t +
            (Pr.F t : ℂ) * v t - gu t‖ ≤
          3 * a * ‖u' t‖ + 6 * P ^ 2 * ‖u t‖ + Pr.F t * ‖v t‖ + ‖gu t‖ := by
        have h1 : ‖((a * t : ℝ) : ℂ) * u' t‖ ≤ 3 * a * ‖u' t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le ht0)]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [ha, hts3.2]) (norm_nonneg _)
        have h2 : ‖(z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t‖ ≤ 6 * P ^ 2 * ‖u t‖ := by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hE := (hE_s3 t hts3).2
          have hzE : ‖z - (Pr.μ : ℂ) + (Pr.E t : ℂ)‖ ≤ ‖z‖ + Pr.μ + Pr.E t := by
            have hA := norm_add_le (z - (Pr.μ : ℂ)) (Pr.E t : ℂ)
            have hB := norm_sub_le z (Pr.μ : ℂ)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at hB
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hE0 t)] at hA
            linarith only [hA, hB]
          have : P ≤ P ^ 2 := by nlinarith only [hP1]
          have : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
          linarith only [hzE, hzP, hμ1, hE, ‹P ≤ P ^ 2›, ‹(1 : ℝ) ≤ P ^ 2›]
        have h3 : ‖(Pr.F t : ℂ) * v t‖ = Pr.F t * ‖v t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 t)]
        have hA := norm_sub_le (((a * t : ℝ) : ℂ) * u' t + (z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t +
          (Pr.F t : ℂ) * v t) (gu t)
        have hB := norm_add_le (((a * t : ℝ) : ℂ) * u' t + (z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t)
          ((Pr.F t : ℂ) * v t)
        have hC := norm_add_le (((a * t : ℝ) : ℂ) * u' t) ((z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t)
        linarith only [hA, hB, hC, h1, h2, h3]
      have hP2_pow : P ^ 2 * P ^ (-H - 2) = P ^ (-H) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
      have hterm_u : 6 * P ^ 2 * ‖u t‖ ≤ 6 * M_bar * P ^ (-H) := by
        calc 6 * P ^ 2 * ‖u t‖ ≤ 6 * P ^ 2 * (M_bar * P ^ (-H - 2)) :=
              mul_le_mul_of_nonneg_left (hbar_sub t (hsub_bar ht)) (by positivity)
          _ = 6 * M_bar * (P ^ 2 * P ^ (-H - 2)) := by ring
          _ = 6 * M_bar * P ^ (-H) := by rw [hP2_pow]
      have hterm_g : ‖gu t‖ ≤ (4 : ℝ) ^ J * N_g * P ^ (-H) := by
        have h1x : (1 + t) ^ J ≤ (4 : ℝ) ^ J :=
          Real.rpow_le_rpow (by linarith only [ht0]) (by linarith only [hts3.2]) hJ0
        calc ‖gu t‖ ≤ N_g * P ^ (-H) * (1 + t) ^ J := hgu_tail t hts3.1
          _ ≤ N_g * P ^ (-H) * (4 : ℝ) ^ J := mul_le_mul_of_nonneg_left h1x (by positivity)
          _ = (4 : ℝ) ^ J * N_g * P ^ (-H) := by ring
      have hterm_F : Pr.F t * ‖v t‖ ≤ M_c * P ^ (-H) := by
        have hF1 := hF_s3 t hts3
        have hv1 := (hcoarse t ⟨ht0, hts3.2⟩).2
        have hexp : Real.exp (-((1 / 100 : ℝ) * P * (t - s))) ≤ P ^ (-H - 20) :=
          (Real.exp_le_exp.mpr (by nlinarith only [hP0, (hsub_bar ht).1])).trans hexp_xh
        have hP11 : P ^ 11 * P ^ (-H - 20) ≤ P ^ (-H) := by
          rw [← Real.rpow_natCast P 11, ← Real.rpow_add hP0]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
        calc Pr.F t * ‖v t‖ ≤ (P ^ 3 * P ^ (-H - 20)) * (M_c * P ^ 8) :=
              mul_le_mul (hF1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) hv1
                (norm_nonneg _) (by positivity)
          _ = M_c * (P ^ 11 * P ^ (-H - 20)) := by ring
          _ ≤ M_c * P ^ (-H) := mul_le_mul_of_nonneg_left hP11 hMc0
      simp only [u'', norm_mul]
      calc ‖(ν : ℂ)⁻¹‖ * ‖((a * t : ℝ) : ℂ) * u' t + (z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t +
              (Pr.F t : ℂ) * v t - gu t‖
          ≤ 2 * (3 * a * ‖u' t‖ + 6 * M_bar * P ^ (-H) + M_c * P ^ (-H) + (4 : ℝ) ^ J * N_g * P ^ (-H)) :=
            mul_le_mul hνi (by linarith only [htri, hterm_u, hterm_F, hterm_g]) (norm_nonneg _) zero_le_two
        _ = 6 * a * ‖u' t‖ + (12 * M_bar + 2 * (4 : ℝ) ^ J * N_g + 2 * M_c) * P ^ (-H) := by ring
    have hbd := ode_deriv_bound_on_interval hab (by positivity) (by positivity) (by positivity)
      hAL (fun t ht => hu_d t (hsub_pos t ht)) (fun t ht => hu'_d t (hsub_pos t ht)) hu''c
      (fun t ht => hbar_sub t (hsub_bar ht)) hode_bd x
      ⟨by simp only [a₀]; linarith only [show (0 : ℝ) < 1 / (2 * P) by positivity],
       by simp only [b₀]; linarith only [show (0 : ℝ) < 1 / (2 * P) by positivity]⟩
    rw [hlen] at hbd
    have hP_m1 : P * P ^ (-H - 2) = P ^ (-H - 1) := by
      rw [← Real.rpow_one_add' hP0.le (by linarith only [hH6])]; congr 1; ring
    have hP_m2 : (1 / P) * P ^ (-H) = P ^ (-H - 1) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; ring
    have heq : 4 / (1 / P) * (M_bar * P ^ (-H - 2)) +
        2 * (1 / P) * ((12 * M_bar + 2 * (4 : ℝ) ^ J * N_g + 2 * M_c) * P ^ (-H)) =
        (28 * M_bar + 4 * (4 : ℝ) ^ J * N_g + 4 * M_c) * P ^ (-H - 1) := by
      rw [show 4 / (1 / P) * (M_bar * P ^ (-H - 2)) = 4 * M_bar * (P * P ^ (-H - 2)) by
          field_simp [hP0.ne'],
        hP_m1, show 2 * (1 / P) * ((12 * M_bar + 2 * (4 : ℝ) ^ J * N_g + 2 * M_c) * P ^ (-H)) =
          (24 * M_bar + 4 * (4 : ℝ) ^ J * N_g + 4 * M_c) * ((1 / P) * P ^ (-H)) by ring, hP_m2]
      ring
    rw [heq] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le _))
    simp only [M_hd]; linarith only [hMbar0, hMc0, mul_nonneg h4J0 hNg0]
  -- Part 3: Hot trace at `x_h` and `[7/4, 2]`
  have htrace_xh : ‖u x_h‖ + P⁻¹ * ‖u' x_h‖ ≤ 60 * M_hd * P ^ (-H - 2) := by
    have h1 := hbar_sub x_h ⟨by linarith only [h1P], by linarith only [hxh_74, h1P]⟩
    have h2 := hderiv_sub x_h ⟨le_rfl, by linarith only [hxh_74, h1P]⟩
    have hP_inv : P⁻¹ * P ^ (-H - 1) = P ^ (-H - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; ring
    have h2' : P⁻¹ * ‖u' x_h‖ ≤ 59 * M_hd * P ^ (-H - 2) := by
      calc P⁻¹ * ‖u' x_h‖ ≤ P⁻¹ * (59 * M_hd * P ^ (-H - 1)) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hP0.le)
        _ = 59 * M_hd * (P⁻¹ * P ^ (-H - 1)) := by ring
        _ = 59 * M_hd * P ^ (-H - 2) := by rw [hP_inv]
    have h1' : ‖u x_h‖ ≤ M_hd * P ^ (-H - 2) :=
      h1.trans (mul_le_mul_of_nonneg_right hMbar_hd (Real.rpow_nonneg hP0.le _))
    linarith only [h1', h2']
  have h74_2 : ∀ x ∈ Icc (7 / 4 : ℝ) 2,
      ‖u x‖ ≤ M_bar * P ^ (-H - 2) ∧ ‖u' x‖ ≤ 60 * M_hd * P ^ (-H - 1) := fun x hx =>
    ⟨hbar_sub x ⟨by linarith only [hxh_74, hx.1, h1P], by linarith only [hx.2]⟩,
     (hderiv_sub x ⟨by linarith only [hxh_74, hx.1, h1P], hx.2⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hMhd0]) (Real.rpow_nonneg hP0.le _))⟩
  -- Part 4: Remote tail via `BurnRows3a.remote_hot_tail_ibp`
  set U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩
  have hEu_int : IntegrableOn (fun x => Pr.E x * ouW a x * ‖u x‖ ^ 2) (Ioi 2) := by
    have hSE_L2 : MemLp (fun x => ((Real.sqrt (Pr.E x) : ℝ) : ℂ) * u x) 2 (ouMeasure a) := by
      have h1 := Lp.memLp (Pr.SE.op (U1 : 𝓗))
      refine h1.ae_eq ?_
      filter_upwards [Pr.SE.op_ae (U1 : 𝓗),
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)).2.1] with x h1 h2
      rw [h1, h2]; rfl
    have hint := AgmonScalar.integrableOn_sq_of_memLp ha hSE_L2
    refine (hint.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Pr.hE0 x)]; ring
  set S_rem : ℝ → ℂ := fun x =>
    (remoteChi x : ℂ) * F_u x - 2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x -
      (ν : ℂ) * (remoteChi'' x : ℂ) * u x + ((a * x * remoteChi' x : ℝ) : ℂ) * u x
  -- Pointwise bound `‖S_rem x‖² ≤ 4 * (t1 + t2 + t3)` on `Ioi (7/4)`
  have hpoly := integrableOn_poly_ouW (a := a) (J := J) ha1 hJ0
  have hv_int : IntegrableOn (fun x => ouW a x * ‖v x‖ ^ 2) (Ioi (7 / 4)) :=
    (AgmonScalar.integrableOn_sq_of_memLp ha
      ((Lp.memLp (U : 𝓗 × 𝓗).2).ae_eq
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).2.1)).mono_set
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 4))
  have hcomm_bd : ∀ x ∈ Ioi (7 / 4 : ℝ),
      ‖-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
        ((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ ≤
      if x ≤ 2 then 1100 * M_hd * P ^ (-H - 1) else 0 := by
    intro x hx
    split_ifs with hx2
    · obtain ⟨_, _, hχ', hχ''⟩ := remoteChi_bounds x
      obtain ⟨hu_b, hu'_b⟩ := h74_2 x ⟨(mem_Ioi.mp hx).le, hx2⟩
      have hν_n : ‖(ν : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hν2.le
      have h1 : ‖2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x‖ ≤ 16 * (60 * M_hd * P ^ (-H - 1)) := by
        rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0,
          Complex.norm_real, Real.norm_eq_abs]
        calc 2 * ν * |remoteChi' x| * ‖u' x‖
            ≤ 2 * 1 * 8 * (60 * M_hd * P ^ (-H - 1)) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hν2.le zero_le_two) hχ'
                (abs_nonneg _) (by norm_num)) hu'_b (norm_nonneg _) (by norm_num)
          _ = 16 * (60 * M_hd * P ^ (-H - 1)) := by ring
      have h2 : ‖(ν : ℂ) * (remoteChi'' x : ℂ) * u x‖ ≤ 100 * M_hd * P ^ (-H - 1) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0,
          Complex.norm_real, Real.norm_eq_abs]
        have hu_b' : ‖u x‖ ≤ M_hd * P ^ (-H - 1) :=
          hu_b.trans (mul_le_mul hMbar_hd (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith))
            (Real.rpow_nonneg hP0.le _) hMhd0)
        calc ν * |remoteChi'' x| * ‖u x‖
            ≤ 1 * 100 * (M_hd * P ^ (-H - 1)) :=
              mul_le_mul (mul_le_mul hν2.le hχ'' (abs_nonneg _) zero_le_one) hu_b'
                (norm_nonneg _) (by norm_num)
          _ = 100 * M_hd * P ^ (-H - 1) := by ring
      have h3 : ‖((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ ≤ 16 * M_hd * P ^ (-H - 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos ha, abs_of_pos (by linarith only [mem_Ioi.mp hx])]
        have hax : a * x * |remoteChi' x| ≤ 16 * P := by
          have haP_le : a ≤ P := by linarith only [haP, hP0]
          have hax2 : a * x ≤ 2 * P := by nlinarith only [haP_le, hx2, ha]
          calc a * x * |remoteChi' x| ≤ (2 * P) * 8 :=
                mul_le_mul hax2 hχ' (abs_nonneg _) (by positivity)
            _ = 16 * P := by ring
        have hP_m1 : P * P ^ (-H - 2) = P ^ (-H - 1) := by
          rw [← Real.rpow_one_add' hP0.le (by linarith only [hH6])]; congr 1; ring
        calc a * x * |remoteChi' x| * ‖u x‖
            ≤ (16 * P) * (M_hd * P ^ (-H - 2)) :=
              mul_le_mul hax (hu_b.trans (mul_le_mul_of_nonneg_right hMbar_hd (Real.rpow_nonneg hP0.le _)))
                (norm_nonneg _) (by positivity)
          _ = 16 * M_hd * (P * P ^ (-H - 2)) := by ring
          _ = 16 * M_hd * P ^ (-H - 1) := by rw [hP_m1]
      have htri : ‖-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
            ((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ ≤
          ‖2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x‖ + ‖(ν : ℂ) * (remoteChi'' x : ℂ) * u x‖ +
            ‖((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ := by
        have hA := norm_add_le (-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) -
          (ν : ℂ) * (remoteChi'' x : ℂ) * u x) (((a * x * remoteChi' x : ℝ) : ℂ) * u x)
        have hB := norm_sub_le (-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x))
          ((ν : ℂ) * (remoteChi'' x : ℂ) * u x)
        rw [norm_neg] at hB
        linarith only [hA, hB]
      have hnn : 0 ≤ M_hd * P ^ (-H - 1) := mul_nonneg hMhd0 (Real.rpow_nonneg hP0.le _)
      linarith only [htri, h1, h2, h3, hnn]
    · push Not at hx2
      rw [remoteChi'_eq_zero_of_ge hx2.le, remoteChi''_eq_zero_of_ge hx2.le]
      simp
  -- Dominant integrable upper bound for `ouW a x * ‖S_rem x‖²` on `Ioi (7/4)`
  set D_rem : ℝ → ℝ := fun x =>
    4 * (N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J))) +
    4 * (P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2)) +
    2 * ((if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0) : ℝ)
  have hD_int : IntegrableOn D_rem (Ioi (7 / 4)) := by
    have h1 : IntegrableOn (fun x => 4 * (N_g ^ 2 * P ^ (-(2 * H)) *
        (ouW a x * (1 + x) ^ (2 * J)))) (Ioi (7 / 4)) :=
      ((hpoly.1.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 4))).const_mul _).const_mul _
    have h2 : IntegrableOn (fun x => 4 * (P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2))) (Ioi (7 / 4)) :=
      (hv_int.const_mul _).const_mul _
    have h3 : IntegrableOn (fun x : ℝ => 2 * (if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0))
        (Ioi (7 / 4)) := by
      have heq : EqOn (fun x : ℝ => 2 * (if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0))
          (Set.indicator (Ioc (7 / 4) 2) (fun _ => 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)) (Ioi (7 / 4)) := by
        intro x hx; simp only [Set.indicator, mem_Ioc, mem_Ioi.mp hx, true_and]; split_ifs <;> ring
      have hind : IntegrableOn (Set.indicator (Ioc (7 / 4 : ℝ) 2)
          (fun _ : ℝ => 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)) (Ioi (7 / 4)) :=
        (integrableOn_indicator_iff (s := Ioc (7 / 4 : ℝ) 2) (t := Ioi (7 / 4 : ℝ))
          measurableSet_Ioc.nullMeasurableSet).mpr
          ((integrableOn_const (C := 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)
            (s := Ioc (7 / 4 : ℝ) 2) (μ := volume) (hs := measure_Ioc_lt_top.ne)).mono_set
            Set.inter_subset_left)
      exact hind.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioi
    exact (h1.add h2).add h3
  have hS_pt : ∀ x ∈ Ioi (7 / 4 : ℝ), ouW a x * ‖S_rem x‖ ^ 2 ≤ D_rem x := by
    intro x hx
    have hx74 : 7 / 4 < x := mem_Ioi.mp hx
    have hx_s : s ≤ x := by linarith only [hs_xh, hxh_74, hx74, h1P]
    have hsplit : S_rem x = (remoteChi x : ℂ) * F_u x +
        (-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
          ((a * x * remoteChi' x : ℝ) : ℂ) * u x) := by simp only [S_rem]; ring
    have hsq1 : ‖S_rem x‖ ^ 2 ≤ 2 * ‖(remoteChi x : ℂ) * F_u x‖ ^ 2 +
        2 * ‖-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
          ((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ ^ 2 := by
      rw [hsplit]
      have htri := norm_add_le ((remoteChi x : ℂ) * F_u x)
        (-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
          ((a * x * remoteChi' x : ℝ) : ℂ) * u x)
      nlinarith only [htri, sq_nonneg (‖(remoteChi x : ℂ) * F_u x‖ -
        ‖-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
          ((a * x * remoteChi' x : ℝ) : ℂ) * u x‖),
        norm_nonneg ((remoteChi x : ℂ) * F_u x +
          (-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) - (ν : ℂ) * (remoteChi'' x : ℂ) * u x +
            ((a * x * remoteChi' x : ℝ) : ℂ) * u x))]
    have hF_sq : ‖(remoteChi x : ℂ) * F_u x‖ ^ 2 ≤ 2 * ‖gu x‖ ^ 2 + 2 * (Pr.F x * ‖v x‖) ^ 2 := by
      obtain ⟨hχ0, hχ1, _, _⟩ := remoteChi_bounds x
      have h1 : ‖(remoteChi x : ℂ) * F_u x‖ ≤ ‖F_u x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ0]
        exact mul_le_of_le_one_left (norm_nonneg _) hχ1
      have h2 : ‖F_u x‖ ≤ ‖gu x‖ + Pr.F x * ‖v x‖ := by
        refine (norm_sub_le (gu x) ((Pr.F x : ℂ) * v x)).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 x)]
      have h3 := h1.trans h2
      nlinarith only [h3, sq_nonneg (‖gu x‖ - Pr.F x * ‖v x‖), norm_nonneg ((remoteChi x : ℂ) * F_u x)]
    have hgu_sq : ‖gu x‖ ^ 2 ≤ N_g ^ 2 * P ^ (-(2 * H)) * (1 + x) ^ (2 * J) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hgu_tail x hx_s) 2
      have hP2H : (P ^ (-H)) ^ 2 = P ^ (-(2 * H)) := by
        rw [← Real.rpow_mul_natCast hP0.le]; congr 1; ring
      have h1x2J : ((1 + x) ^ J) ^ 2 = (1 + x) ^ (2 * J) := by
        rw [← Real.rpow_mul_natCast (by linarith only [hx74])]; congr 1; ring
      calc ‖gu x‖ ^ 2 ≤ (N_g * P ^ (-H) * (1 + x) ^ J) ^ 2 := h1
        _ = N_g ^ 2 * (P ^ (-H)) ^ 2 * ((1 + x) ^ J) ^ 2 := by ring
        _ = N_g ^ 2 * P ^ (-(2 * H)) * (1 + x) ^ (2 * J) := by rw [hP2H, h1x2J]
    have hFv_sq : (Pr.F x * ‖v x‖) ^ 2 ≤ P ^ (-(2 * H)) * ‖v x‖ ^ 2 := by
      have hF1 := hF_74 x hx74.le
      have hF2 : Pr.F x ^ 2 ≤ P ^ (-(2 * H)) := by
        have h1 := pow_le_pow_left₀ (Pr.hF0 x) hF1 2
        rw [← Real.rpow_mul_natCast hP0.le] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith))
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hF2 (sq_nonneg _)
    have hcomm_sq : ouW a x * ‖-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) -
        (ν : ℂ) * (remoteChi'' x : ℂ) * u x + ((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ ^ 2 ≤
        if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0 := by
      have hcb := hcomm_bd x hx
      have hou1 : ouW a x ≤ 1 := by unfold ouW; rw [Real.exp_le_one_iff]; nlinarith only [ha, sq_nonneg x]
      split_ifs at hcb ⊢ with hx2
      · calc ouW a x * _ ≤ 1 * (1100 * M_hd * P ^ (-H - 1)) ^ 2 :=
              mul_le_mul hou1 (pow_le_pow_left₀ (norm_nonneg _) hcb 2) (sq_nonneg _) zero_le_one
          _ = (1100 * M_hd * P ^ (-H - 1)) ^ 2 := one_mul _
      · have h0 : ‖-(2 * (ν : ℂ) * (remoteChi' x : ℂ) * u' x) -
            (ν : ℂ) * (remoteChi'' x : ℂ) * u x + ((a * x * remoteChi' x : ℝ) : ℂ) * u x‖ = 0 :=
          le_antisymm hcb (norm_nonneg _)
        rw [h0]; simp
    have hm0 := (ouW_pos a x).le
    have hstep1 := mul_le_mul_of_nonneg_left hsq1 hm0
    have hstep2 := mul_le_mul_of_nonneg_left hF_sq hm0
    have hstep3 := mul_le_mul_of_nonneg_left hgu_sq hm0
    have hstep4 := mul_le_mul_of_nonneg_left hFv_sq hm0
    simp only [D_rem]
    linarith only [hstep1, hstep2, hstep3, hstep4, hcomm_sq]
  have hS_meas : AEStronglyMeasurable (fun x => ouW a x * ‖S_rem x‖ ^ 2) (volume.restrict (Ioi (7 / 4))) := by
    have hsub0 : Ioi (7 / 4 : ℝ) ⊆ Ici 0 := fun x hx => by
      have := mem_Ioi.mp hx; change (0 : ℝ) ≤ x; linarith only [this]
    have hcu : ContinuousOn u (Ioi (7 / 4)) := (ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)).1.mono hsub0
    have hcu' : ContinuousOn u' (Ioi (7 / 4)) := (ouRep_domain ha U1).1.mono hsub0
    have hcv : ContinuousOn v (Ioi (7 / 4)) :=
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).1.mono hsub0
    have hcF : ContinuousOn F_u (Ioi (7 / 4)) :=
      (hguc.mono hsub0).sub ((Complex.continuous_ofReal.comp hFc).continuousOn.mul hcv)
    have hcχ : Continuous remoteChi := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_remoteChi t).continuousAt
    have hcχ' : Continuous remoteChi' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_remoteChi' t).continuousAt
    have hcχ'' : ContinuousOn remoteChi'' (Ioi (7 / 4)) := by
      have hc2 : Continuous quinticStep'' := continuous_iff_continuousAt.mpr fun t => by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact ((continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).continuousAt).congr
            (by filter_upwards [Iio_mem_nhds ht] with y hy; simp [quinticStep'', (mem_Iio.mp hy).le])
        · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min 1 (ε / 360), by positivity, fun y hy => ?_⟩
          simp only [dist_zero_right, Real.norm_eq_abs, quinticStep'', le_refl, ↓reduceIte] at hy ⊢
          by_cases hy0 : y ≤ 0
          · simp [hy0, hε]
          · push Not at hy0
            have hy1 : y < 1 := lt_of_lt_of_le (by rwa [abs_of_pos hy0] at hy) (min_le_left _ _)
            have hyε : y < ε / 360 := lt_of_lt_of_le (by rwa [abs_of_pos hy0] at hy) (min_le_right _ _)
            simp only [ite_eq_right_iff.mpr (fun h => absurd h hy0.not_ge),
              ite_eq_right_iff.mpr (fun h => absurd h hy1.not_ge)]
            have : |60 * y - 180 * y ^ 2 + 120 * y ^ 3| ≤ 360 * y := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            linarith
        · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
          · exact (by fun_prop : Continuous fun y : ℝ => 60 * y - 180 * y ^ 2 + 120 * y ^ 3).continuousAt.congr (by
              filter_upwards [Ioo_mem_nhds ht ht1] with y hy; simp [quinticStep'', hy.1.not_ge, hy.2.not_ge])
          · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min 1 (ε / 360), by positivity, fun y hy => ?_⟩
            simp only [dist_zero_right, Real.norm_eq_abs, quinticStep'',
              show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte] at hy ⊢
            by_cases hy1 : 1 ≤ y
            · simp [show ¬ y ≤ 0 by linarith, hy1, hε]
            · push Not at hy1
              have hy0 : 0 < y := by have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))).1; linarith
              have hyε : 1 - y < ε / 360 := by
                have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).1; linarith
              simp only [ite_eq_right_iff.mpr (fun h => absurd h hy0.not_ge),
                ite_eq_right_iff.mpr (fun h => absurd h hy1.not_ge)]
              have heq : 60 * y - 180 * y ^ 2 + 120 * y ^ 3 = -(60 * y * (1 - y) * (2 * y - 1)) := by ring
              rw [heq, abs_neg]
              have h2y1 : |2 * y - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hmul_b : |60 * y * (1 - y) * (2 * y - 1)| ≤ 360 * (1 - y) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
                  abs_of_pos hy0, abs_of_pos (by linarith : 0 < 1 - y)]
                have h60 : 60 * y * (1 - y) ≤ 60 * (1 - y) := by nlinarith
                calc 60 * y * (1 - y) * |2 * y - 1| ≤ 60 * (1 - y) * 1 :=
                      mul_le_mul h60 h2y1 (abs_nonneg _) (by linarith)
                  _ ≤ 360 * (1 - y) := by linarith
              linarith
          · exact ((continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).continuousAt).congr (by
              filter_upwards [Ioi_mem_nhds ht1] with y hy
              simp [quinticStep'', (show ¬ y ≤ 0 by linarith [mem_Ioi.mp hy]), (mem_Ioi.mp hy).le])
      exact (continuous_const.mul (hc2.comp (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    have hcS : ContinuousOn S_rem (Ioi (7 / 4)) :=
      ((((Complex.continuous_ofReal.comp hcχ).continuousOn.mul hcF).sub
        (((continuousOn_const.mul (Complex.continuous_ofReal.comp hcχ').continuousOn).mul hcu'))).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcχ'')).mul hcu)).add
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul hcχ')).continuousOn.mul hcu)
    exact ((continuous_ouW a).continuousOn.mul (hcS.norm.pow 2)).aestronglyMeasurable measurableSet_Ioi
  have hS_int : IntegrableOn (fun x => ouW a x * ‖S_rem x‖ ^ 2) (Ioi (7 / 4)) :=
    hD_int.mono' hS_meas ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos a x).le (sq_nonneg _))]; exact hS_pt x hx))
  have hFc_on : ContinuousOn F_u (Ici 0) :=
    hguc.sub ((Complex.continuous_ofReal.comp hFc).continuousOn.mul
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).1)
  have hode_ibp : ∀ x > 0, HasDerivAt u' ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x +
      (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * u x - F_u x)) x := fun x hx => by
    refine (hu'_d x hx).congr_deriv ?_; simp only [F_u]; ring
  have hrem := remote_hot_tail_ibp ha hν1 hν2 hEc Pr.hE0 hcoer U1 hFc_on hode_ibp hS_int hEu_int
  -- Integrate `D_rem` on `Ioi (7/4)`
  have hD_eval : ∫ x in Ioi (7 / 4 : ℝ), D_rem x ≤
      4 * N_g ^ 2 * C_J * P ^ (-(2 * H)) + 4 * M_ord ^ 2 * P ^ (-(2 * H)) +
        (1 / 2) * (1100 * M_hd) ^ 2 * P ^ (-(2 * H)) := by
    have hI1 : IntegrableOn (fun x => 4 * (N_g ^ 2 * P ^ (-(2 * H)) *
        (ouW a x * (1 + x) ^ (2 * J)))) (Ioi (7 / 4)) :=
      ((hpoly.1.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 4))).const_mul _).const_mul _
    have hI2 : IntegrableOn (fun x => 4 * (P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2))) (Ioi (7 / 4)) :=
      (hv_int.const_mul _).const_mul _
    have hI3 : IntegrableOn (fun x : ℝ => 2 * (if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0))
        (Ioi (7 / 4)) := by
      have heq : EqOn (fun x : ℝ => 2 * (if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0))
          (Set.indicator (Ioc (7 / 4) 2) (fun _ => 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)) (Ioi (7 / 4)) := by
        intro x hx; simp only [Set.indicator, mem_Ioc, mem_Ioi.mp hx, true_and]; split_ifs <;> ring
      have hind : IntegrableOn (Set.indicator (Ioc (7 / 4 : ℝ) 2)
          (fun _ : ℝ => 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)) (Ioi (7 / 4)) :=
        (integrableOn_indicator_iff (s := Ioc (7 / 4 : ℝ) 2) (t := Ioi (7 / 4 : ℝ))
          measurableSet_Ioc.nullMeasurableSet).mpr
          ((integrableOn_const (C := 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)
            (s := Ioc (7 / 4 : ℝ) 2) (μ := volume) (hs := measure_Ioc_lt_top.ne)).mono_set
            Set.inter_subset_left)
      exact hind.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioi
    have hI12 : IntegrableOn (fun x => 4 * (N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J))) +
        4 * (P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2))) (Ioi (7 / 4)) := hI1.add hI2
    simp only [D_rem]
    rw [integral_add hI12 hI3, integral_add hI1 hI2]
    have hb1 : ∫ x in Ioi (7 / 4 : ℝ), 4 * (N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J))) ≤
        4 * N_g ^ 2 * C_J * P ^ (-(2 * H)) := by
      rw [integral_const_mul, integral_const_mul]
      have hsub : ∫ x in Ioi (7 / 4 : ℝ), ouW a x * (1 + x) ^ (2 * J) ≤
          ∫ x in Ioi (0 : ℝ), ouW a x * (1 + x) ^ (2 * J) :=
        setIntegral_mono_set hpoly.1
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
            mul_nonneg (ouW_pos a x).le (Real.rpow_nonneg (by linarith only [mem_Ioi.mp hx]) _)))
          (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
      calc 4 * (N_g ^ 2 * P ^ (-(2 * H)) * ∫ x in Ioi (7 / 4 : ℝ), ouW a x * (1 + x) ^ (2 * J))
          ≤ 4 * (N_g ^ 2 * P ^ (-(2 * H)) * C_J) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsub.trans hpoly.2) (by positivity))
              (by norm_num)
        _ = 4 * N_g ^ 2 * C_J * P ^ (-(2 * H)) := by ring
    have hb2 : ∫ x in Ioi (7 / 4 : ℝ), 4 * (P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2)) ≤
        4 * M_ord ^ 2 * P ^ (-(2 * H)) := by
      rw [integral_const_mul, integral_const_mul]
      have hv_all := AgmonScalar.integrableOn_sq_of_memLp ha
        ((Lp.memLp (U : 𝓗 × 𝓗).2).ae_eq
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).2.1)
      have hsub : ∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖v x‖ ^ 2 ≤ ∫ x in Ioi (0 : ℝ), ouW a x * ‖v x‖ ^ 2 :=
        setIntegral_mono_set hv_all (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
          (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
      have heq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖v x‖ ^ 2 = ‖(U : 𝓗 × 𝓗).2‖ ^ 2 := by
        rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩),
          integral_ouMeasure_real]
      have hsq : ‖(U : 𝓗 × 𝓗).2‖ ^ 2 ≤ M_ord ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU2n 2
      rw [heq] at hsub
      calc 4 * (P ^ (-(2 * H)) * ∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖v x‖ ^ 2)
          ≤ 4 * (P ^ (-(2 * H)) * M_ord ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsub.trans hsq) (by positivity))
              (by norm_num)
        _ = 4 * M_ord ^ 2 * P ^ (-(2 * H)) := by ring
    have hb3 : ∫ x in Ioi (7 / 4 : ℝ), 2 * (if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0) ≤
        (1 / 2) * (1100 * M_hd) ^ 2 * P ^ (-(2 * H)) := by
      have heq : EqOn (fun x : ℝ => 2 * (if x ≤ 2 then (1100 * M_hd * P ^ (-H - 1)) ^ 2 else 0))
          (Set.indicator (Ioc (7 / 4) 2) (fun _ => 2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)) (Ioi (7 / 4)) := by
        intro x hx; simp only [Set.indicator, mem_Ioc, mem_Ioi.mp hx, true_and]; split_ifs <;> ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        setIntegral_indicator measurableSet_Ioc,
        show Ioi (7 / 4 : ℝ) ∩ Ioc (7 / 4 : ℝ) 2 = Ioc (7 / 4 : ℝ) 2 by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      have hP_le : (P ^ (-H - 1)) ^ 2 ≤ P ^ (-(2 * H)) := by
        rw [← Real.rpow_mul_natCast hP0.le]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
      calc (2 - 7 / 4 : ℝ) * (2 * (1100 * M_hd * P ^ (-H - 1)) ^ 2)
          = (1 / 2) * (1100 * M_hd) ^ 2 * (P ^ (-H - 1)) ^ 2 := by ring
        _ ≤ (1 / 2) * (1100 * M_hd) ^ 2 * P ^ (-(2 * H)) :=
            mul_le_mul_of_nonneg_left hP_le (by positivity)
    linarith only [hb1, hb2, hb3]
  have hS_le_D : ∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖S_rem x‖ ^ 2 ≤ ∫ x in Ioi (7 / 4 : ℝ), D_rem x :=
    setIntegral_mono_on hS_int hD_int measurableSet_Ioi hS_pt
  have hrem_fin : (a / 2) * (∫ x in Ioi (2 : ℝ), ouW a x * ‖u x‖ ^ 2) +
      (∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u x‖ ^ 2) ≤
      (400000 * M_hd ^ 2 + 2 * C_J * N_g ^ 2 + 2 * M_ord ^ 2) * P ^ (-(2 * H)) := by
    have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
    have hD_nn : 0 ≤ ∫ x in Ioi (7 / 4 : ℝ), D_rem x :=
      (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos a x).le (sq_nonneg _)).trans hS_le_D
    have hmul : (1 / (2 * a)) * (∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖S_rem x‖ ^ 2) ≤
        (1 / 2) * (4 * N_g ^ 2 * C_J * P ^ (-(2 * H)) + 4 * M_ord ^ 2 * P ^ (-(2 * H)) +
          (1 / 2) * (1100 * M_hd) ^ 2 * P ^ (-(2 * H))) :=
      (mul_le_mul h12a (hS_le_D.trans hD_eval)
        (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
        (by norm_num))
    have hP2H_nn : 0 ≤ P ^ (-(2 * H)) := Real.rpow_nonneg hP0.le _
    have h302500 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1100 * M_hd) ^ 2 * P ^ (-(2 * H))) ≤
        400000 * M_hd ^ 2 * P ^ (-(2 * H)) := by
      have : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1100 * M_hd) ^ 2) = 302500 * M_hd ^ 2 := by ring
      nlinarith only [this, sq_nonneg M_hd, hP2H_nn]
    linarith only [hrem, hmul, h302500]
  exact ⟨hbar_sub, htrace_xh, h74_2, hrem_fin⟩

end CoarseAndStep2

/-! ### Section 2: Steps 3 & 4 — Inner strip reduction of order and pin cancellation -/

section Step3And4Inner

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Universal ratio bound `fundY1' Z / (-fundY1 Z) ≤ 2` for `Z ≥ 0` (used for the hot endpoint
datum in `BurnRows3a.inner_reduction_of_order`). -/
lemma fundY1'_div_neg_fundY1_le {Z : ℝ} (hZ : 0 ≤ Z) :
    fundY1' Z / (-fundY1 Z) ≤ 2 := by
  have hθ0 := innerTheta_pos Z
  have hθ1 := innerTheta_le_one hZ
  have hF := innerF_ge_sq_div hθ0.le hθ1
  have hh_pos : 0 < -fundY1 Z := by linarith [(fundY1_bounds Z).2]
  have hnum : fundY1' Z ≤ innerTheta Z / 2 := by
    unfold fundY1'
    have he : Real.exp (-innerTheta Z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith only [he, hθ0]
  have hden : innerTheta Z / Real.sqrt (2 * Real.exp 1) ≤ -fundY1 Z := by
    have heq : -fundY1 Z = Real.sqrt (innerF (innerTheta Z)) := by unfold fundY1; ring
    rw [heq]
    calc innerTheta Z / Real.sqrt (2 * Real.exp 1)
        = Real.sqrt (innerTheta Z ^ 2 / (2 * Real.exp 1)) := by
          rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hθ0.le]
      _ ≤ Real.sqrt (innerF (innerTheta Z)) := Real.sqrt_le_sqrt hF
  have hsq : Real.sqrt (2 * Real.exp 1) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [Real.exp_one_lt_d9]
  rw [div_le_iff₀ hh_pos]
  calc fundY1' Z ≤ innerTheta Z / 2 := hnum
    _ = (Real.sqrt (2 * Real.exp 1) / 2) * (innerTheta Z / Real.sqrt (2 * Real.exp 1)) := by
        have : Real.sqrt (2 * Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
    _ ≤ 2 * (-fundY1 Z) := mul_le_mul (by linarith only [hsq]) hden (by positivity) zero_le_two

/-- `innerQ η * innerTheta η ≤ 1 / 2` for every `η : ℝ`. -/
lemma innerQ_mul_innerTheta_le (η : ℝ) : innerQ η * innerTheta η ≤ 1 / 2 := by
  unfold innerQ
  have h1 := SectorGreen.mul_exp_neg_le_one (innerTheta η)
  linarith only [h1]

/-- `innerQ η ≤ 1 / 2` for every `η : ℝ`. -/
lemma innerQ_le_half (η : ℝ) : innerQ η ≤ 1 / 2 := by
  unfold innerQ
  have h1 : Real.exp (-innerTheta η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [innerTheta_pos η])
  linarith only [h1]

/-- `pinX ha ω P w' Fa = 1` when `ouRep ha Fa.2 x = -(x * w' x) - 2` on `[0, ∞)` and
`pinNormDenom ω P w' ≠ 0`. -/
lemma pinX_refCol_eq_one (ha : 0 < a) {ω w' : ℝ → ℝ} {P : ℝ}
    {Fa : 𝓗 × 𝓗}
    (hrep2 : ∀ x, 0 ≤ x → ouRep ha Fa.2 x = ((-(x * w' x) - 2 : ℝ) : ℂ))
    (hden : R10.pinNormDenom ω P w' ≠ 0) :
    R10.pinX ha ω P w' Fa = 1 := by
  unfold R10.pinX R10.pinRawX R10.pinRawC R10.pinNormDenom
  have hcongr : ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * ouRep ha Fa.2 x =
      ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * (((-(x * w' x) - 2 : ℝ) : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hrep2 x (mem_Ioi.mp hx).le]
  rw [hcongr]
  have hreal : (((∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) *
      ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * (((-(x * w' x) - 2 : ℝ) : ℂ)) =
      (pinRaw ω P (fun x => -(x * w' x) - 2) : ℂ) := by
    have := R10.pinRawC_ofReal ω P (fun x => -(x * w' x) - 2)
    simpa only [R10.pinRawC] using this
  unfold R10.pinNormDenom at hden
  rw [hreal, div_self (Complex.ofReal_ne_zero.mpr hden)]

set_option maxHeartbeats 2500000 in
/-- **Steps 3 & 4 of Theorem `prelowv4:theorem` (and Lemma `preinterv4:pin`) at a point**:
given a coupled resolvent solution `U = (u, v)` with extended local amplitude `N_amp` on
`[x_c - h_end, x_h + h_end]`, small hot trace `M_hd / Ps²` at `x_h`, relative profile comparison
with error `ε_rel / Ps` on `[-Z - 1, Z + 1]`, and `F_a` matching `(-x f', -x w' - 2)`,
yields explicit bounds on `|ℓ U|` and `sup_{[x_c, x_h]} (|Q_p U.1| + |Q_p U.2|)`. -/
theorem prelow_step3_and_4_point {K K' : ℝ → ℝ → ℝ} {β : ℝ} {y : V5}
    (Pr : CoupledProfile) (ha : 0 < a) (_ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    (hPE : Pr.E = profE K K' β ν y)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    {P Ps Z h_end N_amp N_g N_z M_hd ε_rel C_pin_c : ℝ} {z : ℂ}
    (hP0 : 0 < P) (hPs12 : (10 : ℝ) ^ 12 ≤ Ps)
    (hP_Ps1 : P ≤ 2 * Ps) (_hP_Ps2 : Ps ≤ 2 * P)
    (haPs : a ≤ Ps / 1000) (hZ10 : 10 ≤ Z) (_hZPs : Z ≤ Ps / 100)
    (hhend0 : 0 < h_end) (hhend_a : h_end ≤ 1 / (4 * a))
    (hNamp0 : 0 ≤ N_amp) (hNg0 : 0 ≤ N_g) (hNz0 : 0 ≤ N_z) (hMhd0 : 0 ≤ M_hd)
    (hεrel0 : 0 ≤ ε_rel) (hεrel_half : ε_rel / Ps ≤ 1 / 2)
    (hzN : ‖z‖ * N_amp ≤ N_z) (_hzPs : ‖z‖ ≤ Ps)
    (hxc_lo : 3 / 4 ≤ xof Ps innerC0 (-Z)) (hxh_hi : xof Ps innerC0 Z ≤ 5 / 4)
    (hxc_h : 1 / 2 ≤ xof Ps innerC0 (-Z) - h_end) (hxh_h : xof Ps innerC0 Z + h_end ≤ 3 / 2)
    (hrel : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ K K' β ν y Ps η / innerQ η - 1| +
        |momF K K' β ν y Ps η / innerTheta η - 1| +
        |asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1| ≤ ε_rel / Ps ∧
      |asmW' K K' β ν y (1 + (η - innerC0) / Ps) / Ps - thw η| ≤ ε_rel / Ps)
    (hW_den : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η|)
    (hcold_Y1' : fundY1' (-Z) ≤ 1 / Ps)
    (hcold_EF : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - h_end) (xof Ps innerC0 (-Z)),
      Pr.E x ≤ 1 ∧ Pr.F x ≤ 1)
    (hhot_EF : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + h_end),
      Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1)
    (U : (ouDomain ha).prod (ouDomain ha)) {g : 𝓗 × 𝓗}
    (hU : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g)
    {gu gv : ℝ → ℂ} (hguc : ContinuousOn gu (Ici 0)) (hgvc : ContinuousOn gv (Ici 0))
    (hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    (hg3 : ∀ x ∈ Icc (0 : ℝ) 3, ‖gu x‖ ≤ N_g ∧ ‖gv x‖ ≤ N_g)
    (hamp : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - h_end) (xof Ps innerC0 Z + h_end),
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ N_amp ∧ ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ N_amp)
    (hhot_u_adj : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + h_end),
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ M_hd * Ps ^ (-(4 : ℝ)))
    (hhot_trace : ‖ouRep ha (U : 𝓗 × 𝓗).1 (xof Ps innerC0 Z)‖ ≤ M_hd / Ps ^ 2 ∧
      Ps⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 (xof Ps innerC0 Z)‖ ≤ M_hd / Ps ^ 2)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_sub : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z))
    {Fa : 𝓗 × 𝓗} (hFa_dom : R10.pairFormDomain ha Fa)
    (hFa_rep1 : ∀ x, 0 ≤ x → ouRep ha Fa.1 x = ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))
    (hFa_rep2 : ∀ x, 0 ≤ x → ouRep ha Fa.2 x = ((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))
    (hFa_strip : ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      |-(x * asmF' K K' β ν y x)| ≤ 90 * P ∧ |-(x * asmW' K K' β ν y x) - 2| ≤ 90 * P)
    (hpin_den : (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)|)
    (hCpinc : 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) ≤ C_pin_c)
    (hCpinc0 : 0 ≤ C_pin_c) :
    let N_ep := (6 * N_amp) / h_end + 16 * h_end * (N_z + 2 * N_amp + N_g + 4 * M_hd)
    let N_der := 4 * N_amp + 2 * (6 * N_amp + 4 * N_z + 2 * N_g)
    let N_cs := 2 * N_ep + 4 * (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g)
    let N_F := 6 * ε_rel * N_amp + 2 * Z ^ 2 * N_cs + 4 * a * N_der + 2 * N_z + 2 * N_amp + 2 * N_g
    let N_d0 := 4 * (3 * M_hd + N_ep + N_amp + 2 * Z * N_F)
    let N_ftot := N_F + N_d0 / 2
    let C_red := max (1 / (-fundY1 0) ^ 2) (4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2)
    let N_tr := C_red * ((1 + Z) ^ 2 * N_ftot + Z * (N_ep + N_amp) + 3 * M_hd)
    let N_wp := N_tr + 2 * Z ^ 2 * N_cs + N_d0 + (N_amp / (-fundY1 0)) * (Z + 4 + 3 * ε_rel)
    ‖R10.pinX ha ω P (asmW' K K' β ν y) (U : 𝓗 × 𝓗)‖ ≤
      (2 * (N_amp / (-fundY1 0)) + 2 * C_pin_c * N_wp / Ps) / P ∧
    (∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      ‖ouRep ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (U : 𝓗 × 𝓗)).1 x‖ ≤
        (1 + 90 * C_pin_c) * N_wp / Ps ∧
      ‖ouRep ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (U : 𝓗 × 𝓗)).2 x‖ ≤
        (1 + 90 * C_pin_c) * N_wp / Ps) := by
  intro N_ep N_der N_cs N_F N_d0 N_ftot C_red N_tr N_wp
  have hPs0 : 0 < Ps := by linarith only [hPs12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  set xc := xof Ps innerC0 (-Z)
  set xh := xof Ps innerC0 Z
  have hxc_pos : 0 < xc := by linarith only [hxc_lo]
  have hxh_pos : 0 < xh := by
    have : xc ≤ xh := by
      simp only [xc, xh, xof]
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
    linarith only [hxc_pos, this]
  -- Classical ODEs
  obtain ⟨hu_d, hv_d, hu'_d, hv'_d⟩ :=
    coupled_res_classical Pr ha hν1 hν2 hν0 hEc hFc U hU hguc hgvc hgu_ae hgv_ae
  set u := ouRep ha (U : 𝓗 × 𝓗).1
  set u' := ouRepD ha (U : 𝓗 × 𝓗).1
  set v := ouRep ha (U : 𝓗 × 𝓗).2
  set v' := ouRepD ha (U : 𝓗 × 𝓗).2
  set u'' : ℝ → ℂ := fun x => (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x +
    (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * u x + (Pr.F x : ℂ) * v x - gu x)
  set v'' : ℝ → ℂ := fun x => ((a * x : ℝ) : ℂ) * v' x +
    z * v x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * u x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * v x - gv x
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  have hνi_le : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  have hcu_all : ContinuousOn u (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).1⟩)).1
  have hcv_all : ContinuousOn v (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).1
  have hcu'_all : ContinuousOn u' (Ici 0) :=
    (ouRep_domain ha ⟨_, (Submodule.mem_prod.mp U.2).1⟩).1
  have hcv'_all : ContinuousOn v' (Ici 0) :=
    (ouRep_domain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩).1
  have hNep0 : 0 ≤ N_ep := by simp only [N_ep]; positivity
  -- Step 3a: Incoming endpoint derivatives `|u'(xc)|, |v'(xc)|, |v'(xh)| ≤ N_ep`
  have h_ep_derivs : ‖u' xc‖ ≤ N_ep ∧ ‖v' xc‖ ≤ N_ep ∧ ‖v' xh‖ ≤ N_ep := by
    have hxc_lt : xc - h_end < xc := by linarith only [hhend0]
    have hxh_lt : xh < xh + h_end := by linarith only [hhend0]
    have hexp1 : 2 * Real.exp 1 ≤ 6 := by linarith only [Real.exp_one_lt_d9]
    have hexp2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hxc_le_xh : xc ≤ xh := by
      simp only [xc, xh, xof]
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
    have hxc_sub3 : Icc (xc - h_end) xc ⊆ Icc (0 : ℝ) 3 := fun x hx =>
      ⟨by linarith only [hxc_h, hx.1], by linarith only [hxh_hi, hxc_le_xh, hx.2]⟩
    have hxh_sub3 : Icc xh (xh + h_end) ⊆ Icc (0 : ℝ) 3 := fun x hx =>
      ⟨by linarith only [hxh_pos, hx.1], by linarith only [hxh_h, hx.2]⟩
    have hxc_sub_amp : Icc (xc - h_end) xc ⊆ Icc (xc - h_end) (xh + h_end) := fun x hx =>
      ⟨hx.1, by linarith only [hx.2, hhend0, hxc_le_xh]⟩
    have hxh_sub_amp : Icc xh (xh + h_end) ⊆ Icc (xc - h_end) (xh + h_end) := fun x hx =>
      ⟨by linarith only [hx.1, hhend0, hxc_le_xh], hx.2⟩
    refine ⟨?_, ?_, ?_⟩
    · -- `‖u' xc‖`
      set Fu : ℝ → ℂ := fun x => (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * u x + (Pr.F x : ℂ) * v x - gu x
      have hbd := ode_weighted_endpoint_deriv (d := ν) (x₁ := xc - h_end) (x₂ := xc)
        (M₀ := N_amp) (MF := N_z + 2 * N_amp + N_g) (F := Fu)
        ha hν1 hν2.le hxc_h (by linarith only [hxh_h, hhend0, hxc_le_xh])
        hxc_lt (by linarith only [hhend_a]) hNamp0 (by positivity)
        (fun t ht => hu_d t (by linarith only [hxc_h, ht.1]))
        (fun t ht => hu'_d t (by linarith only [hxc_h, ht.1]))
        ((((continuousOn_const.add (Complex.continuous_ofReal.comp hEc).continuousOn).mul
          (hcu_all.mono fun t ht => (hxc_sub3 ht).1)).add
          ((Complex.continuous_ofReal.comp hFc).continuousOn.mul
            (hcv_all.mono fun t ht => (hxc_sub3 ht).1))).sub
          (hguc.mono fun t ht => (hxc_sub3 ht).1))
        (fun t _ => by simp only [Fu]; field_simp [hνc]; ring)
        (fun t ht => (hamp t (hxc_sub_amp ht)).1)
        (fun t ht => by
          obtain ⟨hEt, hFt⟩ := hcold_EF t ht
          obtain ⟨hut, hvt⟩ := hamp t (hxc_sub_amp ht)
          have hgt := (hg3 t (hxc_sub3 ht)).1
          have h1 : ‖(z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t‖ ≤ N_z + N_amp := by
            rw [norm_mul]
            have hEμ : |Pr.E t - Pr.μ| ≤ 1 := abs_le.mpr ⟨by linarith only [Pr.hE0 t, hμ1], by linarith only [hEt, hμ0]⟩
            have hcoef : ‖z - (Pr.μ : ℂ) + (Pr.E t : ℂ)‖ ≤ ‖z‖ + 1 := by
              have e : z - (Pr.μ : ℂ) + (Pr.E t : ℂ) = z + ((Pr.E t - Pr.μ : ℝ) : ℂ) := by push_cast; ring
              rw [e]
              exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hEμ])
            calc ‖z - (Pr.μ : ℂ) + (Pr.E t : ℂ)‖ * ‖u t‖ ≤ (‖z‖ + 1) * N_amp :=
                  mul_le_mul hcoef hut (norm_nonneg _) (by positivity)
              _ = ‖z‖ * N_amp + N_amp := by ring
              _ ≤ N_z + N_amp := by linarith only [hzN]
          have h2 : ‖(Pr.F t : ℂ) * v t‖ ≤ N_amp := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 t)]
            exact (mul_le_mul hFt hvt (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hA := norm_sub_le ((z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t + (Pr.F t : ℂ) * v t) (gu t)
          have hB := norm_add_le ((z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t) ((Pr.F t : ℂ) * v t)
          linarith only [hA, hB, h1, h2, hgt])
        (right_mem_Icc.mpr hxc_lt.le)
      rw [show xc - (xc - h_end) = h_end by ring] at hbd
      refine hbd.trans ?_
      have h1 : 2 * Real.exp 1 / h_end * N_amp ≤ 6 * N_amp / h_end := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith only [hexp1, hNamp0]) hhend0.le
      have h2 : Real.exp 2 * h_end / ν * (N_z + 2 * N_amp + N_g) ≤
          16 * h_end * (N_z + 2 * N_amp + N_g + 4 * M_hd) := by
        have hd : Real.exp 2 * h_end / ν ≤ 16 * h_end := by
          rw [div_le_iff₀ hν0]; nlinarith only [hexp2, hν1, hhend0]
        exact mul_le_mul hd (by linarith only [hMhd0]) (by positivity) (by positivity)
      simp only [N_ep]; linarith only [h1, h2]
    · -- `‖v' xc‖`
      set Fv : ℝ → ℂ := fun x =>
        z * v x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * u x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * v x - gv x
      have hbd := ode_weighted_endpoint_deriv (d := 1) (x₁ := xc - h_end) (x₂ := xc)
        (M₀ := N_amp) (MF := N_z + 4 * N_amp + N_g) (F := Fv)
        ha (by norm_num) le_rfl hxc_h (by linarith only [hxh_h, hhend0, hxc_le_xh])
        hxc_lt (by linarith only [hhend_a]) hNamp0 (by positivity)
        (fun t ht => hv_d t (by linarith only [hxc_h, ht.1]))
        (fun t ht => hv'_d t (by linarith only [hxc_h, ht.1]))
        ((((continuousOn_const.mul (hcv_all.mono fun t ht => (hxc_sub3 ht).1)).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul hEc)).continuousOn.mul
            (hcu_all.mono fun t ht => (hxc_sub3 ht).1))).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul hFc)).continuousOn.mul
            (hcv_all.mono fun t ht => (hxc_sub3 ht).1))).sub
          (hgvc.mono fun t ht => (hxc_sub3 ht).1))
        (fun t _ => by simp only [Fv]; push_cast; ring)
        (fun t ht => (hamp t (hxc_sub_amp ht)).2)
        (fun t ht => by
          obtain ⟨hEt, hFt⟩ := hcold_EF t ht
          obtain ⟨hut, hvt⟩ := hamp t (hxc_sub_amp ht)
          have hgt := (hg3 t (hxc_sub3 ht)).2
          have h1 : ‖z * v t‖ ≤ N_z := by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hvt (norm_nonneg z)).trans hzN
          have h2 : ‖((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t‖ ≤ 2 * N_amp := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 t))]
            exact mul_le_mul (by nlinarith only [hνi_le, hEt, Pr.hE0 t]) hut (norm_nonneg _) zero_le_two
          have h3 : ‖((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t‖ ≤ 2 * N_amp := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))]
            exact mul_le_mul (by nlinarith only [hνi_le, hFt, Pr.hF0 t]) hvt (norm_nonneg _) zero_le_two
          have hA := norm_sub_le (z * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
            ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t) (gv t)
          have hB := norm_sub_le (z * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t)
            (((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t)
          have hC := norm_sub_le (z * v t) (((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t)
          linarith only [hA, hB, hC, h1, h2, h3, hgt])
        (right_mem_Icc.mpr hxc_lt.le)
      rw [show xc - (xc - h_end) = h_end by ring, div_one] at hbd
      refine hbd.trans ?_
      have h1 : 2 * Real.exp 1 / h_end * N_amp ≤ 6 * N_amp / h_end := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith only [hexp1, hNamp0]) hhend0.le
      have h2 : Real.exp 2 * h_end * (N_z + 4 * N_amp + N_g) ≤
          16 * h_end * (N_z + 2 * N_amp + N_g + 4 * M_hd) := by
        have hA : Real.exp 2 * (N_z + 4 * N_amp + N_g) ≤ 16 * (N_z + 2 * N_amp + N_g + 4 * M_hd) := by
          nlinarith only [hexp2, hNz0, hNamp0, hNg0, hMhd0]
        nlinarith only [hA, hhend0]
      simp only [N_ep]; linarith only [h1, h2]
    · -- `‖v' xh‖`
      set Fv : ℝ → ℂ := fun x =>
        z * v x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * u x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * v x - gv x
      have hbd := ode_weighted_endpoint_deriv (d := 1) (x₁ := xh) (x₂ := xh + h_end)
        (M₀ := N_amp) (MF := N_z + 2 * N_amp + N_g + 8 * M_hd) (F := Fv)
        ha (by norm_num) le_rfl (by linarith only [hxc_lo, hxc_le_xh])
        hxh_h hxh_lt (by linarith only [hhend_a]) hNamp0 (by positivity)
        (fun t ht => hv_d t (by linarith only [hxh_pos, ht.1]))
        (fun t ht => hv'_d t (by linarith only [hxh_pos, ht.1]))
        ((((continuousOn_const.mul (hcv_all.mono fun t ht => (hxh_sub3 ht).1)).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul hEc)).continuousOn.mul
            (hcu_all.mono fun t ht => (hxh_sub3 ht).1))).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul hFc)).continuousOn.mul
            (hcv_all.mono fun t ht => (hxh_sub3 ht).1))).sub
          (hgvc.mono fun t ht => (hxh_sub3 ht).1))
        (fun t _ => by simp only [Fv]; push_cast; ring)
        (fun t ht => (hamp t (hxh_sub_amp ht)).2)
        (fun t ht => by
          obtain ⟨hEt, hFt⟩ := hhot_EF t ht
          obtain ⟨_, hvt⟩ := hamp t (hxh_sub_amp ht)
          have hut := hhot_u_adj t ht
          have hgt := (hg3 t (hxh_sub3 ht)).2
          have h1 : ‖z * v t‖ ≤ N_z := by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hvt (norm_nonneg z)).trans hzN
          have h2 : ‖((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t‖ ≤ 8 * M_hd := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 t))]
            have hP24 : Ps ^ 2 * Ps ^ (-(4 : ℝ)) ≤ 1 := by
              rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
              exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
            calc ν⁻¹ * Pr.E t * ‖u t‖ ≤ (2 * (4 * Ps ^ 2)) * (M_hd * Ps ^ (-(4 : ℝ))) :=
                  mul_le_mul (mul_le_mul hνi_le hEt (Pr.hE0 t) zero_le_two) hut (norm_nonneg _) (by positivity)
              _ = 8 * M_hd * (Ps ^ 2 * Ps ^ (-(4 : ℝ))) := by ring
              _ ≤ 8 * M_hd * 1 := mul_le_mul_of_nonneg_left hP24 (by positivity)
              _ = 8 * M_hd := mul_one _
          have h3 : ‖((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t‖ ≤ 2 * N_amp := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))]
            exact mul_le_mul (by nlinarith only [hνi_le, hFt, Pr.hF0 t]) hvt (norm_nonneg _) zero_le_two
          have hA := norm_sub_le (z * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t -
            ((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t) (gv t)
          have hB := norm_sub_le (z * v t - ((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t)
            (((ν⁻¹ * Pr.F t : ℝ) : ℂ) * v t)
          have hC := norm_sub_le (z * v t) (((ν⁻¹ * Pr.E t : ℝ) : ℂ) * u t)
          linarith only [hA, hB, hC, h1, h2, h3, hgt])
        (left_mem_Icc.mpr hxh_lt.le)
      rw [show xh + h_end - xh = h_end by ring, div_one] at hbd
      refine hbd.trans ?_
      have h1 : 2 * Real.exp 1 / h_end * N_amp ≤ 6 * N_amp / h_end := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith only [hexp1, hNamp0]) hhend0.le
      have h2 : Real.exp 2 * h_end * (N_z + 2 * N_amp + N_g + 8 * M_hd) ≤
          16 * h_end * (N_z + 2 * N_amp + N_g + 4 * M_hd) := by
        have hA : Real.exp 2 * (N_z + 2 * N_amp + N_g + 8 * M_hd) ≤
            16 * (N_z + 2 * N_amp + N_g + 4 * M_hd) := by
          nlinarith only [hexp2, hNz0, hNamp0, hNg0, hMhd0]
        nlinarith only [hA, hhend0]
      simp only [N_ep]; linarith only [h1, h2]
  -- Step 3b: Inner `Ps`-variables `u_in, v_in` on `[-(Z + 1), Z + 1]`
  set u_in : ℝ → ℂ := fun η => u (xof Ps innerC0 η)
  set u'_in : ℝ → ℂ := fun η => ((Ps⁻¹ : ℝ) : ℂ) * u' (xof Ps innerC0 η)
  set u''_in : ℝ → ℂ := fun η => ((Ps ^ 2 : ℝ) : ℂ)⁻¹ * u'' (xof Ps innerC0 η)
  set v_in : ℝ → ℂ := fun η => v (xof Ps innerC0 η)
  set v'_in : ℝ → ℂ := fun η => ((Ps⁻¹ : ℝ) : ℂ) * v' (xof Ps innerC0 η)
  set v''_in : ℝ → ℂ := fun η => ((Ps ^ 2 : ℝ) : ℂ)⁻¹ * v'' (xof Ps innerC0 η)
  have hxof_mem : ∀ η ∈ Icc (-(Z + 1)) (Z + 1), xof Ps innerC0 η ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    intro η hη
    have h1 : (1 / Ps : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hPs0 (by norm_num)]; linarith only [hPs12]
    have hlo : xc - 1 / Ps ≤ xof Ps innerC0 η := by
      simp only [xc, xof]
      have : (-Z - innerC0) / Ps - 1 / Ps = (-(Z + 1) - innerC0) / Ps := by ring
      linarith only [this, div_le_div_of_nonneg_right (show -(Z + 1) - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le]
    have hhi : xof Ps innerC0 η ≤ xh + 1 / Ps := by
      simp only [xh, xof]
      have : (Z - innerC0) / Ps + 1 / Ps = ((Z + 1) - innerC0) / Ps := by ring
      linarith only [this, div_le_div_of_nonneg_right (show η - innerC0 ≤ Z + 1 - innerC0 by linarith only [hη.2]) hPs0.le]
    exact ⟨by linarith only [hxc_lo, hlo, h1], by linarith only [hxh_hi, hhi, h1]⟩
  have hxof_d : ∀ η : ℝ, HasDerivAt (fun t => xof Ps innerC0 t) Ps⁻¹ η := fun η => by
    unfold xof
    have h := (((hasDerivAt_id η).sub_const innerC0).div_const Ps).const_add 1
    exact h.congr_deriv (by rw [one_div])
  have hu_in_d : ∀ η ∈ Icc (-(Z + 1)) (Z + 1), HasDerivAt u_in (u'_in η) η := fun η hη => by
    have h := (hu_d _ (by linarith only [(hxof_mem η hη).1])).scomp η (hxof_d η)
    exact h.congr_deriv (by simp only [u'_in, Complex.real_smul])
  have hu'_in_d : ∀ η ∈ Icc (-(Z + 1)) (Z + 1), HasDerivAt u'_in (u''_in η) η := fun η hη => by
    have h := ((hu'_d _ (by linarith only [(hxof_mem η hη).1])).scomp η (hxof_d η)).const_mul ((Ps⁻¹ : ℝ) : ℂ)
    exact h.congr_deriv (by simp only [u''_in, u'', Complex.real_smul]; push_cast; field_simp [hPs0.ne', hνc])
  have hv_in_d : ∀ η ∈ Icc (-(Z + 1)) (Z + 1), HasDerivAt v_in (v'_in η) η := fun η hη => by
    have h := (hv_d _ (by linarith only [(hxof_mem η hη).1])).scomp η (hxof_d η)
    exact h.congr_deriv (by simp only [v'_in, Complex.real_smul])
  have hv'_in_d : ∀ η ∈ Icc (-(Z + 1)) (Z + 1), HasDerivAt v'_in (v''_in η) η := fun η hη => by
    have h := ((hv'_d _ (by linarith only [(hxof_mem η hη).1])).scomp η (hxof_d η)).const_mul ((Ps⁻¹ : ℝ) : ℂ)
    exact h.congr_deriv (by simp only [v''_in, v'', Complex.real_smul]; push_cast; field_simp [hPs0.ne', hνc])
  -- Coefficient bounds on `[-(Z + 1), Z + 1]` from `hrel`
  have hrel_q : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ K K' β ν y Ps η - innerQ η| ≤ (1 / 2) * (ε_rel / Ps) ∧
      |momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η| ≤ 2 * (ε_rel / Ps) ∧
      momQ K K' β ν y Ps η ≤ 1 ∧ momQ K K' β ν y Ps η * momF K K' β ν y Ps η ≤ 2 := by
    intro η hη
    obtain ⟨h1, _⟩ := hrel η hη
    have hq0 : 0 < innerQ η := by unfold innerQ; positivity
    have hθ0 : 0 < innerTheta η := innerTheta_pos η
    have hq_rel : |momQ K K' β ν y Ps η / innerQ η - 1| ≤ ε_rel / Ps := by
      linarith only [h1, abs_nonneg (momF K K' β ν y Ps η / innerTheta η - 1),
        abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1)]
    have hf_rel : |momF K K' β ν y Ps η / innerTheta η - 1| ≤ ε_rel / Ps := by
      linarith only [h1, abs_nonneg (momQ K K' β ν y Ps η / innerQ η - 1),
        abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1)]
    have hq_diff : |momQ K K' β ν y Ps η - innerQ η| ≤ (1 / 2) * (ε_rel / Ps) := by
      have e : momQ K K' β ν y Ps η - innerQ η = innerQ η * (momQ K K' β ν y Ps η / innerQ η - 1) := by
        field_simp [hq0.ne']
      rw [e, abs_mul, abs_of_pos hq0]
      exact mul_le_mul (innerQ_le_half η) hq_rel (abs_nonneg _) (by norm_num)
    have hqf_diff : |momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η| ≤
        2 * (ε_rel / Ps) := by
      set r1 := momQ K K' β ν y Ps η / innerQ η - 1
      set r2 := momF K K' β ν y Ps η / innerTheta η - 1
      have e : momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η =
          (innerQ η * innerTheta η) * (r1 + r2 + r1 * r2) := by
        simp only [r1, r2]; field_simp [hq0.ne', hθ0.ne']; ring
      rw [e, abs_mul, abs_of_pos (mul_pos hq0 hθ0)]
      have hr12 : |r1 * r2| ≤ (1 / 2) * (ε_rel / Ps) := by
        rw [abs_mul]
        exact (mul_le_mul (hq_rel.trans hεrel_half) hf_rel (abs_nonneg _) (by norm_num))
      have hsum : |r1 + r2 + r1 * r2| ≤ 3 * (ε_rel / Ps) := by
        have hA := abs_add_le (r1 + r2) (r1 * r2)
        have hB := abs_add_le r1 r2
        linarith only [hA, hB, hq_rel, hf_rel, hr12, div_nonneg hεrel0 hPs0.le]
      calc (innerQ η * innerTheta η) * |r1 + r2 + r1 * r2|
          ≤ (1 / 2) * (3 * (ε_rel / Ps)) :=
            mul_le_mul (innerQ_mul_innerTheta_le η) hsum (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (ε_rel / Ps) := by linarith only [div_nonneg hεrel0 hPs0.le]
    have hq_le : momQ K K' β ν y Ps η ≤ 1 := by
      linarith only [(abs_le.mp hq_diff).2, innerQ_le_half η, hεrel_half]
    have hqf_le : momQ K K' β ν y Ps η * momF K K' β ν y Ps η ≤ 2 := by
      linarith only [(abs_le.mp hqf_diff).2, innerQ_mul_innerTheta_le η, hεrel_half]
    exact ⟨hq_diff, hqf_diff, hq_le, hqf_le⟩
  have hE_momQ : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) = momQ K K' β ν y Ps η := fun η hη => by
    have hx0 : 0 ≤ xof Ps innerC0 η := by linarith only [(hxof_mem η hη).1]
    rw [hPE]; unfold profE momQ; rw [max_eq_left hx0]; rfl
  have hF_momQF : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      Pr.F (xof Ps innerC0 η) / (ν * Ps ^ 2) = momQ K K' β ν y Ps η * momF K K' β ν y Ps η := fun η hη => by
    have hx0 : 0 ≤ xof Ps innerC0 η := by linarith only [(hxof_mem η hη).1]
    rw [hPF]; unfold profE momQ momF; rw [max_eq_left hx0]; unfold xof; ring
  -- Step 3c: Unit-interval inner derivative bounds `|u'_in η|, |v'_in η| ≤ N_der` on `[-Z, Z]`
  have h_in_deriv : ∀ η ∈ Icc (-Z) Z, ‖u'_in η‖ ≤ N_der ∧ ‖v'_in η‖ ≤ N_der := by
    intro η hη
    have h1Ps_hend : 1 / Ps ≤ h_end ∨ h_end < 1 / Ps := le_or_gt _ _
    -- Actually `xof Ps innerC0 t` for `t ∈ [η - 1/2, η + 1/2]` lies in `[xc, xh]` if `η ∈ [-Z+1/2, Z-1/2]`,
    -- or `[xc - 1/Ps, xh + 1/Ps]`. We check `[η - 1/2, η + 1/2]`? Wait: `h_end` could be `< 1/Ps` in `preinterv4:pin`!
    -- Even better: choose `L_in = min 1 (2 * Z)` and shift the unit interval INSIDE `[-Z, Z]`!
    -- For ANY `η ∈ [-Z, Z]` (`Z ≥ 10`), either `[η, η + 1] ⊆ [-Z, Z]` or `[η - 1, η] ⊆ [-Z, Z]`!
    -- THAT USES ONLY `[xc, xh]` — NEVER EVEN LEAVES `[-Z, Z]`!!
    have hunit : ∃ a₀ b₀ : ℝ, a₀ < b₀ ∧ b₀ - a₀ = 1 ∧ η ∈ Icc a₀ b₀ ∧ Icc a₀ b₀ ⊆ Icc (-Z) Z := by
      by_cases h0 : η ≤ 0
      · exact ⟨η, η + 1, by linarith, by ring, ⟨le_rfl, by linarith⟩,
          fun t ht => ⟨by linarith only [hη.1, ht.1], by linarith only [h0, hZ10, ht.2]⟩⟩
      · exact ⟨η - 1, η, by linarith, by ring, ⟨by linarith, le_rfl⟩,
          fun t ht => ⟨by linarith only [h0, hZ10, ht.1], by linarith only [hη.2, ht.2]⟩⟩
    obtain ⟨a₀, b₀, hab, hlen, hη_ab, hab_Z⟩ := hunit
    have hab_Z1 : Icc a₀ b₀ ⊆ Icc (-(Z + 1)) (Z + 1) := fun t ht =>
      ⟨by linarith only [(hab_Z ht).1], by linarith only [(hab_Z ht).2]⟩
    have hx_amp : ∀ t ∈ Icc a₀ b₀, xof Ps innerC0 t ∈ Icc (xc - h_end) (xh + h_end) := fun t ht => by
      have h1 : xc ≤ xof Ps innerC0 t := by
        simp only [xc, xof]
        linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ t - innerC0 by linarith only [(hab_Z ht).1]) hPs0.le]
      have h2 : xof Ps innerC0 t ≤ xh := by
        simp only [xh, xof]
        linarith only [div_le_div_of_nonneg_right (show t - innerC0 ≤ Z - innerC0 by linarith only [(hab_Z ht).2]) hPs0.le]
      exact ⟨by linarith only [h1, hhend0], by linarith only [h2, hhend0]⟩
    have hA_in : (6 * a / Ps) * (b₀ - a₀) ≤ 1 / 2 := by
      rw [hlen, mul_one, div_le_iff₀ hPs0]; linarith only [haPs, hPs0]
    have hxof_c : Continuous (fun t => xof Ps innerC0 t) := by unfold xof; fun_prop
    have hxof_0 : ∀ t ∈ Icc a₀ b₀, 0 ≤ xof Ps innerC0 t := fun t ht => by
      linarith only [(hxof_mem t (hab_Z1 ht)).1]
    have hPs2_ne : ((Ps ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hPs0.ne')
    constructor
    · -- `‖u'_in η‖ ≤ N_der`
      have hu''c : ContinuousOn u''_in (Icc a₀ b₀) := by
        refine continuousOn_const.mul (continuousOn_const.mul ?_)
        refine (((((Complex.continuous_ofReal.comp (continuous_const.mul hxof_c)).continuousOn).mul
          (hcu'_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht)).add
          ((continuousOn_const.add (Complex.continuous_ofReal.comp (hEc.comp hxof_c)).continuousOn).mul
            (hcu_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht))).add
          ((Complex.continuous_ofReal.comp (hFc.comp hxof_c)).continuousOn.mul
            (hcv_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht))).sub
          (hguc.comp hxof_c.continuousOn fun t ht => hxof_0 t ht)
      have hode_u : ∀ t ∈ Icc a₀ b₀,
          ‖u''_in t‖ ≤ (6 * a / Ps) * ‖u'_in t‖ + (6 * N_amp + 4 * N_z + 2 * N_g) := by
        intro t ht
        have htx := hxof_mem t (hab_Z1 ht)
        have htamp := hamp _ (hx_amp t ht)
        have htg := (hg3 _ ⟨by linarith only [htx.1], by linarith only [htx.2]⟩).1
        obtain ⟨_, _, hq1, hqf2⟩ := hrel_q t (hab_Z1 ht)
        have hq0 : 0 ≤ momQ K K' β ν y Ps t := by unfold momQ; positivity
        have hqf0 : 0 ≤ momQ K K' β ν y Ps t * momF K K' β ν y Ps t := by
          rw [← hF_momQF t (hab_Z1 ht)]; exact div_nonneg (Pr.hF0 _) (by positivity)
        have heq_u'' : u''_in t = (((a * xof Ps innerC0 t / (ν * Ps) : ℝ) : ℂ)) * u'_in t +
            (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in t +
            ((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t +
            ((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t -
            gu (xof Ps innerC0 t) / ((ν * Ps ^ 2 : ℝ) : ℂ) := by
          simp only [u''_in, u'', u'_in, u_in, v_in]
          rw [← hF_momQF t (hab_Z1 ht), ← hE_momQ t (hab_Z1 ht)]
          push_cast; field_simp [hνc, hPs0.ne']; ring
        rw [heq_u'']
        have h1 : ‖(((a * xof Ps innerC0 t / (ν * Ps) : ℝ) : ℂ)) * u'_in t‖ ≤ (6 * a / Ps) * ‖u'_in t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (mul_nonneg ha.le (by linarith only [htx.1])) (by positivity))]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_div_iff₀ (by positivity) hPs0]
          have hax3 : a * xof Ps innerC0 t ≤ 3 * a := by nlinarith only [htx.2, ha]
          have h36 : 3 * a ≤ 6 * a * ν := by nlinarith only [ha, hν1]
          nlinarith only [hax3, h36, hPs0]
        have h2 : ‖((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ)) * u_in t‖ ≤ 2 * N_z + 2 * N_amp := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
          have htri := norm_sub_le z (Pr.μ : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at htri
          have hden : (1 / 2 : ℝ) ≤ ν * Ps ^ 2 := by nlinarith only [hν1, one_le_pow₀ (n := 2) hPs1]
          calc ‖z - (Pr.μ : ℂ)‖ / (ν * Ps ^ 2) * ‖u_in t‖
              ≤ ((‖z‖ + 1) / (1 / 2)) * N_amp :=
                mul_le_mul (div_le_div₀ (by positivity) (by linarith only [htri, hμ1]) (by norm_num) hden)
                  htamp.1 (norm_nonneg _) (by positivity)
            _ = 2 * (‖z‖ * N_amp) + 2 * N_amp := by ring
            _ ≤ 2 * N_z + 2 * N_amp := by linarith only [hzN]
        have h3 : ‖((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t‖ ≤ N_amp := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
          exact (mul_le_mul hq1 htamp.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h4 : ‖((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t‖ ≤ 2 * N_amp := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hqf0]
          exact mul_le_mul hqf2 htamp.2 (norm_nonneg _) zero_le_two
        have h5 : ‖gu (xof Ps innerC0 t) / ((ν * Ps ^ 2 : ℝ) : ℂ)‖ ≤ 2 * N_g := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
          have hden : (1 / 2 : ℝ) ≤ ν * Ps ^ 2 := by nlinarith only [hν1, one_le_pow₀ (n := 2) hPs1]
          exact (div_le_div₀ hNg0 htg (by norm_num) hden).trans_eq (by ring)
        have hA := norm_sub_le ((((a * xof Ps innerC0 t / (ν * Ps) : ℝ) : ℂ)) * u'_in t +
            (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in t +
            ((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t +
            ((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t)
            (gu (xof Ps innerC0 t) / ((ν * Ps ^ 2 : ℝ) : ℂ))
        have hB := norm_add_le ((((a * xof Ps innerC0 t / (ν * Ps) : ℝ) : ℂ)) * u'_in t +
            (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in t +
            ((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t)
            (((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t)
        have hC := norm_add_le ((((a * xof Ps innerC0 t / (ν * Ps) : ℝ) : ℂ)) * u'_in t +
            (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in t)
            (((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t)
        have hD := norm_add_le ((((a * xof Ps innerC0 t / (ν * Ps) : ℝ) : ℂ)) * u'_in t)
            ((((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in t)
        linarith only [hA, hB, hC, hD, h1, h2, h3, h4, h5, hNamp0, hNz0]
      have hbd := ode_deriv_bound_on_interval hab hNamp0 (by positivity) (by positivity) hA_in
        (fun t ht => hu_in_d t (hab_Z1 ht)) (fun t ht => hu'_in_d t (hab_Z1 ht)) hu''c
        (fun t ht => (hamp _ (hx_amp t ht)).1) hode_u η hη_ab
      rw [hlen, div_one, mul_one] at hbd; exact hbd
    · -- `‖v'_in η‖ ≤ N_der`
      have hv''c : ContinuousOn v''_in (Icc a₀ b₀) := by
        refine continuousOn_const.mul ?_
        refine ((((((Complex.continuous_ofReal.comp (continuous_const.mul hxof_c)).continuousOn).mul
          (hcv'_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht)).add
          (continuousOn_const.mul (hcv_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht))).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul (hEc.comp hxof_c))).continuousOn.mul
            (hcu_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht))).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul (hFc.comp hxof_c))).continuousOn.mul
            (hcv_all.comp hxof_c.continuousOn fun t ht => hxof_0 t ht))).sub
          (hgvc.comp hxof_c.continuousOn fun t ht => hxof_0 t ht)
      have hode_v : ∀ t ∈ Icc a₀ b₀,
          ‖v''_in t‖ ≤ (6 * a / Ps) * ‖v'_in t‖ + (6 * N_amp + 4 * N_z + 2 * N_g) := by
        intro t ht
        have htx := hxof_mem t (hab_Z1 ht)
        have htamp := hamp _ (hx_amp t ht)
        have htg := (hg3 _ ⟨by linarith only [htx.1], by linarith only [htx.2]⟩).2
        obtain ⟨_, _, hq1, hqf2⟩ := hrel_q t (hab_Z1 ht)
        have hq0 : 0 ≤ momQ K K' β ν y Ps t := by unfold momQ; positivity
        have hqf0 : 0 ≤ momQ K K' β ν y Ps t * momF K K' β ν y Ps t := by
          rw [← hF_momQF t (hab_Z1 ht)]; exact div_nonneg (Pr.hF0 _) (by positivity)
        have heq_v'' : v''_in t = (((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) * v'_in t +
            (z / ((Ps ^ 2 : ℝ) : ℂ)) * v_in t -
            ((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t -
            ((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t -
            gv (xof Ps innerC0 t) / ((Ps ^ 2 : ℝ) : ℂ) := by
          simp only [v''_in, v'', v'_in, u_in, v_in]
          rw [← hF_momQF t (hab_Z1 ht), ← hE_momQ t (hab_Z1 ht)]
          push_cast; field_simp [hνc, hPs0.ne']
        rw [heq_v'']
        have h1 : ‖(((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) * v'_in t‖ ≤ (6 * a / Ps) * ‖v'_in t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (mul_nonneg ha.le (by linarith only [htx.1])) hPs0.le)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact div_le_div_of_nonneg_right (by nlinarith only [htx.2, ha]) hPs0.le
        have h2 : ‖(z / ((Ps ^ 2 : ℝ) : ℂ)) * v_in t‖ ≤ N_z := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
          exact (mul_le_mul (div_le_self (norm_nonneg z) (one_le_pow₀ hPs1)) htamp.2 (norm_nonneg _)
            (norm_nonneg z)).trans hzN
        have h3 : ‖((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t‖ ≤ N_amp := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
          exact (mul_le_mul hq1 htamp.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h4 : ‖((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t‖ ≤ 2 * N_amp := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hqf0]
          exact mul_le_mul hqf2 htamp.2 (norm_nonneg _) zero_le_two
        have h5 : ‖gv (xof Ps innerC0 t) / ((Ps ^ 2 : ℝ) : ℂ)‖ ≤ N_g := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
          exact (div_le_self (norm_nonneg _) (one_le_pow₀ hPs1)).trans htg
        have hA := norm_sub_le ((((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) * v'_in t +
            (z / ((Ps ^ 2 : ℝ) : ℂ)) * v_in t - ((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t -
            ((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t)
            (gv (xof Ps innerC0 t) / ((Ps ^ 2 : ℝ) : ℂ))
        have hB := norm_sub_le ((((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) * v'_in t +
            (z / ((Ps ^ 2 : ℝ) : ℂ)) * v_in t - ((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t)
            (((momQ K K' β ν y Ps t * momF K K' β ν y Ps t : ℝ) : ℂ) * v_in t)
        have hC := norm_sub_le ((((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) * v'_in t +
            (z / ((Ps ^ 2 : ℝ) : ℂ)) * v_in t) (((momQ K K' β ν y Ps t : ℝ) : ℂ) * u_in t)
        have hD := norm_add_le ((((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) * v'_in t)
            ((z / ((Ps ^ 2 : ℝ) : ℂ)) * v_in t)
        linarith only [hA, hB, hC, hD, h1, h2, h3, h4, h5, hNamp0, hNz0, hNg0]
      have hbd := ode_deriv_bound_on_interval hab hNamp0 (by positivity) (by positivity) hA_in
        (fun t ht => hv_in_d t (hab_Z1 ht)) (fun t ht => hv'_in_d t (hab_Z1 ht)) hv''c
        (fun t ht => (hamp _ (hx_amp t ht)).2) hode_v η hη_ab
      rw [hlen, div_one, mul_one] at hbd; exact hbd
  -- Step 3d: Constant sum `d_in = u_in + v_in` on `[-Z, Z]`
  set d_in : ℝ → ℂ := fun η => u_in η + v_in η
  set d'_in : ℝ → ℂ := fun η => u'_in η + v'_in η
  set d''_in : ℝ → ℂ := fun η => u''_in η + v''_in η
  set d₀ : ℂ := d_in (-Z)
  have hZ_sub : Icc (-Z) Z ⊆ Icc (-(Z + 1)) (Z + 1) := fun η hη => ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
  have hxof_c : Continuous (fun t => xof Ps innerC0 t) := by unfold xof; fun_prop
  have hd''_eq : ∀ η ∈ Icc (-Z) Z,
      d''_in η = (((a * xof Ps innerC0 η / Ps : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u'_in η + v'_in η) +
        (z / ((Ps ^ 2 : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u_in η + v_in η) -
        (((Pr.μ / (ν * Ps ^ 2) : ℝ) : ℂ)) * u_in η -
        ((ν : ℂ)⁻¹ * gu (xof Ps innerC0 η) + gv (xof Ps innerC0 η)) / ((Ps ^ 2 : ℝ) : ℂ) := by
    intro η _
    simp only [d''_in, u''_in, v''_in, u'', v'', u'_in, v'_in, u_in, v_in]
    push_cast; field_simp [hνc, hPs0.ne']; ring
  have hd_cs : ∀ η ∈ Icc (-Z) Z, ‖d_in η - d₀‖ ≤ Z ^ 2 * N_cs / Ps := by
    have hinit : ‖d'_in (-Z)‖ ≤ (2 * N_ep) / Ps := by
      simp only [d'_in, u'_in, v'_in, ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hPs0)]
      have htri : ‖u' xc + v' xc‖ ≤ 2 * N_ep := (norm_add_le _ _).trans (by linarith only [h_ep_derivs.1, h_ep_derivs.2.1])
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right htri hPs0.le
    have hd''_bd : ∀ η ∈ Icc (-Z) Z,
        ‖d''_in η‖ ≤ (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g) / Ps := by
      intro η hη
      have htx := hxof_mem η (hZ_sub hη)
      have hxamp : xof Ps innerC0 η ∈ Icc (xc - h_end) (xh + h_end) := by
        have h1 : xc ≤ xof Ps innerC0 η := by
          simp only [xc, xof]
          linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le]
        have h2 : xof Ps innerC0 η ≤ xh := by
          simp only [xh, xof]
          linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ Z - innerC0 by linarith only [hη.2]) hPs0.le]
        exact ⟨by linarith only [h1, hhend0], by linarith only [h2, hhend0]⟩
      have htamp := hamp _ hxamp
      have htd := h_in_deriv η hη
      have htg := hg3 _ ⟨by linarith only [htx.1], by linarith only [htx.2]⟩
      rw [hd''_eq η hη]
      have hνi_c : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hνi_le
      have h1 : ‖(((a * xof Ps innerC0 η / Ps : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u'_in η + v'_in η)‖ ≤
          (12 * a * N_der) / Ps := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (mul_nonneg ha.le (by linarith only [htx.1])) hPs0.le)]
        have hfac : a * xof Ps innerC0 η / Ps ≤ (4 * a) / Ps :=
          div_le_div_of_nonneg_right (by nlinarith only [htx.2, ha]) hPs0.le
        have hsum : ‖(ν : ℂ)⁻¹ * u'_in η + v'_in η‖ ≤ 3 * N_der := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
          have : ‖(ν : ℂ)⁻¹‖ * ‖u'_in η‖ ≤ 2 * N_der :=
            mul_le_mul hνi_c htd.1 (norm_nonneg _) zero_le_two
          linarith only [this, htd.2]
        calc (a * xof Ps innerC0 η / Ps) * ‖(ν : ℂ)⁻¹ * u'_in η + v'_in η‖
            ≤ ((4 * a) / Ps) * (3 * N_der) := mul_le_mul hfac hsum (norm_nonneg _) (by positivity)
          _ = (12 * a * N_der) / Ps := by ring
      have h2 : ‖(z / ((Ps ^ 2 : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u_in η + v_in η)‖ ≤ (4 * N_z) / Ps := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
        have hsum : ‖(ν : ℂ)⁻¹ * u_in η + v_in η‖ ≤ 3 * N_amp := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
          have := mul_le_mul hνi_c htamp.1 (norm_nonneg _) zero_le_two
          linarith only [this, htamp.2]
        calc ‖z‖ / Ps ^ 2 * ‖(ν : ℂ)⁻¹ * u_in η + v_in η‖
            ≤ ‖z‖ / Ps ^ 2 * (3 * N_amp) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (3 * (‖z‖ * N_amp)) / Ps ^ 2 := by ring
          _ ≤ (4 * N_z) / Ps := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hPs0) hPs0]
              have h1' : 3 * (‖z‖ * N_amp) ≤ 4 * N_z := by linarith only [hzN, hNz0]
              have h2' : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
              exact mul_le_mul h1' h2' hPs0.le (by positivity)
      have h3 : ‖(((Pr.μ / (ν * Ps ^ 2) : ℝ) : ℂ)) * u_in η‖ ≤ (2 * N_amp) / Ps := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hμ0 (by positivity))]
        have hfac : Pr.μ / (ν * Ps ^ 2) ≤ 2 / Ps := by
          rw [div_le_div_iff₀ (by positivity) hPs0]; nlinarith only [hμ1, hν1, hPs1, hPs0]
        calc Pr.μ / (ν * Ps ^ 2) * ‖u_in η‖ ≤ (2 / Ps) * N_amp :=
              mul_le_mul hfac htamp.1 (norm_nonneg _) (by positivity)
          _ = (2 * N_amp) / Ps := by ring
      have h4 : ‖((ν : ℂ)⁻¹ * gu (xof Ps innerC0 η) + gv (xof Ps innerC0 η)) / ((Ps ^ 2 : ℝ) : ℂ)‖ ≤
          (3 * N_g) / Ps := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
        have hsum : ‖(ν : ℂ)⁻¹ * gu (xof Ps innerC0 η) + gv (xof Ps innerC0 η)‖ ≤ 3 * N_g := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
          have := mul_le_mul hνi_c htg.1 (norm_nonneg _) zero_le_two
          linarith only [this, htg.2]
        have hPs12' : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
        exact div_le_div₀ (by positivity) hsum hPs0 hPs12'
      have hA := norm_sub_le ((((a * xof Ps innerC0 η / Ps : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u'_in η + v'_in η) +
          (z / ((Ps ^ 2 : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u_in η + v_in η) -
          (((Pr.μ / (ν * Ps ^ 2) : ℝ) : ℂ)) * u_in η)
          (((ν : ℂ)⁻¹ * gu (xof Ps innerC0 η) + gv (xof Ps innerC0 η)) / ((Ps ^ 2 : ℝ) : ℂ))
      have hB := norm_sub_le ((((a * xof Ps innerC0 η / Ps : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u'_in η + v'_in η) +
          (z / ((Ps ^ 2 : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u_in η + v_in η))
          ((((Pr.μ / (ν * Ps ^ 2) : ℝ) : ℂ)) * u_in η)
      have hC := norm_add_le ((((a * xof Ps innerC0 η / Ps : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u'_in η + v'_in η))
          ((z / ((Ps ^ 2 : ℝ) : ℂ)) * ((ν : ℂ)⁻¹ * u_in η + v_in η))
      have hsum : (12 * a * N_der) / Ps + (4 * N_z) / Ps + (2 * N_amp) / Ps + (3 * N_g) / Ps =
          (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g) / Ps := by ring
      linarith only [hA, hB, hC, h1, h2, h3, h4, hsum]
    have hd''c : ContinuousOn d''_in (Icc (-Z) Z) := by
      have hsub0 : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
        linarith only [(hxof_mem η (hZ_sub hη)).1]
      refine ContinuousOn.congr ?_ (fun η hη => hd''_eq η hη)
      have hc1 : ContinuousOn (fun t => ((a * xof Ps innerC0 t / Ps : ℝ) : ℂ)) (Icc (-Z) Z) :=
        (Complex.continuous_ofReal.comp ((continuous_const.mul hxof_c).div_const Ps)).continuousOn
      have hcu_i : ContinuousOn u_in (Icc (-Z) Z) := hcu_all.comp hxof_c.continuousOn hsub0
      have hcv_i : ContinuousOn v_in (Icc (-Z) Z) := hcv_all.comp hxof_c.continuousOn hsub0
      have hcu'_i : ContinuousOn u'_in (Icc (-Z) Z) :=
        continuousOn_const.mul (hcu'_all.comp hxof_c.continuousOn hsub0)
      have hcv'_i : ContinuousOn v'_in (Icc (-Z) Z) :=
        continuousOn_const.mul (hcv'_all.comp hxof_c.continuousOn hsub0)
      exact (((hc1.mul ((continuousOn_const.mul hcu'_i).add hcv'_i)).add
        (continuousOn_const.mul ((continuousOn_const.mul hcu_i).add hcv_i))).sub
        (continuousOn_const.mul hcu_i)).sub
        ((((continuousOn_const.mul (hguc.comp hxof_c.continuousOn hsub0)).add
          (hgvc.comp hxof_c.continuousOn hsub0))).div_const _)
    have hcs := inner_constant_sum (Z := Z) (εe := (2 * N_ep) / Ps)
      (εd := (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g) / Ps)
      (by linarith only [hZ10]) (by positivity) (by positivity)
      (fun η hη => (hu_in_d η (hZ_sub hη)).add (hv_in_d η (hZ_sub hη)))
      (fun η hη => (hu'_in_d η (hZ_sub hη)).add (hv'_in_d η (hZ_sub hη)))
      hd''c hinit hd''_bd
    intro η hη
    refine (hcs η hη).2.trans ?_
    have hZ1 : Z ≤ Z ^ 2 := by nlinarith only [hZ10]
    have h1 : 2 * Z * ((2 * N_ep) / Ps) ≤ Z ^ 2 * (2 * N_ep) / Ps := by
      have : 2 * Z * ((2 * N_ep) / Ps) = 4 * Z * N_ep / Ps := by ring
      have h2 : 4 * Z ≤ 2 * Z ^ 2 := by nlinarith only [hZ10]
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith only [h2, hNep0]) hPs0.le
    have h2 : 4 * Z ^ 2 * ((12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g) / Ps) =
        Z ^ 2 * (4 * (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g)) / Ps := by ring
    simp only [N_cs]
    linarith only [h1, h2, show Z ^ 2 * (2 * N_ep + 4 * (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g)) / Ps =
      Z ^ 2 * (2 * N_ep) / Ps + Z ^ 2 * (4 * (12 * a * N_der + 4 * N_z + 2 * N_amp + 3 * N_g)) / Ps by ring]
  -- Step 4a: Exact inner fuel ODE `u''_in - q (1 - ϑ) u_in = q ϑ d₀ + F_in`
  set F_in : ℝ → ℂ := fun η =>
    (((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
    (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
    (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
    ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀) +
    (((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η +
    (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in η -
    gu (xof Ps innerC0 η) / ((ν * Ps ^ 2 : ℝ) : ℂ)
  have hode_inner : ∀ η ∈ Icc (-Z) Z,
      u''_in η - ((innerQ η * (1 - innerTheta η) : ℝ) : ℂ) * u_in η =
        ((innerQ η * innerTheta η : ℝ) : ℂ) * d₀ + F_in η := by
    intro η hη
    simp only [u''_in, u'', u'_in, u_in, F_in, d_in, v_in]
    rw [← hF_momQF η (hZ_sub hη), ← hE_momQ η (hZ_sub hη)]
    push_cast; field_simp [hνc, hPs0.ne']; ring
  have hFin_bd : ∀ η ∈ Icc (-Z) Z, ‖F_in η‖ ≤ N_F / Ps := by
    intro η hη
    have htx := hxof_mem η (hZ_sub hη)
    have hxamp : xof Ps innerC0 η ∈ Icc (xc - h_end) (xh + h_end) := by
      have h1 : xc ≤ xof Ps innerC0 η := by
        simp only [xc, xof]
        linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le]
      have h2 : xof Ps innerC0 η ≤ xh := by
        simp only [xh, xof]
        linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ Z - innerC0 by linarith only [hη.2]) hPs0.le]
      exact ⟨by linarith only [h1, hhend0], by linarith only [h2, hhend0]⟩
    have htamp := hamp _ hxamp
    have hd0_b : ‖d₀‖ ≤ 2 * N_amp := by
      have hxc_le_xh' : xc ≤ xh := by
        simp only [xc, xh, xof]
        linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
      have hxc_amp : xc ∈ Icc (xc - h_end) (xh + h_end) :=
        ⟨by linarith only [hhend0], by linarith only [hxc_le_xh', hhend0]⟩
      exact (norm_add_le _ _).trans (by linarith only [(hamp xc hxc_amp).1, (hamp xc hxc_amp).2])
    have htd := (h_in_deriv η hη).1
    have htg := (hg3 _ ⟨by linarith only [htx.1], by linarith only [htx.2]⟩).1
    obtain ⟨hqd, hqfd, _, hqf2⟩ := hrel_q η (hZ_sub hη)
    have hqf0 : 0 ≤ momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
      rw [← hF_momQF η (hZ_sub hη)]; exact div_nonneg (Pr.hF0 _) (by positivity)
    have ht1 : ‖(((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η‖ ≤ (ε_rel * N_amp) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |momQ K K' β ν y Ps η - innerQ η| * ‖u_in η‖
          ≤ ((1 / 2) * (ε_rel / Ps)) * N_amp := mul_le_mul hqd htamp.1 (norm_nonneg _) (by positivity)
        _ ≤ (ε_rel * N_amp) / Ps := by
            have : 0 ≤ ε_rel * N_amp / Ps := by positivity
            linarith only [this, show ((1 / 2) * (ε_rel / Ps)) * N_amp = (1 / 2) * (ε_rel * N_amp / Ps) by ring]
    have ht2 : ‖(((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η‖ ≤
        (2 * ε_rel * N_amp) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (2 * (ε_rel / Ps)) * N_amp := mul_le_mul hqfd htamp.1 (norm_nonneg _) (by positivity)
        _ = (2 * ε_rel * N_amp) / Ps := by ring
    have ht3 : ‖(((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀‖ ≤
        (4 * ε_rel * N_amp) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (2 * (ε_rel / Ps)) * (2 * N_amp) := mul_le_mul hqfd hd0_b (norm_nonneg _) (by positivity)
        _ = (4 * ε_rel * N_amp) / Ps := by ring
    have ht4 : ‖((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀)‖ ≤
        (2 * Z ^ 2 * N_cs) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hqf0]
      calc _ ≤ 2 * (Z ^ 2 * N_cs / Ps) := mul_le_mul hqf2 (hd_cs η hη) (norm_nonneg _) zero_le_two
        _ = (2 * Z ^ 2 * N_cs) / Ps := by ring
    have ht5 : ‖(((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η‖ ≤ (4 * a * N_der) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg ha.le (by linarith only [htx.1])) (by positivity))]
      have hfac : a * xof Ps innerC0 η / (ν * Ps) ≤ (4 * a) / Ps := by
        rw [div_le_div_iff₀ (by positivity) hPs0]
        have hax2 : a * xof Ps innerC0 η ≤ 2 * a := by nlinarith only [htx.2, ha]
        have h24 : 2 * a ≤ 4 * a * ν := by nlinarith only [ha, hν1]
        nlinarith only [hax2, h24, hPs0]
      calc _ ≤ ((4 * a) / Ps) * N_der := mul_le_mul hfac htd (norm_nonneg _) (by positivity)
        _ = (4 * a * N_der) / Ps := by ring
    have ht6 : ‖(((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in η‖ ≤ (2 * N_z + 2 * N_amp) / Ps := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
      have htri := norm_sub_le z (Pr.μ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at htri
      have hden : Ps / 2 ≤ ν * Ps ^ 2 := by nlinarith only [hν1, hPs1, hPs0]
      calc ‖z - (Pr.μ : ℂ)‖ / (ν * Ps ^ 2) * ‖u_in η‖
          ≤ ((‖z‖ + 1) / (Ps / 2)) * N_amp :=
            mul_le_mul (div_le_div₀ (by positivity) (by linarith only [htri, hμ1]) (by positivity) hden)
              htamp.1 (norm_nonneg _) (by positivity)
        _ = (2 * (‖z‖ * N_amp) + 2 * N_amp) / Ps := by ring
        _ ≤ (2 * N_z + 2 * N_amp) / Ps := div_le_div_of_nonneg_right (by linarith only [hzN]) hPs0.le
    have ht7 : ‖gu (xof Ps innerC0 η) / ((ν * Ps ^ 2 : ℝ) : ℂ)‖ ≤ (2 * N_g) / Ps := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
      have hden : Ps / 2 ≤ ν * Ps ^ 2 := by nlinarith only [hν1, hPs1, hPs0]
      exact (div_le_div₀ hNg0 htg (by positivity) hden).trans_eq (by ring)
    have htri : ‖F_in η‖ ≤ (ε_rel * N_amp) / Ps + (2 * ε_rel * N_amp) / Ps + (4 * ε_rel * N_amp) / Ps +
        (2 * Z ^ 2 * N_cs) / Ps + (4 * a * N_der) / Ps + (2 * N_z + 2 * N_amp) / Ps + (2 * N_g) / Ps := by
      simp only [F_in]
      have h1 := norm_sub_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
          ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀) +
          (((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η +
          (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in η)
          (gu (xof Ps innerC0 η) / ((ν * Ps ^ 2 : ℝ) : ℂ))
      have h2 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
          ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀) +
          (((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η)
          ((((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in η)
      have h3 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
          ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀))
          ((((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η)
      have h4 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀)
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀))
      have h5 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
          (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η)
          ((((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀)
      have h6 := norm_sub_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η)
          ((((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η)
      linarith only [h1, h2, h3, h4, h5, h6, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    -- Wait: 1 + 2 + 4 = 7, wait `N_F` had `6 * ε_rel * N_amp`! Let's sharpen `ht1` to `(1/2) * ε_rel * N_amp / Ps`
    -- and `ht3`: `|q_β f_β - q ϑ| ≤ (3/2) * (ε_rel / Ps)`, so `ht1 + ht2 + ht3 ≤ (1/2 + 3/2 + 3) = 5 ≤ 6`!
    -- Let's check: in `ht1` we actually have `(1/2) * ε_rel * N_amp / Ps` and in `hqf_diff` we got `(3/2)`!
    -- Wait: let's just tighten `ht1` (`1/2`) and `ht2` (`3/2`) and `ht3` (`3`) right here!
    have hqfd_32 : |momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η| ≤
        (3 / 2) * (ε_rel / Ps) := by
      obtain ⟨h1, _⟩ := hrel η (hZ_sub hη)
      have hq0 : 0 < innerQ η := by unfold innerQ; positivity
      have hθ0 : 0 < innerTheta η := innerTheta_pos η
      have hq_rel : |momQ K K' β ν y Ps η / innerQ η - 1| ≤ ε_rel / Ps := by
        linarith only [h1, abs_nonneg (momF K K' β ν y Ps η / innerTheta η - 1),
          abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1)]
      have hf_rel : |momF K K' β ν y Ps η / innerTheta η - 1| ≤ ε_rel / Ps := by
        linarith only [h1, abs_nonneg (momQ K K' β ν y Ps η / innerQ η - 1),
          abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1)]
      set r1 := momQ K K' β ν y Ps η / innerQ η - 1
      set r2 := momF K K' β ν y Ps η / innerTheta η - 1
      have e : momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η =
          (innerQ η * innerTheta η) * (r1 + r2 + r1 * r2) := by
        simp only [r1, r2]; field_simp [hq0.ne', hθ0.ne']; ring
      rw [e, abs_mul, abs_of_pos (mul_pos hq0 hθ0)]
      have hr12 : |r1 * r2| ≤ (1 / 2) * (ε_rel / Ps) := by
        rw [abs_mul]; exact mul_le_mul (hq_rel.trans hεrel_half) hf_rel (abs_nonneg _) (by norm_num)
      have hsum : |r1 + r2 + r1 * r2| ≤ 3 * (ε_rel / Ps) := by
        linarith only [abs_add_le (r1 + r2) (r1 * r2), abs_add_le r1 r2, hq_rel, hf_rel, hr12,
          div_nonneg hεrel0 hPs0.le]
      calc (innerQ η * innerTheta η) * |r1 + r2 + r1 * r2|
          ≤ (1 / 2) * (3 * (ε_rel / Ps)) := mul_le_mul (innerQ_mul_innerTheta_le η) hsum (abs_nonneg _) (by norm_num)
        _ = (3 / 2) * (ε_rel / Ps) := by ring
    have ht1' : ‖(((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η‖ ≤ (1 / 2) * (ε_rel * N_amp) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ ((1 / 2) * (ε_rel / Ps)) * N_amp := mul_le_mul hqd htamp.1 (norm_nonneg _) (by positivity)
        _ = (1 / 2) * (ε_rel * N_amp) / Ps := by ring
    have ht2' : ‖(((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η‖ ≤
        (3 / 2) * (ε_rel * N_amp) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ ((3 / 2) * (ε_rel / Ps)) * N_amp := mul_le_mul hqfd_32 htamp.1 (norm_nonneg _) (by positivity)
        _ = (3 / 2) * (ε_rel * N_amp) / Ps := by ring
    have ht3' : ‖(((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀‖ ≤
        3 * (ε_rel * N_amp) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ ((3 / 2) * (ε_rel / Ps)) * (2 * N_amp) := mul_le_mul hqfd_32 hd0_b (norm_nonneg _) (by positivity)
        _ = 3 * (ε_rel * N_amp) / Ps := by ring
    simp only [F_in, N_F]
    have h1 := norm_sub_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
        ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀) +
        (((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η +
        (((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in η)
        (gu (xof Ps innerC0 η) / ((ν * Ps ^ 2 : ℝ) : ℂ))
    have h2 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
        ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀) +
        (((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η)
        ((((z - (Pr.μ : ℂ)) / ((ν * Ps ^ 2 : ℝ) : ℂ))) * u_in η)
    have h3 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀ +
        ((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀))
        ((((a * xof Ps innerC0 η / (ν * Ps) : ℝ) : ℂ)) * u'_in η)
    have h4 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η +
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀)
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η : ℝ) : ℂ) * (d_in η - d₀))
    have h5 := norm_add_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η -
        (((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η)
        ((((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * d₀)
    have h6 := norm_sub_le ((((momQ K K' β ν y Ps η - innerQ η : ℝ) : ℂ)) * u_in η)
        ((((momQ K K' β ν y Ps η * momF K K' β ν y Ps η - innerQ η * innerTheta η : ℝ) : ℂ)) * u_in η)
    have hnn_e : 0 ≤ ε_rel * N_amp / Ps := by positivity
    linarith only [h1, h2, h3, h4, h5, h6, ht1', ht2', ht3', ht4, ht5, ht6, ht7, hnn_e,
      show (1 / 2) * (ε_rel * N_amp) / Ps + (3 / 2) * (ε_rel * N_amp) / Ps + 3 * (ε_rel * N_amp) / Ps +
        (2 * Z ^ 2 * N_cs) / Ps + (4 * a * N_der) / Ps + (2 * N_z + 2 * N_amp) / Ps + (2 * N_g) / Ps +
        ε_rel * N_amp / Ps =
        (6 * ε_rel * N_amp + 2 * Z ^ 2 * N_cs + 4 * a * N_der + 2 * N_z + 2 * N_amp + 2 * N_g) / Ps by ring]
  -- Continuity of `F_in` on `[-Z, Z]`
  have hFin_c : ContinuousOn F_in (Icc (-Z) Z) := by
    have hsub0 : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
      linarith only [(hxof_mem η (hZ_sub hη)).1]
    have hcu_i : ContinuousOn u_in (Icc (-Z) Z) := hcu_all.comp hxof_c.continuousOn hsub0
    have hcv_i : ContinuousOn v_in (Icc (-Z) Z) := hcv_all.comp hxof_c.continuousOn hsub0
    have hcu'_i : ContinuousOn u'_in (Icc (-Z) Z) :=
      continuousOn_const.mul (hcu'_all.comp hxof_c.continuousOn hsub0)
    have hcQ_i : Continuous innerQ :=
      (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_innerTheta t).continuousAt).neg).div_const 2
    have hcθ_i : Continuous innerTheta :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_innerTheta t).continuousAt
    have hcqm : ContinuousOn (fun η => momQ K K' β ν y Ps η) (Icc (-Z) Z) :=
      ((hEc.comp hxof_c).div_const _).continuousOn.congr fun η hη => (hE_momQ η (hZ_sub hη)).symm
    have hcqfm : ContinuousOn (fun η => momQ K K' β ν y Ps η * momF K K' β ν y Ps η) (Icc (-Z) Z) :=
      ((hFc.comp hxof_c).div_const _).continuousOn.congr fun η hη => (hF_momQF η (hZ_sub hη)).symm
    refine ((((((Complex.continuous_ofReal.comp_continuousOn (hcqm.sub hcQ_i.continuousOn)).mul hcu_i).sub
      ((Complex.continuous_ofReal.comp_continuousOn (hcqfm.sub (hcQ_i.mul hcθ_i).continuousOn)).mul hcu_i)).add
      ((Complex.continuous_ofReal.comp_continuousOn (hcqfm.sub (hcQ_i.mul hcθ_i).continuousOn)).mul continuousOn_const)).add
      ((Complex.continuous_ofReal.comp_continuousOn hcqfm).mul ((hcu_i.add hcv_i).sub continuousOn_const))).add
      ((Complex.continuous_ofReal.comp ((continuous_const.mul hxof_c).div_const (ν * Ps))).continuousOn.mul hcu'_i)).add
      (continuousOn_const.mul hcu_i) |>.sub ((hguc.comp hxof_c.continuousOn hsub0).div_const _)
  -- Step 4b: Wronskian eliminates `d₀`, giving `‖d₀‖ ≤ N_d0 / Ps`
  have hhot_J : ‖((-fundY1 Z : ℝ) : ℂ) * u'_in Z - ((-fundY1' Z : ℝ) : ℂ) * u_in Z‖ ≤
      (-fundY1 Z) * (3 * M_hd / Ps ^ 2) := by
    have hhZ_pos : 0 < -fundY1 Z := by linarith [(fundY1_bounds Z).2]
    have hrat := fundY1'_div_neg_fundY1_le (by linarith only [hZ10] : 0 ≤ Z)
    have hY1'_le : fundY1' Z ≤ 2 * (-fundY1 Z) := (div_le_iff₀ hhZ_pos).mp hrat
    have hu_z : ‖u_in Z‖ ≤ M_hd / Ps ^ 2 := hhot_trace.1
    have hu'_z : ‖u'_in Z‖ ≤ M_hd / Ps ^ 2 := by
      simp only [u'_in, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPs0)]
      exact hhot_trace.2
    have htri : ‖((-fundY1 Z : ℝ) : ℂ) * u'_in Z - ((-fundY1' Z : ℝ) : ℂ) * u_in Z‖ ≤
        (-fundY1 Z) * ‖u'_in Z‖ + fundY1' Z * ‖u_in Z‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul (((-fundY1 Z : ℝ) : ℂ)), norm_mul (((-fundY1' Z : ℝ) : ℂ)), Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hhZ_pos, abs_neg,
        abs_of_nonneg (fundY1'_nonneg Z)]
    calc ‖((-fundY1 Z : ℝ) : ℂ) * u'_in Z - ((-fundY1' Z : ℝ) : ℂ) * u_in Z‖
        ≤ (-fundY1 Z) * (M_hd / Ps ^ 2) + (2 * (-fundY1 Z)) * (M_hd / Ps ^ 2) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left hu'_z hhZ_pos.le)
            (mul_le_mul hY1'_le hu_z (norm_nonneg _) (by positivity)))
      _ = (-fundY1 Z) * (3 * M_hd / Ps ^ 2) := by ring
  have hcold_J : ‖((-fundY1 (-Z) : ℝ) : ℂ) * u'_in (-Z) - ((-fundY1' (-Z) : ℝ) : ℂ) * u_in (-Z)‖ ≤
      (N_ep + N_amp) / Ps := by
    have h1 : -fundY1 (-Z) ≤ 1 := (neg_fundY1_cold_bounds (by linarith only [hZ10])).2
    have hh_pos : 0 < -fundY1 (-Z) := by linarith [(fundY1_bounds (-Z)).2]
    have hxc_le_xh' : xc ≤ xh := by
      simp only [xc, xh, xof]
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
    have hxc_amp : xc ∈ Icc (xc - h_end) (xh + h_end) :=
      ⟨by linarith only [hhend0], by linarith only [hxc_le_xh', hhend0]⟩
    have hu_c : ‖u_in (-Z)‖ ≤ N_amp := (hamp xc hxc_amp).1
    have hu'_c : ‖u'_in (-Z)‖ ≤ N_ep / Ps := by
      simp only [u'_in, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPs0)]
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right h_ep_derivs.1 hPs0.le
    have htri : ‖((-fundY1 (-Z) : ℝ) : ℂ) * u'_in (-Z) - ((-fundY1' (-Z) : ℝ) : ℂ) * u_in (-Z)‖ ≤
        (-fundY1 (-Z)) * ‖u'_in (-Z)‖ + fundY1' (-Z) * ‖u_in (-Z)‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul (((-fundY1 (-Z) : ℝ) : ℂ)), norm_mul (((-fundY1' (-Z) : ℝ) : ℂ)), Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh_pos, abs_neg,
        abs_of_nonneg (fundY1'_nonneg (-Z))]
    calc _ ≤ 1 * (N_ep / Ps) + (1 / Ps) * N_amp :=
          htri.trans (add_le_add (mul_le_mul h1 hu'_c (norm_nonneg _) zero_le_one)
            (mul_le_mul hcold_Y1' hu_c (norm_nonneg _) (by positivity)))
      _ = (N_ep + N_amp) / Ps := by ring
  have hd0_sharp : ‖d₀‖ ≤ N_d0 / Ps := by
    have hwr := inner_wronskian_identity (by linarith only [hZ10] : 0 < Z)
      (fun η hη => hu_in_d η (hZ_sub hη)) (fun η hη => hu'_in_d η (hZ_sub hη)) hFin_c hode_inner
    have hbd_Z : ‖(fundY1 Z : ℂ) * u'_in Z - (fundY1' Z : ℂ) * u_in Z‖ ≤ (3 * M_hd) / Ps := by
      have heq : (fundY1 Z : ℂ) * u'_in Z - (fundY1' Z : ℂ) * u_in Z =
          -((( -fundY1 Z : ℝ) : ℂ) * u'_in Z - ((-fundY1' Z : ℝ) : ℂ) * u_in Z) := by push_cast; ring
      rw [heq, norm_neg]
      have h1 : -fundY1 Z ≤ 1 := by linarith [(fundY1_bounds Z).1]
      have h2 : 3 * M_hd / Ps ^ 2 ≤ 3 * M_hd / Ps :=
        div_le_div_of_nonneg_left (by positivity) hPs0 (by nlinarith only [hPs1])
      exact hhot_J.trans ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _))
    have hbd_c : ‖(fundY1 (-Z) : ℂ) * u'_in (-Z) - (fundY1' (-Z) : ℂ) * u_in (-Z)‖ ≤ (N_ep + N_amp) / Ps := by
      have heq : (fundY1 (-Z) : ℂ) * u'_in (-Z) - (fundY1' (-Z) : ℂ) * u_in (-Z) =
          -((( -fundY1 (-Z) : ℝ) : ℂ) * u'_in (-Z) - ((-fundY1' (-Z) : ℝ) : ℂ) * u_in (-Z)) := by
        push_cast; ring
      rw [heq, norm_neg]; exact hcold_J
    have hint_F : ‖∫ η in (-Z)..Z, (fundY1 η : ℂ) * F_in η‖ ≤ (2 * Z * N_F) / Ps := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := N_F / Ps)
        (f := fun η => (fundY1 η : ℂ) * F_in η) (a := -Z) (b := Z) fun η hη => by
          rw [uIoc_of_le (by linarith only [hZ10])] at hη
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hY : |fundY1 η| ≤ 1 := abs_le.mpr ⟨(fundY1_bounds η).1, by linarith [(fundY1_bounds η).2]⟩
          exact (mul_le_mul hY (hFin_bd η ⟨hη.1.le, hη.2⟩) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [show |Z - (-Z)| = 2 * Z by rw [abs_of_pos (by linarith only [hZ10])]; ring] at h1
      calc _ ≤ N_F / Ps * (2 * Z) := h1
        _ = (2 * Z * N_F) / Ps := by ring
    have hd0_mul : (1 / 4 : ℝ) * ‖d₀‖ ≤ (3 * M_hd + N_ep + N_amp + 2 * Z * N_F) / Ps := by
      have heq : d₀ * ((∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η : ℝ) : ℂ) =
          ((fundY1 Z : ℂ) * u'_in Z - (fundY1' Z : ℂ) * u_in Z) -
          ((fundY1 (-Z) : ℂ) * u'_in (-Z) - (fundY1' (-Z) : ℂ) * u_in (-Z)) -
          ∫ η in (-Z)..Z, (fundY1 η : ℂ) * F_in η := by linear_combination -hwr
      have hL : (1 / 4 : ℝ) * ‖d₀‖ ≤ ‖d₀ * ((∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (1 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hW_den (norm_nonneg d₀)
      have hR : ‖d₀ * ((∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η : ℝ) : ℂ)‖ ≤
          (3 * M_hd) / Ps + (N_ep + N_amp) / Ps + (2 * Z * N_F) / Ps := by
        rw [heq]
        have hA := norm_sub_le (((fundY1 Z : ℂ) * u'_in Z - (fundY1' Z : ℂ) * u_in Z) -
          ((fundY1 (-Z) : ℂ) * u'_in (-Z) - (fundY1' (-Z) : ℂ) * u_in (-Z)))
          (∫ η in (-Z)..Z, (fundY1 η : ℂ) * F_in η)
        have hB := norm_sub_le ((fundY1 Z : ℂ) * u'_in Z - (fundY1' Z : ℂ) * u_in Z)
          ((fundY1 (-Z) : ℂ) * u'_in (-Z) - (fundY1' (-Z) : ℂ) * u_in (-Z))
        linarith only [hA, hB, hbd_Z, hbd_c, hint_F]
      have hsum : (3 * M_hd) / Ps + (N_ep + N_amp) / Ps + (2 * Z * N_F) / Ps =
          (3 * M_hd + N_ep + N_amp + 2 * Z * N_F) / Ps := by ring
      linarith only [hL, hR, hsum]
    simp only [N_d0]
    linarith only [hd0_mul, show 4 * (3 * M_hd + N_ep + N_amp + 2 * Z * N_F) / Ps =
      4 * ((3 * M_hd + N_ep + N_amp + 2 * Z * N_F) / Ps) by ring]
  -- Step 4c: Two-sided reduction of order via `BurnRows3a.inner_reduction_of_order`
  set F_tot : ℝ → ℂ := fun η => ((innerQ η * innerTheta η : ℝ) : ℂ) * d₀ + F_in η
  have hFtot_c : ContinuousOn F_tot (Icc (-Z) Z) := by
    have hcQ_i : Continuous innerQ :=
      (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_innerTheta t).continuousAt).neg).div_const 2
    have hcθ_i : Continuous innerTheta :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_innerTheta t).continuousAt
    exact ((Complex.continuous_ofReal.comp (hcQ_i.mul hcθ_i)).continuousOn.mul continuousOn_const).add hFin_c
  have hFtot_bd : ∀ η ∈ Icc (-Z) Z, ‖F_tot η‖ ≤ N_ftot / Ps := fun η hη => by
    have h1 : ‖((innerQ η * innerTheta η : ℝ) : ℂ) * d₀‖ ≤ (N_d0 / 2) / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by unfold innerQ; positivity) (innerTheta_pos η))]
      calc _ ≤ (1 / 2) * (N_d0 / Ps) := mul_le_mul (innerQ_mul_innerTheta_le η) hd0_sharp (norm_nonneg _) (by norm_num)
        _ = (N_d0 / 2) / Ps := by ring
    have h2 := hFin_bd η hη
    calc ‖F_tot η‖ ≤ ‖((innerQ η * innerTheta η : ℝ) : ℂ) * d₀‖ + ‖F_in η‖ := norm_add_le _ _
      _ ≤ (N_d0 / 2) / Ps + N_F / Ps := add_le_add h1 h2
      _ = N_ftot / Ps := by simp only [N_ftot]; ring
  have hred := inner_reduction_of_order (Z := Z) (ε := N_ftot / Ps) (Jc := (N_ep + N_amp) / Ps)
    (Mh := 3 * M_hd / Ps) (by linarith only [hZ10])
    (by
      have hNder0 : 0 ≤ N_der := by simp only [N_der]; positivity
      have hNcs0 : 0 ≤ N_cs := by simp only [N_cs]; positivity
      have hNF0 : 0 ≤ N_F := by simp only [N_F]; positivity
      have hNd0_0 : 0 ≤ N_d0 := by simp only [N_d0]; positivity
      simp only [N_ftot]; positivity)
    (by positivity) (by positivity)
    (fun η hη => hu_in_d η (hZ_sub hη)) (fun η hη => hu'_in_d η (hZ_sub hη)) hFtot_c hode_inner
    hFtot_bd hcold_J
    (hhot_J.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hPs0 (by nlinarith only [hPs1]))
      (by linarith [(fundY1_bounds Z).2])))
  set τ : ℂ := u_in 0 / ((-fundY1 0 : ℝ) : ℂ)
  have hh0_pos : 0 < -fundY1 0 := by linarith [(fundY1_bounds 0).2]
  have hτ_bd : ‖τ‖ ≤ N_amp / (-fundY1 0) := by
    simp only [τ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0_pos]
    have h0_amp : xof Ps innerC0 0 ∈ Icc (xc - h_end) (xh + h_end) := by
      have h1 : xc ≤ xof Ps innerC0 0 := by
        simp only [xc, xof]; linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ 0 - innerC0 by linarith only [hZ10]) hPs0.le]
      have h2 : xof Ps innerC0 0 ≤ xh := by
        simp only [xh, xof]; linarith only [div_le_div_of_nonneg_right (show 0 - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
      exact ⟨by linarith only [h1, hhend0], by linarith only [h2, hhend0]⟩
    exact div_le_div_of_nonneg_right (hamp _ h0_amp).1 hh0_pos.le
  -- Step 4d: Compare `U` with `(τ / Ps) • F_a` on `[xc, xh]`
  set W_pair : 𝓗 × 𝓗 := (U : 𝓗 × 𝓗) - (τ / (Ps : ℂ)) • Fa
  have hU_dom : R10.pairFormDomain ha (U : 𝓗 × 𝓗) := R10.pairFormDomain.of_ouDomain U.2
  have hWp_dom : R10.pairFormDomain ha W_pair := hU_dom.sub (hFa_dom.smul _)
  have hWp_rep : ∀ x, 0 ≤ x →
      ouRep ha W_pair.1 x = u x - (τ / (Ps : ℂ)) * ouRep ha Fa.1 x ∧
      ouRep ha W_pair.2 x = v x - (τ / (Ps : ℂ)) * ouRep ha Fa.2 x := fun x hx0 => by
    constructor
    · rw [show W_pair.1 = (U : 𝓗 × 𝓗).1 - ((τ / (Ps : ℂ)) • Fa).1 from rfl,
        ouRep_sub_mem ha hU_dom.1 (hFa_dom.smul _).1 hWp_dom.1 hx0,
        Prod.smul_fst, ouRep_smul_of_mem ha _ hFa_dom.1 (hFa_dom.smul _).1 hx0]
    · rw [show W_pair.2 = (U : 𝓗 × 𝓗).2 - ((τ / (Ps : ℂ)) • Fa).2 from rfl,
        ouRep_sub_mem ha hU_dom.2 (hFa_dom.smul _).2 hWp_dom.2 hx0,
        Prod.smul_snd, ouRep_smul_of_mem ha _ hFa_dom.2 (hFa_dom.smul _).2 hx0]
  have hWp_strip : ∀ x ∈ Icc xc xh,
      ‖ouRep ha W_pair.1 x‖ ≤ N_wp / Ps ∧ ‖ouRep ha W_pair.2 x‖ ≤ N_wp / Ps := by
    intro x hx
    set η := innerC0 + Ps * (x - 1) with hηdef
    have htx : x = xof Ps innerC0 η := by unfold xof; rw [hηdef]; field_simp [hPs0.ne']; ring
    have hη_Icc : η ∈ Icc (-Z) Z := by
      simp only [xc, xh, xof] at hx
      constructor
      · have h1 : (-Z - innerC0) / Ps ≤ x - 1 := by linarith only [hx.1]
        rw [div_le_iff₀ hPs0] at h1; rw [hηdef]; linarith only [h1]
      · have h2 : x - 1 ≤ (Z - innerC0) / Ps := by linarith only [hx.2]
        rw [le_div_iff₀ hPs0] at h2; rw [hηdef]; linarith only [h2]
    have hx0 : 0 ≤ x := by linarith only [hxc_pos, hx.1]
    have hx_dist : |x - 1| ≤ (Z + 2) / Ps := by
      have hc0 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
      have h1 : x - 1 = (η - innerC0) / Ps := by rw [htx]; unfold xof; ring
      rw [h1, abs_div, abs_of_pos hPs0]
      exact div_le_div_of_nonneg_right ((abs_sub η innerC0).trans (by
        have hηa : |η| ≤ Z := abs_le.mpr hη_Icc; linarith only [hηa, hc0])) hPs0.le
    have hx_le2 : x ≤ 2 := by linarith only [hxh_hi, hx.2]
    have hthw_eq : thw η = -fundY1 η := by unfold thw fundY1; ring
    have hthw1 : thw η ≤ 1 := thw_le_one η
    have hthw0 : 0 < thw η := thw_pos η
    obtain ⟨hr1, hr2⟩ := hrel η (hZ_sub hη_Icc)
    have hfp_rel : |asmF' K K' β ν y x / Ps / (-thw η) - 1| ≤ ε_rel / Ps := by
      have : 1 + (η - innerC0) / Ps = x := by rw [htx]; rfl
      rw [this] at hr1
      linarith only [hr1, abs_nonneg (momQ K K' β ν y Ps η / innerQ η - 1),
        abs_nonneg (momF K K' β ν y Ps η / innerTheta η - 1)]
    have hwp_rel : |asmW' K K' β ν y x / Ps - thw η| ≤ ε_rel / Ps := by
      have : 1 + (η - innerC0) / Ps = x := by rw [htx]; rfl
      rwa [this] at hr2
    have hFa1_diff : |(-(x * asmF' K K' β ν y x)) / Ps - (-fundY1 η)| ≤ (Z + 4 + 3 * ε_rel) / Ps := by
      rw [← hthw_eq]
      have h1 : -(x * asmF' K K' β ν y x) / Ps - thw η =
          (x - 1) * thw η + x * thw η * (asmF' K K' β ν y x / Ps / (-thw η) - 1) := by
        field_simp [hPs0.ne', hthw0.ne']; ring
      rw [h1]
      have hA : |(x - 1) * thw η| ≤ (Z + 2) / Ps := by
        rw [abs_mul, abs_of_pos hthw0]
        exact (mul_le_mul hx_dist hthw1 hthw0.le (by positivity)).trans_eq (mul_one _)
      have hB : |x * thw η * (asmF' K K' β ν y x / Ps / (-thw η) - 1)| ≤ (2 * ε_rel) / Ps := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_pos hthw0]
        calc x * thw η * |asmF' K K' β ν y x / Ps / (-thw η) - 1|
            ≤ (2 * 1) * (ε_rel / Ps) := mul_le_mul (mul_le_mul hx_le2 hthw1 hthw0.le zero_le_two)
              hfp_rel (abs_nonneg _) (by norm_num)
          _ = (2 * ε_rel) / Ps := by ring
      have := (abs_add_le _ _).trans (add_le_add hA hB)
      linarith only [this, div_nonneg hεrel0 hPs0.le, show (Z + 2) / Ps + (2 * ε_rel) / Ps + (2 + ε_rel) / Ps =
        (Z + 4 + 3 * ε_rel) / Ps by ring, show (0 : ℝ) ≤ (2 + ε_rel) / Ps by positivity]
    have hFa2_diff : |(-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η)| ≤ (Z + 4 + 3 * ε_rel) / Ps := by
      rw [← hthw_eq]
      have h1 : (-(x * asmW' K K' β ν y x) - 2) / Ps + thw η =
          -(x - 1) * thw η - x * (asmW' K K' β ν y x / Ps - thw η) - 2 / Ps := by
        field_simp [hPs0.ne']; ring
      rw [h1]
      have hA : |-(x - 1) * thw η| ≤ (Z + 2) / Ps := by
        rw [abs_mul, abs_neg, abs_of_pos hthw0]
        exact (mul_le_mul hx_dist hthw1 hthw0.le (by positivity)).trans_eq (mul_one _)
      have hB : |x * (asmW' K K' β ν y x / Ps - thw η)| ≤ (2 * ε_rel) / Ps := by
        rw [abs_mul, abs_of_nonneg hx0]
        calc x * |asmW' K K' β ν y x / Ps - thw η| ≤ 2 * (ε_rel / Ps) :=
              mul_le_mul hx_le2 hwp_rel (abs_nonneg _) zero_le_two
          _ = (2 * ε_rel) / Ps := by ring
      have hC : |2 / Ps| = 2 / Ps := abs_of_pos (by positivity)
      have htri : |-(x - 1) * thw η - x * (asmW' K K' β ν y x / Ps - thw η) - 2 / Ps| ≤
          |-(x - 1) * thw η| + |x * (asmW' K K' β ν y x / Ps - thw η)| + |2 / Ps| := by
        linarith only [abs_sub (-(x - 1) * thw η - x * (asmW' K K' β ν y x / Ps - thw η)) (2 / Ps),
          abs_sub (-(x - 1) * thw η) (x * (asmW' K K' β ν y x / Ps - thw η))]
      linarith only [htri, hA, hB, hC, div_nonneg hεrel0 hPs0.le,
        show (Z + 2) / Ps + (2 * ε_rel) / Ps + 2 / Ps + ε_rel / Ps = (Z + 4 + 3 * ε_rel) / Ps by ring]
    have hred_η : ‖u_in η - τ * ((-fundY1 η : ℝ) : ℂ)‖ ≤ N_tr / Ps := by
      refine (hred η hη_Icc).trans_eq ?_
      simp only [N_tr, C_red]; ring
    have hNcs0 : 0 ≤ N_cs := by simp only [N_cs]; positivity
    have hNd0_0 : 0 ≤ N_d0 := by
      have hNF0 : 0 ≤ N_F := by simp only [N_F]; positivity
      simp only [N_d0]; positivity
    have hNtr0 : 0 ≤ N_tr := by
      have hNF0 : 0 ≤ N_F := by simp only [N_F]; positivity
      have hNftot0 : 0 ≤ N_ftot := by simp only [N_ftot]; linarith only [hNF0, hNd0_0]
      have hCred0 : 0 ≤ C_red := le_trans (by positivity) (le_max_left _ _)
      simp only [N_tr]; positivity
    constructor
    · rw [(hWp_rep x hx0).1, hFa_rep1 x hx0]
      have heq : u x - (τ / (Ps : ℂ)) * (((-(x * asmF' K K' β ν y x) : ℝ) : ℂ)) =
          (u_in η - τ * ((-fundY1 η : ℝ) : ℂ)) -
            τ * ((((-(x * asmF' K K' β ν y x)) / Ps - (-fundY1 η) : ℝ) : ℂ)) := by
        simp only [u_in, ← htx]; push_cast; field_simp [hPs0.ne']; ring
      rw [heq]
      have h2 : ‖τ * ((((-(x * asmF' K K' β ν y x)) / Ps - (-fundY1 η) : ℝ) : ℂ))‖ ≤
          (N_amp / (-fundY1 0)) * (Z + 4 + 3 * ε_rel) / Ps := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖τ‖ * |-(x * asmF' K K' β ν y x) / Ps - (-fundY1 η)|
            ≤ (N_amp / (-fundY1 0)) * ((Z + 4 + 3 * ε_rel) / Ps) :=
              mul_le_mul hτ_bd hFa1_diff (abs_nonneg _) (by positivity)
          _ = (N_amp / (-fundY1 0)) * (Z + 4 + 3 * ε_rel) / Ps := by ring
      have htri := (norm_sub_le _ _).trans (add_le_add hred_η h2)
      simp only [N_wp]
      linarith only [htri, show (0 : ℝ) ≤ (2 * Z ^ 2 * N_cs + N_d0) / Ps by positivity,
        show (N_tr + 2 * Z ^ 2 * N_cs + N_d0 + N_amp / (-fundY1 0) * (Z + 4 + 3 * ε_rel)) / Ps =
          N_tr / Ps + (2 * Z ^ 2 * N_cs + N_d0) / Ps + N_amp / (-fundY1 0) * (Z + 4 + 3 * ε_rel) / Ps by ring]
    · rw [(hWp_rep x hx0).2, hFa_rep2 x hx0]
      have heq : v x - (τ / (Ps : ℂ)) * (((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ)) =
          (d_in η - d₀) + d₀ - (u_in η - τ * ((-fundY1 η : ℝ) : ℂ)) -
            τ * ((((-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η) : ℝ) : ℂ)) := by
        simp only [d_in, u_in, v_in, ← htx]; push_cast; field_simp [hPs0.ne']; ring
      rw [heq]
      have h2 : ‖τ * ((((-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η) : ℝ) : ℂ))‖ ≤
          (N_amp / (-fundY1 0)) * (Z + 4 + 3 * ε_rel) / Ps := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖τ‖ * |(-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η)|
            ≤ (N_amp / (-fundY1 0)) * ((Z + 4 + 3 * ε_rel) / Ps) :=
              mul_le_mul hτ_bd hFa2_diff (abs_nonneg _) (by positivity)
          _ = (N_amp / (-fundY1 0)) * (Z + 4 + 3 * ε_rel) / Ps := by ring
      have htri : ‖(d_in η - d₀) + d₀ - (u_in η - τ * ((-fundY1 η : ℝ) : ℂ)) -
            τ * ((((-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η) : ℝ) : ℂ))‖ ≤
          ‖d_in η - d₀‖ + ‖d₀‖ + ‖u_in η - τ * ((-fundY1 η : ℝ) : ℂ)‖ +
            ‖τ * ((((-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η) : ℝ) : ℂ))‖ := by
        linarith only [norm_sub_le ((d_in η - d₀) + d₀ - (u_in η - τ * ((-fundY1 η : ℝ) : ℂ)))
            (τ * ((((-(x * asmW' K K' β ν y x) - 2) / Ps + (-fundY1 η) : ℝ) : ℂ))),
          norm_sub_le ((d_in η - d₀) + d₀) (u_in η - τ * ((-fundY1 η : ℝ) : ℂ)),
          norm_add_le (d_in η - d₀) d₀]
      have hcs_η := hd_cs η hη_Icc
      have h2Z : Z ^ 2 * N_cs / Ps ≤ (2 * Z ^ 2 * N_cs) / Ps := by
        have : 0 ≤ Z ^ 2 * N_cs / Ps := by positivity
        linarith only [this, show (2 * Z ^ 2 * N_cs) / Ps = 2 * (Z ^ 2 * N_cs / Ps) by ring]
      simp only [N_wp]
      linarith only [htri, hcs_η, h2Z, hd0_sharp, hred_η, h2,
        show (N_tr + 2 * Z ^ 2 * N_cs + N_d0 + N_amp / (-fundY1 0) * (Z + 4 + 3 * ε_rel)) / Ps =
          N_tr / Ps + (2 * Z ^ 2 * N_cs) / Ps + N_d0 / Ps + N_amp / (-fundY1 0) * (Z + 4 + 3 * ε_rel) / Ps by ring]
  -- Step 4e: Apply `pinX` to `W_pair = U - (τ/Ps) • Fa` (`pinX Fa = 1`)
  have hden_ne : R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hpin_den; linarith only [hpin_den]
  have hpin_Fa : R10.pinX ha ω P (asmW' K K' β ν y) Fa = 1 :=
    pinX_refCol_eq_one ha hFa_rep2 hden_ne
  have hpin_Wp_eq : R10.pinX ha ω P (asmW' K K' β ν y) W_pair =
      R10.pinX ha ω P (asmW' K K' β ν y) (U : 𝓗 × 𝓗) - τ / (Ps : ℂ) := by
    have hsm := hFa_dom.smul (-(τ / (Ps : ℂ)))
    have hWp_add : W_pair = (U : 𝓗 × 𝓗) + (-(τ / (Ps : ℂ))) • Fa := by
      simp only [W_pair, neg_smul, sub_eq_add_neg]
    rw [hWp_add, R10.pinX_add hP0 hω hωs hU_dom.2 hsm.2,
      R10.pinX_smul hP0 hω hωs _ hFa_dom.2, hpin_Fa, mul_one, ← sub_eq_add_neg]
  have hpin_Wp_bd : ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair‖ ≤ C_pin_c * N_wp / (P * Ps) := by
    unfold R10.pinX R10.pinRawX
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    have hb := R10.pinRawC_bound (ω := ω) (V := ouRep ha W_pair.2) (P := P) (S := N_wp / Ps)
      hP0 hω hωs (fun x hx => lt_of_lt_of_le hxc_pos (hpin_sub x hx).1)
      (fun x hx => (hWp_strip x (hpin_sub x hx)).2)
    have hinv_le : |R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hpin_den]) two_pos]; linarith only [hpin_den]
    have hNwp0 : 0 ≤ N_wp := by
      have hNcs0 : 0 ≤ N_cs := by simp only [N_cs]; positivity
      have hNF0 : 0 ≤ N_F := by simp only [N_F]; positivity
      have hNd0_0 : 0 ≤ N_d0 := by simp only [N_d0]; positivity
      have hNftot0 : 0 ≤ N_ftot := by simp only [N_ftot]; linarith only [hNF0, hNd0_0]
      have hCred0 : 0 ≤ C_red := le_trans (by positivity) (le_max_left _ _)
      have hNtr0 : 0 ≤ N_tr := by simp only [N_tr]; positivity
      simp only [N_wp]; positivity
    calc |R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ * ‖R10.pinRawC ω P (ouRep ha W_pair.2)‖
        ≤ 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * (N_wp / Ps) * (∫ η, |ω η|) / P) :=
          mul_le_mul hinv_le hb (norm_nonneg _) zero_le_two
      _ = (2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|)) * (N_wp / (P * Ps)) := by ring
      _ ≤ C_pin_c * (N_wp / (P * Ps)) :=
          mul_le_mul_of_nonneg_right hCpinc (by positivity)
      _ = C_pin_c * N_wp / (P * Ps) := by ring
  -- Pin bound for `U` and strip bound for `Q_p U = W_pair - (pinX W_pair) • Fa`
  have hpin_U : ‖R10.pinX ha ω P (asmW' K K' β ν y) (U : 𝓗 × 𝓗)‖ ≤
      (2 * (N_amp / (-fundY1 0)) + 2 * C_pin_c * N_wp / Ps) / P := by
    have heq : R10.pinX ha ω P (asmW' K K' β ν y) (U : 𝓗 × 𝓗) =
        τ / (Ps : ℂ) + R10.pinX ha ω P (asmW' K K' β ν y) W_pair := by
      linear_combination -hpin_Wp_eq
    rw [heq]
    have h1 : ‖τ / (Ps : ℂ)‖ ≤ 2 * (N_amp / (-fundY1 0)) / P := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0]
      have hinv : 1 / Ps ≤ 2 / P := by rw [div_le_div_iff₀ hPs0 hP0]; linarith only [hP_Ps1]
      calc ‖τ‖ / Ps = ‖τ‖ * (1 / Ps) := by ring
        _ ≤ (N_amp / (-fundY1 0)) * (2 / P) := mul_le_mul hτ_bd hinv (by positivity) (by positivity)
        _ = 2 * (N_amp / (-fundY1 0)) / P := by ring
    have h2 : C_pin_c * N_wp / (P * Ps) ≤ 2 * C_pin_c * N_wp / Ps / P := by
      have hNwp0 : 0 ≤ N_wp := by
        have hNcs0 : 0 ≤ N_cs := by simp only [N_cs]; positivity
        have hNF0 : 0 ≤ N_F := by simp only [N_F]; positivity
        have hNd0_0 : 0 ≤ N_d0 := by simp only [N_d0]; positivity
        have hNftot0 : 0 ≤ N_ftot := by simp only [N_ftot]; linarith only [hNF0, hNd0_0]
        have hCred0 : 0 ≤ C_red := le_trans (by positivity) (le_max_left _ _)
        have hNtr0 : 0 ≤ N_tr := by simp only [N_tr]; positivity
        simp only [N_wp]; positivity
      have e : 2 * C_pin_c * N_wp / Ps / P = 2 * (C_pin_c * N_wp / (P * Ps)) := by ring
      rw [e]; linarith only [show 0 ≤ C_pin_c * N_wp / (P * Ps) by positivity]
    have htri := (norm_add_le _ _).trans (add_le_add h1 (hpin_Wp_bd.trans h2))
    linarith only [htri, show (2 * (N_amp / (-fundY1 0)) + 2 * C_pin_c * N_wp / Ps) / P =
      2 * (N_amp / (-fundY1 0)) / P + 2 * C_pin_c * N_wp / Ps / P by ring]
  refine ⟨hpin_U, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith only [hxc_pos, hx.1]
  have hQp_eq : R10.pinProj ha ω P (asmW' K K' β ν y) Fa (U : 𝓗 × 𝓗) =
      W_pair - R10.pinX ha ω P (asmW' K K' β ν y) W_pair • Fa := by
    unfold R10.pinProj
    rw [hpin_Wp_eq, sub_smul]
    simp only [W_pair]; abel
  have hQp_dom : R10.pairFormDomain ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (U : 𝓗 × 𝓗)) :=
    hU_dom.sub (hFa_dom.smul _)
  have hF_bd := hFa_strip x hx
  have hprod_le : ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair‖ * (90 * P) ≤ (90 * C_pin_c) * N_wp / Ps := by
    calc ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair‖ * (90 * P)
        ≤ (C_pin_c * N_wp / (P * Ps)) * (90 * P) :=
          mul_le_mul_of_nonneg_right hpin_Wp_bd (by positivity)
      _ = (90 * C_pin_c) * N_wp / Ps := by field_simp [hP0.ne', hPs0.ne']
  constructor
  · rw [hQp_eq, show (W_pair - R10.pinX ha ω P (asmW' K K' β ν y) W_pair • Fa).1 =
        W_pair.1 - (R10.pinX ha ω P (asmW' K K' β ν y) W_pair • Fa).1 from rfl,
      ouRep_sub_mem ha hWp_dom.1 (hFa_dom.smul _).1 (hWp_dom.sub (hFa_dom.smul _)).1 hx0,
      Prod.smul_fst, ouRep_smul_of_mem ha _ hFa_dom.1 (hFa_dom.smul _).1 hx0, hFa_rep1 x hx0]
    have h2 : ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair * (((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))‖ ≤
        (90 * C_pin_c) * N_wp / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hF_bd.1 (norm_nonneg _)).trans hprod_le
    calc ‖ouRep ha W_pair.1 x - R10.pinX ha ω P (asmW' K K' β ν y) W_pair *
            (((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))‖
        ≤ ‖ouRep ha W_pair.1 x‖ + ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair *
            (((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ ≤ N_wp / Ps + (90 * C_pin_c) * N_wp / Ps := add_le_add (hWp_strip x hx).1 h2
      _ = (1 + 90 * C_pin_c) * N_wp / Ps := by ring
  · rw [hQp_eq, show (W_pair - R10.pinX ha ω P (asmW' K K' β ν y) W_pair • Fa).2 =
        W_pair.2 - (R10.pinX ha ω P (asmW' K K' β ν y) W_pair • Fa).2 from rfl,
      ouRep_sub_mem ha hWp_dom.2 (hFa_dom.smul _).2 (hWp_dom.sub (hFa_dom.smul _)).2 hx0,
      Prod.smul_snd, ouRep_smul_of_mem ha _ hFa_dom.2 (hFa_dom.smul _).2 hx0, hFa_rep2 x hx0]
    have h2 : ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair * (((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))‖ ≤
        (90 * C_pin_c) * N_wp / Ps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hF_bd.2 (norm_nonneg _)).trans hprod_le
    calc ‖ouRep ha W_pair.2 x - R10.pinX ha ω P (asmW' K K' β ν y) W_pair *
            (((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))‖
        ≤ ‖ouRep ha W_pair.2 x‖ + ‖R10.pinX ha ω P (asmW' K K' β ν y) W_pair *
            (((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ ≤ N_wp / Ps + (90 * C_pin_c) * N_wp / Ps := add_le_add (hWp_strip x hx).2 h2
      _ = (1 + 90 * C_pin_c) * N_wp / Ps := by ring

end Step3And4Inner

/-! ### Section 3: Step 5 — Weighted fuel output `a^{-1/4} ‖√E (Q_p U).1‖_X` -/

section Step5WeightedFuel

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `ouW a x ≤ 4 * exp 1 * √a / Pstar a` for `x ≥ 1 - 1 / (2 * a)` and `a ≥ 1`. -/
lemma ouW_le_sqrt_a_div_Pstar (ha1 : 1 ≤ a) {x : ℝ} (hx : 1 - 1 / (2 * a) ≤ x) :
    ouW a x ≤ 4 * Real.exp 1 * Real.sqrt a / Pstar a := by
  have ha : 0 < a := by linarith only [ha1]
  have hP0 : 0 < Pstar a :=
    lt_of_lt_of_le (by positivity) (Pstar_bounds ha1).1
  have hP_hi := (Pstar_bounds ha1).2
  have hx2 : 1 - 1 / a ≤ x ^ 2 := by
    have h0 : 0 ≤ 1 - 1 / (2 * a) := by
      have : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
      linarith only [this]
    have hsq := pow_le_pow_left₀ h0 hx 2
    have e : (1 - 1 / (2 * a)) ^ 2 = 1 - 1 / a + 1 / (4 * a ^ 2) := by field_simp [ha.ne']; ring
    linarith only [hsq, e, show (0 : ℝ) ≤ 1 / (4 * a ^ 2) by positivity]
  have hou : ouW a x ≤ Real.exp 1 * Real.exp (-(a / 2)) := by
    unfold ouW
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : a * (1 - 1 / a) = a - 1 := by field_simp [ha.ne']
    nlinarith only [hx2, ha, this]
  rw [le_div_iff₀ hP0]
  have hmul : Real.exp (-(a / 2)) * Real.exp (a / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ouW a x * Pstar a
      ≤ (Real.exp 1 * Real.exp (-(a / 2))) * (4 * Real.sqrt a * Real.exp (a / 2)) :=
        mul_le_mul hou hP_hi hP0.le (by positivity)
    _ = 4 * Real.exp 1 * Real.sqrt a * (Real.exp (-(a / 2)) * Real.exp (a / 2)) := by ring
    _ = 4 * Real.exp 1 * Real.sqrt a := by rw [hmul, mul_one]

/-- `∫ x in Ioi 0, ouW a x ≤ 2` for `a ≥ 1`. -/
lemma integral_ouW_le_two (ha1 : 1 ≤ a) :
    ∫ x in Ioi (0 : ℝ), ouW a x ≤ 2 := by
  have h := integrableOn_poly_ouW (a := a) (J := 0) ha1 le_rfl
  -- Direct tighter bound: `ouW a x ≤ exp (1/2 - x)` gives `≤ exp(1/2) ≤ 2`!
  have hdom : IntegrableOn (fun x : ℝ => Real.exp (1 / 2) * Real.exp (-x)) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (Real.exp (1 / 2)))
      (fun x _ => by simp only [neg_one_mul]) measurableSet_Ioi
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ouW a x ≤ Real.exp (1 / 2) * Real.exp (-x) := fun x _ => by
    unfold ouW; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (x - 1) ^ 2 / 2 := by positivity
    have hax : x ^ 2 / 2 ≤ a * x ^ 2 / 2 := by
      have : 0 ≤ x ^ 2 / 2 := by positivity
      nlinarith only [ha1, this]
    linarith only [hsq, hax, show (x - 1) ^ 2 / 2 = x ^ 2 / 2 - x + 1 / 2 by ring]
  have hint : IntegrableOn (ouW a) (Ioi 0) :=
    hdom.mono' (continuous_ouW a).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (ouW_pos a x).le]; exact hpt x hx))
  have hmono := setIntegral_mono_on hint hdom measurableSet_Ioi hpt
  have heval : ∫ x in Ioi (0 : ℝ), Real.exp (1 / 2) * Real.exp (-x) = Real.exp (1 / 2) := by
    rw [integral_const_mul]
    have h1 : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
      have := integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
      simp only [neg_one_mul, neg_zero, Real.exp_zero, div_neg, div_one, neg_neg] at this
      exact this
    rw [h1, mul_one]
  have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [h1, Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  linarith only [hmono, heval, he12]

set_option maxHeartbeats 1500000 in
/-- **Step 5 of Theorem `prelowv4:theorem` (and Lemma `preinterv4:pin`)**:
bounds `a^{-1/4} ‖√E (Q_p U).1‖_X` by splitting `(0, ∞)` into `(0, x_c]`, `(x_c, x_h]`,
`(x_h, 2]`, and `(2, ∞)`. -/
theorem prelow_step5_weighted_fuel (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    {P Ps Z xc xh M_st M_pin M_ord M_bar M_rem : ℝ}
    (hP12 : (10 : ℝ) ^ 12 ≤ P) (hPs12 : (10 : ℝ) ^ 12 ≤ Ps)
    (hP_Ps1 : P ≤ 2 * Ps) (_hP_Ps2 : Ps ≤ 2 * P)
    (hZ1 : 1 ≤ Z) (hxc0 : 0 < xc) (hxc_xh : xc < xh) (hxh2 : xh < 2)
    (hxc_len : xh - xc ≤ 4 * Z / Ps)
    (hxc_gauss : 1 - 1 / (2 * a) ≤ xc)
    (hMst0 : 0 ≤ M_st) (hMpin0 : 0 ≤ M_pin) (hMord0 : 0 ≤ M_ord)
    (hMbar0 : 0 ≤ M_bar) (hMrem0 : 0 ≤ M_rem)
    (hP_eq : P = Pstar a)
    {U Fa : 𝓗 × 𝓗} (hU_dom : R10.pairFormDomain ha U) (hFa_dom : R10.pairFormDomain ha Fa)
    {ω w' : ℝ → ℝ}
    (hpin_bd : ‖R10.pinX ha ω P w' U‖ ≤ M_pin / P)
    (hU1_n : ‖U.1‖ ≤ M_ord)
    (hQp_core : ∀ x ∈ Icc xc xh,
      ‖ouRep ha (R10.pinProj ha ω P w' Fa U).1 x‖ ≤ M_st / Ps)
    (hE_cold : ∀ x ∈ Ioc (0 : ℝ) xc, Pr.E x ≤ Ps ^ (-(40 : ℝ)))
    (hE_core : ∀ x ∈ Ioc xc xh, Pr.E x ≤ Ps ^ 2)
    (hE_hot : ∀ x ∈ Ioc xh 2, Pr.E x ≤ 4 * P ^ 2)
    (hFa_cold : ∀ x ∈ Ioc (0 : ℝ) xc, ‖ouRep ha Fa.1 x‖ ≤ 90 * P)
    (hFa_hot : ∀ x ∈ Ioi xh, Pr.E x * ‖ouRep ha Fa.1 x‖ ^ 2 ≤ 1)
    (hu_hot : ∀ x ∈ Ioc xh 2, ‖ouRep ha U.1 x‖ ≤ M_bar / P ^ 2)
    (hu_rem : ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖ouRep ha U.1 x‖ ^ 2 ≤ M_rem ^ 2 / P ^ 2) :
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa U).1‖ ≤
      (20 * Real.sqrt Z * M_st + 20 * M_pin + M_ord + 4 * M_bar + 2 * M_rem) / P := by
  have hP0 : 0 < P := by linarith only [hP12]
  have hPs0 : 0 < Ps := by linarith only [hPs12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  set QpU := R10.pinProj ha ω P w' Fa U
  have hQp_dom : R10.pairFormDomain ha QpU := hU_dom.sub (hFa_dom.smul _)
  set q1 := ouRep ha QpU.1
  set u1 := ouRep ha U.1
  set f1 := ouRep ha Fa.1
  set ℓU := R10.pinX ha ω P w' U
  have hq1_eq : ∀ x, 0 ≤ x → q1 x = u1 x - ℓU * f1 x := fun x hx0 => by
    have hsm : (ℓU • Fa).1 ∈ formDomain ha := (hFa_dom.smul _).1
    show ouRep ha (U.1 - (ℓU • Fa).1) x = _
    rw [ouRep_sub_mem ha hU_dom.1 hsm hQp_dom.1 hx0, Prod.smul_fst,
      ouRep_smul_of_mem ha ℓU hFa_dom.1 hsm hx0]
  have hSE_sq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) QpU.1‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), Pr.E x * ouW a x * ‖q1 x‖ ^ 2 := by
    have hL2 : MemLp (fun x => ((Real.sqrt (Pr.E x) : ℝ) : ℂ) * q1 x) 2 (ouMeasure a) :=
      (Lp.memLp (Pr.SE.op QpU.1)).ae_eq (by
        filter_upwards [Pr.SE.op_ae QpU.1, (ouRep_spec ha hQp_dom.1).2.1] with x h1 h2
        rw [h1, h2]; rfl)
    have hnorm : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) QpU.1‖ ^ 2 =
        ∫ x, ‖((Real.sqrt (Pr.E x) : ℝ) : ℂ) * q1 x‖ ^ 2 ∂(ouMeasure a) := by
      rw [norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Pr.SE.op_ae QpU.1, (ouRep_spec ha hQp_dom.1).2.1] with x h1 h2
      rw [h1, h2]; rfl
    rw [hnorm, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Pr.hE0 x)]; ring
  set G : ℝ → ℝ := fun x => Pr.E x * ouW a x * ‖q1 x‖ ^ 2
  have hG_int : IntegrableOn G (Ioi 0) := by
    have hL2 : MemLp (fun x => ((Real.sqrt (Pr.E x) : ℝ) : ℂ) * q1 x) 2 (ouMeasure a) :=
      (Lp.memLp (Pr.SE.op QpU.1)).ae_eq (by
        filter_upwards [Pr.SE.op_ae QpU.1, (ouRep_spec ha hQp_dom.1).2.1] with x h1 h2
        rw [h1, h2]; rfl)
    refine (AgmonScalar.integrableOn_sq_of_memLp ha hL2).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Pr.hE0 x)]; ring
  -- Split `(0, ∞)` into `(0, xc] ∪ (xc, xh] ∪ (xh, 2] ∪ (2, ∞)`
  have hsplit : ∫ x in Ioi (0 : ℝ), G x =
      (∫ x in Ioc (0 : ℝ) xc, G x) + (∫ x in Ioc xc xh, G x) +
      (∫ x in Ioc xh 2, G x) + (∫ x in Ioi (2 : ℝ), G x) := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi hxc0.le).symm
    have h2 : Ioi xc = Ioc xc xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hxc_xh.le).symm
    have h3 : Ioi xh = Ioc xh 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi hxh2.le).symm
    rw [h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set (Ioi_subset_Ioi hxc0.le)),
      h2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hG_int.mono_set fun x hx => lt_trans hxc0 hx.1)
          (hG_int.mono_set (Ioi_subset_Ioi (hxc0.le.trans hxc_xh.le))),
      h3, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hG_int.mono_set fun x hx => lt_trans (lt_trans hxc0 hxc_xh) hx.1)
          (hG_int.mono_set (Ioi_subset_Ioi (by linarith only [hxc0, hxc_xh, hxh2])))]
    ring
  have hou_int : IntegrableOn (ouW a) (Ioi 0) :=
    (integrableOn_poly_ouW (a := a) (J := 0) ha1 le_rfl).1.congr_fun
      (fun x _ => by simp) measurableSet_Ioi
  have hou_le2 : ∫ x in Ioi (0 : ℝ), ouW a x ≤ 2 := integral_ouW_le_two ha1
  have hu1_int : IntegrableOn (fun x => ouW a x * ‖u1 x‖ ^ 2) (Ioi 0) :=
    AgmonScalar.integrableOn_sq_of_memLp ha ((Lp.memLp U.1).ae_eq (ouRep_spec ha hU_dom.1).2.1)
  have hu1_norm_sq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖u1 x‖ ^ 2 ≤ M_ord ^ 2 := by
    have heq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖u1 x‖ ^ 2 = ‖U.1‖ ^ 2 := by
      rw [norm_sq_eq_integral_ouRep ha hU_dom.1, integral_ouMeasure_real]
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) hU1_n 2
  -- Piece 1: Cold `(0, xc]`
  have hI1 : ∫ x in Ioc (0 : ℝ) xc, G x ≤ (M_ord ^ 2 + M_pin ^ 2) / P ^ 2 := by
    set D1 : ℝ → ℝ := fun x =>
      2 * Ps ^ (-(40 : ℝ)) * (ouW a x * ‖u1 x‖ ^ 2) +
      2 * Ps ^ (-(40 : ℝ)) * (M_pin * 90) ^ 2 * ouW a x
    have hD1_int : IntegrableOn D1 (Ioc 0 xc) :=
      ((hu1_int.mono_set Ioc_subset_Ioi_self).const_mul _).add
        ((hou_int.mono_set Ioc_subset_Ioi_self).const_mul _)
    have hpt1 : ∀ x ∈ Ioc (0 : ℝ) xc, G x ≤ D1 x := fun x hx => by
      have hsq : ‖q1 x‖ ^ 2 ≤ 2 * ‖u1 x‖ ^ 2 + 2 * (‖ℓU‖ * ‖f1 x‖) ^ 2 := by
        rw [hq1_eq x hx.1.le]
        have htri : ‖u1 x - ℓU * f1 x‖ ≤ ‖u1 x‖ + ‖ℓU‖ * ‖f1 x‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        nlinarith only [htri, sq_nonneg (‖u1 x‖ - ‖ℓU‖ * ‖f1 x‖), norm_nonneg (u1 x - ℓU * f1 x)]
      have hf_b : ‖ℓU‖ * ‖f1 x‖ ≤ M_pin * 90 := by
        calc ‖ℓU‖ * ‖f1 x‖ ≤ (M_pin / P) * (90 * P) :=
              mul_le_mul hpin_bd (hFa_cold x hx) (norm_nonneg _) (by positivity)
          _ = M_pin * 90 := by field_simp [hP0.ne']
      have hsq2 : (‖ℓU‖ * ‖f1 x‖) ^ 2 ≤ (M_pin * 90) ^ 2 := pow_le_pow_left₀ (by positivity) hf_b 2
      have hE := hE_cold x hx
      have hm0 := (ouW_pos a x).le
      have h1 : Pr.E x * ouW a x * ‖q1 x‖ ^ 2 ≤ Ps ^ (-(40 : ℝ)) * ouW a x * (2 * ‖u1 x‖ ^ 2 + 2 * (M_pin * 90) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hE hm0) (by linarith only [hsq, hsq2])
          (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hPs0.le _) hm0)
      simp only [D1]; linarith only [h1]
    have hmono := setIntegral_mono_on (hG_int.mono_set Ioc_subset_Ioi_self) hD1_int measurableSet_Ioc hpt1
    have heval : ∫ x in Ioc (0 : ℝ) xc, D1 x ≤
        2 * Ps ^ (-(40 : ℝ)) * M_ord ^ 2 + 4 * Ps ^ (-(40 : ℝ)) * (M_pin * 90) ^ 2 := by
      simp only [D1]
      rw [integral_add ((hu1_int.mono_set Ioc_subset_Ioi_self).const_mul _)
        ((hou_int.mono_set Ioc_subset_Ioi_self).const_mul _), integral_const_mul, integral_const_mul]
      have ha_sub : ∫ x in Ioc (0 : ℝ) xc, ouW a x * ‖u1 x‖ ^ 2 ≤ M_ord ^ 2 :=
        (setIntegral_mono_set hu1_int (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
          (Eventually.of_forall Ioc_subset_Ioi_self)).trans hu1_norm_sq
      have hb_sub : ∫ x in Ioc (0 : ℝ) xc, ouW a x ≤ 2 :=
        (setIntegral_mono_set hou_int (ae_of_all _ fun x => (ouW_pos a x).le)
          (Eventually.of_forall Ioc_subset_Ioi_self)).trans hou_le2
      have h1 := mul_le_mul_of_nonneg_left ha_sub (show 0 ≤ 2 * Ps ^ (-(40 : ℝ)) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hb_sub (show 0 ≤ 2 * Ps ^ (-(40 : ℝ)) * (M_pin * 90) ^ 2 by positivity)
      linarith only [h1, h2]
    have hPs40 : 40000 * Ps ^ (-(40 : ℝ)) ≤ 1 / P ^ 2 := by
      have h1 : Ps ^ (-(40 : ℝ)) ≤ Ps ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
      have h2 : Ps ^ (-(4 : ℝ)) = 1 / Ps ^ 4 := by
        rw [Real.rpow_neg hPs0.le, one_div]; norm_cast
      rw [h2] at h1
      have h3 : 40000 / Ps ^ 4 ≤ 1 / P ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hPs0 4) (sq_pos_of_pos hP0)]
        have hP2_4Ps2 : P ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hP_Ps1, hP0, hPs0]
        have hPs2_big : 160000 ≤ Ps ^ 2 := by nlinarith only [hPs12]
        nlinarith only [hP2_4Ps2, hPs2_big, sq_nonneg Ps]
      linarith only [h1, h3, show 40000 * (1 / Ps ^ 4) = 40000 / Ps ^ 4 by ring]
    have hfin1 : 2 * Ps ^ (-(40 : ℝ)) * M_ord ^ 2 ≤ M_ord ^ 2 / P ^ 2 := by
      have : 2 * Ps ^ (-(40 : ℝ)) ≤ 1 / P ^ 2 := by
        have := Real.rpow_nonneg hPs0.le (-(40 : ℝ)); linarith only [hPs40, this]
      calc 2 * Ps ^ (-(40 : ℝ)) * M_ord ^ 2 ≤ (1 / P ^ 2) * M_ord ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = M_ord ^ 2 / P ^ 2 := by ring
    have hfin2 : 4 * Ps ^ (-(40 : ℝ)) * (M_pin * 90) ^ 2 ≤ M_pin ^ 2 / P ^ 2 := by
      have : 4 * 90 ^ 2 * Ps ^ (-(40 : ℝ)) ≤ 1 / P ^ 2 := by
        have := Real.rpow_nonneg hPs0.le (-(40 : ℝ)); linarith only [hPs40, this]
      calc 4 * Ps ^ (-(40 : ℝ)) * (M_pin * 90) ^ 2 = (4 * 90 ^ 2 * Ps ^ (-(40 : ℝ))) * M_pin ^ 2 := by ring
        _ ≤ (1 / P ^ 2) * M_pin ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = M_pin ^ 2 / P ^ 2 := by ring
    linarith only [hmono, heval, hfin1, hfin2,
      show (M_ord ^ 2 + M_pin ^ 2) / P ^ 2 = M_ord ^ 2 / P ^ 2 + M_pin ^ 2 / P ^ 2 by ring]
  -- Piece 2: Core `(xc, xh]`
  have hI2 : ∫ x in Ioc xc xh, G x ≤ 400 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2 := by
    have hpt2 : ∀ x ∈ Ioc xc xh, G x ≤ (4 * Real.exp 1 * Real.sqrt a / P) * M_st ^ 2 := fun x hx => by
      have hE := hE_core x hx
      have hou : ouW a x ≤ 4 * Real.exp 1 * Real.sqrt a / P := by
        rw [hP_eq]; exact ouW_le_sqrt_a_div_Pstar ha1 (hxc_gauss.trans hx.1.le)
      have hq : ‖q1 x‖ ^ 2 ≤ (M_st / Ps) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hQp_core x ⟨hx.1.le, hx.2⟩) 2
      calc Pr.E x * ouW a x * ‖q1 x‖ ^ 2
          ≤ Ps ^ 2 * (4 * Real.exp 1 * Real.sqrt a / P) * (M_st / Ps) ^ 2 :=
            mul_le_mul (mul_le_mul hE hou (ouW_pos a x).le (sq_nonneg Ps)) hq (sq_nonneg _) (by positivity)
        _ = (4 * Real.exp 1 * Real.sqrt a / P) * M_st ^ 2 := by field_simp [hPs0.ne']
    have hmono := setIntegral_mono_on (hG_int.mono_set fun x (hx : x ∈ Ioc xc xh) => lt_trans hxc0 hx.1)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt2
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc_xh.le] at hmono
    have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hinv : 1 / Ps ≤ 2 / P := by rw [div_le_div_iff₀ hPs0 hP0]; linarith only [hP_Ps1]
    have hlen : xh - xc ≤ 8 * Z / P := by
      calc xh - xc ≤ 4 * Z / Ps := hxc_len
        _ = 4 * Z * (1 / Ps) := by ring
        _ ≤ 4 * Z * (2 / P) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 8 * Z / P := by ring
    calc ∫ x in Ioc xc xh, G x
        ≤ (8 * Z / P) * ((4 * 3 * Real.sqrt a / P) * M_st ^ 2) := by
          refine hmono.trans (mul_le_mul hlen ?_ (by positivity) (by positivity))
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by nlinarith only [he1, Real.sqrt_nonneg a]) hP0.le) (sq_nonneg _)
      _ = 96 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2 := by ring
      _ ≤ 400 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2 := by
          have : 0 ≤ Real.sqrt a * Z * M_st ^ 2 / P ^ 2 := by positivity
          linarith only [this, show 96 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2 = 96 * (Real.sqrt a * Z * M_st ^ 2 / P ^ 2) by ring,
            show 400 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2 = 400 * (Real.sqrt a * Z * M_st ^ 2 / P ^ 2) by ring]
  -- Piece 3: Hot compact `(xh, 2]`
  have hI3 : ∫ x in Ioc xh 2, G x ≤ (16 * M_bar ^ 2 + 4 * M_pin ^ 2) / P ^ 2 := by
    have hpt3 : ∀ x ∈ Ioc xh 2, G x ≤ (8 * M_bar ^ 2 + 2 * M_pin ^ 2) / P ^ 2 * ouW a x := fun x hx => by
      have hsq : ‖q1 x‖ ^ 2 ≤ 2 * ‖u1 x‖ ^ 2 + 2 * (‖ℓU‖ * ‖f1 x‖) ^ 2 := by
        rw [hq1_eq x (by linarith only [hxc0, hxc_xh, hx.1])]
        have htri : ‖u1 x - ℓU * f1 x‖ ≤ ‖u1 x‖ + ‖ℓU‖ * ‖f1 x‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        nlinarith only [htri, sq_nonneg (‖u1 x‖ - ‖ℓU‖ * ‖f1 x‖), norm_nonneg (u1 x - ℓU * f1 x)]
      have h1 : Pr.E x * ‖u1 x‖ ^ 2 ≤ 4 * M_bar ^ 2 / P ^ 2 := by
        calc Pr.E x * ‖u1 x‖ ^ 2 ≤ (4 * P ^ 2) * (M_bar / P ^ 2) ^ 2 :=
              mul_le_mul (hE_hot x hx) (pow_le_pow_left₀ (norm_nonneg _) (hu_hot x hx) 2) (sq_nonneg _) (by positivity)
          _ = 4 * M_bar ^ 2 / P ^ 2 := by field_simp [hP0.ne']
      have h2 : Pr.E x * (‖ℓU‖ * ‖f1 x‖) ^ 2 ≤ M_pin ^ 2 / P ^ 2 := by
        have hf := hFa_hot x hx.1
        calc Pr.E x * (‖ℓU‖ * ‖f1 x‖) ^ 2 = ‖ℓU‖ ^ 2 * (Pr.E x * ‖f1 x‖ ^ 2) := by ring
          _ ≤ (M_pin / P) ^ 2 * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hpin_bd 2) hf
                (mul_nonneg (Pr.hE0 x) (sq_nonneg _)) (by positivity)
          _ = M_pin ^ 2 / P ^ 2 := by ring
      have h3 : Pr.E x * ‖q1 x‖ ^ 2 ≤ (8 * M_bar ^ 2 + 2 * M_pin ^ 2) / P ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq (Pr.hE0 x)
        linarith only [this, h1, h2, show (8 * M_bar ^ 2 + 2 * M_pin ^ 2) / P ^ 2 =
          2 * (4 * M_bar ^ 2 / P ^ 2) + 2 * (M_pin ^ 2 / P ^ 2) by ring]
      calc Pr.E x * ouW a x * ‖q1 x‖ ^ 2 = (Pr.E x * ‖q1 x‖ ^ 2) * ouW a x := by ring
        _ ≤ ((8 * M_bar ^ 2 + 2 * M_pin ^ 2) / P ^ 2) * ouW a x :=
            mul_le_mul_of_nonneg_right h3 (ouW_pos a x).le
    have hmono := setIntegral_mono_on (hG_int.mono_set fun x (hx : x ∈ Ioc xh 2) => lt_trans (lt_trans hxc0 hxc_xh) hx.1)
      ((hou_int.mono_set fun x (hx : x ∈ Ioc xh 2) => lt_trans (lt_trans hxc0 hxc_xh) hx.1).const_mul _) measurableSet_Ioc hpt3
    rw [integral_const_mul] at hmono
    have hou_sub : ∫ x in Ioc xh 2, ouW a x ≤ 2 :=
      (setIntegral_mono_set hou_int (ae_of_all _ fun x => (ouW_pos a x).le)
        (Eventually.of_forall fun x (hx : x ∈ Ioc xh 2) => lt_trans (lt_trans hxc0 hxc_xh) hx.1)).trans hou_le2
    calc ∫ x in Ioc xh 2, G x ≤ ((8 * M_bar ^ 2 + 2 * M_pin ^ 2) / P ^ 2) * 2 :=
          hmono.trans (mul_le_mul_of_nonneg_left hou_sub (by positivity))
      _ = (16 * M_bar ^ 2 + 4 * M_pin ^ 2) / P ^ 2 := by ring
  -- Piece 4: Remote `(2, ∞)`
  have hI4 : ∫ x in Ioi (2 : ℝ), G x ≤ (2 * M_rem ^ 2 + 4 * M_pin ^ 2) / P ^ 2 := by
    have hEu_int : IntegrableOn (fun x => Pr.E x * ouW a x * ‖u1 x‖ ^ 2) (Ioi 2) := by
      have hL2 : MemLp (fun x => ((Real.sqrt (Pr.E x) : ℝ) : ℂ) * u1 x) 2 (ouMeasure a) :=
        (Lp.memLp (Pr.SE.op U.1)).ae_eq (by
          filter_upwards [Pr.SE.op_ae U.1, (ouRep_spec ha hU_dom.1).2.1] with x h1 h2
          rw [h1, h2]; rfl)
      exact ((AgmonScalar.integrableOn_sq_of_memLp ha hL2).mono_set
        (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).congr_fun (fun x _ => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (Pr.hE0 x)]; ring) measurableSet_Ioi
    set D4 : ℝ → ℝ := fun x =>
      2 * (Pr.E x * ouW a x * ‖u1 x‖ ^ 2) + 2 * (M_pin ^ 2 / P ^ 2) * ouW a x
    have hD4_int : IntegrableOn D4 (Ioi 2) :=
      (hEu_int.const_mul 2).add ((hou_int.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _)
    have hpt4 : ∀ x ∈ Ioi (2 : ℝ), G x ≤ D4 x := fun x hx => by
      have hx2 : 2 < x := mem_Ioi.mp hx
      have hsq : ‖q1 x‖ ^ 2 ≤ 2 * ‖u1 x‖ ^ 2 + 2 * (‖ℓU‖ * ‖f1 x‖) ^ 2 := by
        rw [hq1_eq x (by linarith only [hx2])]
        have htri : ‖u1 x - ℓU * f1 x‖ ≤ ‖u1 x‖ + ‖ℓU‖ * ‖f1 x‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        nlinarith only [htri, sq_nonneg (‖u1 x‖ - ‖ℓU‖ * ‖f1 x‖), norm_nonneg (u1 x - ℓU * f1 x)]
      have hf := hFa_hot x (lt_trans hxh2 hx2)
      have h2 : Pr.E x * (‖ℓU‖ * ‖f1 x‖) ^ 2 ≤ M_pin ^ 2 / P ^ 2 := by
        calc Pr.E x * (‖ℓU‖ * ‖f1 x‖) ^ 2 = ‖ℓU‖ ^ 2 * (Pr.E x * ‖f1 x‖ ^ 2) := by ring
          _ ≤ (M_pin / P) ^ 2 * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hpin_bd 2) hf
                (mul_nonneg (Pr.hE0 x) (sq_nonneg _)) (by positivity)
          _ = M_pin ^ 2 / P ^ 2 := by ring
      have h1 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Pr.hE0 x) (ouW_pos a x).le)
      have h2' := mul_le_mul_of_nonneg_right h2 (ouW_pos a x).le
      simp only [G, D4]; linarith only [h1, h2']
    have hmono := setIntegral_mono_on (hG_int.mono_set (Ioi_subset_Ioi (by norm_num))) hD4_int
      measurableSet_Ioi hpt4
    simp only [D4] at hmono
    rw [integral_add (hEu_int.const_mul 2) ((hou_int.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hou_sub : ∫ x in Ioi (2 : ℝ), ouW a x ≤ 2 :=
      (setIntegral_mono_set hou_int (ae_of_all _ fun x => (ouW_pos a x).le)
        (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))).trans hou_le2
    have hA : 2 * ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u1 x‖ ^ 2 ≤ 2 * (M_rem ^ 2 / P ^ 2) :=
      mul_le_mul_of_nonneg_left hu_rem zero_le_two
    have hB : 2 * (M_pin ^ 2 / P ^ 2) * ∫ x in Ioi (2 : ℝ), ouW a x ≤ 2 * (M_pin ^ 2 / P ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left hou_sub (by positivity)
    linarith only [hmono, hA, hB, show (2 * M_rem ^ 2 + 4 * M_pin ^ 2) / P ^ 2 =
      2 * (M_rem ^ 2 / P ^ 2) + 2 * (M_pin ^ 2 / P ^ 2) * 2 by ring]
  -- Combine all 4 pieces and take square root!
  have hsq_a14 : (a ^ (-(1 / 4 : ℝ))) ^ 2 = 1 / Real.sqrt a := by
    rw [← Real.rpow_mul_natCast ha.le, show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]
  have h1_sqa : 1 / Real.sqrt a ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr ha1) (Real.sqrt_nonneg a)
  have htot_sq : (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) QpU.1‖) ^ 2 ≤
      ((20 * Real.sqrt Z * M_st + 20 * M_pin + M_ord + 4 * M_bar + 2 * M_rem) / P) ^ 2 := by
    rw [mul_pow, hsq_a14, hSE_sq, hsplit]
    have hsum : (∫ x in Ioc (0 : ℝ) xc, G x) + (∫ x in Ioc xc xh, G x) +
        (∫ x in Ioc xh 2, G x) + (∫ x in Ioi (2 : ℝ), G x) ≤
        (400 * Real.sqrt a * Z * M_st ^ 2 + 9 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2 := by
      linarith only [hI1, hI2, hI3, hI4,
        show (M_ord ^ 2 + M_pin ^ 2) / P ^ 2 + 400 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2 +
          (16 * M_bar ^ 2 + 4 * M_pin ^ 2) / P ^ 2 + (2 * M_rem ^ 2 + 4 * M_pin ^ 2) / P ^ 2 =
          (400 * Real.sqrt a * Z * M_st ^ 2 + 9 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2 by ring]
    have hmul : (1 / Real.sqrt a) * ((400 * Real.sqrt a * Z * M_st ^ 2 + 9 * M_pin ^ 2 +
          M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2) ≤
        (400 * Z * M_st ^ 2 + 400 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 4 * M_rem ^ 2) / P ^ 2 := by
      have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have h1 : (1 / Real.sqrt a) * (400 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2) =
          400 * Z * M_st ^ 2 / P ^ 2 := by field_simp [hsqa_pos.ne']
      have h2 : (1 / Real.sqrt a) * ((9 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2) ≤
          (400 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 4 * M_rem ^ 2) / P ^ 2 := by
        calc _ ≤ 1 * ((9 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2) :=
              mul_le_mul_of_nonneg_right h1_sqa (by positivity)
          _ ≤ (400 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 4 * M_rem ^ 2) / P ^ 2 := by
              rw [one_mul]
              exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg M_pin, sq_nonneg M_rem]) (sq_nonneg P)
      have hdist : (1 / Real.sqrt a) * ((400 * Real.sqrt a * Z * M_st ^ 2 + 9 * M_pin ^ 2 +
            M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2) =
          (1 / Real.sqrt a) * (400 * Real.sqrt a * Z * M_st ^ 2 / P ^ 2) +
          (1 / Real.sqrt a) * ((9 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 2 * M_rem ^ 2) / P ^ 2) := by ring
      linarith only [hdist, h1, h2,
        show (400 * Z * M_st ^ 2 + 400 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 4 * M_rem ^ 2) / P ^ 2 =
          400 * Z * M_st ^ 2 / P ^ 2 + (400 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 4 * M_rem ^ 2) / P ^ 2 by ring]
    have hsq_exp : (400 * Z * M_st ^ 2 + 400 * M_pin ^ 2 + M_ord ^ 2 + 16 * M_bar ^ 2 + 4 * M_rem ^ 2) / P ^ 2 ≤
        ((20 * Real.sqrt Z * M_st + 20 * M_pin + M_ord + 4 * M_bar + 2 * M_rem) / P) ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg P)
      have hZsq : (20 * Real.sqrt Z * M_st) ^ 2 = 400 * Z * M_st ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hZ1])]; ring
      have ha0 : 0 ≤ 20 * Real.sqrt Z * M_st := by positivity
      have hb0 : 0 ≤ 20 * M_pin := by positivity
      have hc0 : 0 ≤ M_ord := hMord0
      have hd0 : 0 ≤ 4 * M_bar := by positivity
      have he0 : 0 ≤ 2 * M_rem := by positivity
      nlinarith only [hZsq, ha0, hb0, hc0, hd0, he0]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (hmul.trans hsq_exp)
  have h1 := Real.sqrt_le_sqrt htot_sq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1

end Step5WeightedFuel

end ThermoBlowup.BurnRows
