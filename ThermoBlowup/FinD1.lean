/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 1): Parabolic Gradient Smoothing & `ChartCtx`-Native `C¹` Field Curves

Delivers:
1. **Parabolic `O(τ^{-1/2})` spatial gradient smoothing** (`isClassicalSolution_abs_dSpace_le`,
   `chartCtx_abs_dSpace_le`) for EVERY `IsClassicalSolution` and `ChartCtx` without `C¹` initial data.
2. **`ChartCtx`-native chart scalar continuity & derivatives** (`chart_scalars_of_chartCtx`):
   continuity on `Icc s₀ s₁` of `e, ε, cVelWithin, lam, refA, refMu, refP, calWdot, A, b, q, Theta`
   and interior `HasDerivAt` of `q, lam, Theta, Wh, b, β`, using ONLY `hctx.denom_pos`
   (`calWdot < p * B`) instead of `2 * calWdot ≤ p * B`.
3. **`ChartCtx`-native field curves**:
   - `cut_field_JC1_of_chartCtx`: `V = χ(λx)Z` is `JC1` on `Ioo s₀ s₁` with locally uniform compact support.
   - `aug_field_curve_of_chartCtx`: `U = V + b F_a` is a `C¹` curve in `H2Space b` for EVERY `b > 0`,
     with continuous derivative `t ↦ toX2 b (∂_t U_u) (∂_t U_v)` on `Ioo s₀ s₁`.
   - `cutV_continuousOn_Icc`: `V = χ(λx)Z` is jointly continuous on `Icc s₀ s₁ × Ici 0`, has uniform
     compact support on `Icc s₀ s₁`, and defines a continuous curve `Icc s₀ s₁ → H2Space b` (including `s₀⁺`!)
     for EVERY `b > 0`.
   - `cut_space_cont_of_chartCtx`: `V, V_x, V_xx` are jointly continuous on `Ioo s₀ s₁ × Ici 0` with
     locally uniform compact support.
-/
import ThermoBlowup.ExactEnvelope
import ThermoBlowup.StabilityDeriv
import ThermoBlowup.DynStmtR1

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Modes ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal ThermoBlowup.Wave2
open ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.DynCold

/-! ### Section 1: Parabolic `O(τ^{-1/2})` spatial gradient smoothing without `C¹` initial data -/

/-- Continuity of the power-exponential reaction rate `expPow ρ T = exp (T ^ ρ)`. -/
lemma continuous_expPow (ρ : ℕ) : Continuous (expPow ρ) :=
  Real.continuous_exp.comp (continuous_pow ρ)

/-- **Parabolic `O(τ^{-1/2})` spatial gradient smoothing** for ANY `IsClassicalSolution`
(no `C¹` initial data required): on `(0, τ'] × ℝ` (`0 < τ' < τmax`),
`|∂_X F(τ, X)|, |∂_X T(τ, X)| ≤ C * (1 / √τ + 1)`. -/
theorem isClassicalSolution_abs_dSpace_le {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} (hν : 0 < ν) (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T)
    {τ' : ℝ} (hτ'0 : 0 < τ') (hτ'm : τ' < τmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc 0 τ', ∀ X : ℝ,
      |dSpace F τ X| ≤ C * (1 / √τ + 1) ∧ |dSpace T τ X| ≤ C * (1 / √τ + 1) := by
  have hgc : Continuous (expPow ρ) := continuous_expPow ρ
  obtain ⟨M, hM⟩ := hsol.bounded τ' ⟨hτ'0.le, hτ'm⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, hτ'0.le⟩ 0).1
  obtain ⟨_, _, hDF⟩ := hsol.duhamelHyp_F0 hν hgc hτ'0 hτ'm
  obtain ⟨_, _, hDT⟩ := hsol.duhamelHyp_T0 hgc hτ'0 hτ'm
  have hrc := hsol.react_cont hgc hτ'm
  have hST : SourceHyp τ' (M * G) (fun s y => F s y * expPow ρ (T s y)) := by
    refine ⟨hrc, fun s hs y => ?_⟩
    have hb := hM s hs y
    rw [abs_mul]
    exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
  have hSF : SourceHyp τ' (M * G) (fun s y => -(F s y * expPow ρ (T s y))) := by
    refine ⟨hrc.neg, fun s hs y => ?_⟩
    rw [abs_neg]
    exact hST.bdd s hs y
  have hF0c : Continuous (F 0) :=
    continuousOn_univ.mp
      (hsol.cont_F.comp (f := fun y : ℝ => (0, y)) (by fun_prop)
        fun y _ => ⟨⟨le_rfl, lt_trans hτ'0 hτ'm⟩, mem_univ _⟩)
  have hT0c : Continuous (T 0) :=
    continuousOn_univ.mp
      (hsol.cont_T.comp (f := fun y : ℝ => (0, y)) (by fun_prop)
        fun y _ => ⟨⟨le_rfl, lt_trans hτ'0 hτ'm⟩, mem_univ _⟩)
  have hF0b : ∀ y, |F 0 y| ≤ M := fun y => (hM 0 ⟨le_rfl, hτ'0.le⟩ y).1
  have hT0b : ∀ y, |T 0 y| ≤ M := fun y => (hM 0 ⟨le_rfl, hτ'0.le⟩ y).2
  set C₁ : ℝ := max (M / √(π * ν)) (M / √π)
  set C₂ : ℝ := max (M * G * (2 * √τ' / √(π * ν))) (M * G * (2 * √τ' / √π))
  set C : ℝ := max C₁ C₂
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_left C₁ C₂))
  refine ⟨C, hC0, fun τ hτ X => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hτle : τ ≤ τ' := hτ.2
  have hsqrt_le : √τ ≤ √τ' := Real.sqrt_le_sqrt hτle
  have hC₁_le : C₁ ≤ C := le_max_left C₁ C₂
  have hC₂_le : C₂ ≤ C := le_max_right C₁ C₂
  constructor
  · -- Fuel gradient bound
    have hderF : HasDerivAt (F τ)
        (heatSGx (ν * τ) (F 0) X + duhOpX ν (fun s y => -(F s y * expPow ρ (T s y))) τ X) X := by
      rw [hDF.eq_semigroup hτ0 hτle]
      exact (hasDerivAt_heatSG_x (mul_pos hν hτ0) hF0c.aestronglyMeasurable hF0b X).add
        (hasDerivAt_duhOp_x hν hSF hτ0.le hτle X)
    unfold dSpace
    rw [hderF.deriv]
    have h1 := abs_heatSGx_le (mul_pos hν hτ0) hF0b X
    have h2 := abs_duhOpX_le hν hSF hτ0.le hτle X
    have h1' : M * (1 / √(π * (ν * τ))) = (M / √(π * ν)) * (1 / √τ) := by
      rw [← mul_assoc, Real.sqrt_mul (mul_pos Real.pi_pos hν).le]
      ring
    have h2' : M * G * (2 * √τ / √(π * ν)) ≤ M * G * (2 * √τ' / √(π * ν)) := by
      gcongr
    have h1_le : M / √(π * ν) ≤ C := (le_max_left _ _).trans hC₁_le
    have h2_le : M * G * (2 * √τ' / √(π * ν)) ≤ C := (le_max_left _ _).trans hC₂_le
    calc |heatSGx (ν * τ) (F 0) X + duhOpX ν (fun s y => -(F s y * expPow ρ (T s y))) τ X|
        ≤ |heatSGx (ν * τ) (F 0) X| + |duhOpX ν (fun s y => -(F s y * expPow ρ (T s y))) τ X| :=
          abs_add_le _ _
      _ ≤ M * (1 / √(π * (ν * τ))) + M * G * (2 * √τ / √(π * ν)) := add_le_add h1 h2
      _ ≤ C * (1 / √τ) + C * 1 := by
          rw [h1', mul_one]
          exact add_le_add (mul_le_mul_of_nonneg_right h1_le (by positivity)) (h2'.trans h2_le)
      _ = C * (1 / √τ + 1) := by ring
  · -- Temperature gradient bound
    have hderT : HasDerivAt (T τ)
        (heatSGx (1 * τ) (T 0) X + duhOpX 1 (fun s y => F s y * expPow ρ (T s y)) τ X) X := by
      rw [hDT.eq_semigroup hτ0 hτle]
      exact (hasDerivAt_heatSG_x (mul_pos one_pos hτ0) hT0c.aestronglyMeasurable hT0b X).add
        (hasDerivAt_duhOp_x one_pos hST hτ0.le hτle X)
    unfold dSpace
    rw [hderT.deriv]
    have h1 := abs_heatSGx_le (mul_pos one_pos hτ0) hT0b X
    have h2 := abs_duhOpX_le one_pos hST hτ0.le hτle X
    have h1' : M * (1 / √(π * (1 * τ))) = (M / √π) * (1 / √τ) := by
      rw [one_mul, Real.sqrt_mul Real.pi_pos.le]
      ring
    have h2' : M * G * (2 * √τ / √(π * 1)) ≤ M * G * (2 * √τ' / √π) := by
      rw [mul_one]; gcongr
    have h1_le : M / √π ≤ C := (le_max_right _ _).trans hC₁_le
    have h2_le : M * G * (2 * √τ' / √π) ≤ C := (le_max_right _ _).trans hC₂_le
    calc |heatSGx (1 * τ) (T 0) X + duhOpX 1 (fun s y => F s y * expPow ρ (T s y)) τ X|
        ≤ |heatSGx (1 * τ) (T 0) X| + |duhOpX 1 (fun s y => F s y * expPow ρ (T s y)) τ X| :=
          abs_add_le _ _
      _ ≤ M * (1 / √(π * (1 * τ))) + M * G * (2 * √τ / √(π * 1)) := add_le_add h1 h2
      _ ≤ C * (1 / √τ) + C := by
          rw [h1']
          exact add_le_add (mul_le_mul_of_nonneg_right h1_le (by positivity)) (h2'.trans h2_le)
      _ = C * (1 / √τ + 1) := by ring

/-- Along ANY `ChartCtx`, the physical time satisfies `y.τ t ≥ c_τ * (t - s₀)` for some `c_τ > 0`,
hence `|dSpace F (y.τ t) X| + |dSpace T (y.τ t) X| ≤ C * (1 + (t - s₀) ^ (-(1/2)))` on `(s₀, s₁]`. -/
theorem chartCtx_abs_dSpace_le {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ} (hν : 0 < ν) (hρ : 2 ≤ ρ)
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc s₀ s₁, ∀ X : ℝ,
      |dSpace F (y.τ t) X| + |dSpace T (y.τ t) X| ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  -- `λ(t) = exp((𝒲(β) - B)/2 + h)` is continuous and strictly positive on `[s₀, s₁]`
  have cB : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ s₁) := by
    intro s hs
    have hρK : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 (hctx.K_pos s hs)
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    show ContinuousWithinAt (fun s => (y.β s / (ρ * y.K s)) ^ pExp ρ) (Icc s₀ s₁) s
    exact ((hctx.cont_β s hs).div (continuousWithinAt_const.mul (hctx.cont_K s hs)) hρK.ne').rpow_const
      (Or.inl (div_pos hβ0 hρK).ne')
  have cW : ContinuousOn (fun s => calW (y.β s)) (Icc s₀ s₁) := by
    intro s hs
    have hβ1 : 1 < y.β s := hctx.β_gt_one s hs
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one hβ1
    have hlog0 : 0 < Real.log (y.β s) := Real.log_pos hβ1
    unfold calW
    exact (continuousWithinAt_const.mul ((hctx.cont_β s hs).log hβ0.ne')).add
      (continuousWithinAt_const.mul (((hctx.cont_β s hs).log hβ0.ne').log hlog0.ne'))
  have clam : ContinuousOn (fun s => (y.state s).lam ρ) (Icc s₀ s₁) := by
    unfold ChartState.lam
    exact Real.continuous_exp.comp_continuousOn (((cW.sub cB).div_const 2).add hctx.cont_h)
  obtain ⟨sm, hsm_mem, hsm_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hctx.s₀_lt_s₁.le) clam
  set lmin : ℝ := (y.state sm).lam ρ
  have hlmin_pos : 0 < lmin := Real.exp_pos _
  -- Lower bound `y.τ t ≥ lmin² * (t - s₀)` via monotonicity of `t ↦ y.τ t - lmin² * (t - s₀)`
  have hmono : MonotoneOn (fun r => y.τ r - lmin ^ 2 * (r - s₀)) (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁)
      (hctx.cont_τ.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact ((hctx.hasDerivAt_τ hr).sub (((hasDerivAt_id' r).sub_const s₀).const_mul (lmin ^ 2))).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hd : HasDerivAt (fun r => y.τ r - lmin ^ 2 * (r - s₀))
          ((y.state r).lam ρ ^ 2 - lmin ^ 2) r := by
        simpa [mul_one] using (hctx.hasDerivAt_τ hr).fun_sub
          (((hasDerivAt_id' r).sub_const s₀).const_mul (lmin ^ 2))
      rw [hd.deriv]
      have hle : lmin ≤ (y.state r).lam ρ := hsm_min (Ioo_subset_Icc_self hr)
      have hsq : lmin ^ 2 ≤ (y.state r).lam ρ ^ 2 := pow_le_pow_left₀ hlmin_pos.le hle 2
      linarith
  have hτ_lb : ∀ t ∈ Icc s₀ s₁, lmin ^ 2 * (t - s₀) ≤ y.τ t := fun t ht => by
    have h0 := hmono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht ht.1
    have hτ0 : 0 ≤ y.τ s₀ := (hctx.τ_mem s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).1
    simp only [sub_self, mul_zero, sub_zero] at h0
    linarith
  -- Upper bound `y.τ s₁ ∈ (0, τmax)`
  have hτs₁_mem : y.τ s₁ ∈ Ioo 0 τmax := hctx.τ_mem_Ioo_of_Ioc ⟨hctx.s₀_lt_s₁, le_rfl⟩
  obtain ⟨C₀, hC₀0, hbd⟩ := isClassicalSolution_abs_dSpace_le hν hctx.sol hτs₁_mem.1 hτs₁_mem.2
  refine ⟨2 * C₀ * max (lmin⁻¹) 1, by positivity, fun t ht X => ?_⟩
  have ht_cc : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2⟩
  have hτ_pos : 0 < y.τ t := (hctx.τ_mem_Ioo_of_Ioc ht).1
  have hτ_le : y.τ t ≤ y.τ s₁ :=
    hctx.strictMonoOn_τ.monotoneOn ht_cc ⟨hctx.s₀_lt_s₁.le, le_rfl⟩ ht.2
  obtain ⟨hF, hT⟩ := hbd (y.τ t) ⟨hτ_pos, hτ_le⟩ X
  have hdt : 0 < t - s₀ := sub_pos.mpr ht.1
  have hlb := hτ_lb t ht_cc
  have hsqrt_lb : lmin * √(t - s₀) ≤ √(y.τ t) := by
    calc lmin * √(t - s₀) = √(lmin ^ 2) * √(t - s₀) := by rw [Real.sqrt_sq hlmin_pos.le]
      _ = √(lmin ^ 2 * (t - s₀)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ √(y.τ t) := Real.sqrt_le_sqrt hlb
  have hinv_le : 1 / √(y.τ t) ≤ lmin⁻¹ * (t - s₀) ^ (-(1 / 2 : ℝ)) := by
    have hrpow : (t - s₀) ^ (-(1 / 2 : ℝ)) = 1 / √(t - s₀) := by
      rw [Real.rpow_neg hdt.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hrpow]
    have h1 : 1 / √(y.τ t) ≤ 1 / (lmin * √(t - s₀)) :=
      one_div_le_one_div_of_le (mul_pos hlmin_pos (Real.sqrt_pos.mpr hdt)) hsqrt_lb
    refine h1.trans_eq ?_
    field_simp [hlmin_pos.ne', (Real.sqrt_pos.mpr hdt).ne']
  have hM1 : lmin⁻¹ ≤ max lmin⁻¹ 1 := le_max_left _ _
  have hM2 : (1 : ℝ) ≤ max lmin⁻¹ 1 := le_max_right _ _
  have hrpow_nn : 0 ≤ (t - s₀) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hdt.le _
  have hsum : 1 / √(y.τ t) + 1 ≤ max lmin⁻¹ 1 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
    calc 1 / √(y.τ t) + 1 ≤ lmin⁻¹ * (t - s₀) ^ (-(1 / 2 : ℝ)) + 1 := by linarith
      _ ≤ max lmin⁻¹ 1 * (t - s₀) ^ (-(1 / 2 : ℝ)) + max lmin⁻¹ 1 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hM1 hrpow_nn) (by linarith)
      _ = max lmin⁻¹ 1 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring
  calc |dSpace F (y.τ t) X| + |dSpace T (y.τ t) X|
      ≤ C₀ * (1 / √(y.τ t) + 1) + C₀ * (1 / √(y.τ t) + 1) := add_le_add hF hT
    _ = 2 * C₀ * (1 / √(y.τ t) + 1) := by ring
    _ ≤ 2 * C₀ * (max lmin⁻¹ 1 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * C₀ * max lmin⁻¹ 1 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring

/-! ### Section 2: `ChartCtx`-native scalar continuity, `JC1` cut field, and `C¹` / `Icc`-continuous curves -/

/-- Under bare `ChartCtx` (`calWdot < p * B`, no factor-2 assumption), all chart scalars are
continuous on the closed interval `Icc s₀ s₁` and satisfy their exact ODEs on `Ioo s₀ s₁`. -/
theorem chart_scalars_of_chartCtx {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => y.cVelWithin ν s₀ s₁ t) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => Dyn.refP ν (y.β t)) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).b) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) ∧
      ∀ t ∈ Ioo s₀ s₁,
        HasDerivAt (fun r => (y.state r).q) ((y.state t).eps ν ρ * (y.state t).q) t ∧
        HasDerivAt (fun r => (y.state r).lam ρ)
          (-((refA ν (y.β t) + y.cVelWithin ν s₀ s₁ t) * (y.state t).lam ρ)) t ∧
        HasDerivAt (fun r => (y.state r).Theta ρ)
          (1 / ((ρ : ℝ) - 1) * (y.state t).eps ν ρ * (y.state t).Theta ρ) t ∧
        HasDerivAt (fun r => (y.state r).Wh)
          (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) t) t ∧
        HasDerivAt (fun r => (y.state r).b)
          ((y.state t).A * derivWithin y.h (Icc s₀ s₁) t) t ∧
        HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := by
  obtain ⟨β₁, ⟨hA, hM, hP⟩, -⟩ := scale_locally_bounded hν
  refine ⟨max β₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), ?_⟩
  intro F₀ T₀ τmax F T y s₀ s₁ hctx Hβ
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hb : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t ∧ 1 < y.β t ∧ 0 < y.β t := fun t ht => by
    have h1 := Hβ t ht
    have h2 := (le_max_right β₁ 2).trans_lt h1
    exact ⟨(le_max_left _ _).trans_lt h1, by linarith, by linarith⟩
  have cβ := hctx.cont_β
  have cK := hctx.cont_K
  have ch := hctx.cont_h
  have cdh := hctx.continuousOn_hDeriv
  have cA : ContinuousOn (fun s => (y.state s).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ch)
  have ca : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) :=
    hA.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cμ : ContinuousOn (fun s => refMu ν (y.β s)) (Icc s₀ s₁) :=
    hM.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cP : ContinuousOn (fun s => Dyn.refP ν (y.β s)) (Icc s₀ s₁) :=
    hP.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cB : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ s₁) := by
    intro s hs
    have hρK : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 (hctx.K_pos s hs)
    show ContinuousWithinAt (fun s => (y.β s / (ρ * y.K s)) ^ pExp ρ) (Icc s₀ s₁) s
    exact ((cβ s hs).div (continuousWithinAt_const.mul (cK s hs)) hρK.ne').rpow_const
      (Or.inl (div_pos (hb s hs).2.2 hρK).ne')
  have cWdot : ContinuousOn (fun s => calWdot (y.β s)) (Icc s₀ s₁) := by
    intro s hs
    exact continuousWithinAt_const.add (continuousWithinAt_const.div
      ((cβ s hs).log (hb s hs).2.2.ne') (Real.log_pos (hb s hs).2.1).ne')
  have cW : ContinuousOn (fun s => calW (y.β s)) (Icc s₀ s₁) := by
    intro s hs
    have hβ1 : 1 < y.β s := (hb s hs).2.1
    have hβ0 : 0 < y.β s := (hb s hs).2.2
    have hlog0 : 0 < Real.log (y.β s) := Real.log_pos hβ1
    unfold calW
    exact (continuousWithinAt_const.mul ((cβ s hs).log hβ0.ne')).add
      (continuousWithinAt_const.mul (((cβ s hs).log hβ0.ne').log hlog0.ne'))
  have hden : ∀ s ∈ Icc s₀ s₁, pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≠ 0 := fun s hs =>
    ne_of_gt (sub_pos.mpr (hctx.denom_pos s hs))
  have cE : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) :=
    (cA.mul ((continuousOn_const.mul ca).sub ((continuousOn_const.mul cB).mul cμ))).div
      ((continuousOn_const.mul cB).sub cWdot) hden
  have cε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) := cE.add (cA.mul cμ)
  have cb : ContinuousOn (fun s => (y.state s).b) (Icc s₀ s₁) := (cA.sub continuousOn_const).div_const 2
  have cc : ContinuousOn (fun t => y.cVelWithin ν s₀ s₁ t) (Icc s₀ s₁) := by
    unfold ChartTraj.cVelWithin ChartTraj.cVelOn
    exact ((continuousOn_const.mul ca).mul cb).sub cdh
  have clam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) := by
    unfold ChartState.lam
    exact Real.continuous_exp.comp_continuousOn (((cW.sub cB).div_const 2).add ch)
  have cq : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) :=
    cβ.div cK fun s hs => (hctx.K_pos s hs).ne'
  have cΘ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) := by
    intro s hs
    have hρK : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 (hctx.K_pos s hs)
    show ContinuousWithinAt (fun s => (y.β s / (ρ * y.K s)) ^ (1 / ((ρ : ℝ) - 1))) (Icc s₀ s₁) s
    exact ((cβ s hs).div (continuousWithinAt_const.mul (cK s hs)) hρK.ne').rpow_const
      (Or.inl (div_pos (hb s hs).2.2 hρK).ne')
  refine ⟨cE, cε, cc, clam, ca, cμ, cP, cWdot, cA, cb, cq, cΘ, fun t ht => ?_⟩
  have hdt := hctx.hasDerivAt_h ht
  have hdβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := by
    simpa [mul_comm] using hctx.hasDerivAt_β ht
  have hdq := hctx.hasDerivAt_q ht
  have hdlam : HasDerivAt (fun r => (y.state r).lam ρ)
      (-((refA ν (y.β t) + y.cVelWithin ν s₀ s₁ t) * (y.state t).lam ρ)) t := by
    refine (hctx.hasDerivAt_lam hρ ht).congr_deriv ?_
    unfold ChartTraj.aEffWithin ChartTraj.aEffOn ChartTraj.cVelWithin ChartTraj.cVelOn
    simp only [ChartTraj.state]
  have hdΘ : HasDerivAt (fun r => (y.state r).Theta ρ)
      (1 / ((ρ : ℝ) - 1) * (y.state t).eps ν ρ * (y.state t).Theta ρ) t := by
    refine (hctx.hasDerivAt_Theta hρ ht).congr_deriv ?_
    ring
  have hdWh : HasDerivAt (fun r => (y.state r).Wh)
      (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) t) t := by
    have hβ1 := (hb t (Ioo_subset_Icc_self ht)).2.1
    have hβ0 := (hb t (Ioo_subset_Icc_self ht)).2.2
    have hlog : 0 < Real.log (y.β t) := Real.log_pos hβ1
    have h1 : HasDerivAt (fun r => calW (y.β r)) (calWdot (y.β t) * (y.state t).speedE ν ρ) t := by
      have h2 := hdβ.log hβ0.ne'
      have h3 := h2.log hlog.ne'
      refine ((h2.const_mul 2).add (h3.const_mul 2)).congr_deriv ?_
      unfold calWdot
      field_simp
    exact h1.add (hdt.const_mul 2)
  have hdb : HasDerivAt (fun r => (y.state r).b) ((y.state t).A * derivWithin y.h (Icc s₀ s₁) t) t := by
    have h1 : HasDerivAt (fun r => Real.exp (2 * y.h r))
        (Real.exp (2 * y.h t) * (2 * derivWithin y.h (Icc s₀ s₁) t)) t := (hdt.const_mul 2).exp
    refine ((h1.sub_const 1).div_const 2).congr_deriv ?_
    show _ = Real.exp (2 * y.h t) * derivWithin y.h (Icc s₀ s₁) t
    ring
  exact ⟨hdq, hdlam, hdΘ, hdWh, hdb, hdβ⟩

/-- **The cut field `V = χ(λx)Z` is `JC1` on `Ioo s₀ s₁`** under bare `ChartCtx`, with locally
uniform compact support in `x`. -/
theorem cut_field_JC1_of_chartCtx {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ∃ Vu Vv : ℝ → ℝ → ℝ,
        JC1 (Ioo s₀ s₁) (fun t x => (y.state t).cutVu ν ρ χ F x) Vu ∧
        JC1 (Ioo s₀ s₁) (fun t x => (y.state t).cutVv ν ρ χ T x) Vv ∧
        ∀ s ∈ Ioo s₀ s₁, ∃ X₀ : ℝ, ∀ᶠ t in 𝓝 s, ∀ x, X₀ < x →
          ((y.state t).cutVu ν ρ χ F x = 0 ∧ Vu t x = 0) ∧
            (y.state t).cutVv ν ρ χ T x = 0 ∧ Vv t x = 0 := by
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalars_of_chartCtx hν hρ
  obtain ⟨β₂, hf, -, hw, -⟩ := profile_joint hν
  refine ⟨max β₁ β₂, lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx Hβ
  have H1 : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t := fun t ht => (le_max_left _ _).trans_lt (Hβ t ht)
  have H2 : ∀ t ∈ Ioo s₀ s₁, β₂ < y.β t := fun t ht =>
    (le_max_right _ _).trans_lt (Hβ t (Ioo_subset_Icc_self ht))
  obtain ⟨cE, cε, cc, cl, ca, _, _, cW, _, _, cq, cΘ, hd⟩ := h1 hctx H1
  have sub := Ioo_subset_Icc_self (a := s₀) (b := s₁)
  have cβ := hctx.cont_β.mono sub
  have cdh := hctx.continuousOn_hDeriv.mono sub
  have cl' : ContinuousOn
      (fun t => -((refA ν (y.β t) + y.cVelWithin ν s₀ s₁ t) * (y.state t).lam ρ)) (Ioo s₀ s₁) :=
    (((ca.mono sub).add (cc.mono sub)).mul (cl.mono sub)).neg
  have hτm : ∀ t ∈ Ioo s₀ s₁, y.τ t ∈ Ioo 0 τmax := fun t ht => hctx.τ_mem_Ioo ht
  have cτ' : ContinuousOn (fun t => (y.state t).phiTau ρ) (Ioo s₀ s₁) := (cl.mono sub).pow 2
  have sol := hctx.sol
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have jχ := JC1.cut hχ1 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.1) cl'
  have jF := JC1.phys (I := Ioo s₀ s₁) sol.diffTime_F sol.contDiffSpace_F sol.cont_F sol.contDeriv_F.1
    sol.contDeriv_F.2.1 (fun t ht => hctx.hasDerivAt_τ ht) cτ' (fun t ht => (hd t ht).2.1) cl' hτm
  have jT := JC1.phys (I := Ioo s₀ s₁) sol.diffTime_T sol.contDiffSpace_T sol.cont_T sol.contDeriv_T.1
    sol.contDeriv_T.2.1 (fun t ht => hctx.hasDerivAt_τ ht) cτ' (fun t ht => (hd t ht).2.1) cl' hτm
  have jq := JC1.time (I := Ioo s₀ s₁) (fun t ht => (hd t ht).1) ((cε.mono sub).mul (cq.mono sub))
  have jν := JC1.time (I := Ioo s₀ s₁) (r := fun _ => ν) (r' := fun _ => 0)
    (fun t _ => hasDerivAt_const t ν) continuousOn_const
  have jΘ := JC1.time (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.1)
    ((continuousOn_const.mul (cε.mono sub)).mul (cΘ.mono sub))
  have jW := JC1.time (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.1)
    (((cW.mono sub).mul (cE.mono sub)).add (continuousOn_const.mul cdh))
  have cβ' : ContinuousOn (fun t => y.β t * (y.state t).speedE ν ρ) (Ioo s₀ s₁) :=
    cβ.mul (cE.mono sub)
  have jf := JC1.param hf (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) cβ' H2
  have jw := JC1.param hw (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) cβ' H2
  refine ⟨_, _, jχ.mul (((jq.mul jν).mul jF).sub jf), jχ.mul (((jq.mul (jT.sub jΘ)).sub jw).add jW),
    fun s hs => ?_⟩
  have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  refine ⟨4 * |R| / (y.state s).lam ρ, ?_⟩
  have hcl : ContinuousAt (fun t => (y.state t).lam ρ) s := (hd s hs).2.1.continuousAt
  filter_upwards [hcl.eventually (lt_mem_nhds (show (y.state s).lam ρ / 2 < (y.state s).lam ρ by linarith))]
    with t ht x hx
  have hx' : 2 * |R| < (y.state t).lam ρ * x := by
    rw [div_lt_iff₀ hl0] at hx
    have hx0 : 0 < x := by
      by_contra h0
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hl0.le
      linarith [abs_nonneg R]
    have := mul_lt_mul_of_pos_right ht hx0
    linarith
  obtain ⟨z1, z2⟩ := cutoff_far hχ hx'
  have e1 : (y.state t).cutVu ν ρ χ F x = 0 := by
    show χ ((y.state t).lam ρ * x) * _ = 0
    rw [z1, zero_mul]
  have e2 : (y.state t).cutVv ν ρ χ T x = 0 := by
    show χ ((y.state t).lam ρ * x) * _ = 0
    rw [z1, zero_mul]
  refine ⟨⟨e1, ?_⟩, e2, ?_⟩
  · rw [z1, z2]; ring
  · rw [z1, z2]; ring

set_option maxHeartbeats 1600000 in
/-- **The augmented field `U = χ(λx)Z + b F_a` is a `C¹` curve in EVERY Gaussian space `H2Space b`**
(`b > 0`) under bare `ChartCtx`, with pointwise derivative AND continuous derivative curve on `Ioo s₀ s₁`. -/
theorem aug_field_curve_of_chartCtx {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ∀ s ∈ Ioo s₀ s₁, ∀ b : ℝ, 0 < b →
        HasDerivAt (fun t => toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
          (toX2 b (fun x => deriv (fun t => (y.state t).augUu ν ρ χ F x) s)
            (fun x => deriv (fun t => (y.state t).augUv ν ρ χ T x) s)) s ∧
        ContinuousAt (fun t => toX2 b (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
          (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t)) s ∧
        (∀ x, 0 ≤ x → DifferentiableAt ℝ (fun t => (y.state t).augUu ν ρ χ F x) s ∧
          DifferentiableAt ℝ (fun t => (y.state t).augUv ν ρ χ T x) s) ∧
        MemLp (fun x => ((deriv (fun t => (y.state t).augUu ν ρ χ F x) s : ℝ) : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((deriv (fun t => (y.state t).augUv ν ρ χ T x) s : ℝ) : ℂ)) 2 (ouMeasure b) := by
  obtain ⟨β₁, hβ₁, h1⟩ := cut_field_JC1_of_chartCtx hν hρ
  obtain ⟨β₂, -, h2⟩ := chart_scalars_of_chartCtx hν hρ
  obtain ⟨CF, β₃, hCF, c1, c2, c3, c4⟩ := scaling_column_C1 hν
  obtain ⟨β₄, h4⟩ := refFa_memLp hν
  refine ⟨max (max β₁ β₂) (max β₃ β₄), lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx Hβ s hs b hb
  have B : ∀ t ∈ Icc s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t) ∧ β₃ < y.β t ∧ β₄ < y.β t := fun t ht => by
    have := Hβ t ht
    simp only [max_lt_iff] at this
    exact this
  obtain ⟨Vu, Vv, jU, jV, hsupp⟩ := h1 hχ hctx fun t ht => (B t ht).1.1
  obtain ⟨cE, _, _, _, _, _, _, _, cA, cb, _, _, hd⟩ := h2 hctx fun t ht => (B t ht).1.2
  have sub := Ioo_subset_Icc_self (a := s₀) (b := s₁)
  have cβ := hctx.cont_β.mono sub
  have cdh := hctx.continuousOn_hDeriv.mono sub
  have hnb : Ioo s₀ s₁ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  obtain ⟨X₀, hX₀⟩ := hsupp s hs
  have jFU := JC1.param c2 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) (cβ.mul (cE.mono sub))
    fun t ht => (B t (sub ht)).2.1
  have jFV := JC1.param c3 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) (cβ.mul (cE.mono sub))
    fun t ht => (B t (sub ht)).2.1
  have hβ0 : 0 < y.β s := by linarith [(B s (sub hs)).1.1]
  have mF : ∀ t ∈ Ioo s₀ s₁, _ := fun t ht => h4 (y.β t) (B t (sub ht)).2.2 b hb
  have mV : ∀ᶠ t in 𝓝 s, MemLp (fun x => ((y.state t).cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => ((y.state t).cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (Vu t x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (Vv t x : ℂ)) 2 (ouMeasure b) := by
    filter_upwards [hX₀, hnb] with t ht hI
    have hU' := jU.memLp hI (fun x hx => (ht x hx).1) hb
    have hV' := jV.memLp hI (fun x hx => (ht x hx).2) hb
    exact ⟨hU'.1, hV'.1, hU'.2, hV'.2⟩
  -- `C¹` of cut curve
  have hV1 := jU.curve isOpen_Ioo hs (hX₀.mono fun t ht x hx => (ht x hx).1) hb
  have hV2 := jV.curve isOpen_Ioo hs (hX₀.mono fun t ht x hx => (ht x hx).2) hb
  have dV := hasDerivAt_toX2 hV1.1 hV2.1
  have cVd : ContinuousAt (fun t => toX2 b (Vu t) (Vv t)) s := hV1.2.prodMk hV2.2
  have db := (hd s hs).2.2.2.2.1
  have hF_c1 := c4 b hb
  have dF : HasDerivAt (fun t => toX2 b (refFaU ν (y.β t)) (refFaV ν (y.β t)))
      ((y.β s * (y.state s).speedE ν ρ) • (((y.β s)⁻¹ : ℝ) •
        toX2 b (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)))) s :=
    HasDerivAt.scomp (g₁ := fun t => refColAt ν t b) s (hF_c1 (y.β s) (B s (sub hs)).2.1).1
      (hd s hs).2.2.2.2.2
  have dU := dV.add (hasDerivAt_ofReal_smul db dF)
  -- Pointwise derivatives on `Ioo s₀ s₁`
  have pU : ∀ t ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → HasDerivAt (fun r => (y.state r).augUu ν ρ χ F x)
      ((Vu t x + ((y.state t).A * derivWithin y.h (Icc s₀ s₁) t) * refFaU ν (y.β t) x) +
        ((y.state t).b * (y.state t).speedE ν ρ) * refFaDotU ν (y.β t) x) t := by
    intro t ht x hx
    have h3 := (jU.der t ht x hx).add ((hd t ht).2.2.2.2.1.mul (jFU.der t ht x hx))
    refine h3.congr_deriv ?_
    show _ = (Vu t x + (y.state t).A * derivWithin y.h (Icc s₀ s₁) t * refFaU ν (y.β t) x) +
      ((y.state t).b * (y.state t).speedE ν ρ) * (y.β t * deriv (fun β' => refFaU ν β' x) (y.β t))
    ring
  have pV : ∀ t ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → HasDerivAt (fun r => (y.state r).augUv ν ρ χ T x)
      ((Vv t x + ((y.state t).A * derivWithin y.h (Icc s₀ s₁) t) * refFaV ν (y.β t) x) +
        ((y.state t).b * (y.state t).speedE ν ρ) * refFaDotV ν (y.β t) x) t := by
    intro t ht x hx
    have h3 := (jV.der t ht x hx).add ((hd t ht).2.2.2.2.1.mul (jFV.der t ht x hx))
    refine h3.congr_deriv ?_
    show _ = (Vv t x + (y.state t).A * derivWithin y.h (Icc s₀ s₁) t * refFaV ν (y.β t) x) +
      ((y.state t).b * (y.state t).speedE ν ρ) * (y.β t * deriv (fun β' => refFaV ν β' x) (y.β t))
    ring
  -- Express `toX2 b (∂_t augUu) (∂_t augUv)` near `s` as a sum of continuous curves
  have hderiv_ev : ∀ᶠ t in 𝓝 s,
      toX2 b (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
        (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) =
      toX2 b (Vu t) (Vv t) +
        (((y.state t).A * derivWithin y.h (Icc s₀ s₁) t : ℝ) : ℂ) • refColAt ν (y.β t) b +
        (((y.state t).b * (y.state t).speedE ν ρ : ℝ) : ℂ) •
          toX2 b (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)) := by
    filter_upwards [mV, hnb] with t ⟨_, _, mVu, mVv⟩ ht
    obtain ⟨m1, m2, m3, m4⟩ := mF t ht
    set b' := (y.state t).A * derivWithin y.h (Icc s₀ s₁) t
    set be := (y.state t).b * (y.state t).speedE ν ρ
    have mU1 := memLp_add_mul b' mVu m1
    have mU2 := memLp_add_mul b' mVv m2
    have eU : ∀ᵐ x ∂(ouMeasure b),
        (((Vu t x + b' * refFaU ν (y.β t) x) + be * refFaDotU ν (y.β t) x : ℝ) : ℂ) =
          ((deriv (fun r => (y.state r).augUu ν ρ χ F x) t : ℝ) : ℂ) :=
      (ae_pos_ouMeasure b).mono fun x hx => by rw [(pU t ht x hx.le).deriv]
    have eV : ∀ᵐ x ∂(ouMeasure b),
        (((Vv t x + b' * refFaV ν (y.β t) x) + be * refFaDotV ν (y.β t) x : ℝ) : ℂ) =
          ((deriv (fun r => (y.state r).augUv ν ρ χ T x) t : ℝ) : ℂ) :=
      (ae_pos_ouMeasure b).mono fun x hx => by rw [(pV t ht x hx.le).deriv]
    have eD : toX2 b (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
        (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) =
        toX2 b (fun x => (Vu t x + b' * refFaU ν (y.β t) x) + be * refFaDotU ν (y.β t) x)
          (fun x => (Vv t x + b' * refFaV ν (y.β t) x) + be * refFaDotV ν (y.β t) x) :=
      Prod.ext (FimiRed.toLpOU_congr (eU.mono fun x hx => hx.symm))
        (FimiRed.toLpOU_congr (eV.mono fun x hx => hx.symm))
    rw [eD, toX2_add_smul be mU1 mU2 m3 m4, toX2_add_smul b' mVu mVv m1 m2]
    rfl
  -- Continuity of `t ↦ refColAt ν (y.β t) b` and `t ↦ toX2 b (refFaDotU) (refFaDotV)` at `s`
  have cβs : ContinuousAt y.β s := (hd s hs).2.2.2.2.2.continuousAt
  have cF_at : ContinuousAt (fun t => refColAt ν (y.β t) b) s :=
    (hF_c1 (y.β s) (B s (sub hs)).2.1).1.continuousAt.comp cβs
  have cFd_at : ContinuousAt (fun t => toX2 b (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))) s :=
    (hF_c1 (y.β s) (B s (sub hs)).2.1).2.comp cβs
  have cder_at : ContinuousAt (fun t => toX2 b
      (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
      (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t)) s := by
    have cb' : ContinuousAt (fun t => (((y.state t).A * derivWithin y.h (Icc s₀ s₁) t : ℝ) : ℂ)) s :=
      Complex.continuous_ofReal.continuousAt.comp
        (((cA.mono sub).mul cdh).continuousAt hnb)
    have cbe : ContinuousAt (fun t => (((y.state t).b * (y.state t).speedE ν ρ : ℝ) : ℂ)) s :=
      Complex.continuous_ofReal.continuousAt.comp
        (((cb.mono sub).mul (cE.mono sub)).continuousAt hnb)
    exact ((cVd.add (cb'.smul cF_at)).add (cbe.smul cFd_at)).congr (hderiv_ev.mono fun _ h => h.symm)
  -- MemLp at `s`
  obtain ⟨_, _, mVu_s, mVv_s⟩ := mV.self_of_nhds
  obtain ⟨m1, m2, m3, m4⟩ := mF s hs
  set b'_s := (y.state s).A * derivWithin y.h (Icc s₀ s₁) s
  set be_s := (y.state s).b * (y.state s).speedE ν ρ
  have mU3 := memLp_add_mul be_s (memLp_add_mul b'_s mVu_s m1) m3
  have mU4 := memLp_add_mul be_s (memLp_add_mul b'_s mVv_s m2) m4
  have eUs : ∀ᵐ x ∂(ouMeasure b),
      (((Vu s x + b'_s * refFaU ν (y.β s) x) + be_s * refFaDotU ν (y.β s) x : ℝ) : ℂ) =
        ((deriv (fun r => (y.state r).augUu ν ρ χ F x) s : ℝ) : ℂ) :=
    (ae_pos_ouMeasure b).mono fun x hx => by rw [(pU s hs x hx.le).deriv]
  have eVs : ∀ᵐ x ∂(ouMeasure b),
      (((Vv s x + b'_s * refFaV ν (y.β s) x) + be_s * refFaDotV ν (y.β s) x : ℝ) : ℂ) =
        ((deriv (fun r => (y.state r).augUv ν ρ χ T x) s : ℝ) : ℂ) :=
    (ae_pos_ouMeasure b).mono fun x hx => by rw [(pV s hs x hx.le).deriv]
  refine ⟨?_, cder_at, fun x hx => ⟨(pU s hs x hx).differentiableAt, (pV s hs x hx).differentiableAt⟩,
    (memLp_congr_ae eUs).mp mU3, (memLp_congr_ae eVs).mp mU4⟩
  rw [hderiv_ev.self_of_nhds]
  refine (dU.congr_deriv ?_).congr_of_eventuallyEq ?_
  · set X := toX2 b (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s))
    have e1 : (y.β s * (y.state s).speedE ν ρ) • (((y.β s)⁻¹ : ℝ) • X) =
        (((y.state s).speedE ν ρ : ℝ) : ℂ) • X := by
      rw [smul_smul, show y.β s * (y.state s).speedE ν ρ * (y.β s)⁻¹ = (y.state s).speedE ν ρ by
        field_simp]
      exact (Complex.coe_smul _ X).symm
    rw [e1, smul_smul]
    dsimp only [b'_s]
    push_cast
    show toX2 b (Vu s) (Vv s) +
        ((((y.state s).b : ℂ) * ((y.state s).speedE ν ρ : ℂ)) • X +
          (((y.state s).A : ℂ) * ((derivWithin y.h (Icc s₀ s₁) s : ℝ) : ℂ)) • refColAt ν (y.β s) b) =
      toX2 b (Vu s) (Vv s) +
        (((y.state s).A : ℂ) * ((derivWithin y.h (Icc s₀ s₁) s : ℝ) : ℂ)) • refColAt ν (y.β s) b +
        (((y.state s).b : ℂ) * ((y.state s).speedE ν ρ : ℂ)) • X
    abel
  · filter_upwards [mV, hnb] with t ht hI
    obtain ⟨n1, n2, -, -⟩ := mF t hI
    exact toX2_add_smul (y.state t).b ht.1 ht.2.1 n1 n2

/-- Dominated convergence for `R10.toLpOU b`: if `g t` is continuous on `Ici 0`, uniformly dominated
by `A * (1 + x)^k` on `S`, and converges pointwise at `x > 0` as `t → t₀` within `S`, then
`t ↦ R10.toLpOU b (g t)` is `ContinuousWithinAt` at `t₀` within `S`. -/
lemma continuousWithinAt_toLpOU_of_dominated {b : ℝ} (hb : 0 < b) {k : ℕ} {A : ℝ}
    {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S) {g : ℝ → ℝ → ℝ}
    (hcont_x : ∀ t ∈ S, ContinuousOn (g t) (Ici 0))
    (hdom : ∀ t ∈ S, ∀ x, 0 < x → |g t x| ≤ A * (1 + x) ^ k)
    (hcont_t : ∀ x, 0 < x → ContinuousWithinAt (fun t => g t x) S t₀) :
    ContinuousWithinAt (fun t => R10.toLpOU b (fun x => (g t x : ℂ))) S t₀ := by
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hdom t₀ ht₀ 1 one_pos)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hmem : ∀ t ∈ S, MemLp (fun x => (g t x : ℂ)) 2 (ouMeasure b) := fun t ht =>
    memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn (hcont_x t ht))
      (hdom t ht))
  have hbound : MemLp (fun x : ℝ => (2 * A * (1 + |x|) ^ k) ^ 2) 1 (ouMeasure b) := by
    have h1 : MemLp (fun x : ℝ => 2 * A * (1 + |x|) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := 2 * A) (k := k) fun x hx => by
        rw [abs_of_pos hx, abs_of_nonneg (by positivity)]
    exact memLp_one_iff_integrable.mpr h1.integrable_sq
  have hbound_int : Integrable (fun x : ℝ => (2 * A * (1 + |x|) ^ k) ^ 2) (ouMeasure b) :=
    memLp_one_iff_integrable.mp hbound
  -- Show `‖toLpOU b (g t) - toLpOU b (g t₀)‖² → 0` by dominated convergence
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun t => ∫ x, ‖((g t x : ℂ) - (g t₀ x : ℂ))‖ ^ 2 ∂ouMeasure b)
      (𝓝[S] t₀) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ouMeasure b := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * A * (1 + |x|) ^ k) ^ 2) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((hmem t ht).sub (hmem t₀ ht₀)).norm.integrable_sq).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_pos_ouMeasure b] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |g t x - g t₀ x| ≤ 2 * A * (1 + |x|) ^ k := by
        rw [abs_of_pos hx]
        calc |g t x - g t₀ x| ≤ |g t x| + |g t₀ x| := abs_sub _ _
          _ ≤ A * (1 + x) ^ k + A * (1 + x) ^ k := add_le_add (hdom t ht x hx) (hdom t₀ ht₀ x hx)
          _ = 2 * A * (1 + x) ^ k := by ring
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · filter_upwards [ae_pos_ouMeasure b] with x hx
      have h1 : Tendsto (fun t => g t x - g t₀ x) (𝓝[S] t₀) (𝓝 0) := by
        simpa [sub_self] using (hcont_t x hx).tendsto.sub (tendsto_const_nhds (x := g t₀ x))
      have h2 : Tendsto (fun t => |g t x - g t₀ x| ^ 2) (𝓝[S] t₀) (𝓝 0) := by
        simpa using (h1.abs.pow 2)
      refine h2.congr fun t => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsqrt := hsq_tend.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [R10.toLpOU_eq_of_memLp (hmem t ht), R10.toLpOU_eq_of_memLp (hmem t₀ ht₀),
    ← MemLp.toLp_sub (hmem t ht) (hmem t₀ ht₀)]
  have hnorm_sq : ‖((hmem t ht).sub (hmem t₀ ht₀)).toLp
      ((fun x => (g t x : ℂ)) - (fun x => (g t₀ x : ℂ)))‖ ^ 2 =
      ∫ x, ‖((g t x : ℂ) - (g t₀ x : ℂ))‖ ^ 2 ∂ouMeasure b := by
    rw [← R10.toLpOU_eq_of_memLp ((hmem t ht).sub (hmem t₀ ht₀))]
    exact norm_toLpOU_sq ((hmem t ht).sub (hmem t₀ ht₀))
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma cutV_joint_continuousOn_Icc {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff R χ) {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
    {s₀ s₁ β₂ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hf : JointC1 β₂ (Dyn.profF ν)) (hw : JointC1 β₂ (Dyn.profW ν))
    (H2 : ∀ t ∈ Icc s₀ s₁, β₂ < y.β t)
    (clam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁))
    (cq : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁))
    (cΘ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁)) :
    ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVu ν ρ χ F p.2) (Icc s₀ s₁ ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVv ν ρ χ T p.2) (Icc s₀ s₁ ×ˢ Ici 0) := by
  have cβ := hctx.cont_β
  have cτ := hctx.cont_τ
  have cW0 : ContinuousOn (fun s => calW (y.β s)) (Icc s₀ s₁) := by
    intro s hs
    have hβ1 : 1 < y.β s := hctx.β_gt_one s hs
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one hβ1
    have hlog0 : 0 < Real.log (y.β s) := Real.log_pos hβ1
    unfold calW
    exact (continuousWithinAt_const.mul ((cβ s hs).log hβ0.ne')).add
      (continuousWithinAt_const.mul (((cβ s hs).log hβ0.ne').log hlog0.ne'))
  have cW : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) :=
    cW0.add (continuousOn_const.mul hctx.cont_h)
  have hmaps1 : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc s₀ s₁ ×ˢ Ici 0) (Icc s₀ s₁) := fun _ hp => hp.1
  have cArg : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ * p.2) (Icc s₀ s₁ ×ˢ Ici 0) :=
    (clam.comp continuousOn_fst hmaps1).mul continuousOn_snd
  have cX0 : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) (Icc s₀ s₁ ×ˢ Ici 0) :=
    hχ.1.continuous.comp_continuousOn cArg
  have mPhys : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ s₁ ×ˢ Ici 0) (Ico 0 τmax ×ˢ univ) := fun p hp => ⟨hctx.τ_mem p.1 hp.1, mem_univ _⟩
  have cPhys : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ s₁ ×ˢ Ici 0) :=
    (cτ.comp continuousOn_fst hmaps1).prodMk cArg
  have cF0 := hctx.sol.cont_F.comp cPhys mPhys
  have cT0 := hctx.sol.cont_T.comp cPhys mPhys
  have mProf : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Ici 0)
      (Ioi β₂ ×ˢ Ici 0) := fun p hp => ⟨H2 p.1 hp.1, hp.2⟩
  have cProf : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Ici 0) :=
    (cβ.comp continuousOn_fst hmaps1).prodMk continuousOn_snd
  have cf0 := hf.1.comp cProf mProf
  have cw0 := hw.1.comp cProf mProf
  have cq' := cq.comp continuousOn_fst hmaps1
  have cΘ' := cΘ.comp continuousOn_fst hmaps1
  have cWh' := cW.comp continuousOn_fst hmaps1
  have cGu : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * F (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc s₀ s₁ ×ˢ Ici 0) := (cq'.mul (continuousOn_const (c := ν))).mul cF0
  have cGv : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * (T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
      (y.state p.1).Theta ρ) + (y.state p.1).Wh) (Icc s₀ s₁ ×ˢ Ici 0) :=
    (cq'.mul (cT0.sub cΘ')).add cWh'
  constructor
  · exact (cX0.mul (cGu.sub cf0)).congr fun p _ => rfl
  · refine (cX0.mul (cGv.sub cw0)).congr fun p _ => ?_
    unfold ChartState.cutVv ChartState.rawZv
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, ChartTraj.state]
    ring

/-- **Joint continuity on `Icc s₀ s₁ × Ici 0`, uniform compact support, and `H2Space b` continuity
up to the endpoints `s₀, s₁`** for the cut field `V = χ(λ x) Z` under bare `ChartCtx`. -/
theorem cutV_continuousOn_Icc {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVu ν ρ χ F p.2) (Icc s₀ s₁ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVv ν ρ χ T p.2) (Icc s₀ s₁ ×ˢ Ici 0) ∧
      (∃ X₀ M : ℝ, 0 ≤ X₀ ∧ 0 ≤ M ∧
        (∀ t ∈ Icc s₀ s₁, ∀ x, X₀ < x →
          (y.state t).cutVu ν ρ χ F x = 0 ∧ (y.state t).cutVv ν ρ χ T x = 0) ∧
        (∀ t ∈ Icc s₀ s₁, ∀ x ≥ 0,
          |(y.state t).cutVu ν ρ χ F x| ≤ M ∧ |(y.state t).cutVv ν ρ χ T x| ≤ M)) ∧
      ∀ b : ℝ, 0 < b →
        ContinuousOn (fun t => toX2 b ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T))
          (Icc s₀ s₁) := by
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalars_of_chartCtx hν hρ
  obtain ⟨β₂, hf, -, hw, -⟩ := profile_joint hν
  refine ⟨max β₁ β₂, lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx Hβ
  have H1 : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t := fun t ht => (le_max_left _ _).trans_lt (Hβ t ht)
  have H2 : ∀ t ∈ Icc s₀ s₁, β₂ < y.β t := fun t ht => (le_max_right _ _).trans_lt (Hβ t ht)
  obtain ⟨_, _, _, clam, _, _, _, _, _, _, cq, cΘ, _⟩ := h1 hctx H1
  obtain ⟨cVu, cVv⟩ := cutV_joint_continuousOn_Icc hχ hctx hf hw H2 clam cq cΘ
  -- Uniform compact support on `Icc s₀ s₁`
  obtain ⟨sm, hsm_mem, hsm_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hctx.s₀_lt_s₁.le) clam
  set lmin : ℝ := (y.state sm).lam ρ
  have hlmin_pos : 0 < lmin := Real.exp_pos _
  set X₀ : ℝ := 2 * |R| / lmin + 1
  have hX₀_nn : 0 ≤ X₀ := by positivity
  have hsupp : ∀ t ∈ Icc s₀ s₁, ∀ x, X₀ < x →
      (y.state t).cutVu ν ρ χ F x = 0 ∧ (y.state t).cutVv ν ρ χ T x = 0 := fun t ht x hx => by
    have hl : lmin ≤ (y.state t).lam ρ := hsm_min ht
    have hx_pos : 0 < x := by linarith
    have hx' : 2 * |R| < (y.state t).lam ρ * x := by
      have h1 : 2 * |R| < lmin * x := by
        have : 2 * |R| / lmin < x := by linarith
        rwa [div_lt_iff₀ hlmin_pos, mul_comm x lmin] at this
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hl hx_pos.le)
    have h0 := (cutoff_far hχ hx').1
    constructor
    · show χ ((y.state t).lam ρ * x) * _ = 0; rw [h0, zero_mul]
    · show χ ((y.state t).lam ρ * x) * _ = 0; rw [h0, zero_mul]
  -- Uniform bound on `Icc s₀ s₁ × Ici 0`
  have hK : IsCompact (Icc s₀ s₁ ×ˢ Icc 0 X₀) := isCompact_Icc.prod isCompact_Icc
  have hKsub : Icc s₀ s₁ ×ˢ Icc 0 X₀ ⊆ Icc s₀ s₁ ×ˢ Ici 0 := prod_mono Subset.rfl fun _ hx => hx.1
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn (cVu.mono hKsub)
  obtain ⟨Mv, hMv⟩ := hK.exists_bound_of_continuousOn (cVv.mono hKsub)
  set M : ℝ := max |Mu| |Mv|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM_bd : ∀ t ∈ Icc s₀ s₁, ∀ x ≥ 0,
      |(y.state t).cutVu ν ρ χ F x| ≤ M ∧ |(y.state t).cutVv ν ρ χ T x| ≤ M := fun t ht x hx => by
    rcases le_or_gt x X₀ with hle | hgt
    · have hu := (hMu (t, x) ⟨ht, hx, hle⟩).trans (le_abs_self Mu)
      have hv := (hMv (t, x) ⟨ht, hx, hle⟩).trans (le_abs_self Mv)
      rw [Real.norm_eq_abs] at hu hv
      exact ⟨hu.trans (le_max_left _ _), hv.trans (le_max_right _ _)⟩
    · obtain ⟨z1, z2⟩ := hsupp t ht x hgt
      rw [z1, z2, abs_zero]
      exact ⟨hM_nn, hM_nn⟩
  refine ⟨cVu, cVv, ⟨X₀, M, hX₀_nn, hM_nn, hsupp, hM_bd⟩, fun b hb t₀ ht₀ => ?_⟩
  have hsecU : ∀ t ∈ Icc s₀ s₁, ContinuousOn ((y.state t).cutVu ν ρ χ F) (Ici 0) := fun t ht =>
    cVu.comp (f := fun x : ℝ => (t, x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨ht, hx⟩
  have hsecV : ∀ t ∈ Icc s₀ s₁, ContinuousOn ((y.state t).cutVv ν ρ χ T) (Ici 0) := fun t ht =>
    cVv.comp (f := fun x : ℝ => (t, x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨ht, hx⟩
  have hU_cont : ContinuousWithinAt
      (fun t => R10.toLpOU b (fun x => ((y.state t).cutVu ν ρ χ F x : ℂ))) (Icc s₀ s₁) t₀ :=
    continuousWithinAt_toLpOU_of_dominated hb (k := 0) (A := M) ht₀ hsecU
      (fun t ht x hx => by rw [pow_zero, mul_one]; exact (hM_bd t ht x hx.le).1)
      (fun x hx => cVu.comp (f := fun t : ℝ => (t, x))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hx.le⟩) t₀ ht₀)
  have hV_cont : ContinuousWithinAt
      (fun t => R10.toLpOU b (fun x => ((y.state t).cutVv ν ρ χ T x : ℂ))) (Icc s₀ s₁) t₀ :=
    continuousWithinAt_toLpOU_of_dominated hb (k := 0) (A := M) ht₀ hsecV
      (fun t ht x hx => by rw [pow_zero, mul_one]; exact (hM_bd t ht x hx.le).2)
      (fun x hx => cVv.comp (f := fun t : ℝ => (t, x))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hx.le⟩) t₀ ht₀)
  exact hU_cont.prodMk hV_cont

/-- **Joint continuity of `V, V_x, V_xx` on `Ioo s₀ s₁ × Ici 0`** with locally uniform compact
support, under bare `ChartCtx`. -/
theorem cut_space_cont_of_chartCtx {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      (ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVu ν ρ χ F p.2) (Ioo s₀ s₁ ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv ((y.state p.1).cutVu ν ρ χ F) p.2) (Ioo s₀ s₁ ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv ((y.state p.1).cutVu ν ρ χ F)) p.2)
          (Ioo s₀ s₁ ×ˢ Ici 0)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVv ν ρ χ T p.2) (Ioo s₀ s₁ ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv ((y.state p.1).cutVv ν ρ χ T) p.2) (Ioo s₀ s₁ ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv ((y.state p.1).cutVv ν ρ χ T)) p.2)
          (Ioo s₀ s₁ ×ˢ Ici 0)) ∧
      ∀ s ∈ Ioo s₀ s₁, ∃ X₀ : ℝ, ∀ᶠ t in 𝓝 s, ∀ x, X₀ < x →
        ((y.state t).cutVu ν ρ χ F x = 0 ∧ deriv ((y.state t).cutVu ν ρ χ F) x = 0 ∧
          deriv (deriv ((y.state t).cutVu ν ρ χ F)) x = 0) ∧
        ((y.state t).cutVv ν ρ χ T x = 0 ∧ deriv ((y.state t).cutVv ν ρ χ T) x = 0 ∧
          deriv (deriv ((y.state t).cutVv ν ρ χ T)) x = 0) := by
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalars_of_chartCtx hν hρ
  obtain ⟨β₂, hf, hf', hw, hw'⟩ := profile_joint hν
  obtain ⟨β₃, h3⟩ := profile_derivs
  obtain ⟨β₄, ⟨hA, hM, -⟩, -⟩ := scale_locally_bounded hν
  refine ⟨max (max β₁ β₂) (max β₃ β₄), lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx Hβ
  have B : ∀ t ∈ Icc s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t) ∧ β₃ < y.β t ∧ β₄ < y.β t := fun t ht => by
    have := Hβ t ht
    simp only [max_lt_iff] at this
    exact this
  obtain ⟨_, _, _, cl_cc, ca_cc, cμ_cc, _, _, _, _, cq_cc, cΘ_cc, hd⟩ :=
    h1 hctx fun t ht => (B t ht).1.1
  have sub := Ioo_subset_Icc_self (a := s₀) (b := s₁)
  have cβ := hctx.cont_β.mono sub
  have cl := cl_cc.mono sub
  have ca := ca_cc.mono sub
  have cμ := cμ_cc.mono sub
  have cq := cq_cc.mono sub
  have cΘ := cΘ_cc.mono sub
  have cτ := hctx.cont_τ.mono sub
  have cWh : ContinuousOn (fun t => (y.state t).Wh) (Ioo s₀ s₁) := fun t ht =>
    (hd t ht).2.2.2.1.continuousAt.continuousWithinAt
  have hmaps1 : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Ioo s₀ s₁ ×ˢ Ici 0) (Ioo s₀ s₁) := fun _ hp => hp.1
  have hχ2 : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have hχ1 : ContDiff ℝ 1 (deriv χ) := by
    have h2 : ContDiff ℝ (1 + 1) χ := by exact_mod_cast hχ2
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have cχ0 : Continuous χ := hχ2.continuous
  have cχ1 : Continuous (deriv χ) := hχ1.continuous
  have cχ2 : Continuous (deriv (deriv χ)) := hχ1.continuous_deriv le_rfl
  have cArg : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ * p.2) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    (cl.comp continuousOn_fst hmaps1).mul continuousOn_snd
  have cPhys : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Ioo s₀ s₁ ×ˢ Ici 0) := (cτ.comp continuousOn_fst hmaps1).prodMk cArg
  have mPhys : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Ioo s₀ s₁ ×ˢ Ici 0) (Ioo 0 τmax ×ˢ univ) := fun p hp => ⟨hctx.τ_mem_Ioo hp.1, mem_univ _⟩
  have cProf : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    (cβ.comp continuousOn_fst hmaps1).prodMk continuousOn_snd
  have mProf : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) (Ioi β₂ ×ˢ Ici 0) :=
    fun p hp => ⟨(B p.1 (sub hp.1)).1.2, hp.2⟩
  have cF0 := (hctx.sol.cont_F.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)).comp cPhys mPhys
  have cF1 := hctx.sol.contDeriv_F.2.1.comp cPhys mPhys
  have cF2 := hctx.sol.contDeriv_F.2.2.comp cPhys mPhys
  have cT0 := (hctx.sol.cont_T.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)).comp cPhys mPhys
  have cT1 := hctx.sol.contDeriv_T.2.1.comp cPhys mPhys
  have cT2 := hctx.sol.contDeriv_T.2.2.comp cPhys mPhys
  have cf0 := hf.1.comp cProf mProf
  have cf1 := hf'.1.comp cProf mProf
  have cw0 := hw.1.comp cProf mProf
  have cw1 := hw'.1.comp cProf mProf
  have ca' := ca.comp continuousOn_fst hmaps1
  have cμ' := cμ.comp continuousOn_fst hmaps1
  have cl' := cl.comp continuousOn_fst hmaps1
  have cq' := cq.comp continuousOn_fst hmaps1
  have cΘ' := cΘ.comp continuousOn_fst hmaps1
  have cWh' := cWh.comp continuousOn_fst hmaps1
  have cE := Real.continuous_exp.comp_continuousOn cw0
  have cf2 : ContinuousOn (fun p : ℝ × ℝ => SteadyProfile.f2 (refA ν (y.β p.1)) (refMu ν (y.β p.1)) ν
      (Dyn.profF ν (y.β p.1)) (Dyn.profF' ν (y.β p.1)) (Dyn.profW ν (y.β p.1)) p.2)
      (Ioo s₀ s₁ ×ˢ Ici 0) := by
    unfold SteadyProfile.f2
    exact (((ca'.mul continuousOn_snd).mul cf1).sub ((cμ'.sub cE).mul cf0)).div_const ν
  have cw2 : ContinuousOn (fun p : ℝ × ℝ => SteadyProfile.w2 (refA ν (y.β p.1)) ν
      (Dyn.profF ν (y.β p.1)) (Dyn.profW ν (y.β p.1)) (Dyn.profW' ν (y.β p.1)) p.2)
      (Ioo s₀ s₁ ×ˢ Ici 0) := by
    unfold SteadyProfile.w2
    exact (((ca'.mul continuousOn_snd).mul cw1).sub ((continuousOn_const.mul cE).mul cf0)).add
      (continuousOn_const.mul ca')
  -- Pointwise spatial derivative formulas via `Exact.cut_two_derivs`
  have hder : ∀ t ∈ Ioo s₀ s₁, ∀ x : ℝ,
      let l := (y.state t).lam ρ
      let q := (y.state t).q
      let Gu := fun z => q * ν * F (y.τ t) (l * z)
      let Gv := fun z => q * (T (y.τ t) (l * z) - (y.state t).Theta ρ) + (y.state t).Wh
      let Gu1 := fun z => q * ν * l * dSpace F (y.τ t) (l * z)
      let Gu2 := fun z => q * ν * l ^ 2 * dSpace2 F (y.τ t) (l * z)
      let Gv1 := fun z => q * l * dSpace T (y.τ t) (l * z)
      let Gv2 := fun z => q * l ^ 2 * dSpace2 T (y.τ t) (l * z)
      let f2 := fun z => SteadyProfile.f2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
        (Dyn.profF ν (y.β t)) (Dyn.profF' ν (y.β t)) (Dyn.profW ν (y.β t)) z
      let w2 := fun z => SteadyProfile.w2 (refA ν (y.β t)) ν
        (Dyn.profF ν (y.β t)) (Dyn.profW ν (y.β t)) (Dyn.profW' ν (y.β t)) z
      deriv ((y.state t).cutVu ν ρ χ F) x =
        l * deriv χ (l * x) * (Gu x - Dyn.profF ν (y.β t) x) +
          χ (l * x) * (Gu1 x - Dyn.profF' ν (y.β t) x) ∧
      deriv (deriv ((y.state t).cutVu ν ρ χ F)) x =
        l ^ 2 * deriv (deriv χ) (l * x) * (Gu x - Dyn.profF ν (y.β t) x) +
          2 * l * deriv χ (l * x) * (Gu1 x - Dyn.profF' ν (y.β t) x) +
          χ (l * x) * (Gu2 x - f2 x) ∧
      deriv ((y.state t).cutVv ν ρ χ T) x =
        l * deriv χ (l * x) * (Gv x - Dyn.profW ν (y.β t) x) +
          χ (l * x) * (Gv1 x - Dyn.profW' ν (y.β t) x) ∧
      deriv (deriv ((y.state t).cutVv ν ρ χ T)) x =
        l ^ 2 * deriv (deriv χ) (l * x) * (Gv x - Dyn.profW ν (y.β t) x) +
          2 * l * deriv χ (l * x) * (Gv1 x - Dyn.profW' ν (y.β t) x) +
          χ (l * x) * (Gv2 x - w2 x) := by
    intro t ht x
    have hτ := hctx.τ_mem_Ioo ht
    have cFt := hctx.sol.contDiffSpace_F (y.τ t) hτ
    have cTt := hctx.sol.contDiffSpace_T (y.τ t) hτ
    have cFt1 : ContDiff ℝ 1 (dSpace F (y.τ t)) := by
      have h2 : ContDiff ℝ (1 + 1) (F (y.τ t)) := by exact_mod_cast cFt
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    have cTt1 : ContDiff ℝ 1 (dSpace T (y.τ t)) := by
      have h2 : ContDiff ℝ (1 + 1) (T (y.τ t)) := by exact_mod_cast cTt
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    have hpd := h3 (y.β t) (B t (sub ht)).2.1.le ν hν
    set l := (y.state t).lam ρ
    set q := (y.state t).q
    have hF1 : ∀ z, HasDerivAt (F (y.τ t)) (dSpace F (y.τ t) z) z := fun z =>
      (cFt.differentiable (by norm_num) z).hasDerivAt
    have hF2 : ∀ z, HasDerivAt (dSpace F (y.τ t)) (dSpace2 F (y.τ t) z) z := fun z =>
      (cFt1.differentiable one_ne_zero z).hasDerivAt
    have hT1 : ∀ z, HasDerivAt (T (y.τ t)) (dSpace T (y.τ t) z) z := fun z =>
      (cTt.differentiable (by norm_num) z).hasDerivAt
    have hT2 : ∀ z, HasDerivAt (dSpace T (y.τ t)) (dSpace2 T (y.τ t) z) z := fun z =>
      (cTt1.differentiable one_ne_zero z).hasDerivAt
    obtain ⟨kU1, kU2⟩ := cut_two_derivs hχ2 hF1 hF2 (fun z => (hpd z).1) (fun z => (hpd z).2.1) l (q * ν) 0
    obtain ⟨kV1, kV2⟩ := cut_two_derivs hχ2 hT1 hT2 (fun z => (hpd z).2.2.1) (fun z => (hpd z).2.2.2) l q
      (-q * (y.state t).Theta ρ + (y.state t).Wh)
    have eU : (fun z => χ (l * z) * ((q * ν) * F (y.τ t) (l * z) + 0 - Dyn.profF ν (y.β t) z)) =
        (y.state t).cutVu ν ρ χ F := by
      funext z
      show χ (l * z) * ((q * ν) * F (y.τ t) (l * z) + 0 - Dyn.profF ν (y.β t) z) =
        χ (l * z) * (q * ν * F (y.τ t) (l * z) - Dyn.profF ν (y.β t) z)
      ring
    have eV : (fun z => χ (l * z) * (q * T (y.τ t) (l * z) + (-q * (y.state t).Theta ρ + (y.state t).Wh) -
        Dyn.profW ν (y.β t) z)) = (y.state t).cutVv ν ρ χ T := by
      funext z
      show χ (l * z) * (q * T (y.τ t) (l * z) + (-q * (y.state t).Theta ρ + (y.state t).Wh) -
          Dyn.profW ν (y.β t) z) =
        χ (l * z) * (q * (T (y.τ t) (l * z) - (y.state t).Theta ρ) - Dyn.profW ν (y.β t) z + (y.state t).Wh)
      ring
    rw [eU] at kU1 kU2
    rw [eV] at kV1 kV2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [congrFun kU1 x]; ring
    · rw [congrFun kU2 x]; ring
    · rw [congrFun kV1 x]; ring
    · rw [congrFun kV2 x]; ring
  -- Assemble continuity
  have cGu : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * F (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Ioo s₀ s₁ ×ˢ Ici 0) := (cq'.mul (continuousOn_const (c := ν))).mul cF0
  have cGu1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * (y.state p.1).lam ρ *
      dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    ((cq'.mul (continuousOn_const (c := ν))).mul cl').mul cF1
  have cGu2 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν * (y.state p.1).lam ρ ^ 2 *
      dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    ((cq'.mul (continuousOn_const (c := ν))).mul (cl'.pow 2)).mul cF2
  have cGv : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * (T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
      (y.state p.1).Theta ρ) + (y.state p.1).Wh) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    (cq'.mul (cT0.sub cΘ')).add cWh'
  have cGv1 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * (y.state p.1).lam ρ *
      dSpace T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    (cq'.mul cl').mul cT1
  have cGv2 : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * (y.state p.1).lam ρ ^ 2 *
      dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    (cq'.mul (cl'.pow 2)).mul cT2
  have cX0 : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    cχ0.comp_continuousOn cArg
  have cX1 : ContinuousOn (fun p : ℝ × ℝ => deriv χ ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    cχ1.comp_continuousOn cArg
  have cX2 : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv χ) ((y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Ici 0) :=
    cχ2.comp_continuousOn cArg
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun s hs => ?_⟩
  · exact (cX0.mul (cGu.sub cf0)).congr fun p _ => rfl
  · exact (((cl'.mul cX1).mul (cGu.sub cf0)).add (cX0.mul (cGu1.sub cf1))).congr
      fun p hp => (hder p.1 hp.1 p.2).1
  · exact (((((cl'.pow 2).mul cX2).mul (cGu.sub cf0)).add
      (((continuousOn_const (c := (2 : ℝ))).mul cl').mul cX1 |>.mul (cGu1.sub cf1))).add
      (cX0.mul (cGu2.sub cf2))).congr fun p hp => (hder p.1 hp.1 p.2).2.1
  · refine (cX0.mul (cGv.sub cw0)).congr fun p _ => ?_
    unfold ChartState.cutVv ChartState.rawZv
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, ChartTraj.state]
    ring
  · exact (((cl'.mul cX1).mul (cGv.sub cw0)).add (cX0.mul (cGv1.sub cw1))).congr
      fun p hp => (hder p.1 hp.1 p.2).2.2.1
  · exact (((((cl'.pow 2).mul cX2).mul (cGv.sub cw0)).add
      (((continuousOn_const (c := (2 : ℝ))).mul cl').mul cX1 |>.mul (cGv1.sub cw1))).add
      (cX0.mul (cGv2.sub cw2))).congr fun p hp => (hder p.1 hp.1 p.2).2.2.2
  · have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
    refine ⟨4 * |R| / (y.state s).lam ρ, ?_⟩
    have hcl : ContinuousAt (fun t => (y.state t).lam ρ) s := (hd s hs).2.1.continuousAt
    filter_upwards [hcl.eventually (lt_mem_nhds (show (y.state s).lam ρ / 2 < (y.state s).lam ρ by linarith)),
      isOpen_Ioo.mem_nhds hs] with t ht htI x hx
    have hx' : 2 * |R| < (y.state t).lam ρ * x := by
      rw [div_lt_iff₀ hl0] at hx
      have hx0 : 0 < x := by
        by_contra h0
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hl0.le
        linarith [abs_nonneg R]
      have := mul_lt_mul_of_pos_right ht hx0
      linarith
    have h0 : χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx'] with Y hY
      exact hχ.2.2.2.2 Y ((by linarith [le_abs_self R] : 2 * R ≤ 2 * |R|).trans (hY.le.trans (le_abs_self Y)))
    have z0 : χ ((y.state t).lam ρ * x) = 0 := h0.self_of_nhds
    have h1' : deriv χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => 0 :=
      h0.deriv.trans (Eventually.of_forall fun Y => deriv_const Y 0)
    have z1 : deriv χ ((y.state t).lam ρ * x) = 0 := h1'.self_of_nhds
    have z2 : deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by rw [h1'.deriv_eq, deriv_const]
    have hd_t := hder t htI x
    have vu0 : (y.state t).cutVu ν ρ χ F x = 0 := by show χ ((y.state t).lam ρ * x) * _ = 0; rw [z0, zero_mul]
    have vv0 : (y.state t).cutVv ν ρ χ T x = 0 := by show χ ((y.state t).lam ρ * x) * _ = 0; rw [z0, zero_mul]
    refine ⟨⟨vu0, ?_, ?_⟩, vv0, ?_, ?_⟩
    · rw [hd_t.1, z0, z1]; ring
    · rw [hd_t.2.1, z0, z1, z2]; ring
    · rw [hd_t.2.2.1, z0, z1]; ring
    · rw [hd_t.2.2.2, z0, z1, z2]; ring

end ThermoBlowup.Dyn.Final.D
