/-
# The cold-region boundary problem: existence, uniqueness and the bounds

This file proves the existence-and-uniqueness part of Theorem `coldregv3:theorem` together with
the estimates `coldregv3:fuel`, `coldregv3:temperature` and `coldregv3:I`, by the contraction
argument of Step 3 of the paper:

> For every sufficiently large `β` the boundary problem
> `νU'' - aξU' + (μ - e^w)U = 0`, `w'' - aξw' + βe^wU - 2a = 0` on `[0, ℓ]`,
> `U(0) = 1`, `U'(0) = w'(0) = 0`, `w(ℓ) = θ`,
> has exactly one solution in the class `w = w_θ + φ`, `0 ≤ φ ≤ 1`; `U > 0`, and
> `0 ≤ χ ≤ Cq`, `0 ≤ ψ ≤ CP²q B`, `0 ≤ φ ≤ Cβq`, `w' = W' - I`, `0 ≤ I ≤ CβP²q B`,
> with `B(ξ) = P⁻¹e^{-P(ℓ-ξ)/8} + P⁻²`.

The theorem is proved in an abstract form (`cold_bvp`): the inputs are the Kummer solution `U_K`
on `[0, ℓ]` and the two kernel estimates of Step 2 (`coldregv3:local-kernel`, for `j = 2` and
`j = 0`), with an explicit constant `C_B`, together with two explicit smallness conditions. In
the paper's regime `e^θ/P² = νq ≤ Cβ⁻⁶`, so both smallness conditions hold for large `β`.

The fuel solutions for the trial temperatures come from the linear ODE existence theorem
(`LinearODE.lean`), and the fixed point from Mathlib's Banach fixed point theorem in
`C([0, ℓ])`.
-/
import ThermoBlowup.ColdRegion
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The kernel profile `B` -/

/-- `B(ξ) = P⁻¹ e^{-P(ℓ-ξ)/8} + P⁻²`. -/
noncomputable def kernelB (P ℓ ξ : ℝ) : ℝ := exp (-(P * (ℓ - ξ)) / 8) / P + 1 / P ^ 2

/-- A primitive of `B`. -/
noncomputable def kernelBint (P ℓ ξ : ℝ) : ℝ := 8 / P ^ 2 * exp (-(P * (ℓ - ξ)) / 8) + ξ / P ^ 2

lemma kernelB_pos {P ℓ ξ : ℝ} (hP : 0 < P) : 0 < kernelB P ℓ ξ := by unfold kernelB; positivity

lemma continuous_kernelB (P ℓ : ℝ) : Continuous (kernelB P ℓ) := by unfold kernelB; fun_prop

lemma hasDerivAt_kernelBint {P ℓ : ℝ} (hP : 0 < P) (ξ : ℝ) :
    HasDerivAt (kernelBint P ℓ) (kernelB P ℓ ξ) ξ := by
  have h1 := ((((hasDerivAt_id' ξ).const_sub ℓ).const_mul P).fun_neg.div_const 8).exp.const_mul
    (8 / P ^ 2)
  have h2 := (hasDerivAt_id' ξ).div_const (P ^ 2)
  refine (h1.fun_add h2).congr_deriv ?_
  unfold kernelB
  field_simp

/-- `∫_s^t B ≤ 9/P²` for `s ≤ t ≤ ℓ`, `t - s ≤ 1`, in primitive form. -/
lemma kernelBint_sub_le {P ℓ s t : ℝ} (hP : 0 < P) (htℓ : t ≤ ℓ) (h1 : t - s ≤ 1) :
    kernelBint P ℓ t - kernelBint P ℓ s ≤ 9 / P ^ 2 := by
  unfold kernelBint
  have he : exp (-(P * (ℓ - t)) / 8) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have he' : 0 ≤ exp (-(P * (ℓ - s)) / 8) := (exp_pos _).le
  have hP2 : 0 < P ^ 2 := by positivity
  have e1 : 8 / P ^ 2 * exp (-(P * (ℓ - t)) / 8) ≤ 8 / P ^ 2 :=
    mul_le_of_le_one_right (by positivity) he
  have e2 : 0 ≤ 8 / P ^ 2 * exp (-(P * (ℓ - s)) / 8) := by positivity
  have e3 : t / P ^ 2 - s / P ^ 2 ≤ 1 / P ^ 2 := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right h1 hP2.le
  have e4 : 8 / P ^ 2 + 1 / P ^ 2 = 9 / P ^ 2 := by ring
  linarith

/-! ### `W'`, `W` and the depth -/

lemma continuous_Wd (a : ℝ) : Continuous (Wd a) := by
  unfold Wd
  have : Continuous fun ξ => ∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / 2) :=
    intervalIntegral.continuous_primitive (fun _ _ => (by fun_prop : Continuous fun t : ℝ =>
      exp (-(a * t ^ 2) / 2)).intervalIntegrable _ _) 0
  fun_prop

/-- `W'' = aξW' + 2a`. -/
lemma hasDerivAt_Wd (a ξ : ℝ) : HasDerivAt (Wd a) (a * ξ * Wd a ξ + 2 * a) ξ := by
  have hG := ((by fun_prop : Continuous fun t : ℝ => exp (-(a * t ^ 2) / 2)).integral_hasStrictDerivAt
    0 ξ).hasDerivAt
  have hE : HasDerivAt (fun ξ => exp (a * ξ ^ 2 / 2)) (exp (a * ξ ^ 2 / 2) * (a * (2 * ξ) / 2)) ξ :=
    (((hasDerivAt_pow 2 ξ).const_mul a).div_const 2).exp |>.congr_deriv (by push_cast; ring)
  have h := (hE.const_mul (2 * a)).fun_mul hG
  have he : exp (a * ξ ^ 2 / 2) * exp (-(a * ξ ^ 2) / 2) = 1 := by
    rw [← exp_add]; ring_nf; simp
  refine h.congr_deriv ?_
  unfold Wd
  linear_combination (2 * a) * he

lemma Wd_nonneg {a ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 ≤ ξ) : 0 ≤ Wd a ξ := by
  unfold Wd
  have : 0 ≤ ∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / 2) :=
    intervalIntegral.integral_nonneg hξ (fun t _ => (exp_pos _).le)
  positivity

lemma Wd_zero (a : ℝ) : Wd a 0 = 0 := by simp [Wd]

/-- A primitive `W(ξ) = ∫₀^ξ W'`. -/
noncomputable def Wint (a ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, Wd a s

lemma hasDerivAt_Wint (a ξ : ℝ) : HasDerivAt (Wint a) (Wd a ξ) ξ :=
  ((continuous_Wd a).integral_hasStrictDerivAt 0 ξ).hasDerivAt

/-- The depth `d(ξ) = W(ℓ) - W(ξ) = θ - w_θ(ξ)`. -/
noncomputable def depth (a ℓ ξ : ℝ) : ℝ := Wint a ℓ - Wint a ξ

lemma continuous_depth (a ℓ : ℝ) : Continuous (depth a ℓ) := by
  unfold depth
  have : Continuous (Wint a) := continuous_iff_continuousAt.mpr fun ξ =>
    (hasDerivAt_Wint a ξ).continuousAt
  fun_prop

lemma hasDerivAt_depth (a ℓ ξ : ℝ) : HasDerivAt (depth a ℓ) (-Wd a ξ) ξ :=
  ((hasDerivAt_Wint a ξ).const_sub (Wint a ℓ))

lemma depth_nonneg {a ℓ ξ : ℝ} (ha : 0 ≤ a) (hξ : ξ ∈ Icc 0 ℓ) : 0 ≤ depth a ℓ ξ := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hξ.2
    (fun t _ => hasDerivAt_const t 0) (fun t _ => hasDerivAt_Wint a t)
    (fun t ht => Wd_nonneg ha (hξ.1.trans ht.1))
  unfold depth
  linarith

lemma depth_self (a ℓ : ℝ) : depth a ℓ ℓ = 0 := sub_self _

/-! ### Fuel solutions -/

/-- A solution of the fuel initial value problem `νU'' - aξU' + (μ - E)U = 0`, `U(0) = 1`,
`U'(0) = 0`, on all of `ℝ`. -/
structure FuelSol (ν a μ : ℝ) (E U U' : ℝ → ℝ) : Prop where
  hU : ∀ ξ, HasDerivAt U (U' ξ) ξ
  hU' : ∀ ξ, HasDerivAt U' ((a * ξ * U' ξ - (μ - E ξ) * U ξ) / ν) ξ
  init : U 0 = 1
  init' : U' 0 = 0

/-- Fuel solutions exist for every continuous potential. -/
lemma exists_fuelSol {ν a μ : ℝ} (hν : 0 < ν) {E : ℝ → ℝ} (hE : Continuous E) :
    ∃ U U' : ℝ → ℝ, FuelSol ν a μ E U U' := by
  obtain ⟨y, y', h0, h0', hy⟩ := exists_secondOrder (p := fun t => a * t / ν)
    (q := fun t => -(μ - E t) / ν) (r := fun _ => 0) (by fun_prop) (by fun_prop)
    continuous_const 0 1 0
  refine ⟨y, y', fun ξ => (hy ξ).1, fun ξ => (hy ξ).2.congr_deriv ?_, h0, h0'⟩
  field_simp
  ring

/-- **Uniqueness** for the fuel initial value problem on `[0, ℓ]`. -/
lemma fuel_unique {ν a μ ℓ : ℝ} (hν : 0 < ν) (hℓ : 0 ≤ ℓ) {E U₁ U₁' U₂ U₂' : ℝ → ℝ}
    (hE : ContinuousOn E (Icc 0 ℓ))
    (h₁ : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt U₁ (U₁' ξ) ξ)
    (h₁' : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt U₁' ((a * ξ * U₁' ξ - (μ - E ξ) * U₁ ξ) / ν) ξ)
    (h₂ : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt U₂ (U₂' ξ) ξ)
    (h₂' : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt U₂' ((a * ξ * U₂' ξ - (μ - E ξ) * U₂ ξ) / ν) ξ)
    (h0 : U₁ 0 = U₂ 0) (h0' : U₁' 0 = U₂' 0) : ∀ ξ ∈ Icc 0 ℓ, U₁ ξ = U₂ ξ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := ℓ)).bddAbove_image
    (continuousOn_const.sub hE).abs
  set M₁ := max M 0 with hM₁
  have hMb : ∀ ξ ∈ Icc 0 ℓ, |μ - E ξ| ≤ M₁ := fun ξ hξ =>
    (hM (mem_image_of_mem _ hξ)).trans (le_max_left _ _)
  have hM0 : 0 ≤ M₁ := le_max_right _ _
  set C := 1 + (2 * |a| * ℓ + 2 * M₁) / ν with hC
  have hC0 : 0 < C := by positivity
  intro X hX
  set D := fun ξ => U₁ ξ - U₂ ξ with hD
  set D' := fun ξ => U₁' ξ - U₂' ξ with hD'
  have h := gronwall_affine (E := fun x => D x ^ 2 + D' x ^ 2)
    (E' := fun x => 2 * D x * D' x + 2 * D' x * ((a * x * D' x - (μ - E x) * D x) / ν))
    (B := 0) hC0 hX.1
    (fun x hx => by
      have hxℓ : x ∈ Icc 0 ℓ := ⟨hx.1, hx.2.trans hX.2⟩
      have h1 : HasDerivAt D (D' x) x := (h₁ x hxℓ).fun_sub (h₂ x hxℓ)
      have h2 : HasDerivAt D' ((a * x * D' x - (μ - E x) * D x) / ν) x := by
        refine ((h₁' x hxℓ).fun_sub (h₂' x hxℓ)).congr_deriv ?_
        simp only [hD, hD']; ring
      refine ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by
      have hxℓ : x ∈ Icc 0 ℓ := ⟨hx.1, hx.2.trans hX.2⟩
      have hm := hMb x hxℓ
      have hx0 := hx.1
      have hxl : x ≤ ℓ := hx.2.trans hX.2
      have k1 : 2 * D x * D' x ≤ D x ^ 2 + D' x ^ 2 := by nlinarith [sq_nonneg (D x - D' x)]
      have k2 : 2 * D' x * (a * x * D' x) ≤ 2 * |a| * ℓ * (D x ^ 2 + D' x ^ 2) := by
        have : a * x ≤ |a| * ℓ := (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg hx0]; exact mul_le_mul_of_nonneg_left hxl (abs_nonneg _))
        have h1 : a * x * D' x ^ 2 ≤ |a| * ℓ * D' x ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        have h2 : 0 ≤ |a| * ℓ * D x ^ 2 := by positivity
        have e : 2 * D' x * (a * x * D' x) = 2 * (a * x * D' x ^ 2) := by ring
        rw [e]; nlinarith
      have k3 : -(2 * D' x * ((μ - E x) * D x)) ≤ M₁ * (D x ^ 2 + D' x ^ 2) := by
        have h1 : |2 * D' x * ((μ - E x) * D x)| ≤ M₁ * (D x ^ 2 + D' x ^ 2) := by
          rw [show 2 * D' x * ((μ - E x) * D x) = (μ - E x) * (2 * D x * D' x) by ring, abs_mul]
          have h2 : |2 * D x * D' x| ≤ D x ^ 2 + D' x ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (D x + D' x), sq_nonneg (D x - D' x)]
          exact mul_le_mul hm h2 (abs_nonneg _) hM0
        linarith [neg_abs_le (2 * D' x * ((μ - E x) * D x))]
      have e : 2 * D x * D' x + 2 * D' x * ((a * x * D' x - (μ - E x) * D x) / ν) =
          2 * D x * D' x + (2 * D' x * (a * x * D' x) - 2 * D' x * ((μ - E x) * D x)) / ν := by
        field_simp
      rw [e, hC]
      have hν' : (2 * D' x * (a * x * D' x) - 2 * D' x * ((μ - E x) * D x)) / ν ≤
          (2 * |a| * ℓ + M₁) * (D x ^ 2 + D' x ^ 2) / ν := by
        apply div_le_div_of_nonneg_right _ hν.le; nlinarith
      have hE0 : 0 ≤ D x ^ 2 + D' x ^ 2 := by positivity
      have h3 : (2 * |a| * ℓ + M₁) * (D x ^ 2 + D' x ^ 2) / ν ≤
          (2 * |a| * ℓ + 2 * M₁) / ν * (D x ^ 2 + D' x ^ 2) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hν.le
        nlinarith
      nlinarith)
  simp only [hD, hD', h0, h0', sub_self, zero_div, add_zero] at h
  norm_num at h
  have : (U₁ X - U₂ X) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (U₁' X - U₂' X)]
  have : U₁ X - U₂ X = 0 := by nlinarith [sq_nonneg (U₁ X - U₂ X)]
  linarith

/-- The weighted Wronskian of two fuel solutions with potentials `E₁`, `E₂`:
`(m(U₂U₁' - U₂'U₁))' = m(E₁ - E₂)U₁U₂/ν`. -/
lemma hasDerivAt_pair_wronskian {ν a μ ξ : ℝ} (hν : 0 < ν) {E₁ E₂ U₁ U₁' U₂ U₂' : ℝ → ℝ}
    (h₁ : HasDerivAt U₁ (U₁' ξ) ξ) (h₁' : HasDerivAt U₁' ((a * ξ * U₁' ξ - (μ - E₁ ξ) * U₁ ξ) / ν) ξ)
    (h₂ : HasDerivAt U₂ (U₂' ξ) ξ) (h₂' : HasDerivAt U₂' ((a * ξ * U₂' ξ - (μ - E₂ ξ) * U₂ ξ) / ν) ξ) :
    HasDerivAt (fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)) * (U₂ ξ * U₁' ξ - U₂' ξ * U₁ ξ))
      (exp (-(a * ξ ^ 2) / (2 * ν)) * (E₁ ξ - E₂ ξ) * U₁ ξ * U₂ ξ / ν) ξ := by
  have hm : HasDerivAt (fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)))
      (exp (-(a * ξ ^ 2) / (2 * ν)) * (-(a * (2 * ξ)) / (2 * ν))) ξ := by
    have h := ((((hasDerivAt_pow 2 ξ).const_mul a).fun_neg).div_const (2 * ν)).exp
    refine h.congr_deriv ?_
    push_cast; ring
  have h := hm.fun_mul ((h₂.fun_mul h₁').fun_sub (h₂'.fun_mul h₁))
  refine h.congr_deriv ?_
  field_simp
  ring

/-! ### The data of the problem and the fuel estimates -/

/-- The inputs of the cold-region problem on `[0, ℓ]`: the Kummer solution `U_K`, positive and at
most `1`, and the kernel estimates `coldregv3:local-kernel` for `j = 2` (with `d_* = ν`) and for
`j = 0` (with `d_* = 1`), with the factor `e^{-d}` and a constant `C_B`. -/
structure ColdData (ν a μ ℓ P CB : ℝ) (UK UK' : ℝ → ℝ) : Prop where
  hν : 0 < ν
  ha : 0 < a
  hℓ : 0 < ℓ
  hℓ1 : ℓ ≤ 1
  hP : 0 < P
  hCB : 0 ≤ CB
  hUK : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK (UK' ξ) ξ
  hUK' : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ
  init : UK 0 = 1
  init' : UK' 0 = 0
  pos : ∀ ξ ∈ Icc 0 ℓ, 0 < UK ξ
  le_one : ∀ ξ ∈ Icc 0 ℓ, UK ξ ≤ 1
  kernel2 : ∀ ξ ∈ Icc 0 ℓ, ∫ t in (0 : ℝ)..ξ,
    (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t) ≤
      CB * kernelB P ℓ ξ
  kernel0 : ∀ ξ ∈ Icc 0 ℓ, ∫ t in (0 : ℝ)..ξ,
    exp (a * (ξ ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t) ≤ CB * kernelB P ℓ ξ

namespace ColdData

variable {ν a μ ℓ P CB : ℝ} {UK UK' : ℝ → ℝ}

lemma continuousOn_UK (hD : ColdData ν a μ ℓ P CB UK UK') : ContinuousOn UK (Icc 0 ℓ) :=
  fun ξ hξ => (hD.hUK ξ hξ).continuousAt.continuousWithinAt

/-- **The weighted integral bound** behind `coldregv3:psi-exact`: if `|F| ≤ G e^{-d}` and
`V₁/U_K`, `V₂/U_K` are nondecreasing, then
`|∫₀^ξ m F V₁V₂/ν| ≤ (G C_B/ν) B(ξ) m(ξ)V₁(ξ)V₂(ξ)`, `m(t) = e^{-at²/(2ν)}`. -/
lemma wronskian_bound (hD : ColdData ν a μ ℓ P CB UK UK') {F V₁ V₂ : ℝ → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hF : ContinuousOn F (Icc 0 ℓ)) (hV₁ : ContinuousOn V₁ (Icc 0 ℓ))
    (hV₂ : ContinuousOn V₂ (Icc 0 ℓ)) (hFb : ∀ t ∈ Icc 0 ℓ, |F t| ≤ G * exp (-depth a ℓ t))
    (hV₁pos : ∀ t ∈ Icc 0 ℓ, 0 < V₁ t) (hV₂pos : ∀ t ∈ Icc 0 ℓ, 0 < V₂ t)
    (hV₁r : MonotoneOn (fun t => V₁ t / UK t) (Icc 0 ℓ))
    (hV₂r : MonotoneOn (fun t => V₂ t / UK t) (Icc 0 ℓ)) {ξ : ℝ} (hξ : ξ ∈ Icc 0 ℓ) :
    |∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / (2 * ν)) * F t * V₁ t * V₂ t / ν| ≤
      G * CB / ν * kernelB P ℓ ξ * (exp (-(a * ξ ^ 2) / (2 * ν)) * V₁ ξ * V₂ ξ) := by
  have hν := hD.hν
  have hsub : Icc 0 ξ ⊆ Icc 0 ℓ := Icc_subset_Icc le_rfl hξ.2
  set c := exp (-(a * ξ ^ 2) / (2 * ν)) * V₁ ξ * V₂ ξ with hc
  have hc0 : 0 < c := mul_pos (mul_pos (exp_pos _) (hV₁pos ξ hξ)) (hV₂pos ξ hξ)
  have hKξ := hD.pos ξ hξ
  set k := fun t => (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t)
    with hk
  have hcontK : ContinuousOn k (Icc 0 ξ) := by
    simp only [hk]
    have h1 : ContinuousOn (fun t => UK t / UK ξ) (Icc 0 ξ) :=
      (hD.continuousOn_UK.mono hsub).div_const _
    have h2 : Continuous fun t => exp (-depth a ℓ t) := (continuous_depth a ℓ).neg.rexp
    exact ((h1.pow 2).mul (by fun_prop)).mul h2.continuousOn
  have hcontL : ContinuousOn (fun t => exp (-(a * t ^ 2) / (2 * ν)) * F t * V₁ t * V₂ t / ν)
      (Icc 0 ξ) := by
    have h0 : ContinuousOn (fun t : ℝ => exp (-(a * t ^ 2) / (2 * ν))) (Icc 0 ξ) := by fun_prop
    exact (((h0.mul (hF.mono hsub)).mul (hV₁.mono hsub)).mul (hV₂.mono hsub)).div_const ν
  have hint1 := hcontL.abs.intervalIntegrable_of_Icc (μ := volume) hξ.1
  have hint2 : IntervalIntegrable (fun t => G / ν * c * k t) volume 0 ξ :=
    (continuousOn_const.mul hcontK).intervalIntegrable_of_Icc hξ.1
  have hpt : ∀ t ∈ Icc 0 ξ, |exp (-(a * t ^ 2) / (2 * ν)) * F t * V₁ t * V₂ t / ν| ≤
      G / ν * c * k t := by
    intro t ht
    have htℓ := hsub ht
    have hKt := hD.pos t htℓ
    have hm : exp (-(a * t ^ 2) / (2 * ν)) =
        exp (-(a * ξ ^ 2) / (2 * ν)) * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) := by
      rw [← exp_add]; ring_nf
    have hv : ∀ V : ℝ → ℝ, MonotoneOn (fun t => V t / UK t) (Icc 0 ℓ) → V t ≤ V ξ * (UK t / UK ξ) :=
      fun V hV => by
        have h := hV htℓ hξ ht.2
        simp only at h
        rw [div_le_div_iff₀ hKt hKξ] at h
        rw [mul_div_assoc', le_div_iff₀ hKξ]
        linarith
    have h1 := hv V₁ hV₁r
    have h2 := hv V₂ hV₂r
    have hF' := hFb t htℓ
    have hV1t := hV₁pos t htℓ
    have hV2t := hV₂pos t htℓ
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hV1t,
      abs_of_pos hV2t, abs_of_pos hν]
    calc exp (-(a * t ^ 2) / (2 * ν)) * |F t| * V₁ t * V₂ t / ν ≤
        exp (-(a * t ^ 2) / (2 * ν)) * (G * exp (-depth a ℓ t)) * (V₁ ξ * (UK t / UK ξ)) *
          (V₂ ξ * (UK t / UK ξ)) / ν := by
          apply div_le_div_of_nonneg_right _ hν.le
          have p1 : 0 ≤ exp (-(a * t ^ 2) / (2 * ν)) * (G * exp (-depth a ℓ t)) :=
            mul_nonneg (exp_pos _).le (mul_nonneg hG (exp_pos _).le)
          have p2 : 0 ≤ exp (-(a * t ^ 2) / (2 * ν)) * (G * exp (-depth a ℓ t)) *
              (V₁ ξ * (UK t / UK ξ)) :=
            mul_nonneg p1 (mul_nonneg (hV₁pos ξ hξ).le (div_nonneg hKt.le hKξ.le))
          apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hF' (exp_pos _).le) h1
            hV1t.le p1) h2 hV2t.le p2
      _ = G / ν * c * k t := by
          rw [hm, hc, hk]; field_simp
  calc |∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / (2 * ν)) * F t * V₁ t * V₂ t / ν| ≤
      ∫ t in (0 : ℝ)..ξ, |exp (-(a * t ^ 2) / (2 * ν)) * F t * V₁ t * V₂ t / ν| :=
        intervalIntegral.abs_integral_le_integral_abs hξ.1
    _ ≤ ∫ t in (0 : ℝ)..ξ, G / ν * c * k t := intervalIntegral.integral_mono_on hξ.1 hint1 hint2 hpt
    _ = G / ν * c * ∫ t in (0 : ℝ)..ξ, k t := intervalIntegral.integral_const_mul _ _
    _ ≤ G / ν * c * (CB * kernelB P ℓ ξ) :=
        mul_le_mul_of_nonneg_left (hD.kernel2 ξ hξ) (by positivity)
    _ = G * CB / ν * kernelB P ℓ ξ * c := by ring

/-- **The fuel estimates** (Step 3): a fuel solution whose potential satisfies
`0 ≤ E ≤ Λ e^{-d}` on `[0, ℓ]` has `U ≥ U_K > 0`, `U/U_K` nondecreasing,
`0 ≤ ψ ≤ (ΛC_B/ν) B` and `0 ≤ χ = log(U/U_K) ≤ 9ΛC_B/(νP²)`. -/
theorem fuel_bounds (hD : ColdData ν a μ ℓ P CB UK UK') {Λ : ℝ} (hΛ : 0 ≤ Λ) {E U U' : ℝ → ℝ}
    (hE : Continuous E) (hE0 : ∀ ξ ∈ Icc 0 ℓ, 0 ≤ E ξ)
    (hEb : ∀ ξ ∈ Icc 0 ℓ, E ξ ≤ Λ * exp (-depth a ℓ ξ)) (hU : FuelSol ν a μ E U U') :
    (∀ ξ ∈ Icc 0 ℓ, 0 < U ξ ∧ UK ξ ≤ U ξ) ∧
    MonotoneOn (fun ξ => U ξ / UK ξ) (Icc 0 ℓ) ∧
    (∀ ξ ∈ Icc 0 ℓ, 0 ≤ U' ξ / U ξ - UK' ξ / UK ξ ∧
        U' ξ / U ξ - UK' ξ / UK ξ ≤ Λ * CB / ν * kernelB P ℓ ξ) ∧
    (∀ ξ ∈ Icc 0 ℓ, 0 ≤ log (U ξ / UK ξ) ∧ log (U ξ / UK ξ) ≤ 9 * Λ * CB / (ν * P ^ 2)) := by
  have hν := hD.hν
  obtain ⟨hfc, hid⟩ := fuel_comparison hν hE.continuousOn hE0 hD.hUK hD.hUK' hD.init hD.init'
    hD.pos (fun ξ _ => hU.hU ξ) (fun ξ _ => hU.hU' ξ) hU.init hU.init'
  have hcU : ContinuousOn U (Icc 0 ℓ) := fun ξ _ => (hU.hU ξ).continuousAt.continuousWithinAt
  -- monotonicity of `U/U_K`
  have hmono : MonotoneOn (fun ξ => U ξ / UK ξ) (Icc 0 ℓ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ℓ)
    · exact hcU.div hD.continuousOn_UK fun ξ hξ => (hD.pos ξ hξ).ne'
    · intro ξ hξ
      rw [interior_Icc] at hξ
      exact ((hU.hU ξ).div (hD.hUK ξ (Ioo_subset_Icc_self hξ))
        (hD.pos ξ (Ioo_subset_Icc_self hξ)).ne').differentiableAt.differentiableWithinAt
    · intro ξ hξ
      rw [interior_Icc] at hξ
      have hξ' := Ioo_subset_Icc_self hξ
      have hd : HasDerivAt (fun ξ => U ξ / UK ξ) ((U' ξ * UK ξ - U ξ * UK' ξ) / UK ξ ^ 2) ξ :=
        (hU.hU ξ).div (hD.hUK ξ hξ') (hD.pos ξ hξ').ne'
      rw [hd.deriv]
      obtain ⟨hUp, -, hψ⟩ := hfc ξ hξ'
      have hK := hD.pos ξ hξ'
      have e : (U' ξ * UK ξ - U ξ * UK' ξ) / UK ξ ^ 2 =
          U ξ / UK ξ * (U' ξ / U ξ - UK' ξ / UK ξ) := by field_simp
      rw [e]; positivity
  refine ⟨fun ξ hξ => ⟨(hfc ξ hξ).1, (hfc ξ hξ).2.1⟩, hmono, ?_, ?_⟩
  · intro ξ hξ
    refine ⟨(hfc ξ hξ).2.2, ?_⟩
    obtain ⟨hUp, -, -⟩ := hfc ξ hξ
    have hK := hD.pos ξ hξ
    have hb := hD.wronskian_bound hΛ hE.continuousOn hD.continuousOn_UK hcU
      (fun t ht => by rw [abs_of_nonneg (hE0 t ht)]; exact hEb t ht) hD.pos
      (fun t ht => (hfc t ht).1)
      (by
        intro x hx y hy hxy
        simp only [div_self (hD.pos x hx).ne', div_self (hD.pos y hy).ne', le_refl])
      hmono hξ
    rw [← hid ξ hξ] at hb
    have hm := exp_pos (-(a * ξ ^ 2) / (2 * ν))
    have e : U' ξ / U ξ - UK' ξ / UK ξ = exp (-(a * ξ ^ 2) / (2 * ν)) *
        (UK ξ * U' ξ - UK' ξ * U ξ) / (exp (-(a * ξ ^ 2) / (2 * ν)) * UK ξ * U ξ) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    exact (le_abs_self _).trans hb
  · -- integrate `ψ`
    intro ξ hξ
    have hlog : ∀ t ∈ Icc 0 ξ, HasDerivAt (fun t => log (U t) - log (UK t))
        (U' t / U t - UK' t / UK t) t := by
      intro t ht
      have htℓ : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans hξ.2⟩
      exact ((hU.hU t).log (hfc t htℓ).1.ne').sub ((hD.hUK t htℓ).log (hD.pos t htℓ).ne')
    have hψb : ∀ t ∈ Icc 0 ξ, 0 ≤ U' t / U t - UK' t / UK t ∧
        U' t / U t - UK' t / UK t ≤ Λ * CB / ν * kernelB P ℓ t := by
      intro t ht
      have htℓ : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans hξ.2⟩
      refine ⟨(hfc t htℓ).2.2, ?_⟩
      -- same as above
      obtain ⟨hUp, -, -⟩ := hfc t htℓ
      have hK := hD.pos t htℓ
      have hb := hD.wronskian_bound hΛ hE.continuousOn hD.continuousOn_UK hcU
        (fun s hs => by rw [abs_of_nonneg (hE0 s hs)]; exact hEb s hs) hD.pos
        (fun s hs => (hfc s hs).1)
        (by
          intro x hx y hy hxy
          simp only [div_self (hD.pos x hx).ne', div_self (hD.pos y hy).ne', le_refl])
        hmono htℓ
      rw [← hid t htℓ] at hb
      have hm := exp_pos (-(a * t ^ 2) / (2 * ν))
      have e : U' t / U t - UK' t / UK t = exp (-(a * t ^ 2) / (2 * ν)) *
          (UK t * U' t - UK' t * U t) / (exp (-(a * t ^ 2) / (2 * ν)) * UK t * U t) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      exact (le_abs_self _).trans hb
    have h0 : log (U 0) - log (UK 0) = 0 := by rw [hU.init, hD.init]; simp
    have hlow := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hξ.1
      (fun t _ => hasDerivAt_const t 0) hlog (fun t ht => (hψb t ht).1)
    have hup := sub_le_sub_of_hasDerivAt_le hξ.1 hlog
      (fun t _ => (hasDerivAt_kernelBint hD.hP t).const_mul (Λ * CB / ν))
      (fun t ht => (hψb t ht).2)
    have hB := kernelBint_sub_le (ℓ := ℓ) (s := 0) (t := ξ) hD.hP hξ.2
      (by linarith [hξ.1, hξ.2, hD.hℓ1])
    simp only [h0, sub_zero, sub_self] at hlow hup
    rw [log_div (hfc ξ hξ).1.ne' (hD.pos ξ hξ).ne']
    refine ⟨hlow, ?_⟩
    have : Λ * CB / ν * (kernelBint P ℓ ξ - kernelBint P ℓ 0) ≤ Λ * CB / ν * (9 / P ^ 2) :=
      mul_le_mul_of_nonneg_left hB (by have := hD.hCB; positivity)
    have e : Λ * CB / ν * (9 / P ^ 2) = 9 * Λ * CB / (ν * P ^ 2) := by field_simp
    linarith

/-- **Lipschitz dependence of the fuel on the potential**: if `|E₁ - E₂| ≤ Λδ e^{-d}`, then
`|log U₁ - log U₂| ≤ 9ΛC_Bδ/(νP²)` on `[0, ℓ]`. -/
theorem fuel_diff (hD : ColdData ν a μ ℓ P CB UK UK') {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ)
    {E₁ E₂ U₁ U₁' U₂ U₂' : ℝ → ℝ} (hE₁ : Continuous E₁) (hE₂ : Continuous E₂)
    (hE₁0 : ∀ ξ ∈ Icc 0 ℓ, 0 ≤ E₁ ξ) (hE₂0 : ∀ ξ ∈ Icc 0 ℓ, 0 ≤ E₂ ξ)
    (hE₁b : ∀ ξ ∈ Icc 0 ℓ, E₁ ξ ≤ Λ * exp (-depth a ℓ ξ))
    (hE₂b : ∀ ξ ∈ Icc 0 ℓ, E₂ ξ ≤ Λ * exp (-depth a ℓ ξ))
    (hE12 : ∀ ξ ∈ Icc 0 ℓ, |E₁ ξ - E₂ ξ| ≤ Λ * δ * exp (-depth a ℓ ξ))
    (hU₁ : FuelSol ν a μ E₁ U₁ U₁') (hU₂ : FuelSol ν a μ E₂ U₂ U₂') :
    ∀ ξ ∈ Icc 0 ℓ, |log (U₁ ξ) - log (U₂ ξ)| ≤ 9 * Λ * CB / (ν * P ^ 2) * δ := by
  have hν := hD.hν
  obtain ⟨hp₁, hm₁, -, -⟩ := hD.fuel_bounds hΛ hE₁ hE₁0 hE₁b hU₁
  obtain ⟨hp₂, hm₂, -, -⟩ := hD.fuel_bounds hΛ hE₂ hE₂0 hE₂b hU₂
  have hc₁ : ContinuousOn U₁ (Icc 0 ℓ) := fun ξ _ => (hU₁.hU ξ).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn U₂ (Icc 0 ℓ) := fun ξ _ => (hU₂.hU ξ).continuousAt.continuousWithinAt
  -- the derivative of `log U₁ - log U₂` is `W/(m U₁ U₂)`, with `W = ∫ m(E₁-E₂)U₁U₂/ν`
  have hW : ∀ ξ ∈ Icc 0 ℓ, exp (-(a * ξ ^ 2) / (2 * ν)) * (U₂ ξ * U₁' ξ - U₂' ξ * U₁ ξ) =
      ∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / (2 * ν)) * (E₁ t - E₂ t) * U₁ t * U₂ t / ν := by
    intro ξ hξ
    have hint : IntervalIntegrable
        (fun t => exp (-(a * t ^ 2) / (2 * ν)) * (E₁ t - E₂ t) * U₁ t * U₂ t / ν) volume 0 ξ := by
      apply ContinuousOn.intervalIntegrable
      have hcU₁ : Continuous U₁ := continuous_iff_continuousAt.mpr fun t => (hU₁.hU t).continuousAt
      have hcU₂ : Continuous U₂ := continuous_iff_continuousAt.mpr fun t => (hU₂.hU t).continuousAt
      exact Continuous.continuousOn (by fun_prop)
    have hFTC := integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_pair_wronskian hν
      (hU₁.hU t) (hU₁.hU' t) (hU₂.hU t) (hU₂.hU' t)) hint
    rw [hFTC, hU₁.init, hU₂.init, hU₁.init', hU₂.init']
    simp
  have hder : ∀ ξ ∈ Icc 0 ℓ, |U₁' ξ / U₁ ξ - U₂' ξ / U₂ ξ| ≤ Λ * δ * CB / ν * kernelB P ℓ ξ := by
    intro ξ hξ
    have hb := hD.wronskian_bound (F := fun t => E₁ t - E₂ t) (G := Λ * δ) (by positivity)
      ((hE₁.sub hE₂).continuousOn) hc₁ hc₂ (fun t ht => hE12 t ht) (fun t ht => (hp₁ t ht).1)
      (fun t ht => (hp₂ t ht).1) hm₁ hm₂ hξ
    rw [← hW ξ hξ] at hb
    have hu1 := (hp₁ ξ hξ).1
    have hu2 := (hp₂ ξ hξ).1
    have hm := exp_pos (-(a * ξ ^ 2) / (2 * ν))
    have e : U₁' ξ / U₁ ξ - U₂' ξ / U₂ ξ = exp (-(a * ξ ^ 2) / (2 * ν)) *
        (U₂ ξ * U₁' ξ - U₂' ξ * U₁ ξ) / (exp (-(a * ξ ^ 2) / (2 * ν)) * U₁ ξ * U₂ ξ) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < exp (-(a * ξ ^ 2) / (2 * ν)) * U₁ ξ * U₂ ξ),
      div_le_iff₀ (by positivity)]
    exact hb
  intro ξ hξ
  have hlog : ∀ t ∈ Icc 0 ξ, HasDerivAt (fun t => log (U₁ t) - log (U₂ t))
      (U₁' t / U₁ t - U₂' t / U₂ t) t := by
    intro t ht
    have htℓ : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans hξ.2⟩
    exact ((hU₁.hU t).log (hp₁ t htℓ).1.ne').sub ((hU₂.hU t).log (hp₂ t htℓ).1.ne')
  have hneg : ∀ t ∈ Icc 0 ξ, HasDerivAt (fun t => -(log (U₁ t) - log (U₂ t)))
      (-(U₁' t / U₁ t - U₂' t / U₂ t)) t := fun t ht => (hlog t ht).neg
  have hK := fun t => (hasDerivAt_kernelBint (ℓ := ℓ) hD.hP t).const_mul (Λ * δ * CB / ν)
  have hup := sub_le_sub_of_hasDerivAt_le hξ.1 hlog (fun t _ => hK t)
    (fun t ht => (le_abs_self _).trans (hder t ⟨ht.1, ht.2.trans hξ.2⟩))
  have hlow := sub_le_sub_of_hasDerivAt_le hξ.1 hneg (fun t _ => hK t)
    (fun t ht => (neg_le_abs _).trans (hder t ⟨ht.1, ht.2.trans hξ.2⟩))
  have h0 : log (U₁ 0) - log (U₂ 0) = 0 := by rw [hU₁.init, hU₂.init]; simp
  simp only [h0, neg_zero, sub_zero] at hup hlow
  have hB := kernelBint_sub_le (ℓ := ℓ) (s := 0) (t := ξ) hD.hP hξ.2
    (by linarith [hξ.1, hξ.2, hD.hℓ1])
  have h1 : Λ * δ * CB / ν * (kernelBint P ℓ ξ - kernelBint P ℓ 0) ≤
      Λ * δ * CB / ν * (9 / P ^ 2) :=
    mul_le_mul_of_nonneg_left hB (by have := hD.hCB; positivity)
  have e : Λ * δ * CB / ν * (9 / P ^ 2) = 9 * Λ * CB / (ν * P ^ 2) * δ := by field_simp
  rw [abs_le]; constructor <;> linarith

end ColdData

/-! ### The temperature operator -/

/-- `I(ξ)/β = e^{aξ²/2} ∫₀^ξ e^{-at²/2} F`. -/
noncomputable def innerI (a : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  exp (a * s ^ 2 / 2) * ∫ t in (0 : ℝ)..s, exp (-(a * t ^ 2) / 2) * F t

/-- The temperature correction `(TF)(ξ) = β ∫_ξ^ℓ I(s)/β ds`. -/
noncomputable def topT (a β ℓ : ℝ) (F : ℝ → ℝ) (ξ : ℝ) : ℝ := β * ∫ s in ξ..ℓ, innerI a F s

section Operator

variable {a β ℓ : ℝ} {F : ℝ → ℝ}

lemma continuous_innerI (hF : Continuous F) : Continuous (innerI a F) := by
  unfold innerI
  have : Continuous fun s => ∫ t in (0 : ℝ)..s, exp (-(a * t ^ 2) / 2) * F t :=
    intervalIntegral.continuous_primitive (fun _ _ => (by fun_prop : Continuous fun t : ℝ =>
      exp (-(a * t ^ 2) / 2) * F t).intervalIntegrable _ _) 0
  fun_prop

lemma hasDerivAt_innerI (hF : Continuous F) (s : ℝ) :
    HasDerivAt (innerI a F) (a * s * innerI a F s + F s) s := by
  have hG := ((by fun_prop : Continuous fun t : ℝ => exp (-(a * t ^ 2) / 2) * F t)
    |>.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hE : HasDerivAt (fun s => exp (a * s ^ 2 / 2)) (exp (a * s ^ 2 / 2) * (a * (2 * s) / 2)) s :=
    (((hasDerivAt_pow 2 s).const_mul a).div_const 2).exp |>.congr_deriv (by push_cast; ring)
  have he : exp (a * s ^ 2 / 2) * exp (-(a * s ^ 2) / 2) = 1 := by
    rw [← exp_add]; ring_nf; simp
  refine (hE.fun_mul hG).congr_deriv ?_
  unfold innerI
  linear_combination (F s) * he

lemma innerI_zero (a : ℝ) (F : ℝ → ℝ) : innerI a F 0 = 0 := by simp [innerI]

lemma hasDerivAt_topT (hF : Continuous F) (ξ : ℝ) :
    HasDerivAt (topT a β ℓ F) (-(β * innerI a F ξ)) ξ := by
  have h1 : (fun ξ => ∫ s in ξ..ℓ, innerI a F s) = fun ξ => -∫ s in ℓ..ξ, innerI a F s := by
    funext ξ; rw [intervalIntegral.integral_symm]
  have h2 := (((continuous_innerI (a := a) hF).integral_hasStrictDerivAt ℓ ξ).hasDerivAt).neg
  have h3 : HasDerivAt (fun ξ => ∫ s in ξ..ℓ, innerI a F s) (-innerI a F ξ) ξ := by
    rw [h1]; exact h2
  unfold topT
  exact (h3.const_mul β).congr_deriv (by ring)

lemma continuous_topT (hF : Continuous F) : Continuous (topT a β ℓ F) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_topT hF ξ).continuousAt

lemma topT_self (a β ℓ : ℝ) (F : ℝ → ℝ) : topT a β ℓ F ℓ = 0 := by simp [topT]

lemma innerI_sub {F₁ F₂ : ℝ → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (s : ℝ) :
    innerI a F₁ s - innerI a F₂ s = innerI a (fun t => F₁ t - F₂ t) s := by
  unfold innerI
  rw [← mul_sub, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => exp (-(a * t ^ 2) / 2) * F₁ t).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => exp (-(a * t ^ 2) / 2) * F₂ t).intervalIntegrable _ _)]
  congr 1
  congr 1
  ext t
  ring

lemma topT_sub {F₁ F₂ : ℝ → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (ξ : ℝ) :
    topT a β ℓ F₁ ξ - topT a β ℓ F₂ ξ = topT a β ℓ (fun t => F₁ t - F₂ t) ξ := by
  unfold topT
  rw [← mul_sub, ← intervalIntegral.integral_sub ((continuous_innerI hF₁).intervalIntegrable _ _)
    ((continuous_innerI hF₂).intervalIntegrable _ _)]
  congr 1
  congr 1
  ext s
  exact innerI_sub hF₁ hF₂ s

lemma innerI_nonneg {s : ℝ} (hs : 0 ≤ s) (hF0 : ∀ t ∈ Icc 0 s, 0 ≤ F t) :
    0 ≤ innerI a F s := by
  unfold innerI
  have : 0 ≤ ∫ t in (0 : ℝ)..s, exp (-(a * t ^ 2) / 2) * F t :=
    intervalIntegral.integral_nonneg hs (fun t ht => mul_nonneg (exp_pos _).le (hF0 t ht))
  positivity

end Operator

namespace ColdData

variable {ν a μ ℓ P CB : ℝ} {UK UK' : ℝ → ℝ}

/-- `|I(s)/β| ≤ c C_B B(s)` when `|F| ≤ c e^{-d}` (the `j = 0` kernel estimate). -/
lemma innerI_bound (hD : ColdData ν a μ ℓ P CB UK UK') {F : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : Continuous F) (hFb : ∀ t ∈ Icc 0 ℓ, |F t| ≤ c * exp (-depth a ℓ t)) {s : ℝ}
    (hs : s ∈ Icc 0 ℓ) : |innerI a F s| ≤ c * CB * kernelB P ℓ s := by
  have hsub : Icc 0 s ⊆ Icc 0 ℓ := Icc_subset_Icc le_rfl hs.2
  have hcd : Continuous fun t => exp (-depth a ℓ t) := (continuous_depth a ℓ).neg.rexp
  have h1 : |∫ t in (0 : ℝ)..s, exp (-(a * t ^ 2) / 2) * F t| ≤
      ∫ t in (0 : ℝ)..s, c * (exp (-(a * s ^ 2) / 2) *
        (exp (a * (s ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_
    apply intervalIntegral.integral_mono_on hs.1
    · exact (by fun_prop : Continuous fun t : ℝ => |exp (-(a * t ^ 2) / 2) * F t|).intervalIntegrable
        _ _
    · exact (by fun_prop : Continuous fun t : ℝ => c * (exp (-(a * s ^ 2) / 2) *
        (exp (a * (s ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t)))).intervalIntegrable _ _
    · intro t ht
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have he : exp (-(a * t ^ 2) / 2) = exp (-(a * s ^ 2) / 2) * exp (a * (s ^ 2 - t ^ 2) / 2) := by
        rw [← exp_add]; ring_nf
      rw [he]
      have := hFb t (hsub ht)
      have hp : 0 ≤ exp (-(a * s ^ 2) / 2) * exp (a * (s ^ 2 - t ^ 2) / 2) := by positivity
      calc exp (-(a * s ^ 2) / 2) * exp (a * (s ^ 2 - t ^ 2) / 2) * |F t| ≤
          exp (-(a * s ^ 2) / 2) * exp (a * (s ^ 2 - t ^ 2) / 2) * (c * exp (-depth a ℓ t)) :=
            mul_le_mul_of_nonneg_left this hp
        _ = c * (exp (-(a * s ^ 2) / 2) * (exp (a * (s ^ 2 - t ^ 2) / 2) *
            exp (-depth a ℓ t))) := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  have h2 := hD.kernel0 s hs
  have he : exp (a * s ^ 2 / 2) * exp (-(a * s ^ 2) / 2) = 1 := by
    rw [← exp_add]; ring_nf; simp
  unfold innerI
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc exp (a * s ^ 2 / 2) * |∫ t in (0 : ℝ)..s, exp (-(a * t ^ 2) / 2) * F t| ≤
      exp (a * s ^ 2 / 2) * (c * (exp (-(a * s ^ 2) / 2) * ∫ t in (0 : ℝ)..s,
        exp (a * (s ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t))) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = c * (exp (a * s ^ 2 / 2) * exp (-(a * s ^ 2) / 2)) * ∫ t in (0 : ℝ)..s,
        exp (a * (s ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t) := by ring
    _ = c * ∫ t in (0 : ℝ)..s, exp (a * (s ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t) := by
        rw [he, mul_one]
    _ ≤ c * (CB * kernelB P ℓ s) := mul_le_mul_of_nonneg_left h2 hc
    _ = c * CB * kernelB P ℓ s := by ring

/-- `|T F| ≤ 9βcC_B/P²` on `[0, ℓ]` when `|F| ≤ c e^{-d}`. -/
lemma topT_bound (hD : ColdData ν a μ ℓ P CB UK UK') {β : ℝ} (hβ : 0 ≤ β) {F : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hF : Continuous F) (hFb : ∀ t ∈ Icc 0 ℓ, |F t| ≤ c * exp (-depth a ℓ t))
    {ξ : ℝ} (hξ : ξ ∈ Icc 0 ℓ) : |topT a β ℓ F ξ| ≤ 9 * β * c * CB / P ^ 2 := by
  have hP := hD.hP
  have hcB : Continuous fun s => c * CB * kernelB P ℓ s := by
    have := continuous_kernelB P ℓ; fun_prop
  have h1 : |∫ s in ξ..ℓ, innerI a F s| ≤ ∫ s in ξ..ℓ, c * CB * kernelB P ℓ s := by
    refine (intervalIntegral.abs_integral_le_integral_abs hξ.2).trans ?_
    apply intervalIntegral.integral_mono_on hξ.2
    · exact (continuous_innerI hF).abs.intervalIntegrable _ _
    · exact hcB.intervalIntegrable _ _
    · intro s hs
      exact hD.innerI_bound hc hF hFb ⟨hξ.1.trans hs.1, hs.2⟩
  have h2 : ∫ s in ξ..ℓ, c * CB * kernelB P ℓ s =
      c * CB * (kernelBint P ℓ ℓ - kernelBint P ℓ ξ) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_kernelBint hP s)
      ((continuous_kernelB P ℓ).intervalIntegrable _ _)
  have h3 := kernelBint_sub_le (ℓ := ℓ) (s := ξ) (t := ℓ) hP le_rfl
    (by linarith [hξ.1, hD.hℓ1])
  have hcc : 0 ≤ c * CB := mul_nonneg hc hD.hCB
  unfold topT
  rw [abs_mul, abs_of_nonneg hβ]
  calc β * |∫ s in ξ..ℓ, innerI a F s| ≤ β * (c * CB * (9 / P ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hβ
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 hcc)
    _ = 9 * β * c * CB / P ^ 2 := by ring

end ColdData

/-! ### Trial temperatures -/

/-- The potential `e^{w_θ + φ}` of a trial `φ ∈ C([0, ℓ])`, extended to `ℝ`. -/
noncomputable def trialPot (a ℓ θ : ℝ) (hℓ : 0 ≤ ℓ) (φ : C(Icc (0 : ℝ) ℓ, ℝ)) (t : ℝ) : ℝ :=
  exp (θ - depth a ℓ t + IccExtend hℓ φ t)

section Trial

variable {a ℓ θ : ℝ} {hℓ : 0 ≤ ℓ}

lemma continuous_trialPot (φ : C(Icc (0 : ℝ) ℓ, ℝ)) : Continuous (trialPot a ℓ θ hℓ φ) := by
  unfold trialPot
  have := (continuous_depth a ℓ)
  have h2 : Continuous (IccExtend hℓ φ) := φ.continuous.Icc_extend'
  fun_prop

lemma trialPot_of_mem (φ : C(Icc (0 : ℝ) ℓ, ℝ)) {t : ℝ} (ht : t ∈ Icc 0 ℓ) :
    trialPot a ℓ θ hℓ φ t = exp (θ - depth a ℓ t + φ ⟨t, ht⟩) := by
  unfold trialPot; rw [IccExtend_of_mem hℓ φ ht]

lemma trialPot_bound {φ : C(Icc (0 : ℝ) ℓ, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (t : ℝ) :
    0 < trialPot a ℓ θ hℓ φ t ∧ trialPot a ℓ θ hℓ φ t ≤ exp (θ + 1) * exp (-depth a ℓ t) := by
  refine ⟨exp_pos _, ?_⟩
  unfold trialPot
  rw [← exp_add]
  apply exp_le_exp.mpr
  have : IccExtend hℓ φ t ≤ 1 := (hφ _).2
  linarith

lemma trialPot_lip {φ₁ φ₂ : C(Icc (0 : ℝ) ℓ, ℝ)} (hφ₁ : ∀ x, 0 ≤ φ₁ x ∧ φ₁ x ≤ 1)
    (hφ₂ : ∀ x, 0 ≤ φ₂ x ∧ φ₂ x ≤ 1) (t : ℝ) :
    |trialPot a ℓ θ hℓ φ₁ t - trialPot a ℓ θ hℓ φ₂ t| ≤
      exp (θ + 1) * dist φ₁ φ₂ * exp (-depth a ℓ t) := by
  unfold trialPot
  have h := abs_exp_sub_exp_le (θ - depth a ℓ t + IccExtend hℓ φ₁ t)
    (θ - depth a ℓ t + IccExtend hℓ φ₂ t)
  have h1 : max (θ - depth a ℓ t + IccExtend hℓ φ₁ t) (θ - depth a ℓ t + IccExtend hℓ φ₂ t) ≤
      θ + 1 + -depth a ℓ t := by
    have e1 : IccExtend hℓ φ₁ t ≤ 1 := (hφ₁ _).2
    have e2 : IccExtend hℓ φ₂ t ≤ 1 := (hφ₂ _).2
    apply max_le <;> linarith
  have h2 : |θ - depth a ℓ t + IccExtend hℓ φ₁ t - (θ - depth a ℓ t + IccExtend hℓ φ₂ t)| ≤
      dist φ₁ φ₂ := by
    rw [show θ - depth a ℓ t + IccExtend hℓ φ₁ t - (θ - depth a ℓ t + IccExtend hℓ φ₂ t) =
      IccExtend hℓ φ₁ t - IccExtend hℓ φ₂ t by ring, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  calc |exp (θ - depth a ℓ t + IccExtend hℓ φ₁ t) - exp (θ - depth a ℓ t + IccExtend hℓ φ₂ t)| ≤
      exp (max (θ - depth a ℓ t + IccExtend hℓ φ₁ t) (θ - depth a ℓ t + IccExtend hℓ φ₂ t)) *
        |θ - depth a ℓ t + IccExtend hℓ φ₁ t - (θ - depth a ℓ t + IccExtend hℓ φ₂ t)| := h
    _ ≤ exp (θ + 1 + -depth a ℓ t) * dist φ₁ φ₂ :=
        mul_le_mul (exp_le_exp.mpr h1) h2 (abs_nonneg _) (exp_pos _).le
    _ = exp (θ + 1) * dist φ₁ φ₂ * exp (-depth a ℓ t) := by rw [exp_add]; ring

end Trial

namespace ColdData

variable {ν a μ ℓ P CB : ℝ} {UK UK' : ℝ → ℝ}

/-- The fuel of a trial: `0 < U ≤ 2` on `[0, ℓ]` under the first smallness condition. -/
lemma fuel_le_two (hD : ColdData ν a μ ℓ P CB UK UK') {θ : ℝ}
    (hS1 : 9 * exp (θ + 1) * CB / (ν * P ^ 2) ≤ 1 / 2) {φ : C(Icc (0 : ℝ) ℓ, ℝ)}
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {U U' : ℝ → ℝ}
    (hU : FuelSol ν a μ (trialPot a ℓ θ hD.hℓ.le φ) U U') :
    ∀ ξ ∈ Icc 0 ℓ, 0 < U ξ ∧ U ξ ≤ 2 := by
  obtain ⟨hp, -, -, hχ⟩ := hD.fuel_bounds (exp_pos (θ + 1)).le (continuous_trialPot φ)
    (fun t _ => (trialPot_bound hφ t).1.le) (fun t _ => (trialPot_bound hφ t).2) hU
  intro ξ hξ
  refine ⟨(hp ξ hξ).1, ?_⟩
  have h1 := (hχ ξ hξ).2
  have hK := hD.pos ξ hξ
  have hK1 := hD.le_one ξ hξ
  have h2 : U ξ / UK ξ ≤ exp (1 / 2) := by
    rw [← exp_log (div_pos (hp ξ hξ).1 hK)]
    exact exp_le_exp.mpr (h1.trans hS1)
  have h3 := exp_half_lt_two
  rw [div_le_iff₀ hK] at h2
  nlinarith [exp_pos (1 / 2 : ℝ)]

end ColdData

namespace ColdData

variable {ν a μ ℓ P CB : ℝ} {UK UK' : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Theorem `coldregv3:theorem`: existence, uniqueness and the bounds** (abstract form).

Under the inputs `ColdData` (the Kummer solution and the kernel estimates of Step 2) and the
smallness conditions `9e^{θ+1}C_B/(νP²) ≤ 1/2` and `27βe^{θ+1}C_B/P² ≤ 1/2`, the boundary
problem `νU'' - aξU' + (μ - e^w)U = 0`, `w'' - aξw' + βe^wU - 2a = 0` on `[0, ℓ]`,
`U(0) = 1`, `U'(0) = w'(0) = 0`, `w(ℓ) = θ`, has a solution with `w = w_θ + φ`, `0 ≤ φ ≤ 1`, and
it is the only one in this class. Moreover (`coldregv3:fuel`–`coldregv3:I`)
`0 < U_K ≤ U`, `0 ≤ χ ≤ 9e^{θ+1}C_B/(νP²)`, `0 ≤ ψ ≤ (e^{θ+1}C_B/ν)B`,
`0 ≤ φ ≤ 18βe^{θ+1}C_B/P²`, `w' = W' - I` and `0 ≤ I ≤ 2βe^{θ+1}C_B B`. -/
theorem cold_bvp (hD : ColdData ν a μ ℓ P CB UK UK') {β θ : ℝ} (hβ : 0 < β)
    (hS1 : 9 * exp (θ + 1) * CB / (ν * P ^ 2) ≤ 1 / 2)
    (hS2 : 27 * β * exp (θ + 1) * CB / P ^ 2 ≤ 1 / 2) :
    ∃ U U' w w' : ℝ → ℝ,
      (∀ ξ ∈ Icc 0 ℓ, HasDerivAt U (U' ξ) ξ ∧
        HasDerivAt U' ((a * ξ * U' ξ - (μ - exp (w ξ)) * U ξ) / ν) ξ ∧
        HasDerivAt w (w' ξ) ξ ∧ HasDerivAt w' (a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) ξ) ∧
      U 0 = 1 ∧ U' 0 = 0 ∧ w' 0 = 0 ∧ w ℓ = θ ∧
      (∀ ξ ∈ Icc 0 ℓ, 0 ≤ w ξ - (θ - depth a ℓ ξ) ∧
        w ξ - (θ - depth a ℓ ξ) ≤ 18 * β * exp (θ + 1) * CB / P ^ 2) ∧
      (∀ ξ ∈ Icc 0 ℓ, 0 < U ξ ∧ UK ξ ≤ U ξ ∧
        0 ≤ log (U ξ / UK ξ) ∧ log (U ξ / UK ξ) ≤ 9 * exp (θ + 1) * CB / (ν * P ^ 2) ∧
        0 ≤ U' ξ / U ξ - UK' ξ / UK ξ ∧
        U' ξ / U ξ - UK' ξ / UK ξ ≤ exp (θ + 1) * CB / ν * kernelB P ℓ ξ) ∧
      (∀ ξ ∈ Icc 0 ℓ, w' ξ = Wd a ξ - β * innerI a (fun t => exp (w t) * U t) ξ ∧
        0 ≤ β * innerI a (fun t => exp (w t) * U t) ξ ∧
        β * innerI a (fun t => exp (w t) * U t) ξ ≤ 2 * β * exp (θ + 1) * CB * kernelB P ℓ ξ) ∧
      (∀ V V' v v' : ℝ → ℝ,
        (∀ ξ ∈ Icc 0 ℓ, HasDerivAt V (V' ξ) ξ ∧
          HasDerivAt V' ((a * ξ * V' ξ - (μ - exp (v ξ)) * V ξ) / ν) ξ ∧
          HasDerivAt v (v' ξ) ξ ∧ HasDerivAt v' (a * ξ * v' ξ - β * exp (v ξ) * V ξ + 2 * a) ξ) →
        V 0 = 1 → V' 0 = 0 → v' 0 = 0 → v ℓ = θ →
        (∀ ξ ∈ Icc 0 ℓ, 0 ≤ v ξ - (θ - depth a ℓ ξ) ∧ v ξ - (θ - depth a ℓ ξ) ≤ 1) →
        ∀ ξ ∈ Icc 0 ℓ, V ξ = U ξ ∧ v ξ = w ξ) := by
  set Λ := exp (θ + 1) with hΛdef
  have hΛ0 : 0 ≤ Λ := (exp_pos _).le
  have hν := hD.hν
  have hP := hD.hP
  have hℓ0 : (0 : ℝ) ≤ ℓ := hD.hℓ.le
  have hCB := hD.hCB
  have hβ0 := hβ.le
  -- the closed set of trials
  set S : Set C(Icc (0 : ℝ) ℓ, ℝ) := {φ | ∀ x, 0 ≤ φ x ∧ φ x ≤ 1} with hSdef
  have hSc : IsClosed S := by
    have : S = ⋂ x, {φ : C(Icc (0 : ℝ) ℓ, ℝ) | 0 ≤ φ x ∧ φ x ≤ 1} := by
      ext φ; simp [hSdef]
    rw [this]
    refine isClosed_iInter fun x => ?_
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const (continuous_eval_const x)).inter
      (isClosed_le (continuous_eval_const x) continuous_const)
  -- potentials and fuel solutions of trials
  set E := fun φ : C(Icc (0 : ℝ) ℓ, ℝ) => trialPot a ℓ θ hℓ0 φ with hEdef
  have hex : ∀ φ : C(Icc (0 : ℝ) ℓ, ℝ), ∃ U U' : ℝ → ℝ, FuelSol ν a μ (E φ) U U' :=
    fun φ => exists_fuelSol hν (continuous_trialPot φ)
  choose Uf Uf' hUf using hex
  have hUc : ∀ φ, Continuous (Uf φ) := fun φ =>
    continuous_iff_continuousAt.mpr fun t => ((hUf φ).hU t).continuousAt
  set F := fun φ : C(Icc (0 : ℝ) ℓ, ℝ) => fun t => E φ t * Uf φ t with hFdef
  have hFc : ∀ φ, Continuous (F φ) := fun φ => (continuous_trialPot φ).mul (hUc φ)
  -- `|F| ≤ 2Λ e^{-d}` for trials in `S`
  have hFb : ∀ φ ∈ S, ∀ t ∈ Icc 0 ℓ, 0 ≤ F φ t ∧ F φ t ≤ 2 * Λ * exp (-depth a ℓ t) := by
    intro φ hφ t ht
    obtain ⟨hU0, hU2⟩ := hD.fuel_le_two hS1 hφ (hUf φ) t ht
    obtain ⟨hE0, hEb⟩ := trialPot_bound (a := a) (θ := θ) (hℓ := hℓ0) hφ t
    refine ⟨mul_nonneg hE0.le hU0.le, ?_⟩
    calc F φ t = E φ t * Uf φ t := rfl
      _ ≤ Λ * exp (-depth a ℓ t) * 2 := mul_le_mul hEb hU2 hU0.le (by positivity)
      _ = 2 * Λ * exp (-depth a ℓ t) := by ring
  -- the map
  set Tm : C(Icc (0 : ℝ) ℓ, ℝ) → C(Icc (0 : ℝ) ℓ, ℝ) := fun φ =>
    ⟨fun x => topT a β ℓ (F φ) x, (continuous_topT (hFc φ)).comp continuous_subtype_val⟩
    with hTmdef
  have hTm : ∀ φ x, Tm φ x = topT a β ℓ (F φ) x := fun _ _ => rfl
  -- `T` maps `S` into `S`
  have hTbound : ∀ φ ∈ S, ∀ ξ ∈ Icc 0 ℓ, 0 ≤ topT a β ℓ (F φ) ξ ∧
      topT a β ℓ (F φ) ξ ≤ 18 * β * Λ * CB / P ^ 2 := by
    intro φ hφ ξ hξ
    have hb := hD.topT_bound hβ0 (c := 2 * Λ) (by positivity) (hFc φ)
      (fun t ht => by rw [abs_of_nonneg (hFb φ hφ t ht).1]; exact (hFb φ hφ t ht).2) hξ
    have hnn : 0 ≤ topT a β ℓ (F φ) ξ := by
      unfold topT
      apply mul_nonneg hβ0
      apply intervalIntegral.integral_nonneg hξ.2
      intro s hs
      exact innerI_nonneg (hξ.1.trans hs.1) (fun t ht => (hFb φ hφ t ⟨ht.1, ht.2.trans hs.2⟩).1)
    refine ⟨hnn, ?_⟩
    have := (abs_le.mp hb).2
    linarith [show 9 * β * (2 * Λ) * CB / P ^ 2 = 18 * β * Λ * CB / P ^ 2 by ring]
  have hTS : ∀ φ ∈ S, Tm φ ∈ S := by
    intro φ hφ x
    obtain ⟨h1, h2⟩ := hTbound φ hφ x x.2
    rw [hTm]
    refine ⟨h1, h2.trans ?_⟩
    have : 18 * β * Λ * CB / P ^ 2 = 2 / 3 * (27 * β * Λ * CB / P ^ 2) := by ring
    rw [this]; linarith
  -- `T` is a contraction on `S`
  have hTL : ∀ φ₁ ∈ S, ∀ φ₂ ∈ S, dist (Tm φ₁) (Tm φ₂) ≤ 1 / 2 * dist φ₁ φ₂ := by
    intro φ₁ hφ₁ φ₂ hφ₂
    set δ := dist φ₁ φ₂ with hδ
    have hδ0 : 0 ≤ δ := dist_nonneg
    -- the fuels
    have hlog := hD.fuel_diff hΛ0 hδ0 (continuous_trialPot φ₁) (continuous_trialPot φ₂)
      (fun t _ => (trialPot_bound hφ₁ t).1.le) (fun t _ => (trialPot_bound hφ₂ t).1.le)
      (fun t _ => (trialPot_bound hφ₁ t).2) (fun t _ => (trialPot_bound hφ₂ t).2)
      (fun t _ => trialPot_lip hφ₁ hφ₂ t) (hUf φ₁) (hUf φ₂)
    have hdiff : ∀ t ∈ Icc 0 ℓ, |F φ₁ t - F φ₂ t| ≤ 3 * Λ * δ * exp (-depth a ℓ t) := by
      intro t ht
      obtain ⟨hU1p, hU12⟩ := hD.fuel_le_two hS1 hφ₁ (hUf φ₁) t ht
      obtain ⟨hU2p, hU22⟩ := hD.fuel_le_two hS1 hφ₂ (hUf φ₂) t ht
      have hl := hlog t ht
      have hU : |Uf φ₁ t - Uf φ₂ t| ≤ δ := by
        have h1 := abs_exp_sub_exp_le (log (Uf φ₁ t)) (log (Uf φ₂ t))
        rw [exp_log hU1p, exp_log hU2p] at h1
        have h2 : exp (max (log (Uf φ₁ t)) (log (Uf φ₂ t))) ≤ 2 := by
          rcases le_total (log (Uf φ₁ t)) (log (Uf φ₂ t)) with h | h
          · rw [max_eq_right h, exp_log hU2p]; exact hU22
          · rw [max_eq_left h, exp_log hU1p]; exact hU12
        have h3 : 9 * Λ * CB / (ν * P ^ 2) * δ ≤ 1 / 2 * δ :=
          mul_le_mul_of_nonneg_right hS1 hδ0
        calc |Uf φ₁ t - Uf φ₂ t| ≤ exp (max (log (Uf φ₁ t)) (log (Uf φ₂ t))) *
            |log (Uf φ₁ t) - log (Uf φ₂ t)| := h1
          _ ≤ 2 * (1 / 2 * δ) := mul_le_mul h2 (hl.trans h3) (abs_nonneg _) (by norm_num)
          _ = δ := by ring
      have hE := trialPot_lip (a := a) (θ := θ) (hℓ := hℓ0) hφ₁ hφ₂ t
      obtain ⟨hE2p, hE2b⟩ := trialPot_bound (a := a) (θ := θ) (hℓ := hℓ0) hφ₂ t
      have hed := exp_pos (-depth a ℓ t)
      have e : F φ₁ t - F φ₂ t = (E φ₁ t - E φ₂ t) * Uf φ₁ t + E φ₂ t * (Uf φ₁ t - Uf φ₂ t) := by
        simp only [hFdef]; ring
      rw [e]
      calc |(E φ₁ t - E φ₂ t) * Uf φ₁ t + E φ₂ t * (Uf φ₁ t - Uf φ₂ t)| ≤
          |(E φ₁ t - E φ₂ t) * Uf φ₁ t| + |E φ₂ t * (Uf φ₁ t - Uf φ₂ t)| := abs_add_le _ _
        _ = |E φ₁ t - E φ₂ t| * Uf φ₁ t + E φ₂ t * |Uf φ₁ t - Uf φ₂ t| := by
            rw [abs_mul, abs_mul, abs_of_pos hU1p, abs_of_pos hE2p]
        _ ≤ Λ * δ * exp (-depth a ℓ t) * 2 + Λ * exp (-depth a ℓ t) * δ := by
            apply add_le_add
            · exact mul_le_mul hE hU12 hU1p.le (by positivity)
            · exact mul_le_mul hE2b hU (abs_nonneg _) (by positivity)
        _ = 3 * Λ * δ * exp (-depth a ℓ t) := by ring
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    rw [hTm, hTm, Real.dist_eq, topT_sub (hFc φ₁) (hFc φ₂)]
    have hb := hD.topT_bound hβ0 (c := 3 * Λ * δ) (by positivity)
      ((hFc φ₁).sub (hFc φ₂)) hdiff x.2
    have e : 9 * β * (3 * Λ * δ) * CB / P ^ 2 = 27 * β * Λ * CB / P ^ 2 * δ := by ring
    rw [e] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hS2 hδ0)
  -- the fixed point
  have : CompleteSpace S := hSc.completeSpace_coe
  have : Nonempty S := ⟨⟨0, fun x => by simp⟩⟩
  set Ts : S → S := fun φ => ⟨Tm φ, hTS φ φ.2⟩ with hTsdef
  have hcontr : ContractingWith 2⁻¹ Ts := by
    refine ⟨two_inv_lt_one, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have := hTL φ₁ φ₁.2 φ₂ φ₂.2
    simpa using this
  set φs := ContractingWith.fixedPoint Ts hcontr with hφsdef
  have hfix : Ts φs = φs := ContractingWith.fixedPoint_isFixedPt hcontr
  have hφsS : (φs : C(Icc (0 : ℝ) ℓ, ℝ)) ∈ S := φs.2
  have hfixval : ∀ x : Icc (0 : ℝ) ℓ, topT a β ℓ (F φs) (x : ℝ) = (φs : C(Icc (0 : ℝ) ℓ, ℝ)) x := by
    intro x
    have := congrArg (fun φ : S => (φ : C(Icc (0 : ℝ) ℓ, ℝ)) x) hfix
    simpa [hTsdef, hTm] using this
  -- the solution
  set U := Uf φs with hUdef
  set U' := Uf' φs with hU'def
  set G := F φs with hGdef
  set w := fun ξ => θ - depth a ℓ ξ + topT a β ℓ G ξ with hwdef
  set w' := fun ξ => Wd a ξ - β * innerI a G ξ with hw'def
  have hGc : Continuous G := hFc φs
  -- on `[0, ℓ]`, the trial potential is `e^w`
  have hEw : ∀ ξ ∈ Icc 0 ℓ, E φs ξ = exp (w ξ) := by
    intro ξ hξ
    rw [hEdef]; simp only
    rw [trialPot_of_mem _ hξ, ← hfixval ⟨ξ, hξ⟩]
  have hGw : ∀ ξ ∈ Icc 0 ℓ, G ξ = exp (w ξ) * U ξ := by
    intro ξ hξ; simp only [hGdef, hFdef]; rw [hEw ξ hξ]
  have hwd : ∀ ξ, HasDerivAt w (w' ξ) ξ := by
    intro ξ
    have h := ((hasDerivAt_depth a ℓ ξ).const_sub θ).add (hasDerivAt_topT (a := a) (β := β)
      (ℓ := ℓ) hGc ξ)
    refine h.congr_deriv ?_
    simp only [hw'def]; ring
  have hw'd : ∀ ξ, HasDerivAt w' (a * ξ * w' ξ - β * G ξ + 2 * a) ξ := by
    intro ξ
    have h := (hasDerivAt_Wd a ξ).sub ((hasDerivAt_innerI (a := a) hGc ξ).const_mul β)
    refine h.congr_deriv ?_
    simp only [hw'def]; ring
  -- the integral `I` in terms of `w`
  have hIeq : ∀ ξ ∈ Icc 0 ℓ, innerI a (fun t => exp (w t) * U t) ξ = innerI a G ξ := by
    intro ξ hξ
    unfold innerI
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hξ.1] at ht
    simp only
    rw [hGw t ⟨ht.1, ht.2.trans hξ.2⟩]
  -- the fuel bounds for the solution
  obtain ⟨hfp, -, hfψ, hfχ⟩ := hD.fuel_bounds hΛ0 (continuous_trialPot (φs : C(Icc (0 : ℝ) ℓ, ℝ)))
    (fun t _ => (trialPot_bound hφsS t).1.le) (fun t _ => (trialPot_bound hφsS t).2) (hUf φs)
  refine ⟨U, U', w, w', ?_, (hUf φs).init, (hUf φs).init', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the equations
    intro ξ hξ
    refine ⟨(hUf φs).hU ξ, ?_, hwd ξ, ?_⟩
    · have := (hUf φs).hU' ξ
      rw [hEw ξ hξ] at this
      exact this
    · have := hw'd ξ
      rw [hGw ξ hξ] at this
      convert this using 1
      ring
  · simp only [hw'def, Wd_zero, innerI_zero, mul_zero, sub_zero]
  · simp only [hwdef, depth_self, topT_self, sub_zero, add_zero]
  · -- the class and the bound on `φ`
    intro ξ hξ
    have e : w ξ - (θ - depth a ℓ ξ) = topT a β ℓ G ξ := by simp only [hwdef]; ring
    rw [e]
    exact hTbound φs hφsS ξ hξ
  · -- the fuel bounds
    intro ξ hξ
    exact ⟨(hfp ξ hξ).1, (hfp ξ hξ).2, (hfχ ξ hξ).1, (hfχ ξ hξ).2, (hfψ ξ hξ).1, (hfψ ξ hξ).2⟩
  · -- `w' = W' - I` and the bounds on `I`
    intro ξ hξ
    rw [hIeq ξ hξ]
    refine ⟨rfl, mul_nonneg hβ0 (innerI_nonneg hξ.1 (fun t ht =>
      (hFb φs hφsS t ⟨ht.1, ht.2.trans hξ.2⟩).1)), ?_⟩
    have hb := hD.innerI_bound (c := 2 * Λ) (by positivity) hGc
      (fun t ht => by rw [abs_of_nonneg (hFb φs hφsS t ht).1]; exact (hFb φs hφsS t ht).2) hξ
    have := mul_le_mul_of_nonneg_left (le_abs_self (innerI a G ξ) |>.trans hb) hβ0
    linarith [show β * (2 * Λ * CB * kernelB P ℓ ξ) = 2 * β * Λ * CB * kernelB P ℓ ξ by ring]
  · -- uniqueness in the class
    intro V V' v v' hsol hV0 hV0' hv0' hvℓ hclass
    have hvc : ContinuousOn v (Icc 0 ℓ) := fun ξ hξ =>
      (hsol ξ hξ).2.2.1.continuousAt.continuousWithinAt
    set φv : C(Icc (0 : ℝ) ℓ, ℝ) := ⟨fun x => v x - (θ - depth a ℓ x),
      (hvc.sub (continuousOn_const.sub (continuous_depth a ℓ).continuousOn)).domRestrict⟩ with hφvdef
    have hφvapp : ∀ x, φv x = v x - (θ - depth a ℓ x) := fun x => rfl
    have hφvS : φv ∈ S := fun x => by rw [hφvapp]; exact hclass x x.2
    have hEv : ∀ ξ ∈ Icc 0 ℓ, E φv ξ = exp (v ξ) := by
      intro ξ hξ
      rw [hEdef]; simp only
      rw [trialPot_of_mem _ hξ, hφvapp]
      congr 1
      ring
    -- the fuel of `φv` is `V`
    have hVeq : ∀ ξ ∈ Icc 0 ℓ, V ξ = Uf φv ξ := by
      refine fuel_unique hν hℓ0 (E := E φv) (continuous_trialPot φv).continuousOn
        (fun ξ hξ => (hsol ξ hξ).1) (fun ξ hξ => ?_) (fun ξ _ => (hUf φv).hU ξ)
        (fun ξ _ => (hUf φv).hU' ξ) (by rw [hV0, (hUf φv).init]) (by rw [hV0', (hUf φv).init'])
      have := (hsol ξ hξ).2.1
      rw [← hEv ξ hξ] at this
      exact this
    set Gv := F φv with hGvdef
    have hGvc : Continuous Gv := hFc φv
    have hGv : ∀ ξ ∈ Icc 0 ℓ, Gv ξ = exp (v ξ) * V ξ := by
      intro ξ hξ; simp only [hGvdef, hFdef]; rw [hEv ξ hξ, hVeq ξ hξ]
    -- `v' = W' - β I_v`
    have hv'eq : ∀ ξ ∈ Icc 0 ℓ, v' ξ = Wd a ξ - β * innerI a Gv ξ := by
      intro ξ hξ
      have hq : ∀ t ∈ Icc 0 ξ, HasDerivAt
          (fun t => exp (-(a * t ^ 2) / 2) * (v' t - Wd a t + β * innerI a Gv t)) 0 t := by
        intro t ht
        have htℓ : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans hξ.2⟩
        have hm : HasDerivAt (fun t => exp (-(a * t ^ 2) / 2))
            (exp (-(a * t ^ 2) / 2) * (-(a * (2 * t)) / 2)) t :=
          ((((hasDerivAt_pow 2 t).const_mul a).fun_neg).div_const 2).exp.congr_deriv
            (by push_cast; ring)
        have h := hm.fun_mul ((((hsol t htℓ).2.2.2).fun_sub (hasDerivAt_Wd a t)).fun_add
          ((hasDerivAt_innerI (a := a) hGvc t).const_mul β))
        refine h.congr_deriv ?_
        rw [hGv t htℓ]
        ring
      have h0 := eq_of_hasDerivAt_zero hξ.1 hq
      simp only [hv0', Wd_zero, innerI_zero, mul_zero, sub_zero, add_zero] at h0
      have hm := exp_pos (-(a * ξ ^ 2) / 2)
      have : v' ξ - Wd a ξ + β * innerI a Gv ξ = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hm.ne'
        · exact h
      linarith
    -- `φv = T φv`
    have hr : ∀ ξ ∈ Icc 0 ℓ, v ξ - (θ - depth a ℓ ξ) = topT a β ℓ Gv ξ := by
      intro ξ hξ
      have hd : ∀ t ∈ Icc ξ ℓ, HasDerivAt
          (fun t => v t - (θ - depth a ℓ t) - topT a β ℓ Gv t) 0 t := by
        intro t ht
        have htℓ : t ∈ Icc 0 ℓ := ⟨hξ.1.trans ht.1, ht.2⟩
        have h := ((hsol t htℓ).2.2.1.sub ((hasDerivAt_depth a ℓ t).const_sub θ)).sub
          (hasDerivAt_topT (a := a) (β := β) (ℓ := ℓ) hGvc t)
        refine h.congr_deriv ?_
        rw [hv'eq t htℓ]; ring
      have h0 := eq_of_hasDerivAt_zero hξ.2 hd
      simp only [hvℓ, depth_self, topT_self, sub_zero, sub_self] at h0
      linarith
    have hTv : Tm φv = φv := by
      ext x
      rw [hTm, ← hr x x.2, hφvapp]
    have hfixv : Ts ⟨φv, hφvS⟩ = ⟨φv, hφvS⟩ := Subtype.ext hTv
    have heq : (⟨φv, hφvS⟩ : S) = φs := ContractingWith.fixedPoint_unique hcontr hfixv
    have heq' : φv = (φs : C(Icc (0 : ℝ) ℓ, ℝ)) := congrArg Subtype.val heq
    intro ξ hξ
    constructor
    · rw [hVeq ξ hξ, heq']
    · have h1 : v ξ - (θ - depth a ℓ ξ) = φv ⟨ξ, hξ⟩ := (hφvapp ⟨ξ, hξ⟩).symm
      have h2 : φv ⟨ξ, hξ⟩ = topT a β ℓ G ξ := by
        rw [heq', ← hfixval ⟨ξ, hξ⟩]
      simp only [hwdef]
      linarith

end ColdData

end ThermoBlowup
