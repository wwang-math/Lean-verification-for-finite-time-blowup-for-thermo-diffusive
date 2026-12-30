/-
# The first zero of the cold scalar problem (Lemma `coldv3:firstzero`)

> **Lemma `coldv3:firstzero`.** Let `K_σ` solve `K'' - x K' + σ K = 0`, `K(0) = 1`, `K'(0) = 0`.
> For `0 < σ ≤ 2` its first positive zero `b(σ)` exists. The map `b : (0, 2] → [1, ∞)` is a
> smooth decreasing bijection. ... Then `0 < K < 1`, `K' < 0`, and `K'' < 0` on `(0, b)`, and
> `σ(b)⁻¹ = ∫_0^b e^{t²/2} J_b(t) dt`, `k(b) = σ(b) e^{b²/2} J_b(b)`, where `m = e^{-x²/2}`,
> `k(b) = -K'(b)`, `J_b(t) = ∫_0^t m K`. [Also: `σ'(b) = -m(b) k(b)²/I₂(b)`.]

What is proved here, for any solution `K` of the initial value problem on `[0, ∞)` (existence
of the solution is the hypothesis of the lemma: "Let `K_σ` solve ..."):

* `cold_flux`: `m K' = -σ J` on `[0, ∞)`;
* `cold_first_zero`: for every `σ > 0` the first positive zero exists;
* `cold_signs`: `0 < K < 1`, `K' < 0`, `K'' < 0` on `(0, b)`, and `K'(b) < 0` (the zero is simple);
* `cold_integrals`: `σ⁻¹ = ∫_0^b e^{t²/2} J(t) dt` and `k(b) = σ e^{b²/2} J(b)`;
* `cold_unique`: uniqueness for the initial value problem;
* `cold_sturm`: `σ₁ < σ₂ ⇒ b(σ₂) < b(σ₁)` (Sturm comparison through the Wronskian), so `b` is
  strictly decreasing;
* `cold_b_two`, `cold_b_ge_one`: `b(2) = 1` and `b(σ) ≥ 1` for `0 < σ ≤ 2`;
* `cold_b_lower`: `b(σ)² ≥ 2 log(1 + 1/σ)`, so `b(σ) → ∞` as `σ → 0⁺`;
* `cold_variation`: if `y` solves `y'' - x y' + σ y = K` with zero data (as `-∂_σ K` does), then
  `m(b) k(b) y(b) = I₂(b) = ∫_0^b m K²`, the identity behind `σ'(b) = -m(b) k(b)²/I₂(b)`.

The comparison of different values of `σ` (continuity of `b`, the bijection
`(0, 2] → [1, ∞)`, and the derivative formula `coldv3:shape`) is in `ColdFamily.lean`.
-/
import ThermoBlowup.ProfileFacts
import ThermoBlowup.RealCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- `K` (with derivative `K'`) solves `K'' - x K' + σ K = 0`, `K(0) = 1`, `K'(0) = 0` on
`[0, ∞)`. -/
structure ColdSol (σ : ℝ) (K K' : ℝ → ℝ) : Prop where
  hK : ∀ x ≥ 0, HasDerivAt K (K' x) x
  hK' : ∀ x ≥ 0, HasDerivAt K' (x * K' x - σ * K x) x
  init : K 0 = 1
  init' : K' 0 = 0

/-- `b` is the first positive zero of `K`. -/
def IsFirstZero (K : ℝ → ℝ) (b : ℝ) : Prop :=
  0 < b ∧ K b = 0 ∧ ∀ x ∈ Ico 0 b, 0 < K x

namespace ColdSol

variable {σ : ℝ} {K K' : ℝ → ℝ}

lemma continuousOn (h : ColdSol σ K K') (X : ℝ) : ContinuousOn K (Icc 0 X) :=
  fun x hx => (h.hK x hx.1).continuousAt.continuousWithinAt

lemma continuousOn' (h : ColdSol σ K K') (X : ℝ) : ContinuousOn K' (Icc 0 X) :=
  fun x hx => (h.hK' x hx.1).continuousAt.continuousWithinAt

/-- **The flux identity, integrated:** `m(t) K'(t) = -σ ∫_0^t m K` for `t ≥ 0`. -/
theorem cold_flux (h : ColdSol σ K K') {t : ℝ} (ht : 0 ≤ t) :
    exp (-t ^ 2 / 2) * K' t = -σ * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun x => exp (-x ^ 2 / 2) * K' x)
      (-σ * (exp (-x ^ 2 / 2) * K x)) x := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    refine ((hasDerivAt_gaussian x).fun_mul (h.hK' x hx.1)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x => -σ * (exp (-x ^ 2 / 2) * K x)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul ((continuous_exp.comp_continuousOn
      (by fun_prop)).mul (h.continuousOn t))
  have := integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at this
  simp only [h.init', mul_zero, sub_zero] at this
  rw [this]

/-- `K' = -σ e^{t²/2} J(t)`. -/
theorem cold_deriv_eq (h : ColdSol σ K K') {t : ℝ} (ht : 0 ≤ t) :
    K' t = -σ * exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by
  have h1 := h.cold_flux ht
  have he : exp (t ^ 2 / 2) * exp (-t ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  calc K' t = exp (t ^ 2 / 2) * (exp (-t ^ 2 / 2) * K' t) := by rw [← mul_assoc, he, one_mul]
    _ = -σ * exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by rw [h1]; ring

/-- `J(t) > 0` as long as `K > 0` on `[0, t)`. -/
lemma J_pos (h : ColdSol σ K K') {t : ℝ} (ht : 0 < t) (hpos : ∀ x ∈ Ico 0 t, 0 < K x) :
    0 < ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) ht
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact (continuous_exp.comp_continuousOn (by fun_prop)).mul (h.continuousOn t)
  · exact mul_pos (exp_pos _) (hpos x ⟨hx.1.le, hx.2⟩)

/-- **Existence of the first positive zero** (for every `σ > 0`). -/
theorem cold_first_zero (h : ColdSol σ K K') (hσ : 0 < σ) : ∃ b, IsFirstZero K b := by
  -- Step 1: `K` has a nonpositive value on `[0, ∞)`.
  have hneg : ∃ x₀ ≥ 0, K x₀ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hJ1 := h.J_pos one_pos (fun x hx => hcon x hx.1)
    set J1 := ∫ x in (0 : ℝ)..1, exp (-x ^ 2 / 2) * K x with hJ1def
    -- `J(t) ≥ J(1)` for `t ≥ 1`
    have hJmono : ∀ t ≥ 1, J1 ≤ ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by
      intro t ht
      have hadd := integral_add_adjacent_intervals (a := 0) (b := 1) (c := t) (μ := volume)
        (f := fun x => exp (-x ^ 2 / 2) * K x)
        (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
            exact (continuous_exp.comp_continuousOn (by fun_prop)).mul (h.continuousOn 1))
        (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht]
            exact (continuous_exp.comp_continuousOn (by fun_prop)).mul
              ((h.continuousOn t).mono (Icc_subset_Icc zero_le_one le_rfl)))
      have hnn : 0 ≤ ∫ x in (1 : ℝ)..t, exp (-x ^ 2 / 2) * K x :=
        intervalIntegral.integral_nonneg ht fun x hx =>
          (mul_pos (exp_pos _) (hcon x (by linarith [hx.1]))).le
      linarith
    -- `K' ≤ -σ J(1)` on `[1, ∞)`
    have hK'le : ∀ t ≥ 1, K' t ≤ -(σ * J1) := by
      intro t ht
      rw [h.cold_deriv_eq (by linarith)]
      have he : 1 ≤ exp (t ^ 2 / 2) := one_le_exp (by positivity)
      have hJt := hJmono t ht
      have : σ * J1 ≤ σ * exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by
        have h1 : J1 ≤ exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x := by
          nlinarith
        nlinarith
      linarith
    have hlin : ∀ t ≥ 1, K t - K 1 ≤ -(σ * J1) * t - -(σ * J1) * 1 := fun t ht =>
      sub_le_sub_of_hasDerivAt_le (ψ := fun t => -(σ * J1) * t) (ψ' := fun _ => -(σ * J1)) ht
        (fun x hx => h.hK x (by linarith [hx.1]))
        (fun x _ => ((hasDerivAt_id' x).const_mul _).congr_deriv (mul_one _))
        (fun x hx => hK'le x hx.1)
    have hσJ : 0 < σ * J1 := mul_pos hσ hJ1
    have hK1 := hcon 1 zero_le_one
    have key := hlin (K 1 / (σ * J1) + 2) (by have := div_pos hK1 hσJ; linarith)
    have e : -(σ * J1) * (K 1 / (σ * J1) + 2) - -(σ * J1) * 1 = -K 1 - σ * J1 := by
      field_simp; ring
    rw [e] at key
    have := hcon (K 1 / (σ * J1) + 2) (by have := div_pos hK1 hσJ; linarith)
    linarith
  -- Step 2: the least nonpositive point is a zero.
  obtain ⟨x₀, hx₀, hKx₀⟩ := hneg
  set S := Icc 0 x₀ ∩ K ⁻¹' Iic 0 with hS
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      ((h.continuousOn x₀).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  have hSne : S.Nonempty := ⟨x₀, ⟨⟨hx₀, le_rfl⟩, hKx₀⟩⟩
  set b := sInf S with hb
  have hbS : b ∈ S := hSc.sInf_mem hSne
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hb0 : 0 ≤ b := hbS.1.1
  have hKb : K b ≤ 0 := hbS.2
  have hbpos : 0 < b := by
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← h0, h.init] at hKb; norm_num at hKb
    · exact h0
  have hlt : ∀ x ∈ Ico 0 b, 0 < K x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hxS : x ∈ S := ⟨⟨hx.1, by linarith [hx.2, hbS.1.2]⟩, hle⟩
    have := csInf_le hbdd hxS
    linarith [hx.2]
  refine ⟨b, hbpos, ?_, hlt⟩
  -- `K b = 0` by the intermediate value theorem on `[0, b]`
  obtain ⟨c, hc, hKc⟩ := intermediate_value_Icc' hb0 (h.continuousOn b)
    ⟨hKb, by rw [h.init]; norm_num⟩
  have hcS : c ∈ S := ⟨⟨hc.1, le_trans hc.2 hbS.1.2⟩, by simp [hKc]⟩
  have hbc : b ≤ c := csInf_le hbdd hcS
  have hcb : c = b := le_antisymm hc.2 hbc
  rw [← hcb]; exact hKc

/-- **Signs on `(0, b)`**: `0 < K < 1`, `K' < 0`, `K'' = xK' - σK < 0`; moreover `K'(b) < 0`. -/
theorem cold_signs (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) :
    (∀ x ∈ Ioo 0 b, 0 < K x ∧ K x < 1 ∧ K' x < 0 ∧ x * K' x - σ * K x < 0) ∧ K' b < 0 := by
  obtain ⟨hb0, hKb, hpos⟩ := hb
  have hK'neg : ∀ x ∈ Ioc 0 b, K' x < 0 := by
    intro x hx
    rw [h.cold_deriv_eq hx.1.le]
    have hJ := h.J_pos hx.1 (fun y hy => hpos y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
    have he := exp_pos (x ^ 2 / 2)
    have : 0 < σ * exp (x ^ 2 / 2) * ∫ y in (0 : ℝ)..x, exp (-y ^ 2 / 2) * K y := by positivity
    linarith
  have hanti : StrictAntiOn K (Icc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) (h.continuousOn b) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(h.hK x hx.1.le).deriv]
    exact hK'neg x ⟨hx.1, hx.2.le⟩
  refine ⟨fun x hx => ⟨hpos x ⟨hx.1.le, hx.2⟩, ?_, hK'neg x ⟨hx.1, hx.2.le⟩, ?_⟩,
    hK'neg b ⟨hb0, le_rfl⟩⟩
  · have := hanti ⟨le_rfl, hb0.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    rwa [h.init] at this
  · have h1 := hK'neg x ⟨hx.1, hx.2.le⟩
    have h2 := hpos x ⟨hx.1.le, hx.2⟩
    have : x * K' x < 0 := mul_neg_of_pos_of_neg hx.1 h1
    nlinarith

/-- **The integral formulas** `coldv3:integrals`: `σ⁻¹ = ∫_0^b e^{t²/2} J(t) dt` and
`k(b) = -K'(b) = σ e^{b²/2} J(b)`. -/
theorem cold_integrals (h : ColdSol σ K K') {b : ℝ} (hb : IsFirstZero K b) :
    σ⁻¹ = ∫ t in (0 : ℝ)..b, exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x ∧
      -K' b = σ * exp (b ^ 2 / 2) * ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x := by
  obtain ⟨hb0, hKb, hpos⟩ := hb
  constructor
  · have hd : ∀ t ∈ uIcc 0 b, HasDerivAt K (K' t) t := by
      intro t ht; rw [uIcc_of_le hb0.le] at ht; exact h.hK t ht.1
    have hint : IntervalIntegrable K' volume 0 b := (h.continuousOn' b).intervalIntegrable_of_Icc
      hb0.le
    have hFTC := integral_eq_sub_of_hasDerivAt hd hint
    rw [hKb, h.init] at hFTC
    have hcongr : ∫ t in (0 : ℝ)..b, K' t = ∫ t in (0 : ℝ)..b,
        -σ * (exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hb0.le] at ht
      rw [h.cold_deriv_eq ht.1]; ring
    rw [hcongr, intervalIntegral.integral_const_mul] at hFTC
    have hI : (∫ t in (0 : ℝ)..b, exp (t ^ 2 / 2) * ∫ x in (0 : ℝ)..t,
        exp (-x ^ 2 / 2) * K x) * σ = 1 := by linarith
    exact (eq_inv_of_mul_eq_one_left hI).symm
  · rw [h.cold_deriv_eq hb0.le]; ring

/-! ### Uniqueness and comparison -/

/-- **Uniqueness** for the initial value problem: two solutions with the same `σ` agree on
`[0, ∞)`. -/
theorem cold_unique {K₁ K₁' K₂ K₂' : ℝ → ℝ} (h₁ : ColdSol σ K₁ K₁') (h₂ : ColdSol σ K₂ K₂') :
    ∀ x ≥ 0, K₁ x = K₂ x := by
  intro X hX
  set D := fun x => K₁ x - K₂ x with hD
  set D' := fun x => K₁' x - K₂' x with hD'
  set C := |1 - σ| + 2 * X with hC
  have hC0 : 0 ≤ C := by positivity
  -- `E = D² + D'²` satisfies `E' ≤ C E` on `[0, X]`
  set E := fun x => D x ^ 2 + D' x ^ 2 with hE
  have hEd : ∀ x ≥ 0, HasDerivAt E (2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x)) x := by
    intro x hx
    have h1 : HasDerivAt D (D' x) x := (h₁.hK x hx).fun_sub (h₂.hK x hx)
    have h2 : HasDerivAt D' (x * D' x - σ * D x) x := by
      refine ((h₁.hK' x hx).fun_sub (h₂.hK' x hx)).congr_deriv ?_
      simp only [hD, hD']; ring
    refine ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).congr_deriv ?_
    push_cast; ring
  -- `(E e^{-Cx})' ≤ 0`
  have hG : ∀ x ∈ Icc 0 X, HasDerivAt (fun x => E x * exp (-(C * x)))
      ((2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x)) * exp (-(C * x)) +
        E x * (exp (-(C * x)) * (-C))) x := by
    intro x hx
    have := ((hasDerivAt_id' x).const_mul C).fun_neg.exp
    refine ((hEd x hx.1).fun_mul this).congr_deriv ?_
    ring
  have hGle : ∀ x ∈ Icc 0 X, (2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x)) *
      exp (-(C * x)) + E x * (exp (-(C * x)) * (-C)) ≤ 0 := by
    intro x hx
    have he := exp_pos (-(C * x))
    have hab : |2 * (1 - σ) * D x * D' x| ≤ |1 - σ| * (D x ^ 2 + D' x ^ 2) := by
      rw [show 2 * (1 - σ) * D x * D' x = (1 - σ) * (2 * D x * D' x) by ring, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (D x + D' x), sq_nonneg (D x - D' x)]
    have h1 : 2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x) ≤ C * E x := by
      have e : 2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x) =
          2 * (1 - σ) * D x * D' x + 2 * x * D' x ^ 2 := by ring
      rw [e, hC]
      simp only [hE]
      have h3 : 2 * x * D' x ^ 2 ≤ 2 * X * (D x ^ 2 + D' x ^ 2) := by
        have := sq_nonneg (D x); have := sq_nonneg (D' x)
        nlinarith [hx.1, hx.2]
      have h4 := (abs_le.mp hab).2
      nlinarith
    nlinarith
  have hmono := sub_le_sub_of_hasDerivAt_le (φ := fun x => E x * exp (-(C * x)))
    (ψ := fun _ => (0 : ℝ)) (ψ' := fun _ => 0) hX hG (fun x _ => hasDerivAt_const x 0) hGle
  have hE0 : E 0 = 0 := by simp [hE, hD, hD', h₁.init, h₂.init, h₁.init', h₂.init']
  simp only [hE0, zero_mul, sub_zero, sub_self] at hmono
  have hEX : E X ≤ 0 := by
    have he := exp_pos (-(C * X))
    by_contra hpos; push Not at hpos
    have := mul_pos hpos he
    linarith
  have hDX : D X ^ 2 ≤ 0 := by have := sq_nonneg (D' X); simp only [hE] at hEX; linarith
  have : D X = 0 := by nlinarith [sq_nonneg (D X)]
  simp only [hD] at this
  linarith

/-- **Sturm comparison**: if `σ₁ < σ₂`, the first zero of `K_{σ₂}` comes strictly before the
first zero of `K_{σ₁}`. Hence `b` is strictly decreasing. -/
theorem cold_sturm {σ₁ σ₂ : ℝ} {K₁ K₁' K₂ K₂' : ℝ → ℝ} (h₁ : ColdSol σ₁ K₁ K₁')
    (h₂ : ColdSol σ₂ K₂ K₂') (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) {b₁ b₂ : ℝ}
    (hb₁ : IsFirstZero K₁ b₁) (hb₂ : IsFirstZero K₂ b₂) : b₂ < b₁ := by
  by_contra hle
  push Not at hle
  obtain ⟨hb₁0, hK₁b, hpos₁⟩ := hb₁
  obtain ⟨hb₂0, hK₂b, hpos₂⟩ := hb₂
  -- the Wronskian `W = m (K₁ K₂' - K₁' K₂)`
  set W := fun x => exp (-x ^ 2 / 2) * (K₁ x * K₂' x - K₁' x * K₂ x) with hW
  have hWd : ∀ x ≥ 0, HasDerivAt W ((σ₁ - σ₂) * (exp (-x ^ 2 / 2) * K₁ x * K₂ x)) x := by
    intro x hx
    refine ((hasDerivAt_gaussian x).fun_mul (((h₁.hK x hx).fun_mul (h₂.hK' x hx)).fun_sub
      ((h₁.hK' x hx).fun_mul (h₂.hK x hx)))).congr_deriv ?_
    ring
  have hWanti : StrictAntiOn W (Icc 0 b₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 b₁)
      (fun x hx => (hWd x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hWd x hx.1.le).deriv]
    have h1 := hpos₁ x ⟨hx.1.le, hx.2⟩
    have h2 := hpos₂ x ⟨hx.1.le, lt_of_lt_of_le hx.2 hle⟩
    have : 0 < exp (-x ^ 2 / 2) * K₁ x * K₂ x := by positivity
    nlinarith
  have hW0 : W 0 = 0 := by simp [hW, h₁.init', h₂.init']
  have hWb : W b₁ < 0 := by
    have := hWanti ⟨le_rfl, hb₁0.le⟩ ⟨hb₁0.le, le_rfl⟩ hb₁0
    rwa [hW0] at this
  -- but `W(b₁) = -m(b₁) K₁'(b₁) K₂(b₁) ≥ 0`
  have hK₁' : K₁' b₁ < 0 := (cold_signs h₁ hσ₁ ⟨hb₁0, hK₁b, hpos₁⟩).2
  have hK₂ : 0 ≤ K₂ b₁ := by
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hK₂b]
    · exact (hpos₂ b₁ ⟨hb₁0.le, hlt⟩).le
  have : 0 ≤ W b₁ := by
    simp only [hW, hK₁b, zero_mul, zero_sub]
    have : 0 ≤ -(K₁' b₁ * K₂ b₁) := by nlinarith
    positivity
  linarith

/-- The explicit solution for `σ = 2`: `K₂(x) = 1 - x²`. -/
lemma coldSol_two : ColdSol 2 (fun x => 1 - x ^ 2) (fun x => -(2 * x)) where
  hK := fun x _ => ((hasDerivAt_sq' x).const_sub 1).congr_deriv (by ring)
  hK' := fun x _ => ((hasDerivAt_id' x).const_mul 2).fun_neg.congr_deriv (by ring)
  init := by norm_num
  init' := by norm_num

lemma isFirstZero_two : IsFirstZero (fun x : ℝ => 1 - x ^ 2) 1 :=
  ⟨one_pos, by norm_num, fun x hx => by
    simp only
    nlinarith [hx.1, hx.2]⟩

/-- **`b(2) = 1`.** -/
theorem cold_b_two {K K' : ℝ → ℝ} (h : ColdSol 2 K K') {b : ℝ} (hb : IsFirstZero K b) :
    b = 1 := by
  have hu := cold_unique h coldSol_two
  obtain ⟨hb0, hKb, -⟩ := hb
  have := hu b hb0.le
  rw [hKb] at this
  nlinarith

/-- **`b(σ) ≥ 1` for `0 < σ ≤ 2`** (and `b(σ) > 1` for `σ < 2`). -/
theorem cold_b_ge_one (h : ColdSol σ K K') (hσ : 0 < σ) (hσ2 : σ ≤ 2) {b : ℝ}
    (hb : IsFirstZero K b) : 1 ≤ b := by
  rcases hσ2.eq_or_lt with heq | hlt
  · subst heq; exact (cold_b_two h hb).ge
  · exact (cold_sturm h coldSol_two hσ hlt hb isFirstZero_two).le

/-- **`b(σ)² ≥ 2 log(1 + 1/σ)`**, hence `b(σ) → ∞` as `σ → 0⁺`. -/
theorem cold_b_lower (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) :
    2 * log (1 + 1 / σ) ≤ b ^ 2 := by
  obtain ⟨hint, -⟩ := cold_integrals h hb
  obtain ⟨hsigns, -⟩ := cold_signs h hσ hb
  obtain ⟨hb0, hKb, hpos⟩ := hb
  -- `J(t) ≤ t` on `[0, b]`
  have hKle : ∀ x ∈ Icc 0 b, K x ≤ 1 := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, h.init]
    rcases hx.2.eq_or_lt with h1 | h1
    · rw [h1, hKb]; norm_num
    · exact (hsigns x ⟨h0, h1⟩).2.1.le
  have hmK : ContinuousOn (fun x => exp (-x ^ 2 / 2) * K x) (Icc 0 b) :=
    ((continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn).mul
      (h.continuousOn b)
  have hJc : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x) (Icc 0 b) := by
    have := continuousOn_primitive_interval (μ := volume) (a := 0) (b := b)
      (f := fun x => exp (-x ^ 2 / 2) * K x) (by rw [uIcc_of_le hb0.le]; exact hmK.integrableOn_Icc)
    rwa [uIcc_of_le hb0.le] at this
  have hJ : ∀ t ∈ Icc 0 b, ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x ≤ t := by
    intro t ht
    have := intervalIntegral.integral_mono_on (f := fun x => exp (-x ^ 2 / 2) * K x)
      (g := fun _ => (1 : ℝ)) ht.1
      (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht.1]
          exact hmK.mono (Icc_subset_Icc le_rfl ht.2))
      (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 t)
      (fun x hx => by
        have hK1 := hKle x ⟨hx.1, le_trans hx.2 ht.2⟩
        have hK0 : 0 ≤ K x := by
          rcases (show x < b ∨ x = b from (le_trans hx.2 ht.2).lt_or_eq) with hlt | heq
          · exact (hpos x ⟨hx.1, hlt⟩).le
          · rw [heq, hKb]
        have he : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        have := exp_pos (-x ^ 2 / 2)
        nlinarith)
    simpa using this
  -- `σ⁻¹ ≤ ∫_0^b t e^{t²/2} dt = e^{b²/2} - 1`
  have h1 : σ⁻¹ ≤ ∫ t in (0 : ℝ)..b, t * exp (t ^ 2 / 2) := by
    rw [hint]
    apply intervalIntegral.integral_mono_on hb0.le
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb0.le]
      exact ((continuous_exp.comp (by fun_prop : Continuous fun t : ℝ => t ^ 2 / 2)).continuousOn).mul
        hJc
    · exact (by fun_prop : Continuous fun t : ℝ => t * exp (t ^ 2 / 2)).intervalIntegrable _ _
    · intro t ht
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hJ t ht) (exp_pos _).le
  have h2 : ∫ t in (0 : ℝ)..b, t * exp (t ^ 2 / 2) = exp (b ^ 2 / 2) - 1 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt (fun t : ℝ => exp (t ^ 2 / 2))
        (x * exp (x ^ 2 / 2)) x := by
      intro x _
      refine ((hasDerivAt_sq' x).div_const 2).exp.congr_deriv ?_
      ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => t * exp (t ^ 2 / 2)).intervalIntegrable _ _)]
    simp
  rw [h2] at h1
  have h3 : 1 + 1 / σ ≤ exp (b ^ 2 / 2) := by rw [one_div]; linarith
  have h4 := log_le_log (by positivity) h3
  rw [log_exp] at h4
  linarith

/-- **The variational identity** behind `σ'(b) = -m(b) k(b)²/I₂(b)`: if `y` solves
`y'' - x y' + σ y = K` with `y(0) = y'(0) = 0` (as `y = -∂_σ K` does), then
`m(b) k(b) y(b) = I₂(b) = ∫_0^b m K²`, where `k(b) = -K'(b)`. In particular `y(b) > 0`. -/
theorem cold_variation (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b)
    {y y' : ℝ → ℝ} (hy : ∀ x ≥ 0, HasDerivAt y (y' x) x)
    (hy' : ∀ x ≥ 0, HasDerivAt y' (K x + x * y' x - σ * y x) x) (hy0 : y 0 = 0)
    (hy0' : y' 0 = 0) :
    exp (-b ^ 2 / 2) * (-K' b) * y b = ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x ^ 2 ∧
      0 < y b := by
  obtain ⟨hb0, hKb, hpos⟩ := hb
  have hd : ∀ x ∈ uIcc 0 b, HasDerivAt (fun t => exp (-t ^ 2 / 2) * (K t * y' t - K' t * y t))
      (exp (-x ^ 2 / 2) * K x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hb0.le] at hx
    exact hasDerivAt_wronskian (h.hK x hx.1) (h.hK' x hx.1) (hy x hx.1) (hy' x hx.1)
  have hint : IntervalIntegrable (fun x => exp (-x ^ 2 / 2) * K x ^ 2) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb0.le]
    exact (continuous_exp.comp_continuousOn (by fun_prop)).mul ((h.continuousOn b).pow 2)
  have hFTC := integral_eq_sub_of_hasDerivAt hd hint
  simp only [hKb, hy0, hy0', zero_mul, mul_zero, sub_zero, zero_sub] at hFTC
  have heq : exp (-b ^ 2 / 2) * -K' b * y b = ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x ^ 2 := by
    rw [hFTC]; ring
  refine ⟨heq, ?_⟩
  have hI : 0 < ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx => mul_pos (exp_pos _) (pow_pos (hpos x ⟨hx.1.le, hx.2⟩) 2)) hb0
  have hk : 0 < -K' b := by linarith [(cold_signs h hσ ⟨hb0, hKb, hpos⟩).2]
  have hm := exp_pos (-b ^ 2 / 2)
  rw [← heq] at hI
  by_contra hyb
  push Not at hyb
  have : exp (-b ^ 2 / 2) * -K' b * y b ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hyb
  linarith

end ColdSol

end ThermoBlowup
