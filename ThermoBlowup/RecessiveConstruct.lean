/-
Copyright (c) 2026. All rights reserved.

# Construction of the recessive outer solution (`outv4:theorem`, `sectorcoupledv4:outer`)

The recessive solution of `g'' + axg' = λg` is constructed through its logarithmic derivative
`U = v₋ + e`, where the error `e` is the fixed point of the backward integral operator

`(T e)(x) = ∫_x^∞ exp(-∫_x^t (Q - e)) f(t) dt`, `f = av₋/Q`,

on the closed ball of radius `12/X₀` in the bounded continuous functions on `[X₀, ∞)`, for
`aX₀² ≥ 192`. The rate `Re(Q - e) ≥ ax/8` gives `|Te(x)| ≤ 12/x` (a Mills bound) and the Lipschitz
constant `96/(ax²) ≤ 1/2`.

The fixed point (`recessive_error_exists`, by `ContractingWith.fixedPoint`) solves
`e' = (Q - e)e - f` (through the FTC form `Te(x) = e^{Φ(x)}(K - ∫_{X₀}^x e^{-Φ}f)`), and
`g₋ = exp ∫_{X₁}^x (v₋ + e)`, with `e` extended linearly below `X₁ > X₀`, is a zero-free `C²`
solution of `g₋'' + axg₋' = λg₋` on `[X₁, ∞)` with `e₋ = g₋'/g₋ - v₋ → 0` and
`|e₋(x)| ≤ 12/x` (`recessive_exists`). This replaces the Laplace integral
`(outv4:recessive-integral)` and the expansion of `Y` at infinity.
-/
import ThermoBlowup.SectorOuter
import Mathlib.Topology.MetricSpace.Contracting

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup

/-- `k(t - x) → ∞`. -/
lemma tendsto_lin_shift {k x : ℝ} (hk : 0 < k) :
    Tendsto (fun t => k * (t - x)) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => t - x) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-x) tendsto_id
  exact h1.const_mul_atTop hk

/-- `∫_{(x,∞)} e^{-k(t - x)} dt = 1/k`. -/
lemma integral_exp_shift {x k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t => Real.exp (-(k * (t - x)))) (Ioi x) ∧
      ∫ t in Ioi x, Real.exp (-(k * (t - x))) = 1 / k := by
  have hd : ∀ t ∈ Ioi x, HasDerivAt (fun t => -Real.exp (-(k * (t - x))) / k)
      (Real.exp (-(k * (t - x)))) t := by
    intro t _
    have h0 := (((hasDerivAt_id' t).sub_const x).const_mul k).neg.exp
    have h1 := h0.neg.div_const k
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [Pi.neg_apply]
    field_simp
  have hlim : Tendsto (fun t => -Real.exp (-(k * (t - x))) / k) atTop (𝓝 0) := by
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_lin_shift (x := x) hk)
    have h3 := (h2.neg).div_const k
    simpa [Function.comp] using h3
  have hcont : ContinuousWithinAt (fun t => -Real.exp (-(k * (t - x))) / k) (Ici x) x :=
    (by fun_prop : Continuous fun t => -Real.exp (-(k * (t - x))) / k).continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hd (fun t _ => (Real.exp_pos _).le) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- `∫_{(x,∞)} (t - x)e^{-k(t - x)} dt = 1/k²`. -/
lemma integral_lin_exp_shift {x k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t => (t - x) * Real.exp (-(k * (t - x)))) (Ioi x) ∧
      ∫ t in Ioi x, (t - x) * Real.exp (-(k * (t - x))) = 1 / k ^ 2 := by
  have hd : ∀ t ∈ Ioi x, HasDerivAt
      (fun t => -(((t - x) / k + 1 / k ^ 2) * Real.exp (-(k * (t - x)))))
      ((t - x) * Real.exp (-(k * (t - x)))) t := by
    intro t _
    have hlin : HasDerivAt (fun t => (t - x) / k + 1 / k ^ 2) (1 / k) t := by
      have := ((hasDerivAt_id' t).sub_const x).div_const k
      refine (this.add_const (1 / k ^ 2)).congr_deriv ?_
      simp
    have hexp := (((hasDerivAt_id' t).sub_const x).const_mul k).neg.exp
    have h1 := (hlin.mul hexp).neg
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hlim : Tendsto (fun t => -(((t - x) / k + 1 / k ^ 2) * Real.exp (-(k * (t - x)))))
      atTop (𝓝 0) := by
    have hA : Tendsto (fun u : ℝ => u ^ 1 * Real.exp (-u)) atTop (𝓝 0) :=
      tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hB := hA.comp (tendsto_lin_shift (x := x) hk)
    have hC := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_lin_shift (x := x) hk)
    have hD := ((hB.div_const (k ^ 2)).add (hC.mul_const (1 / k ^ 2))).neg
    simp only [Function.comp, zero_div, zero_mul, add_zero, neg_zero] at hD
    refine hD.congr' (Eventually.of_forall fun t => ?_)
    simp only [pow_one]
    field_simp
  have hcont : ContinuousWithinAt
      (fun t => -(((t - x) / k + 1 / k ^ 2) * Real.exp (-(k * (t - x))))) (Ici x) x :=
    (by fun_prop : Continuous fun t =>
      -(((t - x) / k + 1 / k ^ 2) * Real.exp (-(k * (t - x))))).continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hd
    (fun t ht => mul_nonneg (by linarith [ht.out]) (Real.exp_pos _).le) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  ring

/-! ### The operator -/

/-- The forcing `f = av₋/Q`. -/
noncomputable def recF (a : ℝ) (lam : ℂ) (t : ℝ) : ℂ := (a : ℂ) * rootVm a lam t / rootQ a 1 lam t

/-- The extension of `e ∈ C_b([X₀, ∞))` to the line, constant below `X₀`. -/
noncomputable def recExt {X₀ : ℝ} (e : Ici X₀ →ᵇ ℂ) (s : ℝ) : ℂ :=
  e ⟨max X₀ s, Set.mem_Ici.mpr (le_max_left X₀ s)⟩

/-- The phase `Φ_e(y) = ∫_{X₀}^y (Q - ê)`. -/
noncomputable def recPhi (a : ℝ) (lam : ℂ) {X₀ : ℝ} (e : Ici X₀ →ᵇ ℂ) (y : ℝ) : ℂ :=
  ∫ s in X₀..y, (rootQ a 1 lam s - recExt e s)

/-- The operator `(Te)(x) = ∫_{(x,∞)} e^{Φ(x) - Φ(t)} f(t) dt`. -/
noncomputable def recT (a : ℝ) (lam : ℂ) {X₀ : ℝ} (e : Ici X₀ →ᵇ ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi x, Complex.exp (recPhi a lam e x - recPhi a lam e t) * recF a lam t

section Operator

variable {a : ℝ} {lam : ℂ} {X₀ : ℝ}

lemma recExt_continuous (e : Ici X₀ →ᵇ ℂ) : Continuous (recExt e) :=
  e.continuous.comp ((continuous_const.max continuous_id).subtype_mk _)

lemma recExt_norm_le (e : Ici X₀ →ᵇ ℂ) (s : ℝ) : ‖recExt e s‖ ≤ ‖e‖ :=
  e.norm_coe_le_norm _

lemma recExt_of_ge (e : Ici X₀ →ᵇ ℂ) {s : ℝ} (hs : X₀ ≤ s) : recExt e s = e ⟨s, hs⟩ := by
  unfold recExt; congr 2; exact max_eq_right hs

lemma recExt_dist (e₁ e₂ : Ici X₀ →ᵇ ℂ) (s : ℝ) :
    ‖recExt e₁ s - recExt e₂ s‖ ≤ dist e₁ e₂ := by
  rw [← dist_eq_norm]; exact e₁.dist_coe_le_dist _

lemma recF_continuous (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) :
    Continuous (recF a lam) :=
  (continuous_const.mul (rootVm_continuous hsec hlam0)).div
    (rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0)
    (rootQ_ne_zero (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0)

lemma recF_norm_le (ha : 0 ≤ a) (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : ‖recF a lam t‖ ≤ 3 * a / 2 := by
  have hvn := rootVm_norm_le ha hsec ht
  have hQpos : 0 < ‖rootQ a 1 lam t‖ :=
    norm_pos_iff.mpr (rootQ_ne_zero (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0 t)
  unfold recF
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    div_le_iff₀ hQpos]
  have := mul_le_mul_of_nonneg_left hvn ha
  linarith

lemma recPhi_hasDerivAt (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (e : Ici X₀ →ᵇ ℂ) (y : ℝ) :
    HasDerivAt (recPhi a lam e) (rootQ a 1 lam y - recExt e y) y := by
  have hc : Continuous fun s => rootQ a 1 lam s - recExt e s :=
    (rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0).sub
      (recExt_continuous e)
  exact (hc.integral_hasStrictDerivAt X₀ y).hasDerivAt

lemma recPhi_continuous (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (e : Ici X₀ →ᵇ ℂ) : Continuous (recPhi a lam e) :=
  continuous_iff_continuousAt.mpr fun y => (recPhi_hasDerivAt hsec hlam0 e y).continuousAt

/-- **The rate**: for `‖e‖ ≤ 12/X₀`, `aX₀² ≥ 96`, `X₀ ≤ x ≤ t`:
`Re(Φ(t) - Φ(x)) ≥ (ax/8)(t - x)`. -/
lemma recPhi_re_lower (ha : 0 ≤ a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) {x t : ℝ} (hx : X₀ ≤ x) (hxt : x ≤ t) :
    a * x / 8 * (t - x) ≤ (recPhi a lam e t - recPhi a lam e x).re := by
  have hc : Continuous fun s => rootQ a 1 lam s - recExt e s :=
    (rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0).sub
      (recExt_continuous e)
  have hsplit : recPhi a lam e t - recPhi a lam e x = ∫ s in x..t, (rootQ a 1 lam s - recExt e s) := by
    unfold recPhi
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [hsplit]
  have hre : (∫ s in x..t, (rootQ a 1 lam s - recExt e s)).re =
      ∫ s in x..t, (rootQ a 1 lam s - recExt e s).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) x t)
    simpa using this.symm
  rw [hre]
  have hlow : ∀ s ∈ Icc x t, a * x / 8 ≤ (rootQ a 1 lam s - recExt e s).re := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec s
    have hQh := rootQ_ge_half ha hsec hs0
    have he' := (recExt_norm_le e s).trans he
    have hre' := Complex.re_le_norm (recExt e s)
    rw [Complex.sub_re]
    have h1 : 12 / X₀ ≤ a * x / 8 := by
      rw [div_le_iff₀ hX₀]
      have : a * X₀ ≤ a * x := mul_le_mul_of_nonneg_left hx ha
      nlinarith
    have h2 : a * x ≤ a * s := mul_le_mul_of_nonneg_left hs.1 ha
    linarith
  have := intervalIntegral.integral_mono_on hxt (by simp)
    ((Complex.reCLM.continuous.comp hc).intervalIntegrable (μ := volume) x t) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  simp only [Function.comp, Complex.reCLM_apply] at this
  linarith

end Operator

/-- `‖e^α - e^β‖ ≤ ‖α - β‖e^M` when `Re α, Re β ≤ M`. -/
lemma norm_cexp_sub_cexp_le {α β : ℂ} {M : ℝ} (hα : α.re ≤ M) (hβ : β.re ≤ M) :
    ‖Complex.exp α - Complex.exp β‖ ≤ ‖α - β‖ * Real.exp M := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => Complex.exp (β + s * (α - β)))
      (Complex.exp (β + s * (α - β)) * (α - β)) (Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => β + (s : ℂ) * (α - β)) (α - β) s := by
      have := ((hasDerivAt_id' s).ofReal_comp.mul_const (α - β)).const_add β
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simp
    exact h1.cexp.hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖Complex.exp (β + s * (α - β)) * (α - β)‖ ≤
      ‖α - β‖ * Real.exp M := by
    intro s hs
    rw [norm_mul, Complex.norm_exp, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have : (β + (s : ℂ) * (α - β)).re = (1 - s) * β.re + s * α.re := by
      simp [Complex.add_re, Complex.mul_re]; ring
    rw [this]
    have h0 := hs.1
    have h1 : s ≤ 1 := hs.2.le
    nlinarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.mpr zero_le_one)
  simpa using this

section Operator2

variable {a : ℝ} {lam : ℂ} {X₀ : ℝ}

lemma recT_integrand_bound (ha : 0 ≤ a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) {x t : ℝ} (hx : X₀ ≤ x) (hxt : x ≤ t) :
    ‖Complex.exp (recPhi a lam e x - recPhi a lam e t) * recF a lam t‖ ≤
      3 * a / 2 * Real.exp (-(a * x / 8 * (t - x))) := by
  rw [norm_mul, Complex.norm_exp]
  have h1 := recPhi_re_lower ha hX₀ haX hsec hlam0 e he hx hxt
  have h2 : (recPhi a lam e x - recPhi a lam e t).re ≤ -(a * x / 8 * (t - x)) := by
    have : (recPhi a lam e x - recPhi a lam e t).re =
        -(recPhi a lam e t - recPhi a lam e x).re := by
      simp only [Complex.sub_re]; ring
    linarith
  have h3 := recF_norm_le ha hsec hlam0 (by linarith : (0 : ℝ) ≤ t)
  calc Real.exp ((recPhi a lam e x - recPhi a lam e t).re) * ‖recF a lam t‖
      ≤ Real.exp (-(a * x / 8 * (t - x))) * (3 * a / 2) :=
        mul_le_mul (Real.exp_le_exp.mpr h2) h3 (norm_nonneg _) (Real.exp_pos _).le
    _ = 3 * a / 2 * Real.exp (-(a * x / 8 * (t - x))) := by ring

lemma recT_integrand_continuous (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (e : Ici X₀ →ᵇ ℂ) (x : ℝ) :
    Continuous fun t => Complex.exp (recPhi a lam e x - recPhi a lam e t) * recF a lam t :=
  ((continuous_const.sub (recPhi_continuous hsec hlam0 e)).cexp).mul (recF_continuous hsec hlam0)

lemma recT_integrable (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) {x : ℝ} (hx : X₀ ≤ x) :
    IntegrableOn (fun t => Complex.exp (recPhi a lam e x - recPhi a lam e t) * recF a lam t)
      (Ioi x) := by
  have hk : 0 < a * x / 8 := by have : 0 < x := by linarith
                                positivity
  obtain ⟨hint, -⟩ := integral_exp_shift (x := x) hk
  refine Integrable.mono' (hint.const_mul (3 * a / 2))
    (recT_integrand_continuous hsec hlam0 e x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact recT_integrand_bound ha.le hX₀ haX hsec hlam0 e he hx (le_of_lt ht)

/-- `|Te(x)| ≤ 12/x`. -/
lemma recT_norm_le (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) {x : ℝ} (hx : X₀ ≤ x) : ‖recT a lam e x‖ ≤ 12 / x := by
  have hx0 : 0 < x := by linarith
  have hk : 0 < a * x / 8 := by positivity
  obtain ⟨hint, hval⟩ := integral_exp_shift (x := x) hk
  unfold recT
  calc ‖∫ t in Ioi x, Complex.exp (recPhi a lam e x - recPhi a lam e t) * recF a lam t‖
      ≤ ∫ t in Ioi x, 3 * a / 2 * Real.exp (-(a * x / 8 * (t - x))) := by
        apply norm_integral_le_of_norm_le (hint.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact recT_integrand_bound ha.le hX₀ haX hsec hlam0 e he hx (le_of_lt ht)
    _ = 3 * a / 2 * (1 / (a * x / 8)) := by rw [integral_const_mul, hval]
    _ = 12 / x := by field_simp; ring

/-- **The Lipschitz bound**: `|Te₁(x) - Te₂(x)| ≤ dist(e₁, e₂)·(3a/2)/(ax/8)²`. -/
lemma recT_lipschitz (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e₁ e₂ : Ici X₀ →ᵇ ℂ)
    (he₁ : ‖e₁‖ ≤ 12 / X₀) (he₂ : ‖e₂‖ ≤ 12 / X₀) {x : ℝ} (hx : X₀ ≤ x) :
    ‖recT a lam e₁ x - recT a lam e₂ x‖ ≤ dist e₁ e₂ * (3 * a / 2) / (a * x / 8) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hk : 0 < a * x / 8 := by positivity
  obtain ⟨hint, hval⟩ := integral_lin_exp_shift (x := x) hk
  have hc : ∀ (e : Ici X₀ →ᵇ ℂ), Continuous fun s => rootQ a 1 lam s - recExt e s := fun e =>
    (rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0).sub
      (recExt_continuous e)
  unfold recT
  rw [← integral_sub (recT_integrable ha hX₀ haX hsec hlam0 e₁ he₁ hx)
    (recT_integrable ha hX₀ haX hsec hlam0 e₂ he₂ hx)]
  calc ‖∫ t in Ioi x, (Complex.exp (recPhi a lam e₁ x - recPhi a lam e₁ t) * recF a lam t -
        Complex.exp (recPhi a lam e₂ x - recPhi a lam e₂ t) * recF a lam t)‖
      ≤ ∫ t in Ioi x, dist e₁ e₂ * (3 * a / 2) * ((t - x) * Real.exp (-(a * x / 8 * (t - x)))) := by
        apply norm_integral_le_of_norm_le (hint.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hxt : x ≤ t := le_of_lt ht
        rw [← sub_mul, norm_mul]
        -- the phases
        have hα : ∀ (e : Ici X₀ →ᵇ ℂ), ‖e‖ ≤ 12 / X₀ →
            (recPhi a lam e x - recPhi a lam e t).re ≤ -(a * x / 8 * (t - x)) := by
          intro e he
          have h1 := recPhi_re_lower ha.le hX₀ haX hsec hlam0 e he hx hxt
          have : (recPhi a lam e x - recPhi a lam e t).re =
              -(recPhi a lam e t - recPhi a lam e x).re := by
            simp only [Complex.sub_re]; ring
          linarith
        have hdiff : (recPhi a lam e₁ x - recPhi a lam e₁ t) - (recPhi a lam e₂ x - recPhi a lam e₂ t) =
            ∫ s in x..t, (recExt e₁ s - recExt e₂ s) := by
          unfold recPhi
          rw [intervalIntegral.integral_interval_sub_left ((hc e₁).intervalIntegrable _ _)
            ((hc e₁).intervalIntegrable _ _),
            intervalIntegral.integral_interval_sub_left ((hc e₂).intervalIntegrable _ _)
            ((hc e₂).intervalIntegrable _ _)]
          rw [← intervalIntegral.integral_sub ((hc e₁).intervalIntegrable _ _)
            ((hc e₂).intervalIntegrable _ _), intervalIntegral.integral_symm x t,
            ← intervalIntegral.integral_neg]
          congr 1; funext s; ring
        have hdn : ‖(recPhi a lam e₁ x - recPhi a lam e₁ t) - (recPhi a lam e₂ x - recPhi a lam e₂ t)‖
            ≤ dist e₁ e₂ * (t - x) := by
          rw [hdiff]
          have := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := x) (b := t) (C := dist e₁ e₂) (f := fun s => recExt e₁ s - recExt e₂ s)
            (fun s _ => recExt_dist e₁ e₂ s)
          rwa [abs_of_nonneg (by linarith)] at this
        have hexp := norm_cexp_sub_cexp_le (hα e₁ he₁) (hα e₂ he₂)
        have hf := recF_norm_le ha.le hsec hlam0 (by linarith : (0 : ℝ) ≤ t)
        calc ‖Complex.exp (recPhi a lam e₁ x - recPhi a lam e₁ t) -
              Complex.exp (recPhi a lam e₂ x - recPhi a lam e₂ t)‖ * ‖recF a lam t‖
            ≤ (dist e₁ e₂ * (t - x) * Real.exp (-(a * x / 8 * (t - x)))) * (3 * a / 2) :=
              mul_le_mul (hexp.trans (mul_le_mul_of_nonneg_right hdn (Real.exp_pos _).le)) hf
                (norm_nonneg _) (by have := dist_nonneg (x := e₁) (y := e₂)
                                    have : 0 ≤ t - x := by linarith
                                    positivity)
          _ = dist e₁ e₂ * (3 * a / 2) * ((t - x) * Real.exp (-(a * x / 8 * (t - x)))) := by ring
    _ = dist e₁ e₂ * (3 * a / 2) * (1 / (a * x / 8) ^ 2) := by rw [integral_const_mul, hval]
    _ = dist e₁ e₂ * (3 * a / 2) / (a * x / 8) ^ 2 := by ring

end Operator2

/-! ### The fixed point -/

section FixedPoint

variable {a : ℝ} {lam : ℂ} {X₀ : ℝ}

lemma recPhi_self (e : Ici X₀ →ᵇ ℂ) : recPhi a lam e X₀ = 0 := intervalIntegral.integral_same

lemma recG_continuous (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (e : Ici X₀ →ᵇ ℂ) :
    Continuous fun t => Complex.exp (-recPhi a lam e t) * recF a lam t :=
  ((recPhi_continuous hsec hlam0 e).neg.cexp).mul (recF_continuous hsec hlam0)

lemma recG_integrable (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) :
    IntegrableOn (fun t => Complex.exp (-recPhi a lam e t) * recF a lam t) (Ioi X₀) := by
  have := recT_integrable ha hX₀ haX hsec hlam0 e he (le_refl X₀)
  simpa [recPhi_self] using this

/-- The FTC form of the operator. -/
lemma recT_eq_ftc (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) {x : ℝ} (hx : X₀ ≤ x) :
    recT a lam e x = Complex.exp (recPhi a lam e x) *
      ((∫ t in Ioi X₀, Complex.exp (-recPhi a lam e t) * recF a lam t) -
        ∫ t in X₀..x, Complex.exp (-recPhi a lam e t) * recF a lam t) := by
  have hg := recG_integrable ha hX₀ haX hsec hlam0 e he
  have hsplit : (∫ t in Ioi X₀, Complex.exp (-recPhi a lam e t) * recF a lam t) -
      (∫ t in X₀..x, Complex.exp (-recPhi a lam e t) * recF a lam t) =
      ∫ t in Ioi x, Complex.exp (-recPhi a lam e t) * recF a lam t := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hg hx]; ring
  rw [hsplit]
  unfold recT
  rw [← integral_const_mul]
  congr 1; funext t
  rw [sub_eq_add_neg, Complex.exp_add]; ring

/-- The derivative of the FTC form. -/
lemma recFtc_hasDerivAt (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (e : Ici X₀ →ᵇ ℂ) (K : ℂ) (x : ℝ) :
    HasDerivAt (fun x => Complex.exp (recPhi a lam e x) *
        (K - ∫ t in X₀..x, Complex.exp (-recPhi a lam e t) * recF a lam t))
      ((rootQ a 1 lam x - recExt e x) * (Complex.exp (recPhi a lam e x) *
        (K - ∫ t in X₀..x, Complex.exp (-recPhi a lam e t) * recF a lam t)) - recF a lam x) x := by
  have h1 := (recPhi_hasDerivAt (a := a) hsec hlam0 e x).cexp
  have h2 := ((recG_continuous (a := a) hsec hlam0 e).integral_hasStrictDerivAt X₀ x).hasDerivAt
  have h3 := h1.mul (h2.const_sub K)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have : Complex.exp (recPhi a lam e x) * (-(Complex.exp (-recPhi a lam e x) * recF a lam x)) =
      -recF a lam x := by
    rw [mul_neg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [this]; ring

lemma recFtc_continuous (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (e : Ici X₀ →ᵇ ℂ) (K : ℂ) :
    Continuous (fun x => Complex.exp (recPhi a lam e x) *
        (K - ∫ t in X₀..x, Complex.exp (-recPhi a lam e t) * recF a lam t)) :=
  continuous_iff_continuousAt.mpr fun x => (recFtc_hasDerivAt hsec hlam0 e K x).continuousAt

/-- The operator as a bounded continuous function on `[X₀, ∞)`, for `‖e‖ ≤ 12/X₀`. -/
noncomputable def recTb (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) : Ici X₀ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici X₀ => recT a lam e x)
    (((recFtc_continuous hsec hlam0 e _).comp continuous_subtype_val).congr
      fun x => (recT_eq_ftc ha hX₀ haX hsec hlam0 e he x.2).symm)
    (12 / X₀) (fun x => (recT_norm_le ha hX₀ haX hsec hlam0 e he x.2).trans
      (div_le_div_of_nonneg_left (by norm_num) hX₀ x.2))

lemma recTb_apply (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) (x : Ici X₀) :
    recTb ha hX₀ haX hsec hlam0 e he x = recT a lam e x := rfl

lemma recTb_norm_le (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 96 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (e : Ici X₀ →ᵇ ℂ)
    (he : ‖e‖ ≤ 12 / X₀) : ‖recTb ha hX₀ haX hsec hlam0 e he‖ ≤ 12 / X₀ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
    (recT_norm_le ha hX₀ haX hsec hlam0 e he x.2).trans
      (div_le_div_of_nonneg_left (by norm_num) hX₀ x.2)

/-- **The fixed point**: for `aX₀² ≥ 192` there is a continuous `E` with
`E' = (Q - E)E - f` on `(X₀, ∞)` and `|E(x)| ≤ 12/x` on `[X₀, ∞)`. -/
theorem recessive_error_exists (ha : 0 < a) (hX₀ : 0 < X₀) (haX : 192 ≤ a * X₀ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) :
    ∃ E : ℝ → ℂ, Continuous E ∧
      (∀ x, X₀ < x → HasDerivAt E ((rootQ a 1 lam x - E x) * E x - recF a lam x) x) ∧
      (∀ x, X₀ ≤ x → ‖E x‖ ≤ 12 / x) := by
  have haX96 : 96 ≤ a * X₀ ^ 2 := by linarith
  set B := Metric.closedBall (0 : Ici X₀ →ᵇ ℂ) (12 / X₀) with hB
  have hmem : ∀ e : B, ‖(e : Ici X₀ →ᵇ ℂ)‖ ≤ 12 / X₀ := fun e => mem_closedBall_zero_iff.mp e.2
  let T : B → B := fun e => ⟨recTb ha hX₀ haX96 hsec hlam0 e.1 (hmem e),
    mem_closedBall_zero_iff.mpr (recTb_norm_le ha hX₀ haX96 hsec hlam0 e.1 (hmem e))⟩
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun e₁ e₂ => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have hd0 := dist_nonneg (x := e₁.1) (y := e₂.1)
    have hK : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hK]
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro x
    rw [dist_eq_norm]
    show ‖recT a lam e₁.1 x - recT a lam e₂.1 x‖ ≤ 1 / 2 * dist e₁.1 e₂.1
    have hx0 : 0 < (x : ℝ) := lt_of_lt_of_le hX₀ x.2
    refine (recT_lipschitz ha hX₀ haX96 hsec hlam0 e₁.1 e₂.1 (hmem e₁) (hmem e₂) x.2).trans ?_
    have hax : 192 ≤ a * (x : ℝ) ^ 2 := by
      have : X₀ ^ 2 ≤ (x : ℝ) ^ 2 := pow_le_pow_left₀ hX₀.le x.2 2
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have e1 : 1 / 2 * dist e₁.1 e₂.1 * (a * (x : ℝ) / 8) ^ 2 =
        dist e₁.1 e₂.1 * (a * (a * (x : ℝ) ^ 2) / 128) := by ring
    rw [e1]
    have : dist e₁.1 e₂.1 * (3 * a / 2) ≤ dist e₁.1 e₂.1 * (a * (a * (x : ℝ) ^ 2) / 128) := by
      apply mul_le_mul_of_nonneg_left _ hd0
      nlinarith
    linarith
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  set e := ContractingWith.fixedPoint T hT with he_def
  have hfix : T e = e := ContractingWith.fixedPoint_isFixedPt hT
  have hfix' : ∀ x : Ici X₀, recT a lam e.1 x = e.1 x := by
    intro x
    have := congrArg (fun f : B => (f : Ici X₀ →ᵇ ℂ) x) hfix
    simpa [T, recTb_apply] using this
  refine ⟨recExt e.1, recExt_continuous e.1, ?_, ?_⟩
  · intro x hx
    set K := ∫ t in Ioi X₀, Complex.exp (-recPhi a lam e.1 t) * recF a lam t
    have hftc := recFtc_hasDerivAt (a := a) hsec hlam0 e.1 K x
    have heq : ∀ y, X₀ ≤ y → recExt e.1 y = Complex.exp (recPhi a lam e.1 y) *
        (K - ∫ t in X₀..y, Complex.exp (-recPhi a lam e.1 t) * recF a lam t) := by
      intro y hy
      rw [recExt_of_ge e.1 hy, ← hfix' ⟨y, hy⟩]
      exact recT_eq_ftc ha hX₀ haX96 hsec hlam0 e.1 (hmem e) hy
    have hev : recExt e.1 =ᶠ[𝓝 x] fun y => Complex.exp (recPhi a lam e.1 y) *
        (K - ∫ t in X₀..y, Complex.exp (-recPhi a lam e.1 t) * recF a lam t) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using heq y (le_of_lt hy)
    refine (hftc.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [← heq x hx.le]
  · intro x hx
    rw [recExt_of_ge e.1 hx, ← hfix' ⟨x, hx⟩]
    exact recT_norm_le ha hX₀ haX96 hsec hlam0 e.1 (hmem e) hx

end FixedPoint

/-! ### The recessive solution -/

/-- The linear (Taylor) extension below `X₁`: `E` on `[X₁, ∞)`, `E(X₁) + D(x - X₁)` below. -/
noncomputable def taylorExt (E : ℝ → ℂ) (X₁ : ℝ) (D : ℂ) (x : ℝ) : ℂ :=
  if X₁ ≤ x then E x else E X₁ + D * ((x - X₁ : ℝ) : ℂ)

lemma taylorExt_of_ge {E : ℝ → ℂ} {X₁ : ℝ} {D : ℂ} {x : ℝ} (hx : X₁ ≤ x) :
    taylorExt E X₁ D x = E x := by
  unfold taylorExt; simp [hx]

lemma lin_hasDerivAt (c D : ℂ) (X₁ x : ℝ) :
    HasDerivAt (fun y : ℝ => c + D * ((y - X₁ : ℝ) : ℂ)) D x := by
  have := (((hasDerivAt_id' x).sub_const X₁).ofReal_comp.const_mul D).const_add c
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp

/-- The Taylor extension of a function differentiable on `(X₀, ∞)` is differentiable on the
line, for `X₀ < X₁`. -/
lemma taylorExt_hasDerivAt {E E' : ℝ → ℂ} {X₀ X₁ : ℝ} (hX : X₀ < X₁)
    (hE : ∀ x, X₀ < x → HasDerivAt E (E' x) x) (x : ℝ) :
    HasDerivAt (taylorExt E X₁ (E' X₁)) (if X₁ ≤ x then E' x else E' X₁) x := by
  rcases lt_trichotomy x X₁ with hlt | heq | hgt
  · have hne : ¬ X₁ ≤ x := not_le.mpr hlt
    simp only [hne, ↓reduceIte]
    refine (lin_hasDerivAt (E X₁) (E' X₁) X₁ x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    have hny : ¬ X₁ ≤ y := not_le.mpr (show y < X₁ from hy)
    simp only [taylorExt, hny, ↓reduceIte]
  · subst heq
    simp only [le_refl, ↓reduceIte]
    have h1 : HasDerivWithinAt (taylorExt E x (E' x)) (E' x) (Iic x) x := by
      refine (lin_hasDerivAt (E x) (E' x) x x).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (mem_Iic.mp hy) with h | h
        · subst h; simp [taylorExt]
        · have hny : ¬ x ≤ y := not_le.mpr h
          simp only [taylorExt, hny, ↓reduceIte]
      · simp [taylorExt]
    have h2 : HasDerivWithinAt (taylorExt E x (E' x)) (E' x) (Ici x) x := by
      refine (hE x (by linarith)).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · exact taylorExt_of_ge (mem_Ici.mp hy)
      · exact taylorExt_of_ge le_rfl
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · simp only [hgt.le, ↓reduceIte]
    refine (hE x (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact taylorExt_of_ge (le_of_lt hy)

section Construction

variable {a : ℝ} {lam : ℂ}

/-- **The recessive solution** (`outv4:theorem`, `(outv4:recessive-integral)`): for `a > 0`,
`aX₁² ≥ 200` and `λ ≠ 0` in the `1/48`-sector there is a `C²` solution `g₋` of
`g₋'' + axg₋' = λg₋` on `[X₁, ∞)`, zero-free on the line, with `e₋ = g₋'/g₋ - v₋ → 0` and
`|e₋(x)| ≤ 12/x` on `[X₁, ∞)`. It is built from the fixed point `e₋` of the backward operator,
`g₋ = exp ∫_{X₁}^x (v₋ + e₋)`. -/
theorem recessive_exists {X₁ : ℝ} (ha : 0 < a) (hX₁ : 0 < X₁) (haX : 200 ≤ a * X₁ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) :
    ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
      Continuous gm ∧ Continuous gm1 ∧
      (∀ x, X₁ ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x) ∧
      (∀ x, gm x ≠ 0) ∧
      Tendsto (fun x => gm1 x / gm x - rootVm a lam x) atTop (𝓝 0) ∧
      (∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVm a lam x‖ ≤ 12 / x) := by
  set X₀ := 49 / 50 * X₁ with hX₀def
  have hX₀ : 0 < X₀ := by positivity
  have hX01 : X₀ < X₁ := by rw [hX₀def]; linarith
  have haX₀ : 192 ≤ a * X₀ ^ 2 := by
    have : a * X₀ ^ 2 = 2401 / 2500 * (a * X₁ ^ 2) := by rw [hX₀def]; ring
    rw [this]; linarith
  obtain ⟨E, hEc, hEd, hEb⟩ := recessive_error_exists ha hX₀ haX₀ hsec hlam0
  set E' : ℝ → ℂ := fun x => (rootQ a 1 lam x - E x) * E x - recF a lam x with hE'def
  set Et := taylorExt E X₁ (E' X₁) with hEtdef
  set Et' : ℝ → ℂ := fun x => if X₁ ≤ x then E' x else E' X₁ with hEt'def
  have hEt : ∀ x, HasDerivAt Et (Et' x) x := fun x => taylorExt_hasDerivAt hX01 hEd x
  set U : ℝ → ℂ := fun x => rootVm a lam x + Et x with hUdef
  set U' : ℝ → ℂ := fun x => recF a lam x + Et' x with hU'def
  have hU : ∀ x, HasDerivAt U (U' x) x := fun x =>
    (rootVm_hasDerivAt (a := a) hsec hlam0 x).add (hEt x)
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  set gm : ℝ → ℂ := fun x => Complex.exp (∫ t in X₁..x, U t) with hgmdef
  have hgm : ∀ x, HasDerivAt gm (U x * gm x) x := by
    intro x
    have := ((hUc.integral_hasStrictDerivAt X₁ x).hasDerivAt).cexp
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  have hgm0 : ∀ x, gm x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hratio : ∀ x, U x * gm x / gm x - rootVm a lam x = Et x := by
    intro x
    rw [mul_div_assoc, div_self (hgm0 x), mul_one]
    simp only [hUdef]; ring
  refine ⟨gm, fun x => U x * gm x, fun x => (U' x + U x ^ 2) * gm x, hgm, ?_, ?_, ?_, ?_,
    hgm0, ?_, ?_⟩
  · intro x
    have := (hU x).mul (hgm x)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  · exact continuous_iff_continuousAt.mpr fun x => (hgm x).continuousAt
  · exact hUc.mul (continuous_iff_continuousAt.mpr fun x => (hgm x).continuousAt)
  · intro x hx
    have hEtx : Et x = E x := taylorExt_of_ge hx
    have hEt'x : Et' x = E' x := by simp only [hEt'def, hx, ↓reduceIte]
    have hquad := rootVm_quadratic (a := a) hsec x
    have hQv : rootQ a 1 lam x = -2 * rootVm a lam x - ((a * x : ℝ) : ℂ) := by
      unfold rootVm; ring
    simp only [hUdef, hU'def, hEtx, hEt'x, hE'def]
    rw [hQv]
    linear_combination gm x * hquad
  · have h12 : Tendsto (fun x : ℝ => 12 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h12
    filter_upwards [eventually_ge_atTop X₁] with x hx
    have hEtx : Et x = E x := taylorExt_of_ge hx
    rw [hratio x, hEtx]
    exact hEb x (by linarith)
  · intro x hx
    have hEtx : Et x = E x := taylorExt_of_ge hx
    rw [hratio x, hEtx]
    exact hEb x (by linarith)

end Construction

end ThermoBlowup
