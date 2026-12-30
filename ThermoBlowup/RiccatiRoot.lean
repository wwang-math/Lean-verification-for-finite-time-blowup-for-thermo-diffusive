/-
Copyright (c) 2026. All rights reserved.

# Tools for the complex Riccati bootstrap (`outv4:theorem`, `nativesectorv4:robin`,
`largeinterv4:cold`)

* `vc_bound`: for a complex linear equation `e' = -ωe + f` with an integrating factor `I`
  (`I' = ωI`, `I ≠ 0`), `Re ω ≥ κ > 0` and `|f| ≤ F` on `[x₀, x]`,
  `|e(x)| ≤ |e(x₀)|e^{-κ(x - x₀)} + F/κ`.
* `first_exit_bootstrap`: if `|e(0)| < Bq(0)` and the a priori bound on `[0, x]` always improves
  to `|e(x)| ≤ (B/2)q(x)`, then `|e| ≤ Bq` on `[0, X]` (continuity argument at the first exit
  time).
-/
import ThermoBlowup.ConeProperty

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- The derivative of `|I|²` along `I' = ωI` is `2 Re ω |I|²`. -/
lemma normSq_hasDerivAt_of_linear {I : ℝ → ℂ} {ω : ℂ} {y : ℝ} (hI : HasDerivAt I (ω * I y) y) :
    HasDerivAt (fun y => ‖I y‖ ^ 2) (2 * ω.re * ‖I y‖ ^ 2) y := by
  have hconj : HasDerivAt (fun y => conj (I y)) (conj (ω * I y)) y := by
    have := hI.star
    simpa [Complex.star_def] using this
  have hprod := hI.fun_mul hconj
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hprod)
  have e1 : (fun y => ‖I y‖ ^ 2) = fun y => (Complex.reCLM ∘ fun y => I y * conj (I y)) y := by
    funext t
    simp only [Function.comp, Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [e1]
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, map_mul]
  have hn : I y * conj (I y) = ((‖I y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : ω * I y * conj (I y) + I y * (conj ω * conj (I y)) =
      (ω + conj ω) * ((‖I y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hn]; ring
  rw [this, Complex.add_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **The variation-of-constants bound with an integrating factor.** -/
theorem vc_bound {e ω f I : ℝ → ℂ} {x₀ x κ F : ℝ} (hx : x₀ ≤ x) (hκ : 0 < κ)
    (he : ∀ y ∈ Icc x₀ x, HasDerivAt e (-(ω y) * e y + f y) y)
    (hI : ∀ y ∈ Icc x₀ x, HasDerivAt I (ω y * I y) y) (hI0 : ∀ y ∈ Icc x₀ x, I y ≠ 0)
    (hfc : ContinuousOn f (Icc x₀ x))
    (hω : ∀ y ∈ Icc x₀ x, κ ≤ (ω y).re) (hf : ∀ y ∈ Icc x₀ x, ‖f y‖ ≤ F) :
    ‖e x‖ ≤ ‖e x₀‖ * Real.exp (-(κ * (x - x₀))) + F / κ := by
  have hF : 0 ≤ F := le_trans (norm_nonneg _) (hf x₀ (left_mem_Icc.mpr hx))
  -- `|I(t)| ≤ |I(y)|e^{-κ(y - t)}` for `t ≤ y`
  have hDer : ∀ y ∈ Icc x₀ x, HasDerivAt (fun y => ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)))
      (2 * (ω y).re * ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)) +
        ‖I y‖ ^ 2 * (Real.exp (-(2 * κ * y)) * -(2 * κ * 1))) y := fun y hy =>
    (normSq_hasDerivAt_of_linear (hI y hy)).fun_mul
      ((hasDerivAt_id' y).const_mul (2 * κ)).neg.exp
  have hmono : MonotoneOn (fun y => ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y))) (Icc x₀ x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x₀ x)
    · intro y hy
      exact (hDer y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hDer y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hyI := Ioo_subset_Icc_self hy
      rw [(hDer y hyI).deriv]
      have h1 := hω y hyI
      have h2 : 0 ≤ ‖I y‖ ^ 2 := sq_nonneg _
      have h3 := Real.exp_pos (-(2 * κ * y))
      have : 2 * (ω y).re * ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)) +
          ‖I y‖ ^ 2 * (Real.exp (-(2 * κ * y)) * -(2 * κ * 1)) =
          2 * ((ω y).re - κ) * ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)) := by ring
      rw [this]
      have : 0 ≤ (ω y).re - κ := by linarith
      positivity
  have hratio : ∀ t ∈ Icc x₀ x, ‖I t‖ ≤ ‖I x‖ * Real.exp (-(κ * (x - t))) := by
    intro t ht
    have h := hmono ht (right_mem_Icc.mpr hx) ht.2
    simp only at h
    have hsq : ‖I t‖ ^ 2 ≤ (‖I x‖ * Real.exp (-(κ * (x - t)))) ^ 2 := by
      have e1 : (‖I x‖ * Real.exp (-(κ * (x - t)))) ^ 2 =
          ‖I x‖ ^ 2 * Real.exp (-(2 * κ * x)) * Real.exp (2 * κ * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast; ring
      rw [e1]
      have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (2 * κ * t)).le
      calc ‖I t‖ ^ 2 = ‖I t‖ ^ 2 * Real.exp (-(2 * κ * t)) * Real.exp (2 * κ * t) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := h2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  -- `J = eI` has `J' = fI`
  have hJ : ∀ y ∈ uIcc x₀ x, HasDerivAt (fun y => e y * I y) (f y * I y) y := by
    intro y hy
    rw [uIcc_of_le hx] at hy
    refine ((he y hy).fun_mul (hI y hy)).congr_deriv ?_
    ring
  have hIc : ContinuousOn I (Icc x₀ x) := fun y hy => (hI y hy).continuousAt.continuousWithinAt
  have hfI : IntervalIntegrable (fun y => f y * I y) volume x₀ x :=
    ((hfc.mul hIc).mono (by rw [uIcc_of_le hx])).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ hfI
  have hJx : e x * I x = e x₀ * I x₀ + ∫ y in x₀..x, f y * I y := by linear_combination -hFTC
  -- estimate
  have hIx : 0 < ‖I x‖ := norm_pos_iff.mpr (hI0 x (right_mem_Icc.mpr hx))
  have hint : ‖∫ y in x₀..x, f y * I y‖ ≤ ∫ y in x₀..x, F * (‖I x‖ * Real.exp (-(κ * (x - y)))) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hx
    · filter_upwards with y hy
      have hy' : y ∈ Icc x₀ x := ⟨hy.1.le, hy.2⟩
      rw [norm_mul]
      exact mul_le_mul (hf y hy') (hratio y hy') (norm_nonneg _) hF
    · exact (by fun_prop : Continuous fun y => F * (‖I x‖ * Real.exp (-(κ * (x - y))))).intervalIntegrable _ _
  have hexpint : ∫ y in x₀..x, Real.exp (-(κ * (x - y))) ≤ 1 / κ := by
    have hd : ∀ y ∈ uIcc x₀ x, HasDerivAt (fun y => Real.exp (-(κ * (x - y))) / κ)
        (Real.exp (-(κ * (x - y)))) y := by
      intro y _
      have h0 := ((hasDerivAt_id' y).const_sub x).const_mul κ
      have h1 : HasDerivAt (fun y => -(κ * (x - y))) κ y :=
        (h0.neg.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      refine (h1.exp.div_const κ).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y => Real.exp (-(κ * (x - y)))).intervalIntegrable _ _)]
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (-(κ * (x - x₀))) / κ := by positivity
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hkey : ‖e x‖ * ‖I x‖ ≤ ‖e x₀‖ * ‖I x₀‖ + F * (‖I x‖ * (1 / κ)) := by
    have h1 : ‖e x * I x‖ ≤ ‖e x₀ * I x₀‖ + ‖∫ y in x₀..x, f y * I y‖ := by
      rw [hJx]; exact norm_add_le _ _
    rw [norm_mul, norm_mul] at h1
    have h2 : F * (‖I x‖ * ∫ y in x₀..x, Real.exp (-(κ * (x - y)))) ≤ F * (‖I x‖ * (1 / κ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpint hIx.le) hF
    linarith
  have hI0x := hratio x₀ (left_mem_Icc.mpr hx)
  have h3 : ‖e x₀‖ * ‖I x₀‖ ≤ ‖e x₀‖ * (‖I x‖ * Real.exp (-(κ * (x - x₀)))) :=
    mul_le_mul_of_nonneg_left hI0x (norm_nonneg _)
  have h4 : ‖e x‖ * ‖I x‖ ≤ (‖e x₀‖ * Real.exp (-(κ * (x - x₀))) + F / κ) * ‖I x‖ := by
    have : (‖e x₀‖ * Real.exp (-(κ * (x - x₀))) + F / κ) * ‖I x‖ =
        ‖e x₀‖ * (‖I x‖ * Real.exp (-(κ * (x - x₀)))) + F * (‖I x‖ * (1 / κ)) := by
      field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_right h4 hIx

/-- **The first-exit bootstrap.** -/
theorem first_exit_bootstrap {e : ℝ → ℂ} {q : ℝ → ℝ} {X B : ℝ} (hX : 0 ≤ X) (hB : 0 < B)
    (hec : ContinuousOn e (Icc 0 X)) (hqc : ContinuousOn q (Icc 0 X))
    (hq : ∀ x ∈ Icc 0 X, 0 < q x) (h0 : ‖e 0‖ < B * q 0)
    (himp : ∀ x ∈ Icc 0 X, (∀ y ∈ Icc 0 x, ‖e y‖ ≤ B * q y) → ‖e x‖ ≤ B / 2 * q x) :
    ∀ x ∈ Icc 0 X, ‖e x‖ ≤ B * q x := by
  by_contra hcon
  push Not at hcon
  set S := {x ∈ Icc 0 X | B * q x < ‖e x‖} with hS
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hlt⟩ := hcon; exact ⟨x, hx, hlt⟩
  have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set xs := sInf S with hxs
  have hxsI : xs ∈ Icc 0 X := by
    constructor
    · exact le_csInf hSne fun x hx => hx.1.1
    · obtain ⟨x, hx⟩ := hSne
      exact le_trans (csInf_le hSbdd hx) hx.1.2
  -- below `xs` the bound holds
  have hbelow : ∀ y ∈ Icc 0 xs, y < xs → ‖e y‖ ≤ B * q y := by
    intro y hy hlt
    by_contra h; push Not at h
    have hyS : y ∈ S := ⟨⟨hy.1, le_trans hy.2 hxsI.2⟩, h⟩
    exact absurd (csInf_le hSbdd hyS) (not_le.mpr hlt)
  -- at `xs` the bound holds
  have hat : ‖e xs‖ ≤ B * q xs := by
    rcases eq_or_lt_of_le hxsI.1 with hz | hpos
    · rw [← hz]; exact h0.le
    · have hcont : ContinuousWithinAt (fun y => B * q y - ‖e y‖) (Icc 0 xs) xs :=
        ((continuousWithinAt_const.mul (hqc xs hxsI)).sub (hec xs hxsI).norm).mono
          (Icc_subset_Icc le_rfl hxsI.2)
      have hlim : Tendsto (fun y => B * q y - ‖e y‖) (𝓝[<] xs) (𝓝 (B * q xs - ‖e xs‖)) := by
        have h1 : 𝓝[<] xs ≤ 𝓝[Icc 0 xs] xs := by
          apply nhdsWithin_le_of_mem
          exact mem_of_superset (Ioo_mem_nhdsLT hpos) Ioo_subset_Icc_self
        exact hcont.tendsto.mono_left h1
      have hev : ∀ᶠ y in 𝓝[<] xs, 0 ≤ B * q y - ‖e y‖ := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
        have := hbelow y ⟨hy.1.le, hy.2.le⟩ hy.2
        linarith
      have := ge_of_tendsto hlim hev
      linarith
  have himp' := himp xs hxsI (fun y hy => by
    rcases eq_or_lt_of_le hy.2 with heq | hlt
    · rw [heq]; exact hat
    · exact hbelow y hy hlt)
  -- `xs` is in the closure of `S`, where `‖e‖ ≥ Bq`
  have hclosed : IsClosed {x ∈ Icc 0 X | B * q x ≤ ‖e x‖} := by
    have : ContinuousOn (fun x => ‖e x‖ - B * q x) (Icc 0 X) :=
      hec.norm.sub (continuousOn_const.mul hqc)
    have h := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    convert h using 1
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
  have hmem : xs ∈ {x ∈ Icc 0 X | B * q x ≤ ‖e x‖} := by
    apply hclosed.closure_subset
    have hsub : S ⊆ {x ∈ Icc 0 X | B * q x ≤ ‖e x‖} := fun x hx => ⟨hx.1, hx.2.le⟩
    exact closure_mono hsub (csInf_mem_closure hSne hSbdd)
  have hqxs := hq xs hxsI
  have : B * q xs ≤ B / 2 * q xs := le_trans hmem.2 himp'
  nlinarith

end ThermoBlowup
