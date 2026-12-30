/-
# Task B, part 8: the bounds of the spectral derivatives (milestone M5, equation
`agmonv4:spectral-derivatives`)

With `c = 1/65` and `R = |z|`, on the smaller sector (`ScalarData.Inner`):

* `deriv1_bound`: `(e^{c√R|x - y|}|∂_zΦ̂_z(x, y)|)² ≤ 2²⁴/R³`, i.e. `|∂_zΦ̂_z| ≤ 2¹²R^{-3/2}e^{-c√R|x-y|}`;
* `deriv2_bound`: `(e^{c√R|x - y|}|∂_z²Φ̂_z(x, y)|)² ≤ 2³⁶/R⁵`, i.e.
  `|∂_z²Φ̂_z| ≤ 2¹⁸R^{-5/2}e^{-c√R|x-y|}`;
* `deriv_rows_cols`: the rows and columns of the derivative kernels,
  `∂_zΦ̂_z(x, y) = -√m(x)(Φ_zj_y)^(x) = -conj(√m(y)(Φ_z*k_x)^(y))` and
  `∂_z²Φ̂_z(x, y) = 2√m(x)(Φ_z²j_y)^(x) = 2conj(√m(y)(Φ_z*²k_x)^(y))`, with weighted norms
  `(∫e^{2c√R|· - x|}|Φ_z*k_x|²m)² ≤ 2⁴⁴/R⁷` (`R^{-1-3/4}` for the norm),
  `(∫e^{2c√R|· - x|}|Φ_z*²k_x|²m)² ≤ 2⁶⁴/R¹¹` (`R^{-2-3/4}`), and the same for the columns.

Tools: the weighted Cauchy–Schwarz inequality `weighted_cs` (through the bounded weights
`e^{±cψ_n}` and the Lipschitz bound of `ψ_n`) and the weighted operator bound `weighted_apply`
(M2 through the truncated weights and Fatou's lemma).

In the paper's form: `kernel_bound'` (`|Φ̂_z(x, y)| ≤ 128R^{-1/2}e^{-c√R|x-y|}`), `deriv1_bound'`,
`deriv2_bound'`; `agmonv4_scalar` collects all the estimates of Theorem `agmonv4:scalar` for
`|arg z| ≤ π/2 + δ₀`, `0 ≤ δ₀ < π/8`, `|z| ≥ 20a`; and `agmonv4_spectral_derivatives` states the
derivative bounds with Lean's `deriv` (`kernel_deriv2`: the derivative of `deriv (z ↦ Φ̂_z(x, y))`
on the open set `Re z > -(2/5)|z|`, `|z| > 20a`), for `|z| ≥ 21a`.
-/
import ThermoBlowup.AgmonScalar7

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-- `ψ_n` is `1`-Lipschitz. -/
lemma psi_lipschitz (n : ℕ) (s t : ℝ) : |psi n s - psi n t| ≤ |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := psi n) (f' := psiD n)
    (s := Set.univ) (C := 1) (fun x _ => (hasDerivAt_psi n x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact abs_psiD_le n x) convex_univ (mem_univ t)
    (mem_univ s)
  simpa [Real.norm_eq_abs] using h

section Weighted

variable {a : ℝ} {ha : 0 < a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma exp_psi_bound (n : ℕ) (y : ℝ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    |Real.exp (c * psi n (t - y))| ≤ Real.exp (c * ((n : ℝ) + 1)) := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (psi_le n _) hc)

lemma exp_neg_psi_bound (n : ℕ) (y : ℝ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    |Real.exp (-(c * psi n (t - y)))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by have := psi_nonneg n (t - y); nlinarith)

lemma meas_exp_psi (n : ℕ) (y c : ℝ) : Measurable fun t => Real.exp (c * psi n (t - y)) :=
  (Real.continuous_exp.comp (continuous_const.mul ((continuous_psi n).comp
    (continuous_id.sub continuous_const)))).measurable

lemma meas_exp_neg_psi (n : ℕ) (y c : ℝ) : Measurable fun t => Real.exp (-(c * psi n (t - y))) :=
  (Real.continuous_exp.comp (continuous_const.mul ((continuous_psi n).comp
    (continuous_id.sub continuous_const))).neg).measurable

/-- `∫W²|u|²` is dominated by an integrable weight. -/
lemma integral_sq_weight_le {W G : ℝ → ℝ} (u : 𝓗) (hG : Integrable (fun t => G t * ‖u t‖ ^ 2)
    (ouMeasure a)) (hWm : Measurable W) {C : ℝ} (hC : ∀ t, |W t| ≤ C)
    (hWG : ∀ t, W t ^ 2 ≤ G t) :
    ∫ t, W t ^ 2 * ‖u t‖ ^ 2 ∂(ouMeasure a) ≤ ∫ t, G t * ‖u t‖ ^ 2 ∂(ouMeasure a) := by
  have hu2 := integrable_sq_of_memLp (Lp.memLp u)
  have hi : Integrable (fun t => W t ^ 2 * ‖u t‖ ^ 2) (ouMeasure a) := by
    refine (hu2.const_mul (C ^ 2)).mono' ((hWm.pow_const 2).aestronglyMeasurable.mul
      hu2.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : W t ^ 2 ≤ C ^ 2 := by
      have := hC t
      have h0 : 0 ≤ C := (abs_nonneg _).trans this
      nlinarith [sq_abs (W t), abs_nonneg (W t)]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact integral_mono hi hG fun t => mul_le_mul_of_nonneg_right (hWG t) (sq_nonneg _)

/-- **The weighted Cauchy–Schwarz inequality**: with `I_k = ∫e^{2c|t - x|}|k|²m`,
`I_j = ∫e^{2c|t - y|}|j|²m`: `|⟨k, j⟩|² ≤ e^{-2c|x - y|}I_kI_j`. -/
theorem weighted_cs {c : ℝ} (hc : 0 ≤ c) {x y : ℝ} (k j : 𝓗)
    (hk : Integrable (fun t => Real.exp (2 * c * |t - x|) * ‖k t‖ ^ 2) (ouMeasure a))
    (hj : Integrable (fun t => Real.exp (2 * c * |t - y|) * ‖j t‖ ^ 2) (ouMeasure a)) :
    ‖inner ℂ k j‖ ^ 2 ≤ Real.exp (-(2 * c * |x - y|)) *
      ((∫ t, Real.exp (2 * c * |t - x|) * ‖k t‖ ^ 2 ∂(ouMeasure a)) *
        ∫ t, Real.exp (2 * c * |t - y|) * ‖j t‖ ^ 2 ∂(ouMeasure a)) := by
  set Ik := ∫ t, Real.exp (2 * c * |t - x|) * ‖k t‖ ^ 2 ∂(ouMeasure a)
  set Ij := ∫ t, Real.exp (2 * c * |t - y|) * ‖j t‖ ^ 2 ∂(ouMeasure a)
  have hIk : 0 ≤ Ik := integral_nonneg fun t => by positivity
  have hIj : 0 ≤ Ij := integral_nonneg fun t => by positivity
  have hn : ∀ n : ℕ, ‖inner ℂ k j‖ ^ 2 ≤ Real.exp (-(2 * c * psi n (x - y))) * (Ik * Ij) := by
    intro n
    set Mp : 𝓗 →L[ℂ] 𝓗 := mulOp (fun t => Real.exp (c * psi n (t - y))) (meas_exp_psi n y c)
      (Real.exp_pos _).le (exp_psi_bound n y hc) with hMp
    set Mm : 𝓗 →L[ℂ] 𝓗 := mulOp (fun t => Real.exp (-(c * psi n (t - y))))
      (meas_exp_neg_psi n y c) zero_le_one (exp_neg_psi_bound n y hc) with hMm
    have hMM : Mm (Mp j) = j := by
      apply Lp.ext
      filter_upwards [mulOp_ae (fun t => Real.exp (-(c * psi n (t - y)))) (meas_exp_neg_psi n y c)
        zero_le_one (exp_neg_psi_bound n y hc) (Mp j), mulOp_ae (fun t => Real.exp
          (c * psi n (t - y))) (meas_exp_psi n y c) (Real.exp_pos _).le (exp_psi_bound n y hc) j]
        with t h1 h2
      rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one, one_mul]
    have hkj : inner ℂ k j = inner ℂ (Mm k) (Mp j) := by
      rw [inner_mulOp_left, hMM]
    have hMk : ‖Mm k‖ ^ 2 ≤ Real.exp (-(2 * c * psi n (x - y))) * Ik := by
      set A := Real.exp (-(2 * c * psi n (x - y))) with hA
      have hG : Integrable (fun t => A * Real.exp (2 * c * |t - x|) * ‖k t‖ ^ 2) (ouMeasure a) := by
        simpa only [mul_assoc] using hk.const_mul A
      have hWG : ∀ t, Real.exp (-(c * psi n (t - y))) ^ 2 ≤ A * Real.exp (2 * c * |t - x|) := by
        intro t
        rw [hA, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        have hl := psi_lipschitz n (x - y) (t - y)
        rw [show x - y - (t - y) = x - t by ring, abs_sub_comm x t] at hl
        have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hc
        push_cast
        nlinarith
      have h1 := integral_sq_weight_le (W := fun t => Real.exp (-(c * psi n (t - y))))
        (G := fun t => A * Real.exp (2 * c * |t - x|)) k hG (meas_exp_neg_psi n y c)
        (exp_neg_psi_bound n y hc) hWG
      rw [hMm, norm_mulOp_sq]
      refine h1.trans (le_of_eq ?_)
      rw [← integral_const_mul]
      congr 1; funext t; ring
    have hMj : ‖Mp j‖ ^ 2 ≤ Ij := by
      have hWG : ∀ t, Real.exp (c * psi n (t - y)) ^ 2 ≤ Real.exp (2 * c * |t - y|) := by
        intro t
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have h2 := mul_le_mul_of_nonneg_left (psi_le_abs n (t - y)) hc
        push_cast
        nlinarith
      have h1 := integral_sq_weight_le (W := fun t => Real.exp (c * psi n (t - y)))
        (G := fun t => Real.exp (2 * c * |t - y|)) j hj (meas_exp_psi n y c)
        (exp_psi_bound n y hc) hWG
      rw [hMp, norm_mulOp_sq]
      exact h1
    rw [hkj]
    calc ‖inner ℂ (Mm k) (Mp j)‖ ^ 2 ≤ (‖Mm k‖ * ‖Mp j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖Mm k‖ ^ 2 * ‖Mp j‖ ^ 2 := by ring
      _ ≤ Real.exp (-(2 * c * psi n (x - y))) * Ik * Ij :=
          mul_le_mul hMk hMj (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hlim : Tendsto (fun n => Real.exp (-(2 * c * psi n (x - y))) * (Ik * Ij)) atTop
      (𝓝 (Real.exp (-(2 * c * |x - y|)) * (Ik * Ij))) :=
    ((Real.continuous_exp.tendsto _).comp (((tendsto_psi (x - y)).const_mul (2 * c)).neg)).mul_const _
  exact ge_of_tendsto' hlim hn

/-- **The weighted operator bound** (M2 through the truncations and Fatou's lemma): if `S` has
the weighted energy bounds and `I_h = ∫e^{2c|t - x₀|}|h|²m < ∞` with `c = √R/65`, then
`∫e^{2c|t - x₀|}|Sh|²m ≤ (1024/R²)I_h`. -/
theorem weighted_apply {S : 𝓗 →L[ℂ] 𝓗} {hS : ∀ g, S g ∈ ouDomain ha} {R : ℝ} (hR : 0 < R)
    (hW : WeightedBounds ha S hS R) {x₀ : ℝ} (h : 𝓗)
    (hh : Integrable (fun t => Real.exp (2 * (√R / 65) * |t - x₀|) * ‖h t‖ ^ 2) (ouMeasure a)) :
    Integrable (fun t => Real.exp (2 * (√R / 65) * |t - x₀|) * ‖(S h) t‖ ^ 2) (ouMeasure a) ∧
      ∫ t, Real.exp (2 * (√R / 65) * |t - x₀|) * ‖(S h) t‖ ^ 2 ∂(ouMeasure a) ≤
        1024 / R ^ 2 * ∫ t, Real.exp (2 * (√R / 65) * |t - x₀|) * ‖h t‖ ^ 2 ∂(ouMeasure a) := by
  set c : ℝ := √R / 65 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcR : 4225 * c ^ 2 ≤ R := by
    rw [hc, div_pow, Real.sq_sqrt hR.le]; linarith
  set Ih := ∫ t, Real.exp (2 * c * |t - x₀|) * ‖h t‖ ^ 2 ∂(ouMeasure a)
  have hbound : ∀ n : ℕ, Integrable (fun t => Real.exp (2 * c * psi n (t - x₀)) * ‖(S h) t‖ ^ 2)
      (ouMeasure a) ∧
      ∫ t, Real.exp (2 * c * psi n (t - x₀)) * ‖(S h) t‖ ^ 2 ∂(ouMeasure a) ≤ 1024 / R ^ 2 * Ih := by
    intro n
    have hφ : AgmonWeight (fun t => c * psi n (t - x₀)) (fun t => c * psiD n (t - x₀)) c
        (c * ((n : ℝ) + 1)) :=
      { deriv := fun t => by
          have h1 := (hasDerivAt_psi n (t - x₀)).comp t ((hasDerivAt_id t).sub_const x₀)
          exact (h1.const_mul c).congr_deriv (by simp)
        contD := ((continuous_psiD n).comp (continuous_id.sub continuous_const)).const_mul c
        bound := fun t => by
          rw [abs_mul, abs_of_nonneg hc0]
          exact mul_le_of_le_one_right hc0 (abs_psiD_le n _)
        upper := fun t => mul_le_mul_of_nonneg_left (psi_le n _) hc0 }
    obtain ⟨hS1, -⟩ := hW _ _ _ _ hφ hcR h
    have hSu : ∀ᵐ t ∂(ouMeasure a), (S h : 𝓗) t = ouRep ha (S h) t :=
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, hS h⟩)).2.1
    have hu2 := integrable_sq_of_memLp (Lp.memLp (S h))
    have hint : Integrable (fun t => Real.exp (2 * c * psi n (t - x₀)) * ‖(S h) t‖ ^ 2)
        (ouMeasure a) := by
      refine (hu2.const_mul (Real.exp (2 * c * ((n : ℝ) + 1)))).mono'
        ((meas_exp_psi n x₀ (2 * c)).aestronglyMeasurable.mul hu2.aestronglyMeasurable)
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        have := psi_le n (t - x₀); nlinarith)) (sq_nonneg _)
    refine ⟨hint, ?_⟩
    have e1 : ∫ t, Real.exp (2 * c * psi n (t - x₀)) * ‖(S h) t‖ ^ 2 ∂(ouMeasure a) =
        ∫ t, ‖wfun (fun t => c * psi n (t - x₀)) (ouRep ha (S h)) t‖ ^ 2 ∂(ouMeasure a) := by
      refine integral_congr_ae ?_
      filter_upwards [hSu] with t ht
      simp only [wfun]
      rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul]
      push_cast; ring_nf
    have e2 : ∫ t, Real.exp (2 * (c * psi n (t - x₀))) * ‖h t‖ ^ 2 ∂(ouMeasure a) ≤ Ih := by
      have hWG : ∀ t, Real.exp (c * psi n (t - x₀)) ^ 2 ≤ Real.exp (2 * c * |t - x₀|) := by
        intro t
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have h2 := mul_le_mul_of_nonneg_left (psi_le_abs n (t - x₀)) hc0
        push_cast
        nlinarith
      have := integral_sq_weight_le (W := fun t => Real.exp (c * psi n (t - x₀)))
        (G := fun t => Real.exp (2 * c * |t - x₀|)) h hh (meas_exp_psi n x₀ c)
        (exp_psi_bound n x₀ hc0) hWG
      calc _ = ∫ t, Real.exp (c * psi n (t - x₀)) ^ 2 * ‖h t‖ ^ 2 ∂(ouMeasure a) := by
            congr 1; funext t; rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ _ := this
    rw [e1]
    calc _ ≤ 1024 / R ^ 2 * ∫ t, Real.exp (2 * (c * psi n (t - x₀))) * ‖h t‖ ^ 2 ∂(ouMeasure a) :=
          hS1
      _ ≤ 1024 / R ^ 2 * Ih := by gcongr
  have hlim : ∀ t, Tendsto (fun n => Real.exp (2 * c * psi n (t - x₀)) * ‖(S h) t‖ ^ 2) atTop
      (𝓝 (Real.exp (2 * c * |t - x₀|) * ‖(S h) t‖ ^ 2)) := fun t =>
    ((Real.continuous_exp.tendsto _).comp ((tendsto_psi (t - x₀)).const_mul (2 * c))).mul_const _
  have hGm : AEStronglyMeasurable (fun t => Real.exp (2 * c * |t - x₀|) * ‖(S h) t‖ ^ 2)
      (ouMeasure a) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const)))).aestronglyMeasurable).mul
        (integrable_sq_of_memLp (Lp.memLp (S h))).aestronglyMeasurable
  exact fatou_bound (fun n t => by positivity) (fun n => (hbound n).1) (fun n => (hbound n).2)
    hlim hGm

end Weighted

namespace ScalarData

variable {a : ℝ} {D : ScalarData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK

lemma wb_inv {z : ℂ} (h : D.Good z) : WeightedBounds D.ha (D.inv z) (inv_mem h) ‖z‖ :=
  weightedBounds_inv (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0) (hK := D.hK) D.hVμ D.hμa h.1 h.2
    (D.inv z) (inv_mem h) (inv_eq h)

lemma wb_adj {z : ℂ} (h : D.Good z) : ∃ hS : ∀ g, ContinuousLinearMap.adjoint (D.inv z) g ∈
    ouDomain D.ha, WeightedBounds D.ha (ContinuousLinearMap.adjoint (D.inv z)) hS ‖z‖ := by
  obtain ⟨hS, -, hW⟩ := weightedBounds_adj (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0)
    (hK := D.hK) D.hVμ D.hμa h.1 h.2 h.ne_zero (D.inv z) (inv_mem h) (inv_eq h)
  exact ⟨hS, hW⟩

/-- `I_kI_j ≤ A` from `I_k² ≤ A`, `I_j² ≤ A` (as `2I_kI_j ≤ I_k² + I_j²`). -/
lemma prod_le_of_sq_le {Ik Ij A : ℝ} (hk : Ik ^ 2 ≤ A) (hj : Ij ^ 2 ≤ A) : Ik * Ij ≤ A := by
  nlinarith [sq_nonneg (Ik - Ij)]

/-- **M5, the first derivative** (`agmonv4:spectral-derivatives`, `j = 1`): on the smaller sector,
`(e^{c√R|x - y|}|∂_zΦ̂_z(x, y)|)² ≤ 2²⁴/R³`, `c = 1/65`, where
`∂_zΦ̂_z(x, y) = -⟨k_x, j_y⟩` (`hasDerivAt_kernel`). -/
theorem deriv1_bound {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.exp (√‖z‖ / 65 * |x - y|) * ‖-inner ℂ (D.row z x) (D.col z y)‖) ^ 2 ≤
      2 ^ 24 / ‖z‖ ^ 3 := by
  have hg := hz.good
  obtain ⟨-, -, hki, hkI⟩ := row_spec hg hx
  obtain ⟨-, -, hji, hjI, -, -⟩ := col_spec hg hy
  have hcs := weighted_cs (by positivity : (0 : ℝ) ≤ √‖z‖ / 65) (D.row z x) (D.col z y) hki hji
  have hprod := prod_le_of_sq_le hkI hjI
  rw [norm_neg, mul_pow]
  have he : Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  calc Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * ‖inner ℂ (D.row z x) (D.col z y)‖ ^ 2 ≤
      Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * (Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) *
        (2 ^ 24 / ‖z‖ ^ 3)) := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
    _ = 2 ^ 24 / ‖z‖ ^ 3 := by rw [← mul_assoc, he, one_mul]

/-- **M5, the second derivative** (`agmonv4:spectral-derivatives`, `j = 2`): on the smaller
sector, `(e^{c√R|x - y|}|∂_z²Φ̂_z(x, y)|)² ≤ 2³⁶/R⁵`, where
`∂_z²Φ̂_z(x, y) = 2⟨k_x, Φ_zj_y⟩` (`hasDerivAt_kernel1`). -/
theorem deriv2_bound {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.exp (√‖z‖ / 65 * |x - y|) * ‖2 * inner ℂ (D.row z x) (D.inv z (D.col z y))‖) ^ 2 ≤
      2 ^ 36 / ‖z‖ ^ 5 := by
  have hg := hz.good
  have hzpos := hg.pos
  have hzne : ‖z‖ ≠ 0 := hzpos.ne'
  obtain ⟨-, -, hki, hkI⟩ := row_spec hg hx
  obtain ⟨-, -, hji, hjI, -, -⟩ := col_spec hg hy
  obtain ⟨hΦi, hΦI⟩ := weighted_apply hzpos (wb_inv hg) (D.col z y) hji
  have hcs := weighted_cs (by positivity : (0 : ℝ) ≤ √‖z‖ / 65) (D.row z x) (D.inv z (D.col z y))
    hki hΦi
  set Ik := ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖(D.row z x : 𝓗) t‖ ^ 2 ∂(ouMeasure a)
  set Ij := ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖(D.col z y : 𝓗) t‖ ^ 2 ∂(ouMeasure a)
  set IΦ := ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖(D.inv z (D.col z y) : 𝓗) t‖ ^ 2
    ∂(ouMeasure a)
  have hIk0 : 0 ≤ Ik := integral_nonneg fun t => by positivity
  have hIj0 : 0 ≤ Ij := integral_nonneg fun t => by positivity
  have hIΦ0 : 0 ≤ IΦ := integral_nonneg fun t => by positivity
  have hprod : Ik * IΦ ≤ 1024 / ‖z‖ ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) := by
    calc Ik * IΦ ≤ Ik * (1024 / ‖z‖ ^ 2 * Ij) := mul_le_mul_of_nonneg_left hΦI hIk0
      _ = 1024 / ‖z‖ ^ 2 * (Ik * Ij) := by ring
      _ ≤ 1024 / ‖z‖ ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (prod_le_of_sq_le hkI hjI) (by positivity)
  have he : Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  rw [norm_mul, mul_pow, mul_pow, show ‖(2 : ℂ)‖ = 2 by simp]
  calc Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * (2 ^ 2 * ‖inner ℂ (D.row z x) (D.inv z (D.col z y))‖ ^ 2)
      ≤ Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * (2 ^ 2 * (Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) *
        (1024 / ‖z‖ ^ 2 * (2 ^ 24 / ‖z‖ ^ 3)))) := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
    _ = 2 ^ 2 * (1024 / ‖z‖ ^ 2 * (2 ^ 24 / ‖z‖ ^ 3)) := by
        rw [show Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 * (2 ^ 2 * (Real.exp (-(2 * (√‖z‖ / 65) *
          |x - y|)) * (1024 / ‖z‖ ^ 2 * (2 ^ 24 / ‖z‖ ^ 3)))) = (Real.exp (√‖z‖ / 65 * |x - y|) ^ 2 *
            Real.exp (-(2 * (√‖z‖ / 65) * |x - y|))) * (2 ^ 2 * (1024 / ‖z‖ ^ 2 *
              (2 ^ 24 / ‖z‖ ^ 3))) by ring, he, one_mul]
    _ = 2 ^ 36 / ‖z‖ ^ 5 := by field_simp; ring

/-- **M5, the rows and columns of the derivative kernels** (`agmonv4:spectral-derivatives`,
weighted rows and columns): `∂_zΦ̂_z(x, y) = -√m(x)(Φ_zj_y)^(x) = -conj(√m(y)(Φ_z*k_x)^(y))`,
`∂_z²Φ̂_z(x, y) = 2√m(x)(Φ_z²j_y)^(x) = 2conj(√m(y)(Φ_z*²k_x)^(y))`, and with `c = 1/65`:
`(∫e^{2c√R|t - x|}|Φ_z*k_x|²m)² ≤ 2⁴⁴/R⁷`, `(∫e^{2c√R|t - y|}|Φ_zj_y|²m)² ≤ 2⁴⁴/R⁷`,
`(∫e^{2c√R|t - x|}|Φ_z*²k_x|²m)² ≤ 2⁶⁴/R¹¹`, `(∫e^{2c√R|t - y|}|Φ_z²j_y|²m)² ≤ 2⁶⁴/R¹¹`
(i.e. weighted norms `≤ C_jR^{-j-3/4}`). -/
theorem deriv_rows_cols {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -inner ℂ (D.row z x) (D.col z y) = -conjRep D.ha (D.inv z (D.col z y)) x ∧
    -inner ℂ (D.row z x) (D.col z y) =
      -conj (conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z) (D.row z x)) y) ∧
    2 * inner ℂ (D.row z x) (D.inv z (D.col z y)) =
      2 * conjRep D.ha (D.inv z (D.inv z (D.col z y))) x ∧
    2 * inner ℂ (D.row z x) (D.inv z (D.col z y)) =
      2 * conj (conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z)
        (ContinuousLinearMap.adjoint (D.inv z) (D.row z x))) y) ∧
    (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) *
      ‖(ContinuousLinearMap.adjoint (D.inv z) (D.row z x) : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 44 / ‖z‖ ^ 7 ∧
    (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) *
      ‖(D.inv z (D.col z y) : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤ 2 ^ 44 / ‖z‖ ^ 7 ∧
    (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) *
      ‖(ContinuousLinearMap.adjoint (D.inv z) (ContinuousLinearMap.adjoint (D.inv z) (D.row z x)) :
        𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤ 2 ^ 64 / ‖z‖ ^ 11 ∧
    (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) *
      ‖(D.inv z (D.inv z (D.col z y)) : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤ 2 ^ 64 / ‖z‖ ^ 11 := by
  have hg := hz.good
  have hzpos := hg.pos
  have hzne : ‖z‖ ≠ 0 := hzpos.ne'
  obtain ⟨-, hk, hki, hkI⟩ := row_spec hg hx
  obtain ⟨-, hj, hji, hjI, -, -⟩ := col_spec hg hy
  obtain ⟨hS, hWa⟩ := wb_adj hg
  have hWi := wb_inv hg
  obtain ⟨hA1i, hA1⟩ := weighted_apply hzpos hWa (D.row z x) hki
  obtain ⟨hA2i, hA2⟩ := weighted_apply hzpos hWa _ hA1i
  obtain ⟨hB1i, hB1⟩ := weighted_apply hzpos hWi (D.col z y) hji
  obtain ⟨hB2i, hB2⟩ := weighted_apply hzpos hWi _ hB1i
  have hsq : ∀ {I J A : ℝ}, 0 ≤ I → I ≤ A * J → 0 ≤ A → J ^ 2 ≤ 2 ^ 24 / ‖z‖ ^ 3 →
      0 ≤ J → I ^ 2 ≤ A ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) := by
    intro I J A hI hIJ hA hJ hJ0
    calc I ^ 2 ≤ (A * J) ^ 2 := pow_le_pow_left₀ hI hIJ 2
      _ = A ^ 2 * J ^ 2 := by ring
      _ ≤ A ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) := mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
  have h0 : ∀ (u : 𝓗) (w : ℝ), 0 ≤ ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - w|) * ‖u t‖ ^ 2
      ∂(ouMeasure a) := fun u w => integral_nonneg fun t => by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
  · rw [hj, inner_conj_symm]
  · rw [hk]
  · rw [hj, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]
  · calc _ ≤ (1024 / ‖z‖ ^ 2) ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) :=
          hsq (h0 _ _) hA1 (by positivity) hkI (h0 _ _)
      _ = 2 ^ 44 / ‖z‖ ^ 7 := by field_simp; ring
  · calc _ ≤ (1024 / ‖z‖ ^ 2) ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) :=
          hsq (h0 _ _) hB1 (by positivity) hjI (h0 _ _)
      _ = 2 ^ 44 / ‖z‖ ^ 7 := by field_simp; ring
  · have hA2' : ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) *
        ‖(ContinuousLinearMap.adjoint (D.inv z) (ContinuousLinearMap.adjoint (D.inv z)
          (D.row z x)) : 𝓗) t‖ ^ 2 ∂(ouMeasure a) ≤ (1024 / ‖z‖ ^ 2) ^ 2 *
            ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖(D.row z x : 𝓗) t‖ ^ 2 ∂(ouMeasure a) :=
      hA2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hA1 (by positivity)) (by ring))
    calc _ ≤ ((1024 / ‖z‖ ^ 2) ^ 2) ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) :=
          hsq (h0 _ _) hA2' (by positivity) hkI (h0 _ _)
      _ = 2 ^ 64 / ‖z‖ ^ 11 := by field_simp; ring
  · have hB2' : ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) *
        ‖(D.inv z (D.inv z (D.col z y)) : 𝓗) t‖ ^ 2 ∂(ouMeasure a) ≤ (1024 / ‖z‖ ^ 2) ^ 2 *
            ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖(D.col z y : 𝓗) t‖ ^ 2 ∂(ouMeasure a) :=
      hB2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hB1 (by positivity)) (by ring))
    calc _ ≤ ((1024 / ‖z‖ ^ 2) ^ 2) ^ 2 * (2 ^ 24 / ‖z‖ ^ 3) :=
          hsq (h0 _ _) hB2' (by positivity) hjI (h0 _ _)
      _ = 2 ^ 64 / ‖z‖ ^ 11 := by field_simp; ring

/-! ### The bounds in the paper's form -/

/-- `e^{t}e^{-t} = 1`, in the form used below. -/
lemma exp_mul_exp_neg (t A : ℝ) : A = Real.exp t * A * Real.exp (-t) := by
  rw [mul_comm (Real.exp t) A, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **`agmonv4:point`, in the paper's form**: `|Φ̂_z(x, y)| ≤ 128R^{-1/2}e^{-c√R|x - y|}`,
`c = 1/65`, on `Good` (in particular for `|arg z| ≤ π/2 + δ₀`, `R ≥ 10a`). -/
theorem kernel_bound' {z : ℂ} (h : D.Good z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖D.kernel z x y‖ ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hb := kernel_bound h hx hy
  have hz := h.pos
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hz
  have hA : Real.exp (√‖z‖ / 65 * |x - y|) * ‖D.kernel z x y‖ ≤ 128 / √‖z‖ := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) (hb.trans ?_)
    have e : (√‖z‖) ^ 8 = ‖z‖ ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt hz.le]
    rw [div_pow, e]
    gcongr
    norm_num
  rw [exp_mul_exp_neg (√‖z‖ / 65 * |x - y|) ‖D.kernel z x y‖]
  exact mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

/-- **`agmonv4:spectral-derivatives`, `j = 1`, in the paper's form**:
`|∂_zΦ̂_z(x, y)| ≤ 2¹²R^{-3/2}e^{-c√R|x - y|}` on the smaller sector. -/
theorem deriv1_bound' {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖-inner ℂ (D.row z x) (D.col z y)‖ ≤
      2 ^ 12 / (‖z‖ * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hb := deriv1_bound hz hx hy
  have hzp := hz.good.pos
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hzp
  have hA : Real.exp (√‖z‖ / 65 * |x - y|) * ‖-inner ℂ (D.row z x) (D.col z y)‖ ≤
      2 ^ 12 / (‖z‖ * √‖z‖) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hb.trans ?_)
    have e : (‖z‖ * √‖z‖) ^ 2 = ‖z‖ ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hzp.le]; ring
    rw [div_pow, e]
    norm_num
  rw [exp_mul_exp_neg (√‖z‖ / 65 * |x - y|) ‖-inner ℂ (D.row z x) (D.col z y)‖]
  exact mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

/-- **`agmonv4:spectral-derivatives`, `j = 2`, in the paper's form**:
`|∂_z²Φ̂_z(x, y)| ≤ 2¹⁸R^{-5/2}e^{-c√R|x - y|}` on the smaller sector. -/
theorem deriv2_bound' {z : ℂ} (hz : D.Inner z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖2 * inner ℂ (D.row z x) (D.inv z (D.col z y))‖ ≤
      2 ^ 18 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hb := deriv2_bound hz hx hy
  have hzp := hz.good.pos
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hzp
  have hA : Real.exp (√‖z‖ / 65 * |x - y|) * ‖2 * inner ℂ (D.row z x) (D.inv z (D.col z y))‖ ≤
      2 ^ 18 / (‖z‖ ^ 2 * √‖z‖) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hb.trans ?_)
    have e : (‖z‖ ^ 2 * √‖z‖) ^ 2 = ‖z‖ ^ 5 := by
      rw [mul_pow, Real.sq_sqrt hzp.le]; ring
    rw [div_pow, e]
    norm_num
  rw [exp_mul_exp_neg (√‖z‖ / 65 * |x - y|) ‖2 * inner ℂ (D.row z x) (D.inv z (D.col z y))‖]
  exact mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

/-- The sector `|arg z| ≤ π/2 + δ₀` (`0 ≤ δ₀ < π/8`) with `|z| ≥ 20a` lies in the smaller sector. -/
theorem inner_of_arg {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ < π / 8) {z : ℂ}
    (harg : |Complex.arg z| ≤ π / 2 + δ₀) (hR : 20 * a ≤ ‖z‖) : D.Inner z :=
  ⟨sector_of_arg hδ0 hδ1 harg, hR⟩

/-- **Theorem `agmonv4:scalar`** (all estimates at one point, with `M = 20`, `c = 1/65`): for
`0 ≤ δ₀ < π/8`, `|arg z| ≤ π/2 + δ₀`, `R = |z| ≥ 20a` and `x, y ≥ 0`: the scalar inverse
`Φ_z = (z - T)⁻¹` exists with `‖Φ_z‖ ≤ 16/R`; `|Φ̂_z(x, y)| ≤ 128R^{-1/2}e^{-c√R|x-y|}`
(`agmonv4:point`); the weighted column `j_y` (`Φ̂_z(·, y) = √m j_y`) and row `k_x`
(`Φ̂_z(x, ·) = √m conj k_x`) satisfy `(∫e^{2c√R|·-y|}|j_y|²m)² ≤ 2²⁴R⁻³`,
`(∫e^{2c√R|·-x|}|k_x|²m)² ≤ 2²⁴R⁻³` (`agmonv4:row-column`: norms `≤ 2⁶R^{-3/4}`); and
`z ↦ Φ̂_z(x, y)` is twice complex differentiable with
`|∂_zΦ̂_z(x, y)| ≤ 2¹²R^{-3/2}e^{-c√R|x-y|}`, `|∂_z²Φ̂_z(x, y)| ≤ 2¹⁸R^{-5/2}e^{-c√R|x-y|}`
(`agmonv4:spectral-derivatives`; the rows and columns of the derivatives are in
`deriv_rows_cols`). No constant depends on `E`, `μ`, `ν` or `a`. -/
theorem agmonv4_scalar {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ < π / 8) {z : ℂ}
    (harg : |Complex.arg z| ≤ π / 2 + δ₀) (hR : 20 * a ≤ ‖z‖) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    (∃ hm : ∀ g, D.inv z g ∈ ouDomain D.ha, ∀ g, z • D.inv z g - 𝐓 ⟨D.inv z g, hm g⟩ = g) ∧
    ‖D.inv z‖ ≤ 16 / ‖z‖ ∧
    ‖D.kernel z x y‖ ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) ∧
    (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y|) * ‖(D.col z y : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
      2 ^ 24 / ‖z‖ ^ 3 ∧
    (∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖(D.row z x : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
      2 ^ 24 / ‖z‖ ^ 3 ∧
    HasDerivAt (fun w => D.kernel w x y) (-inner ℂ (D.row z x) (D.col z y)) z ∧
    ‖-inner ℂ (D.row z x) (D.col z y)‖ ≤
      2 ^ 12 / (‖z‖ * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) ∧
    HasDerivAt (fun w => -inner ℂ (D.row w x) (D.col w y))
      (2 * inner ℂ (D.row z x) (D.inv z (D.col z y))) z ∧
    ‖2 * inner ℂ (D.row z x) (D.inv z (D.col z y))‖ ≤
      2 ^ 18 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hz : D.Inner z := inner_of_arg hδ0 hδ1 harg hR
  have hg := hz.good
  exact ⟨inv_spec hg, inv_norm hg, kernel_bound' hg hx hy, (col_spec hg hy).2.2.2.1,
    (row_spec hg hx).2.2.2, hasDerivAt_kernel hz hx hy, deriv1_bound' hz hx hy,
    hasDerivAt_kernel1 hz hx hy, deriv2_bound' hz hx hy⟩

/-- The strict form of `sector_of_arg`: `|arg z| ≤ π/2 + δ₀`, `0 ≤ δ₀ < π/8`, `z ≠ 0` give
`Re z > -(2/5)|z|`. -/
lemma sector_of_arg_strict {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ < π / 8) {z : ℂ} (hz : z ≠ 0)
    (harg : |Complex.arg z| ≤ π / 2 + δ₀) : -(2 / 5 * ‖z‖) < z.re := by
  have hcos : Real.cos (π / 2 + δ₀) ≤ Real.cos (Complex.arg z) := by
    rw [← Real.cos_abs (Complex.arg z)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ harg
    linarith [Real.pi_pos]
  rw [add_comm, Real.cos_add_pi_div_two] at hcos
  have hre := Complex.norm_mul_cos_arg z
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs := sin_lt_two_fifths h0 h1
  have : ‖z‖ * (-Real.sin δ₀) ≤ ‖z‖ * Real.cos (Complex.arg z) :=
    mul_le_mul_of_nonneg_left hcos hn.le
  nlinarith

/-- **The second derivative is the derivative of `∂_zΦ̂`**: on the open set
`Re z > -(2/5)|z|`, `|z| > 20a`, `deriv (z ↦ Φ̂_z(x, y)) = -⟨k_x, j_y⟩`, and this derivative is
itself complex differentiable with derivative `2⟨k_x, Φ_zj_y⟩`. -/
theorem kernel_deriv2 {z : ℂ} (hz : -(2 / 5 * ‖z‖) < z.re) (hzR : 20 * a < ‖z‖) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    deriv (fun w => D.kernel w x y) z = -inner ℂ (D.row z x) (D.col z y) ∧
      HasDerivAt (deriv (fun w => D.kernel w x y))
        (2 * inner ℂ (D.row z x) (D.inv z (D.col z y))) z := by
  have hU : IsOpen {w : ℂ | -(2 / 5 * ‖w‖) < w.re ∧ 20 * a < ‖w‖} :=
    (isOpen_lt (continuous_const.mul continuous_norm).neg Complex.continuous_re).inter
      (isOpen_lt continuous_const continuous_norm)
  have hInner : ∀ w ∈ {w : ℂ | -(2 / 5 * ‖w‖) < w.re ∧ 20 * a < ‖w‖}, D.Inner w :=
    fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hev : deriv (fun w => D.kernel w x y) =ᶠ[𝓝 z]
      fun w => -inner ℂ (D.row w x) (D.col w y) := by
    filter_upwards [hU.mem_nhds ⟨hz, hzR⟩] with w hw
    exact (hasDerivAt_kernel (hInner w hw) hx hy).deriv
  refine ⟨(hasDerivAt_kernel (hInner z ⟨hz, hzR⟩) hx hy).deriv, ?_⟩
  exact (hasDerivAt_kernel1 (hInner z ⟨hz, hzR⟩) hx hy).congr_of_eventuallyEq hev

/-- **`agmonv4:spectral-derivatives` for `j = 1, 2` with Lean's `deriv`** (`M = 21`, `c = 1/65`):
for `0 ≤ δ₀ < π/8`, `|arg z| ≤ π/2 + δ₀`, `R = |z| ≥ 21a` and `x, y ≥ 0`, the conjugated kernel
`z ↦ Φ̂_z(x, y)` and its derivative are complex differentiable at `z`, and
`|∂_zΦ̂_z(x, y)| ≤ 2¹²R^{-3/2}e^{-c√R|x-y|}`, `|∂_z²Φ̂_z(x, y)| ≤ 2¹⁸R^{-5/2}e^{-c√R|x-y|}`. -/
theorem agmonv4_spectral_derivatives {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ < π / 8) {z : ℂ}
    (harg : |Complex.arg z| ≤ π / 2 + δ₀) (hR : 21 * a ≤ ‖z‖) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    DifferentiableAt ℂ (fun w => D.kernel w x y) z ∧
    DifferentiableAt ℂ (deriv (fun w => D.kernel w x y)) z ∧
    ‖deriv (fun w => D.kernel w x y) z‖ ≤
      2 ^ 12 / (‖z‖ * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) ∧
    ‖deriv (deriv (fun w => D.kernel w x y)) z‖ ≤
      2 ^ 18 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have ha := D.ha
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hR
    linarith
  have hstrict := sector_of_arg_strict hδ0 hδ1 hz0 harg
  have hR' : 20 * a < ‖z‖ := by linarith
  obtain ⟨h1, h2⟩ := kernel_deriv2 (D := D) hstrict hR' hx hy
  have hz : D.Inner z := ⟨hstrict.le, hR'.le⟩
  refine ⟨(hasDerivAt_kernel hz hx hy).differentiableAt, h2.differentiableAt, ?_, ?_⟩
  · rw [h1]; exact deriv1_bound' hz hx hy
  · rw [h2.deriv]; exact deriv2_bound' hz hx hy

end ScalarData

end ThermoBlowup.AgmonScalar
