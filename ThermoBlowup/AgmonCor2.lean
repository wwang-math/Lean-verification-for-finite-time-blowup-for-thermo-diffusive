/-
# Task E, part 2: Corollary `agmonv4:physical` (milestone M1)

For the scalar inverse `Φ_z` of `AgmonScalar7.lean` (data `ScalarData a`, `z` in `Good`, so in
particular for `|arg z| ≤ π/2 + δ₀`, `δ₀ < π/8`, `R = |z| ≥ 20a`) and the continuous representative
`(Φ_zg)^` of `Φ_zg`:

* `physical_bound` (`agmonv4:physical`): for `0 ≤ A ≤ B`, `R ≥ 4225a²B²`, `0 ≤ x ≤ A`, and
  `|g| ≤ G` a.e. on `(0, B]`:
  `|(Φ_zg)^(x)| ≤ 33280G/R + 2⁶R^{-3/4}e^{aA²/4}e^{-c√R(B - A)}‖1_{y>B}g‖`, `c = 1/65`
  (`R^{3/4}` is written `√(R√R)`);
* `physical_prepared` (the consequence for prepared sources): for `R ≥ 38025a² = (195a)²`,
  `|g| ≤ N` a.e. on `(0, 3]` and `‖g‖ ≤ N/√P` with `P ≥ 1`: `|(Φ_zg)^(x)| ≤ 36416N/R` on
  `[0, 2]` (which contains the window `|x - 1| ≤ C/a` once `a ≥ C`);
* the thermal case: `thermalData` (`ν = 1`, `V = 0`, `μ = 0`) has `T = 𝒜₁` (`thermal_op`), so its
  inverse is `Γ_z = (z - 𝒜₁)⁻¹` on all of `Good`; it equals the project's `freeResolvent` where
  both are defined (`thermal_inv_eq`), and `physical_bound_thermal`, `physical_prepared_thermal`
  state the corollary for `freeResolvent`.

The proof follows the paper: the physical kernel is `√(m(y)/m(x))Φ̂_z(x, y)`
(`ouRep_inv_eq`, from the kernel representation of M0); on `[0, B]` the Gaussian factor is
`≤ e^{aB|x - y|/2}`, absorbed by half of the Agmon exponent (`gauss_absorb`), and
`∫e^{-c√R|x-y|/2}dy ≤ 4/(c√R)`; on `y > B` the weighted Cauchy–Schwarz inequality with the
weighted row bound `kernel_row_bound` gives the second term.
-/
import ThermoBlowup.AgmonCor

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### Elementary lemmas -/

/-- `∫_s^t e^{-k(y - s)}dy ≤ 1/k`. -/
lemma exp_tail_le {k s t : ℝ} (hk : 0 < k) : ∫ y in s..t, Real.exp (-k * (y - s)) ≤ 1 / k := by
  have hd : ∀ y, HasDerivAt (fun y => Real.exp (-k * (y - s)) * (-1 / k))
      (Real.exp (-k * (y - s))) y := by
    intro y
    have h := ((((hasDerivAt_id' y).sub_const s).const_mul (-k)).exp).mul_const (-1 / k)
    convert h using 1
    rw [mul_one, mul_assoc, show -k * (-1 / k) = 1 by field_simp, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((by fun_prop : Continuous fun y => Real.exp (-k * (y - s))).intervalIntegrable _ _)]
  have h0 : Real.exp (-k * (s - s)) = 1 := by simp
  rw [h0]
  have hpos := Real.exp_pos (-k * (t - s))
  have : Real.exp (-k * (t - s)) * (-1 / k) - 1 * (-1 / k) = (1 - Real.exp (-k * (t - s))) / k := by
    ring
  rw [this, div_le_div_iff_of_pos_right hk]
  linarith

/-- `∫_0^B e^{-k|x - y|}dy ≤ 2/k` for `0 ≤ x ≤ B`. -/
lemma integral_exp_abs_le {k x B : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hxB : x ≤ B) :
    ∫ y in (0)..B, Real.exp (-(k * |x - y|)) ≤ 2 / k := by
  have hc : Continuous fun y => Real.exp (-(k * |x - y|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ y in (0)..x, Real.exp (-(k * |x - y|)) ≤ 1 / k := by
    have e1 : ∫ y in (0)..x, Real.exp (-(k * |x - y|)) =
        ∫ y in (0)..x, Real.exp (-k * (x - y - 0)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hx] at hy
      show Real.exp (-(k * |x - y|)) = Real.exp (-k * (x - y - 0))
      rw [abs_of_nonneg (by linarith [hy.2]), sub_zero, neg_mul]
    rw [e1, intervalIntegral.integral_comp_sub_left (fun u => Real.exp (-k * (u - 0))) x,
      sub_self, sub_zero]
    exact exp_tail_le hk
  have h2 : ∫ y in x..B, Real.exp (-(k * |x - y|)) ≤ 1 / k := by
    have e2 : ∫ y in x..B, Real.exp (-(k * |x - y|)) = ∫ y in x..B, Real.exp (-k * (y - x)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hxB] at hy
      show Real.exp (-(k * |x - y|)) = Real.exp (-k * (y - x))
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1]), neg_mul]
    rw [e2]; exact exp_tail_le hk
  have : (2 : ℝ) / k = 1 / k + 1 / k := by ring
  linarith

/-- **The Gaussian factor on `[0, B]`, absorbed in half the Agmon exponent**: for `x, y ∈ [0, B]`
and `aB ≤ c`: `ax²/4 - c|x - y| - ay²/4 ≤ -(c/2)|x - y|` (`√(m(y)/m(x)) ≤ e^{aB|x-y|/2}`). -/
lemma gauss_absorb {a B c x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxB : x ≤ B) (hy : 0 ≤ y)
    (hyB : y ≤ B) (hc : a * B ≤ c) :
    a * x ^ 2 / 4 + -(c * |x - y|) + -(a * y ^ 2) / 4 ≤ -(c / 2 * |x - y|) := by
  have h1 : x ^ 2 - y ^ 2 ≤ |x - y| * (2 * B) := by
    have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [e]
    calc (x - y) * (x + y) ≤ |x - y| * (x + y) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |x - y| * (2 * B) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : a * (x ^ 2 - y ^ 2) ≤ a * (|x - y| * (2 * B)) := mul_le_mul_of_nonneg_left h1 ha
  have h3 : a * B * |x - y| ≤ c * |x - y| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  linarith

/-- **Cauchy–Schwarz** for nonnegative real functions: `∫uv ≤ √(∫u²)√(∫v²)`. -/
lemma integral_mul_le_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ} (hu0 : ∀ t, 0 ≤ u t) (hv0 : ∀ t, 0 ≤ v t)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun t => u t ^ 2) μ) (hv2 : Integrable (fun t => v t ^ 2) μ) :
    ∫ t, u t * v t ∂μ ≤ √(∫ t, u t ^ 2 ∂μ) * √(∫ t, v t ^ 2 ∂μ) := by
  have e2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hu' : MemLp u (ENNReal.ofReal 2) μ := by
    rw [e2]; exact (memLp_two_iff_integrable_sq hu).mpr hu2
  have hv' : MemLp v (ENNReal.ofReal 2) μ := by
    rw [e2]; exact (memLp_two_iff_integrable_sq hv).mpr hv2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (ae_of_all _ hu0)
    (ae_of_all _ hv0) hu' hv'
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

/-- The arithmetic of the prepared consequence: with `s = t² > 0` (`s = √R`, `t = R^{1/4}`),
`195a ≤ s`, `0 ≤ J ≤ N`: `2⁶/(st)·e^a·e^{-s/65}·J ≤ 3136N/s²` (from `te^{-2s/195} ≤ 49`). -/
lemma prepared_arith {s t a N J : ℝ} (ht : 0 < t) (hst : s = t * t) (ha : 195 * a ≤ s)
    (hJ0 : 0 ≤ J) (hJ : J ≤ N) :
    2 ^ 6 / (s * t) * Real.exp a * Real.exp (-(s / 65)) * J ≤ 3136 * N / (s * s) := by
  have hs : 0 < s := by rw [hst]; positivity
  have hE : Real.exp a * Real.exp (-(s / 65)) ≤ Real.exp (-(2 * s / 195)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h1 : t ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (t - 1)]
  have h2 : 2 * s / 195 + 1 ≤ Real.exp (2 * s / 195) := Real.add_one_le_exp _
  have h3 : t * Real.exp (-(2 * s / 195)) ≤ 49 := by
    have h4 : t ≤ 49 * Real.exp (2 * s / 195) := by linarith
    calc t * Real.exp (-(2 * s / 195)) ≤
          49 * Real.exp (2 * s / 195) * Real.exp (-(2 * s / 195)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 49 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h5 : t * (Real.exp a * Real.exp (-(s / 65))) ≤ 49 :=
    (mul_le_mul_of_nonneg_left hE ht.le).trans h3
  have h6 : 0 ≤ t * (Real.exp a * Real.exp (-(s / 65))) := by positivity
  have e1 : 2 ^ 6 / (s * t) * Real.exp a * Real.exp (-(s / 65)) * J =
      2 ^ 6 * (t * (Real.exp a * Real.exp (-(s / 65)))) * J / (s * s) := by
    have htne : t ≠ 0 := ht.ne'
    have hsne : s ≠ 0 := hs.ne'
    field_simp
    rw [hst]
    ring
  rw [e1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h7 := mul_le_mul h5 hJ hJ0 (by norm_num : (0 : ℝ) ≤ 49)
  nlinarith

namespace ScalarData

variable {a : ℝ} {D : ScalarData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The physical kernel**: `(Φ_zg)^(x) = ∫_0^∞ e^{ax²/4}Φ̂_z(x, y)e^{-ay²/4}g(y)dy`, i.e. the
kernel of `Φ_z` in the physical variables is `√(m(y)/m(x))Φ̂_z(x, y)` against `g(y)dy`. -/
lemma ouRep_inv_eq {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗) :
    ouRep D.ha (D.inv z g) x = ∫ y in Ioi 0, (Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)) := by
  rw [integral_const_mul, ← kernel_integral_repr h hx g]
  show _ = (Real.exp (a * x ^ 2 / 4) : ℂ) *
    ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * ouRep D.ha (D.inv z g) x)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **The compact part of `agmonv4:physical`**: for `R ≥ 4225a²B²`, `0 ≤ x ≤ B` and `|g| ≤ G` a.e.
on `(0, B]`: `|∫_0^B √(m(y)/m(x))Φ̂_z(x, y)g(y)dy| ≤ 33280G/R`. -/
lemma physical_compact {z : ℂ} (h : D.Good z) {B G : ℝ} (hR : 4225 * a ^ 2 * B ^ 2 ≤ ‖z‖)
    (hG0 : 0 ≤ G) (g : 𝓗) (hG : ∀ᵐ y ∂(ouMeasure a), y ≤ B → ‖g y‖ ≤ G) {x : ℝ} (hx : 0 ≤ x)
    (hxB : x ≤ B) :
    ‖∫ y in Ioc 0 B, (Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))‖ ≤ 33280 / ‖z‖ * G := by
  have ha := D.ha
  have hB0 : 0 ≤ B := hx.trans hxB
  have hzpos := h.pos
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hzpos
  have hsne : √‖z‖ ≠ 0 := hs.ne'
  have hss : √‖z‖ * √‖z‖ = ‖z‖ := Real.mul_self_sqrt hzpos.le
  have h65 : 65 * (a * B) ≤ √‖z‖ := by
    have := Real.sqrt_le_sqrt hR
    rwa [show 4225 * a ^ 2 * B ^ 2 = (65 * (a * B)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at this
  have haB : a * B ≤ √‖z‖ / 65 := by linarith
  have hbint : IntegrableOn (fun y => 128 / √‖z‖ * G * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)))
      (Ioc 0 B) :=
    ((by fun_prop : Continuous fun y => Real.exp (-(√‖z‖ / 65 / 2 * |x - y|))).integrableOn_Ioc
      ).const_mul _
  have hpt : ∀ᵐ y ∂(volume.restrict (Ioc 0 B)), ‖(Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))‖ ≤
      128 / √‖z‖ * G * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)) := by
    have hG' : ∀ᵐ y ∂(volume.restrict (Ioc 0 B)), y ≤ B → ‖g y‖ ≤ G :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ((ouMeasure_ac a).ae_le hG)
    filter_upwards [hG', ae_restrict_mem measurableSet_Ioc] with y hy hmem
    have hy0 : 0 ≤ y := le_of_lt hmem.1
    have hgy := hy hmem.2
    have hk := kernel_bound' h hx hy0
    have e1 : ‖(Real.exp (a * x ^ 2 / 4) : ℂ) *
        (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))‖ =
        Real.exp (a * x ^ 2 / 4) * ‖D.kernel z x y‖ * Real.exp (-(a * y ^ 2) / 4) * ‖g y‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      ring
    rw [e1]
    have hgauss := gauss_absorb ha.le hx hxB hy0 hmem.2 haB
    calc Real.exp (a * x ^ 2 / 4) * ‖D.kernel z x y‖ * Real.exp (-(a * y ^ 2) / 4) * ‖g y‖ ≤
          Real.exp (a * x ^ 2 / 4) * (128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|))) *
            Real.exp (-(a * y ^ 2) / 4) * G := by gcongr
      _ = 128 / √‖z‖ * G * Real.exp (a * x ^ 2 / 4 + -(√‖z‖ / 65 * |x - y|) +
            -(a * y ^ 2) / 4) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ 128 / √‖z‖ * G * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)) := by gcongr
  calc _ ≤ ∫ y in Ioc 0 B, 128 / √‖z‖ * G * Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)) :=
        norm_integral_le_of_norm_le hbint hpt
    _ = 128 / √‖z‖ * G * ∫ y in (0)..B, Real.exp (-(√‖z‖ / 65 / 2 * |x - y|)) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hB0]
    _ ≤ 128 / √‖z‖ * G * (2 / (√‖z‖ / 65 / 2)) := by
        gcongr
        exact integral_exp_abs_le (by positivity) hx hxB
    _ = 33280 * G / (√‖z‖ * √‖z‖) := by field_simp; ring
    _ = 33280 / ‖z‖ * G := by rw [hss]; ring

/-- **The tail part of `agmonv4:physical`**: for `0 ≤ x ≤ A ≤ B`:
`|∫_B^∞ √(m(y)/m(x))Φ̂_z(x, y)g(y)dy| ≤ 2⁶R^{-3/4}e^{aA²/4}e^{-c√R(B - A)}‖1_{y>B}g‖`. -/
lemma physical_tail {z : ℂ} (h : D.Good z) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (g : 𝓗)
    {x : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) :
    ‖∫ y in Ioi B, (Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))‖ ≤
      2 ^ 6 / √(‖z‖ * √‖z‖) * Real.exp (a * A ^ 2 / 4) * Real.exp (-(√‖z‖ / 65 * (B - A))) *
        √(∫ y in Ioi B, ‖g y‖ ^ 2 ∂(ouMeasure a)) := by
  have ha := D.ha
  have hB0 : 0 ≤ B := hA.trans hAB
  have hzpos := h.pos
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hzpos
  have hsub : Ioi B ⊆ Ioi 0 := Ioi_subset_Ioi hB0
  obtain ⟨hKi, hKb⟩ := kernel_row_bound h hx
  -- the two factors of the weighted Cauchy–Schwarz inequality
  have hgm : AEStronglyMeasurable (g : ℝ → ℂ) (volume.restrict (Ioi B)) :=
    ((Lp.aestronglyMeasurable g).mono_ac (ouMeasure_ac a)).mono_set hsub
  have hum : AEStronglyMeasurable (fun y => Real.exp (√‖z‖ / 65 * |y - x|) * ‖D.kernel z x y‖)
      (volume.restrict (Ioi B)) :=
    (by fun_prop : Continuous fun y => Real.exp (√‖z‖ / 65 * |y - x|)).aestronglyMeasurable.mul
      ((aesm_kernel_row h hx).mono_set hsub).norm
  have hvm : AEStronglyMeasurable (fun y => Real.exp (-(√‖z‖ / 65 * |y - x|)) *
      ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) (volume.restrict (Ioi B)) :=
    (by fun_prop : Continuous fun y => Real.exp (-(√‖z‖ / 65 * |y - x|))).aestronglyMeasurable.mul
      ((by fun_prop : Continuous fun y : ℝ =>
        ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul hgm).norm
  have eu : ∀ y, (Real.exp (√‖z‖ / 65 * |y - x|) * ‖D.kernel z x y‖) ^ 2 =
      Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2 := by
    intro y; rw [mul_pow, exp_sq]; ring_nf
  have ev : ∀ y, (Real.exp (-(√‖z‖ / 65 * |y - x|)) *
      ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) ^ 2 =
      Real.exp (-(2 * (√‖z‖ / 65) * |y - x|)) * (ouW a y * ‖g y‖ ^ 2) := by
    intro y; rw [mul_pow, exp_sq, norm_sqrtm_mul_sq]; ring_nf
  have hu2 : Integrable (fun y => (Real.exp (√‖z‖ / 65 * |y - x|) * ‖D.kernel z x y‖) ^ 2)
      (volume.restrict (Ioi B)) := by
    simp only [eu]; exact hKi.mono_set hsub
  have hgB : IntegrableOn (fun y => ouW a y * ‖g y‖ ^ 2) (Ioi B) :=
    (integrableOn_sq_of_memLp ha (Lp.memLp g)).mono_set hsub
  have hv2 : Integrable (fun y => (Real.exp (-(√‖z‖ / 65 * |y - x|)) *
      ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) ^ 2) (volume.restrict (Ioi B)) := by
    simp only [ev]
    refine hgB.mono' ((by fun_prop : Continuous fun y =>
      Real.exp (-(2 * (√‖z‖ / 65) * |y - x|))).aestronglyMeasurable.mul
      (((continuous_ouW a).aestronglyMeasurable).mul (hgm.norm.pow 2))) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (ouW_pos a y).le (sq_nonneg _)))]
    have h1 : Real.exp (-(2 * (√‖z‖ / 65) * |y - x|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg (y - x); have := hs.le; nlinarith)
    have h2 : 0 ≤ ouW a y * ‖g y‖ ^ 2 := mul_nonneg (ouW_pos a y).le (sq_nonneg _)
    nlinarith
  have hcs := integral_mul_le_sqrt (fun y => by positivity) (fun y => by positivity) hum hvm hu2 hv2
  -- the norm of the integral
  have hnorm : ∀ y, ‖(Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))‖ =
      Real.exp (a * x ^ 2 / 4) * ((Real.exp (√‖z‖ / 65 * |y - x|) * ‖D.kernel z x y‖) *
        (Real.exp (-(√‖z‖ / 65 * |y - x|)) * ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖)) := by
    intro y
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (√‖z‖ / 65 * |y - x|) * Real.exp (-(√‖z‖ / 65 * |y - x|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc _ = Real.exp (a * x ^ 2 / 4) * (‖D.kernel z x y‖ *
          ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) := by ring
      _ = Real.exp (a * x ^ 2 / 4) * ((Real.exp (√‖z‖ / 65 * |y - x|) *
          Real.exp (-(√‖z‖ / 65 * |y - x|))) * (‖D.kernel z x y‖ *
          ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖)) := by rw [this, one_mul]
      _ = _ := by ring
  have h1 : ‖∫ y in Ioi B, (Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))‖ ≤
      Real.exp (a * x ^ 2 / 4) * (√(∫ y in Ioi B,
        (Real.exp (√‖z‖ / 65 * |y - x|) * ‖D.kernel z x y‖) ^ 2) *
        √(∫ y in Ioi B, (Real.exp (-(√‖z‖ / 65 * |y - x|)) *
          ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) ^ 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [hnorm]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
  -- the row factor
  have hU : √(∫ y in Ioi B, (Real.exp (√‖z‖ / 65 * |y - x|) * ‖D.kernel z x y‖) ^ 2) ≤
      2 ^ 6 / √(‖z‖ * √‖z‖) := by
    simp only [eu]
    have hmono : ∫ y in Ioi B, Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2 ≤
        ∫ y in Ioi 0, Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2 :=
      setIntegral_mono_set hKi (ae_of_all _ fun y => by positivity) hsub.eventuallySubset
    have hI0 : 0 ≤ ∫ y in Ioi 0, Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2 :=
      integral_nonneg fun y => by positivity
    have hI : ∫ y in Ioi 0, Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2 ≤
        (2 ^ 6 / √(‖z‖ * √‖z‖)) ^ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hKb.trans ?_)
      have e : ((2 : ℝ) ^ 6 / √(‖z‖ * √‖z‖)) ^ 2 = 2 ^ 12 / (‖z‖ * √‖z‖) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [e, div_pow, mul_pow, Real.sq_sqrt hzpos.le]
      norm_num
      ring_nf
      exact le_refl _
    calc _ ≤ √((2 ^ 6 / √(‖z‖ * √‖z‖)) ^ 2) := Real.sqrt_le_sqrt (hmono.trans hI)
      _ = 2 ^ 6 / √(‖z‖ * √‖z‖) := Real.sqrt_sq (by positivity)
  -- the source factor
  have hV : √(∫ y in Ioi B, (Real.exp (-(√‖z‖ / 65 * |y - x|)) *
      ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) ^ 2) ≤
      Real.exp (-(√‖z‖ / 65 * (B - A))) * √(∫ y in Ioi B, ‖g y‖ ^ 2 ∂(ouMeasure a)) := by
    simp only [ev]
    rw [setIntegral_ouMeasure_Ioi hB0]
    have hmono : ∫ y in Ioi B, Real.exp (-(2 * (√‖z‖ / 65) * |y - x|)) * (ouW a y * ‖g y‖ ^ 2) ≤
        ∫ y in Ioi B, Real.exp (-(√‖z‖ / 65 * (B - A))) ^ 2 * (ouW a y * ‖g y‖ ^ 2) := by
      refine setIntegral_mono_on (hv2.congr (ae_of_all _ fun y => ev y)) (hgB.const_mul _)
        measurableSet_Ioi fun y hy => ?_
      have h0 : 0 ≤ ouW a y * ‖g y‖ ^ 2 := mul_nonneg (ouW_pos a y).le (sq_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ h0
      rw [exp_sq, Real.exp_le_exp]
      have hyx : B - A ≤ |y - x| := by
        have : B - A ≤ y - x := by linarith [show B < y from hy]
        exact this.trans (le_abs_self _)
      have := mul_le_mul_of_nonneg_left hyx (by positivity : (0 : ℝ) ≤ √‖z‖ / 65)
      linarith
    rw [integral_const_mul] at hmono
    calc _ ≤ √(Real.exp (-(√‖z‖ / 65 * (B - A))) ^ 2 *
          ∫ y in Ioi B, ouW a y * ‖g y‖ ^ 2) := Real.sqrt_le_sqrt hmono
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  -- the Gaussian factor
  have hXA : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a * A ^ 2 / 4) := by
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hx hxA 2
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  refine h1.trans ?_
  have hJ0 : 0 ≤ √(∫ y in Ioi B, ‖g y‖ ^ 2 ∂(ouMeasure a)) := Real.sqrt_nonneg _
  calc _ ≤ Real.exp (a * A ^ 2 / 4) * (2 ^ 6 / √(‖z‖ * √‖z‖) *
        (Real.exp (-(√‖z‖ / 65 * (B - A))) * √(∫ y in Ioi B, ‖g y‖ ^ 2 ∂(ouMeasure a)))) := by
        gcongr
    _ = _ := by ring

/-- **Corollary `agmonv4:physical`** (M1): for `0 ≤ A ≤ B`, `z ∈ Good` with
`R = |z| ≥ 4225a²B²`, `0 ≤ x ≤ A`, and a source with `|g| ≤ G` a.e. on `(0, B]`:
`|(Φ_zg)^(x)| ≤ 33280G/R + 2⁶R^{-3/4}e^{aA²/4}e^{-c√R(B - A)}‖1_{y>B}g‖` with `c = 1/65`
(`R^{3/4} = √(R√R)`, `‖1_{y>B}g‖² = ∫_{y>B}|g|²dm`). The constants are absolute. -/
theorem physical_bound {z : ℂ} (h : D.Good z) {A B G : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hR : 4225 * a ^ 2 * B ^ 2 ≤ ‖z‖) (hG0 : 0 ≤ G) (g : 𝓗)
    (hG : ∀ᵐ y ∂(ouMeasure a), y ≤ B → ‖g y‖ ≤ G) {x : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) :
    ‖ouRep D.ha (D.inv z g) x‖ ≤ 33280 / ‖z‖ * G +
      2 ^ 6 / √(‖z‖ * √‖z‖) * Real.exp (a * A ^ 2 / 4) * Real.exp (-(√‖z‖ / 65 * (B - A))) *
        √(∫ y in Ioi B, ‖g y‖ ^ 2 ∂(ouMeasure a)) := by
  have hB0 : 0 ≤ B := hA.trans hAB
  have hPi : IntegrableOn (fun y => (Real.exp (a * x ^ 2 / 4) : ℂ) *
      (D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))) (Ioi 0) :=
    (integrableOn_kernel_mul h hx g).const_mul _
  rw [ouRep_inv_eq h hx g, ← Set.Ioc_union_Ioi_eq_Ioi hB0,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hPi.mono_set Ioc_subset_Ioi_self) (hPi.mono_set (Ioi_subset_Ioi hB0))]
  exact (norm_add_le _ _).trans (add_le_add
    (physical_compact h hR hG0 g hG hx (hxA.trans hAB)) (physical_tail h hA hAB g hx hxA))

/-- **Corollary `agmonv4:physical` for prepared sources** (M1): if `R = |z| ≥ 38025a²`
(`= (195a)²`, i.e. `C₀ = 38025`), `|g| ≤ N` a.e. on `(0, 3]` and `‖g‖ ≤ N/√P` with `P ≥ 1`,
then `|(Φ_zg)^(x)| ≤ 36416N/R` for `0 ≤ x ≤ 2`. (The paper's window `|x - 1| ≤ C/a` lies in
`[0, 2]` once `a ≥ C`; the paper's `Pm(1) ≍ √a` is used only through `P ≥ 1`.) -/
theorem physical_prepared {z : ℂ} (h : D.Good z) (hR : 38025 * a ^ 2 ≤ ‖z‖) {N P : ℝ}
    (hN : 0 ≤ N) (hP : 1 ≤ P) (g : 𝓗) (hg3 : ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖g y‖ ≤ N)
    (hgP : ‖g‖ ≤ N / √P) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    ‖ouRep D.ha (D.inv z g) x‖ ≤ 36416 * N / ‖z‖ := by
  have ha := D.ha
  have hzpos := h.pos
  have hb := physical_bound h (A := 2) (B := 3) (G := N) (by norm_num) (by norm_num)
    (by linarith [show (4225 : ℝ) * a ^ 2 * 3 ^ 2 = 38025 * a ^ 2 by ring]) hN g hg3 hx hx2
  rw [show a * 2 ^ 2 / 4 = a by ring, show √‖z‖ / 65 * (3 - 2) = √‖z‖ / 65 by ring,
    Real.sqrt_mul (norm_nonneg _)] at hb
  -- the tail norm
  have hJ0 : 0 ≤ √(∫ y in Ioi 3, ‖g y‖ ^ 2 ∂(ouMeasure a)) := Real.sqrt_nonneg _
  have hJ : √(∫ y in Ioi 3, ‖g y‖ ^ 2 ∂(ouMeasure a)) ≤ N := by
    have h1 : ∫ y in Ioi 3, ‖g y‖ ^ 2 ∂(ouMeasure a) ≤ ‖g‖ ^ 2 := by
      rw [norm_sq_eq_integral]
      exact setIntegral_le_integral (integrable_sq_of_memLp (Lp.memLp g))
        (ae_of_all _ fun y => by positivity)
    have hsP : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP
    have h2 : N / √P ≤ N := div_le_self hN hsP
    calc _ ≤ √(‖g‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = ‖g‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ N := hgP.trans h2
  -- the arithmetic with `s = √R`, `t = R^{1/4}`
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr hzpos
  have ht : 0 < √(√‖z‖) := Real.sqrt_pos.mpr hs
  have hst : √‖z‖ = √(√‖z‖) * √(√‖z‖) := (Real.mul_self_sqrt hs.le).symm
  have h195 : 195 * a ≤ √‖z‖ := by
    have := Real.sqrt_le_sqrt hR
    rwa [show 38025 * a ^ 2 = (195 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have harith := prepared_arith ht hst h195 hJ0 hJ
  rw [Real.mul_self_sqrt hzpos.le] at harith
  calc _ ≤ _ := hb
    _ ≤ 33280 / ‖z‖ * N + 3136 * N / ‖z‖ := by gcongr
    _ = 36416 * N / ‖z‖ := by ring

end ScalarData

/-! ### The thermal resolvent `Γ_z` -/

/-- **The thermal data** `ν = 1`, `V = 0`, `μ = 0`: the operator is `T = 𝒜₁ = ∂² - ax∂`
(`thermal_op`), so `(thermalData ha).inv z` is `Γ_z = (z - 𝒜₁)⁻¹` on `Good`. -/
noncomputable def thermalData {a : ℝ} (ha : 0 < a) : ScalarData a where
  ha := ha
  ν := 1
  hν1 := by norm_num
  hν2 := le_rfl
  V := fun _ => 0
  hV := measurable_const
  K := 0
  hK0 := le_rfl
  hK := fun _ => by simp
  μ := 0
  hVμ := fun _ => le_rfl
  hμa := ha.le

section Thermal

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The thermal operator is the Ornstein–Uhlenbeck generator `𝒜₁`. -/
theorem thermal_op (ha : 0 < a) (u : ouDomain ha) :
    commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2 (thermalData ha).V
      (thermalData ha).hV (thermalData ha).hK0 (thermalData ha).hK u = ouGen ha u := by
  rw [commonOp_eq_dil]
  have h0 : mulOp (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0 (thermalData ha).hK
      (u : 𝓗) = 0 := by
    apply Lp.ext
    filter_upwards [mulOp_ae (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
      (thermalData ha).hK (u : 𝓗), Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x h1 h2
    rw [h1, h2]
    simp [thermalData]
  rw [h0]
  simp [thermalData]

/-- **`Γ_z` is the project's free resolvent** where both are defined (`z ∈ Good`,
`Re z ≥ -a/8`, `z ≠ 0`). -/
theorem thermal_inv_eq (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    (thermalData ha).inv z = freeResolvent ha hz hz0 := by
  ext1 g
  set A : ouDomain ha := ⟨(thermalData ha).inv z g, ScalarData.inv_mem h g⟩ with hAdef
  set F : ouDomain ha := ⟨freeResolvent ha hz hz0 g, freeResolvent_mem_ouDomain ha hz hz0 g⟩
    with hFdef
  have h1 : z • (A : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
      (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0 (thermalData ha).hK A = g :=
    ScalarData.inv_eq h g
  have h2 : z • (F : 𝓗) - ouGen ha F = g := resolvent_right_inverse ha hz hz0 g
  rw [← thermal_op ha F] at h2
  have hu : z • ((A - F : ouDomain ha) : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1
      (thermalData ha).hν2 (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
      (thermalData ha).hK (A - F) = 0 := by
    rw [commonOp_sub, Submodule.coe_sub, smul_sub]
    calc _ = (z • (A : 𝓗) - commonOp (thermalData ha).ha (thermalData ha).hν1
          (thermalData ha).hν2 (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
          (thermalData ha).hK A) - (z • (F : 𝓗) - commonOp (thermalData ha).ha
          (thermalData ha).hν1 (thermalData ha).hν2 (thermalData ha).V (thermalData ha).hV
          (thermalData ha).hK0 (thermalData ha).hK F) := by abel
      _ = 0 := by rw [h1, h2, sub_self]
  have h3 := ScalarData.inj h (A - F) hu
  rw [Submodule.coe_sub, sub_eq_zero] at h3
  exact h3

/-- **Corollary `agmonv4:physical` for `Γ_z`** (the free resolvent): the bound of
`physical_bound` for `freeResolvent` on `Good ∩ {Re z ≥ -a/8}`. -/
theorem physical_bound_thermal (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) {A B G : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hR : 4225 * a ^ 2 * B ^ 2 ≤ ‖z‖) (hG0 : 0 ≤ G) (g : 𝓗)
    (hG : ∀ᵐ y ∂(ouMeasure a), y ≤ B → ‖g y‖ ≤ G) {x : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) :
    ‖ouRep ha (freeResolvent ha hz hz0 g) x‖ ≤ 33280 / ‖z‖ * G +
      2 ^ 6 / √(‖z‖ * √‖z‖) * Real.exp (a * A ^ 2 / 4) * Real.exp (-(√‖z‖ / 65 * (B - A))) *
        √(∫ y in Ioi B, ‖g y‖ ^ 2 ∂(ouMeasure a)) := by
  rw [← thermal_inv_eq ha h hz hz0]
  exact ScalarData.physical_bound h hA hAB hR hG0 g hG hx hxA

/-- **Corollary `agmonv4:physical` for `Γ_z`, prepared sources**. -/
theorem physical_prepared_thermal (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hR : 38025 * a ^ 2 ≤ ‖z‖) {N P : ℝ} (hN : 0 ≤ N)
    (hP : 1 ≤ P) (g : 𝓗) (hg3 : ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖g y‖ ≤ N)
    (hgP : ‖g‖ ≤ N / √P) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    ‖ouRep ha (freeResolvent ha hz hz0 g) x‖ ≤ 36416 * N / ‖z‖ := by
  rw [← thermal_inv_eq ha h hz hz0]
  exact ScalarData.physical_prepared h hR hN hP g hg3 hgP hx hx2

end Thermal

end ThermoBlowup.AgmonScalar
