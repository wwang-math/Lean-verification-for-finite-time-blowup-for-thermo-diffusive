/-
# Task E, part 1: the joint kernel identity (milestone M0)

For the scalar inverse `Φ_z` of `AgmonScalar7.lean` (data `ScalarData a`, `z` in `Good`), the
row representer `k_x` (`√m(x)(Φ_zg)^(x) = ⟨k_x, g⟩`) and the column representer `j_y`
(`√m(y)(Φ_z*g)^(y) = ⟨j_y, g⟩`) describe the same kernel `Φ̂_z(x, y) = √m(x)ĵ_y(x)`:

* `kernel_repr`: `⟨k_x, g⟩ = ∫ g(y)Φ̂_z(x, y)/√m(y) dm(y)` for every `g`, i.e.
  `√m(x)(Φ_zg)^(x) = ∫_0^∞ Φ̂_z(x, y)√m(y)g(y)dy` (`kernel_integral_repr`);
* `row_ae_eq`: `k_x(y) = conj Φ̂_z(x, y)/√m(y)` for `m`-a.e. `y`, i.e. the row function
  `y ↦ conj(√m(y)k_x(y))` is `Φ̂_z(x, ·)` almost everywhere;
* `kernel_row_bound`, `kernel_col_bound`: the weighted row and column bounds of M4 for the kernel
  itself, as Lebesgue integrals: `(∫_0^∞e^{2c√R|y-x|}|Φ̂_z(x, y)|²dy)² ≤ 2²⁴/R³` and
  `(∫_0^∞e^{2c√R|x-y|}|Φ̂_z(x, y)|²dx)² ≤ 2²⁴/R³`, `c = 1/65`.

Proof: the averages `w_ε = ε⁻¹1_{(x, x+ε]}e^{a·²/4}` satisfy `⟨w_ε, u⟩ → √m(x)û(x)` with rate
`√(ε(D(u) + (a/2)‖u‖²))` for `u` in the form domain (`avg_sub_bound`, from the Hölder bound of
`KernelJoint.lean`). Then `⟨k_x, g⟩ = lim⟨w_ε, Φ_zg⟩ = lim⟨Φ_z*w_ε, g⟩`, the functions
`(Φ_z*w_ε)(y) = ⟨j_y, w_ε⟩/√m(y)` converge pointwise to `conj Φ̂_z(x, y)/√m(y)`, and they are
dominated by `Ce^{-c√R|x-y|}/√m(y)` (the point bound of M3); dominated convergence gives
`kernel_repr`.
-/
import ThermoBlowup.AgmonScalar8

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

section Avg

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The averaging function `w_{x,ε}(t) = ε⁻¹1_{(x, x+ε]}(t)e^{at²/4}`: `⟨w_{x,ε}, u⟩` is the
average of `√m û` over `(x, x + ε]`. -/
noncomputable def avgFun (a x ε : ℝ) (t : ℝ) : ℂ :=
  Set.indicator (Ioc x (x + ε)) (fun t => ((ε⁻¹ * Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ)) t

lemma measurable_avgFun (a x ε : ℝ) : Measurable (avgFun a x ε) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

lemma norm_avgFun_le {x ε : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hε : 0 < ε) (t : ℝ) :
    ‖avgFun a x ε t‖ ≤ ε⁻¹ * Real.exp (a * (x + ε) ^ 2 / 4) := by
  unfold avgFun
  by_cases ht : t ∈ Ioc x (x + ε)
  · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have h1 : t ^ 2 ≤ (x + ε) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
    have h2 : a * t ^ 2 / 4 ≤ a * (x + ε) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left h1 ha; linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma memLp_avgFun (ha : 0 < a) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    MemLp (avgFun a x ε) 2 (ouMeasure a) := by
  have := isFiniteMeasure_ouMeasure ha
  exact MemLp.of_bound (measurable_avgFun a x ε).aestronglyMeasurable _
    (ae_of_all _ (norm_avgFun_le ha.le hx hε))

/-- The averaging element `w_{x,ε}` of `𝓗`. -/
noncomputable def avgLp (ha : 0 < a) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : 𝓗 :=
  (memLp_avgFun ha hx hε).toLp _

/-- `⟨w_{x,ε}, u⟩ = ε⁻¹∫_x^{x+ε}√m û` for `u` in the form domain. -/
lemma inner_avgLp (ha : 0 < a) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) {u : 𝓗}
    (hu : u ∈ formDomain ha) :
    inner ℂ (avgLp ha hx hε) u = (ε⁻¹ : ℂ) * ∫ t in x..x + ε, conjRep ha u t := by
  rw [← inner_conj_symm, inner_eq_integral_conjRep ha hu]
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi 0)), conj (conjRep ha u t) *
      ((Real.exp (-(a * t ^ 2) / 4) : ℂ) * (avgLp ha hx hε : ℝ → ℂ) t) =
      Set.indicator (Ioc x (x + ε)) (fun t => (ε⁻¹ : ℂ) * conj (conjRep ha u t)) t := by
    filter_upwards [(ouMeasure_ac a).ae_le (memLp_avgFun ha hx hε).coeFn_toLp] with t ht
    rw [show (avgLp ha hx hε : ℝ → ℂ) t = avgFun a x ε t from ht]
    unfold avgFun
    by_cases hmem : t ∈ Ioc x (x + ε)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      have e : Real.exp (-(a * t ^ 2) / 4) * (ε⁻¹ * Real.exp (a * t ^ 2 / 4)) = ε⁻¹ := by
        rw [mul_left_comm, ← Real.exp_add, show -(a * t ^ 2) / 4 + a * t ^ 2 / 4 = 0 by ring,
          Real.exp_zero, mul_one]
      rw [← Complex.ofReal_mul, e, Complex.ofReal_inv]
      ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero, mul_zero]
  have hsub : Ioc x (x + ε) ⊆ Ioi 0 := fun t ht => lt_of_le_of_lt hx ht.1
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub, integral_const_mul,
    map_mul, integral_conj, Complex.conj_conj, intervalIntegral.integral_of_le (by linarith)]
  congr 1
  rw [map_inv₀, Complex.conj_ofReal]

/-- **The averages converge**: `|⟨w_{x,ε}, u⟩ - √m(x)û(x)| ≤ √(ε(D(u) + (a/2)‖u‖²))`. -/
lemma avg_sub_bound (ha : 0 < a) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) {u : 𝓗}
    (hu : u ∈ formDomain ha) :
    ‖inner ℂ (avgLp ha hx hε) u - conjRep ha u x‖ ≤
      √(ε * (formNormSq ha u + a / 2 * ‖u‖ ^ 2)) := by
  set C := formNormSq ha u + a / 2 * ‖u‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by have := formNormSq_nonneg' ha u; have := ha.le; positivity
  set f := conjRep ha u with hf
  have hfc : ContinuousOn f (Ici 0) := conjRep_continuousOn ha hu
  have hsub : Icc x (x + ε) ⊆ Ici 0 := fun t ht => le_trans hx ht.1
  have hint : IntervalIntegrable f volume x (x + ε) :=
    (hfc.mono hsub).intervalIntegrable_of_Icc (by linarith)
  have e : inner ℂ (avgLp ha hx hε) u - f x = (ε⁻¹ : ℂ) * ∫ t in x..x + ε, (f t - f x) := by
    rw [inner_avgLp ha hx hε hu, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, show x + ε - x = ε by ring, mul_sub, Complex.real_smul]
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    field_simp
    rfl
  have hb : ‖∫ t in x..x + ε, (f t - f x)‖ ≤ √(ε * C) * |x + ε - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    have h1 := conjRep_holder_form ha hu hx ht.1.le
    have h2 : (t - x) * C ≤ ε * C := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hC0
    exact Real.le_sqrt_of_sq_le (h1.trans h2)
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  rw [show x + ε - x = ε by ring, abs_of_pos hε] at hb
  calc ε⁻¹ * ‖∫ t in x..x + ε, (f t - f x)‖ ≤ ε⁻¹ * (√(ε * C) * ε) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = √(ε * C) := by field_simp

/-- The averaging radii `ε_n = 1/(n + 1)`. -/
noncomputable def epsN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma epsN_pos (n : ℕ) : 0 < epsN n := Nat.one_div_pos_of_nat

lemma epsN_le_one (n : ℕ) : epsN n ≤ 1 := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  unfold epsN
  rw [div_le_one (by linarith)]
  exact h

lemma tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  unfold epsN; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- `⟨w_{x,ε_n}, u⟩ → √m(x)û(x)` for `u` in the form domain. -/
lemma tendsto_inner_avg (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) {u : 𝓗} (hu : u ∈ formDomain ha) :
    Tendsto (fun n => inner ℂ (avgLp ha hx (epsN_pos n)) u) atTop (𝓝 (conjRep ha u x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => √(epsN n * (formNormSq ha u + a / 2 * ‖u‖ ^ 2))) atTop (𝓝 0) := by
    have := (tendsto_epsN.mul_const (formNormSq ha u + a / 2 * ‖u‖ ^ 2)).sqrt
    rwa [zero_mul, Real.sqrt_zero] at this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => avg_sub_bound ha hx (epsN_pos n) hu) hlim

end Avg

/-! ### Elementary integrals -/

/-- `e^{-k|x - y|}` is integrable on `(0, ∞)`. -/
lemma integrableOn_exp_abs {x k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun y => Real.exp (-(k * |x - y|))) (Ioi 0) := by
  have h1 : IntegrableOn (fun y => Real.exp (k * x) * Real.exp (-k * y)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hk).const_mul _
  refine h1.mono' (by fun_prop : Continuous fun y => Real.exp (-(k * |x - y|))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
  have := mul_le_mul_of_nonneg_left h2 hk.le
  linarith

/-- `e^u` squared is `e^{2u}`. -/
lemma exp_sq (u : ℝ) : Real.exp u ^ 2 = Real.exp (2 * u) := by
  rw [sq, ← Real.exp_add, two_mul]

/-- `m(y)e^{ay²/2} = 1`. -/
lemma ouW_mul_exp (a y : ℝ) : ouW a y * Real.exp (a * y ^ 2 / 2) = 1 := by
  unfold ouW; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `pq ≤ p² + q²`. -/
lemma mul_le_sq_add_sq (p q : ℝ) : p * q ≤ p ^ 2 + q ^ 2 := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p + q)]

/-- **Transfer of weighted square integrals** from `L²(m)` to Lebesgue measure: if
`‖u(t)‖² = e^{at²/2}‖f(t)‖²` for `m`-a.e. `t`, then `∫W‖u‖²dm = ∫_0^∞W‖f‖²dt`, and the
integrability transfers. -/
lemma transfer_sq {a : ℝ} (ha : 0 < a) {u f : ℝ → ℂ} {W : ℝ → ℝ}
    (hu : ∀ᵐ t ∂(ouMeasure a), ‖u t‖ ^ 2 = Real.exp (a * t ^ 2 / 2) * ‖f t‖ ^ 2)
    (hi : Integrable (fun t => W t * ‖u t‖ ^ 2) (ouMeasure a)) :
    IntegrableOn (fun t => W t * ‖f t‖ ^ 2) (Ioi 0) ∧
      ∫ t, W t * ‖u t‖ ^ 2 ∂(ouMeasure a) = ∫ t in Ioi 0, W t * ‖f t‖ ^ 2 := by
  have hpt : ∀ t, ouW a t * (W t * (Real.exp (a * t ^ 2 / 2) * ‖f t‖ ^ 2)) = W t * ‖f t‖ ^ 2 := by
    intro t
    calc _ = (ouW a t * Real.exp (a * t ^ 2 / 2)) * (W t * ‖f t‖ ^ 2) := by ring
      _ = _ := by rw [ouW_mul_exp, one_mul]
  have hae : (fun t => W t * ‖u t‖ ^ 2) =ᵐ[ouMeasure a]
      fun t => W t * (Real.exp (a * t ^ 2 / 2) * ‖f t‖ ^ 2) := by
    filter_upwards [hu] with t ht; rw [ht]
  refine ⟨(integrableOn_ouW_mul ha (hi.congr hae)).congr_fun (fun t _ => hpt t) measurableSet_Ioi,
    ?_⟩
  rw [integral_congr_ae hae, integral_ouMeasure_real]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => hpt t

/-- Set integrals over `(B, ∞)` against `m`: `∫_{y>B}f dm = ∫_B^∞ m(y)f(y)dy` (`B ≥ 0`). -/
lemma setIntegral_ouMeasure_Ioi {a B : ℝ} (hB : 0 ≤ B) (f : ℝ → ℝ) :
    ∫ y in Ioi B, f y ∂(ouMeasure a) = ∫ y in Ioi B, ouW a y * f y := by
  rw [← integral_indicator measurableSet_Ioi, integral_ouMeasure_real]
  have e : (fun y => ouW a y * (Ioi B).indicator f y) =
      (Ioi B).indicator (fun y => ouW a y * f y) := by
    funext y
    by_cases hy : y ∈ Ioi B
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [e, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hB)]

/-! ### The kernel of the scalar inverse -/

namespace ScalarData

variable {a : ℝ} {D : ScalarData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `|⟨w_{x,ε}, j_y⟩| ≤ 128R^{-1/2}e^{c√R}e^{-c√R|x - y|}` for `ε ≤ 1` (`c = 1/65`). -/
lemma norm_inner_avg_col_le {z : ℂ} (h : D.Good z) {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖inner ℂ (avgLp D.ha hx hε) (D.col z y)‖ ≤
      128 / √‖z‖ * Real.exp (√‖z‖ / 65) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  set B := 128 / √‖z‖ * Real.exp (√‖z‖ / 65) * Real.exp (-(√‖z‖ / 65 * |x - y|)) with hB
  rw [inner_avgLp D.ha hx hε (col_spec h hy).2.2.2.2.1, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hε]
  have hb : ‖∫ t in x..x + ε, conjRep D.ha (D.col z y) t‖ ≤ B * |x + ε - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    have hk : ‖D.kernel z t y‖ ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |t - y|)) :=
      kernel_bound' h (hx.trans ht.1.le) hy
    refine hk.trans ?_
    have habs : |x - y| ≤ |t - y| + 1 := by
      have h1 : |x - y| ≤ |x - t| + |t - y| := abs_sub_le x t y
      have h2 : |x - t| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      linarith
    have hc : 0 ≤ √‖z‖ / 65 := by positivity
    have := mul_le_mul_of_nonneg_left habs hc
    rw [hB, mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  rw [show x + ε - x = ε by ring, abs_of_pos hε] at hb
  calc ε⁻¹ * ‖∫ t in x..x + ε, conjRep D.ha (D.col z y) t‖ ≤ ε⁻¹ * (B * ε) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = B := by field_simp

/-- `⟨w_{x,ε_n}, j_y⟩ → Φ̂_z(x, y)`. -/
lemma tendsto_inner_avg_col {z : ℂ} (h : D.Good z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n => inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.col z y)) atTop
      (𝓝 (D.kernel z x y)) :=
  tendsto_inner_avg D.ha hx (col_spec h hy).2.2.2.2.1

/-- The functions `y ↦ ⟨w_{x,ε_n}, j_y⟩ = conj(√m(y)(Φ_z*w_{x,ε_n})^(y))` are a.e. strongly
measurable on `(0, ∞)`. -/
lemma aesm_inner_avg_col {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    AEStronglyMeasurable (fun y => inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.col z y))
      (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z)
      (avgLp D.ha hx (epsN_pos n)))) (Ioi 0) :=
    (conjRep_continuousOn D.ha (adj_mem_form h _)).mono Ioi_subset_Ici_self
  refine (Complex.continuous_conj.comp_aestronglyMeasurable
    (hcont.aestronglyMeasurable measurableSet_Ioi)).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
  show conj (conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z) (avgLp D.ha hx (epsN_pos n))) y) =
    inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.col z y)
  rw [(col_spec h (le_of_lt hy)).2.1, inner_conj_symm]

/-- **The kernel rows are measurable**: `y ↦ Φ̂_z(x, y)` is a.e. strongly measurable on `(0, ∞)`
(the a.e. limit of `y ↦ ⟨w_{x,ε_n}, j_y⟩`). -/
lemma aesm_kernel_row {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    AEStronglyMeasurable (fun y => D.kernel z x y) (volume.restrict (Ioi 0)) :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => aesm_inner_avg_col h hx n)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun _ hy => tendsto_inner_avg_col h hx (le_of_lt hy)))

/-- The dominating function of the kernel representation. -/
lemma kernel_integrand_bound {z : ℂ} {x y : ℝ} {K : ℂ} (hK : ‖K‖ ≤ 128 / √‖z‖ * Real.exp (√‖z‖ / 65) * Real.exp (-(√‖z‖ / 65 * |x - y|)))
    (g : 𝓗) :
    ‖K * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)‖ ≤
      128 / √‖z‖ * Real.exp (√‖z‖ / 65) *
        (Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) + ouW a y * ‖g y‖ ^ 2) := by
  have hq : ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖ ^ 2 = ouW a y * ‖g y‖ ^ 2 :=
    norm_sqrtm_mul_sq a y (g y)
  have hp : Real.exp (-(√‖z‖ / 65 * |x - y|)) ^ 2 = Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) := by
    rw [exp_sq]; ring_nf
  have hC : 0 ≤ 128 / √‖z‖ * Real.exp (√‖z‖ / 65) := by positivity
  have hmm := mul_le_sq_add_sq (Real.exp (-(√‖z‖ / 65 * |x - y|)))
    ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖
  rw [hp, hq] at hmm
  calc ‖K * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)‖ =
        ‖K‖ * ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖ := norm_mul _ _
    _ ≤ (128 / √‖z‖ * Real.exp (√‖z‖ / 65) * Real.exp (-(√‖z‖ / 65 * |x - y|))) *
          ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖ :=
        mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    _ = 128 / √‖z‖ * Real.exp (√‖z‖ / 65) * (Real.exp (-(√‖z‖ / 65 * |x - y|)) *
          ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmm hC

lemma integrableOn_kernel_bound {z : ℂ} (h : D.Good z) (x : ℝ) (g : 𝓗) :
    IntegrableOn (fun y => 128 / √‖z‖ * Real.exp (√‖z‖ / 65) *
      (Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) + ouW a y * ‖g y‖ ^ 2)) (Ioi 0) := by
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr h.pos
  exact ((integrableOn_exp_abs (x := x) (by positivity : (0 : ℝ) < 2 * (√‖z‖ / 65))).add
    (integrableOn_sq_of_memLp D.ha (Lp.memLp g))).const_mul _

/-- `‖Φ̂_z(x, y)‖ ≤ 128R^{-1/2}e^{c√R}e^{-c√R|x - y|}` (the point bound with the harmless
factor `e^{c√R} ≥ 1`). -/
lemma kernel_bound'' {z : ℂ} (h : D.Good z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖D.kernel z x y‖ ≤
      128 / √‖z‖ * Real.exp (√‖z‖ / 65) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  refine (kernel_bound' h hx hy).trans ?_
  have h1 : 1 ≤ Real.exp (√‖z‖ / 65) := Real.one_le_exp (by positivity)
  have h2 : 0 ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by positivity
  nlinarith

/-- The integrand `Φ̂_z(x, y)√m(y)g(y)` is integrable on `(0, ∞)`. -/
lemma integrableOn_kernel_mul {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗) :
    IntegrableOn (fun y => D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))
      (Ioi 0) := by
  have hgm : AEStronglyMeasurable (g : ℝ → ℂ) (volume.restrict (Ioi 0)) :=
    (Lp.aestronglyMeasurable g).mono_ac (ouMeasure_ac a)
  have hm : AEStronglyMeasurable (fun y => D.kernel z x y *
      ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)) (volume.restrict (Ioi 0)) :=
    (aesm_kernel_row h hx).mul ((by fun_prop : Continuous fun y : ℝ =>
      ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul hgm)
  refine (integrableOn_kernel_bound h x g).mono' hm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
  exact kernel_integrand_bound (kernel_bound'' h hx (le_of_lt hy)) g

/-- **The kernel representation** (M0): `⟨k_x, g⟩ = ∫_0^∞ Φ̂_z(x, y)√m(y)g(y) dy`. -/
theorem kernel_repr {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗) :
    inner ℂ (D.row z x) g =
      ∫ y in Ioi 0, D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) := by
  have hgm : AEStronglyMeasurable (g : ℝ → ℂ) (volume.restrict (Ioi 0)) :=
    (Lp.aestronglyMeasurable g).mono_ac (ouMeasure_ac a)
  have hsgm : AEStronglyMeasurable (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)
      (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun y : ℝ =>
      ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul hgm
  -- step 1: `⟨w_n, Φg⟩ → ⟨k_x, g⟩`
  have h1 : Tendsto (fun n => inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.inv z g)) atTop
      (𝓝 (inner ℂ (D.row z x) g)) := by
    rw [← (row_spec h hx).2.1 g]
    exact tendsto_inner_avg D.ha hx (mem_formDomain_of_ouDomain D.ha ⟨_, inv_mem h g⟩)
  -- step 2: `⟨w_n, Φg⟩ = ⟨Φ*w_n, g⟩ = ∫⟨w_n, j_y⟩√m(y)g(y)dy`
  have h2 : ∀ n, inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.inv z g) =
      ∫ y in Ioi 0, inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.col z y) *
        ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) := by
    intro n
    rw [← ContinuousLinearMap.adjoint_inner_left,
      inner_eq_integral_conjRep D.ha (adj_mem_form h _) g]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    show conj (conjRep D.ha (ContinuousLinearMap.adjoint (D.inv z) (avgLp D.ha hx (epsN_pos n))) y) *
        ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) =
      inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.col z y) * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)
    rw [(col_spec h (le_of_lt hy)).2.1, inner_conj_symm]
  -- step 3: dominated convergence
  have h3 : Tendsto (fun n => ∫ y in Ioi 0, inner ℂ (avgLp D.ha hx (epsN_pos n)) (D.col z y) *
      ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)) atTop
      (𝓝 (∫ y in Ioi 0, D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (aesm_inner_avg_col h hx n).mul hsgm)
      (integrableOn_kernel_bound h x g) (fun n => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      exact kernel_integrand_bound
        (norm_inner_avg_col_le h hx (le_of_lt hy) (epsN_pos n) (epsN_le_one n)) g
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      exact (tendsto_inner_avg_col h hx (le_of_lt hy)).mul_const _
  exact tendsto_nhds_unique (h1.congr h2) h3

/-- **The kernel representation of `Φ_z`** (M0): `√m(x)(Φ_zg)^(x) = ∫_0^∞ Φ̂_z(x, y)√m(y)g(y) dy`. -/
theorem kernel_integral_repr {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗) :
    conjRep D.ha (D.inv z g) x =
      ∫ y in Ioi 0, D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) := by
  rw [(row_spec h hx).2.1 g, kernel_repr h hx g]

/-- `‖Φ̂_z(x, ·)‖²` is integrable on `(0, ∞)`. -/
lemma integrableOn_kernel_row_sq {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => ‖D.kernel z x y‖ ^ 2) (Ioi 0) := by
  have hs : 0 < √‖z‖ := Real.sqrt_pos.mpr h.pos
  refine ((integrableOn_exp_abs (x := x) (by positivity : (0 : ℝ) < 2 * (√‖z‖ / 65))).const_mul
    ((128 / √‖z‖) ^ 2)).mono' ((aesm_kernel_row h hx).norm.pow 2)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hk := kernel_bound' h hx (le_of_lt hy)
  calc ‖D.kernel z x y‖ ^ 2 ≤ (128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hk 2
    _ = (128 / √‖z‖) ^ 2 * Real.exp (-(2 * (√‖z‖ / 65) * |x - y|)) := by
        rw [mul_pow, exp_sq]; ring_nf

/-- **The kernel rows** (M0): `k_x(y) = e^{ay²/4}conj Φ̂_z(x, y)` for `m`-a.e. `y`, i.e. the row
function `y ↦ conj(√m(y)k_x(y))` is `Φ̂_z(x, ·)` almost everywhere. -/
theorem row_ae_eq {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ y ∂(ouMeasure a), (D.row z x : ℝ → ℂ) y =
      (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (D.kernel z x y) := by
  have hKm : AEStronglyMeasurable (fun y => D.kernel z x y) (ouMeasure a) :=
    (aesm_kernel_row h hx).mono_ac (ouMeasure_ac' a)
  have hm : AEStronglyMeasurable (fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (D.kernel z x y))
      (ouMeasure a) :=
    (by fun_prop : Continuous fun y : ℝ =>
      ((Real.exp (a * y ^ 2 / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hKm)
  have hint : Integrable (fun y => ‖(Real.exp (a * y ^ 2 / 4) : ℂ) * conj (D.kernel z x y)‖ ^ 2)
      (ouMeasure a) := by
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine (integrableOn_kernel_row_sq h hx).congr (ae_of_all _ fun y => ?_)
    simp only [ENNReal.toReal_ofReal (ouW_pos a y).le]
    rw [norm_ofReal_mul_sq, Complex.norm_conj, exp_sq,
      show 2 * (a * y ^ 2 / 4) = a * y ^ 2 / 2 by ring]
    calc ‖D.kernel z x y‖ ^ 2 = (ouW a y * Real.exp (a * y ^ 2 / 2)) * ‖D.kernel z x y‖ ^ 2 := by
          rw [ouW_mul_exp, one_mul]
      _ = _ := by ring
  have hL : MemLp (fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (D.kernel z x y)) 2
      (ouMeasure a) := (memLp_two_iff_integrable_sq_norm hm).mpr hint
  have e : D.row z x = hL.toLp _ := by
    refine ext_inner_right ℂ fun g => ?_
    rw [kernel_repr h hx g, MeasureTheory.L2.inner_def, integral_ouMeasure]
    refine integral_congr_ae ?_
    filter_upwards [(ouMeasure_ac a).ae_le hL.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply', map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.real_smul]
    have e2 : ouW a y * Real.exp (a * y ^ 2 / 4) = Real.exp (-(a * y ^ 2) / 4) := by
      unfold ouW; rw [← Real.exp_add]; ring_nf
    rw [← e2]
    push_cast
    ring
  filter_upwards [hL.coeFn_toLp] with y hy
  rw [e, hy]

/-- `‖k_x(y)‖² = e^{ay²/2}‖Φ̂_z(x, y)‖²` for `m`-a.e. `y`. -/
lemma row_norm_sq_ae {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂(ouMeasure a), ‖(D.row z x : ℝ → ℂ) t‖ ^ 2 =
      Real.exp (a * t ^ 2 / 2) * ‖D.kernel z x t‖ ^ 2 := by
  filter_upwards [row_ae_eq h hx] with t ht
  rw [ht, norm_ofReal_mul_sq, Complex.norm_conj, exp_sq,
    show 2 * (a * t ^ 2 / 4) = a * t ^ 2 / 2 by ring]

/-- `‖j_y(t)‖² = e^{at²/2}‖Φ̂_z(t, y)‖²` for `m`-a.e. `t`. -/
lemma col_norm_sq_ae {z : ℂ} (h : D.Good z) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ t ∂(ouMeasure a), ‖(D.col z y : ℝ → ℂ) t‖ ^ 2 =
      Real.exp (a * t ^ 2 / 2) * ‖D.kernel z t y‖ ^ 2 := by
  obtain ⟨-, hae, -⟩ := ouRep_spec D.ha (col_spec h hy).2.2.2.2.1
  filter_upwards [hae] with t ht
  rw [ht]
  show ‖ouRep D.ha (D.col z y) t‖ ^ 2 = Real.exp (a * t ^ 2 / 2) *
    ‖(Real.exp (-(a * t ^ 2) / 4) : ℂ) * ouRep D.ha (D.col z y) t‖ ^ 2
  rw [norm_ofReal_mul_sq, ← mul_assoc, exp_sq, ← Real.exp_add,
    show a * t ^ 2 / 2 + 2 * (-(a * t ^ 2) / 4) = 0 by ring, Real.exp_zero, one_mul]

/-- **The weighted row bound for the kernel rows** (M0 + M4): with `c = 1/65`,
`(∫_0^∞ e^{2c√R|y - x|}|Φ̂_z(x, y)|²dy)² ≤ 2²⁴/R³`. -/
theorem kernel_row_bound {z : ℂ} (h : D.Good z) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2) (Ioi 0) ∧
    (∫ y in Ioi 0, Real.exp (2 * (√‖z‖ / 65) * |y - x|) * ‖D.kernel z x y‖ ^ 2) ^ 2 ≤
      2 ^ 24 / ‖z‖ ^ 3 := by
  obtain ⟨-, -, hi, hb⟩ := row_spec h hx
  obtain ⟨h1, h2⟩ := transfer_sq (W := fun t => Real.exp (2 * (√‖z‖ / 65) * |t - x|))
    (f := fun t => D.kernel z x t) D.ha (row_norm_sq_ae h hx) hi
  exact ⟨h1, by rw [← h2]; exact hb⟩

/-- **The weighted column bound for the kernel columns** (M4): with `c = 1/65`,
`(∫_0^∞ e^{2c√R|x - y|}|Φ̂_z(x, y)|²dx)² ≤ 2²⁴/R³`. -/
theorem kernel_col_bound {z : ℂ} (h : D.Good z) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun x => Real.exp (2 * (√‖z‖ / 65) * |x - y|) * ‖D.kernel z x y‖ ^ 2) (Ioi 0) ∧
    (∫ x in Ioi 0, Real.exp (2 * (√‖z‖ / 65) * |x - y|) * ‖D.kernel z x y‖ ^ 2) ^ 2 ≤
      2 ^ 24 / ‖z‖ ^ 3 := by
  obtain ⟨-, -, hi, hb, -, -⟩ := col_spec h hy
  obtain ⟨h1, h2⟩ := transfer_sq (W := fun t => Real.exp (2 * (√‖z‖ / 65) * |t - y|))
    (f := fun t => D.kernel z t y) D.ha (col_norm_sq_ae h hy) hi
  exact ⟨h1, by rw [← h2]; exact hb⟩

end ScalarData

end ThermoBlowup.AgmonScalar
