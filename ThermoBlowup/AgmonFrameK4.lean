/-
# Task F, part 4: the bounds of Lemma `interframev4:kernel` (integrated form)

Thermal data, `z ∈ Good`, `R = |z| ≥ 4225` (so `c = √R/65 ≥ 1`), `a² ≤ R`, `ν ∈ [1/2, 1]`,
`0 ≤ μ ≤ 1`, `x ≥ 0`. With `m(y) = e^{-ay²/2}`:

* `thermalGD_weighted` (equation `interframev4:derivative`, integrated):
  `∫_0^∞ e^{c√R|x-y|}|∂_yĜ_z(x, y)|²dy ≤ (2¹⁵ + 3·2¹¹a²(1 + x)²/R)/√R`;
* `frameKernel_master`: `∫_0^∞ (1 + y)^k e^{c√R|x-y|}(m(x)/m(y))|𝓕_z(x, y)|²dy
  ≤ 3·2¹⁶(k + 4)!(1 + x)^{k+4}√R` for every `k ∈ ℕ` (`interframev4:globalkernel` in `L²` form is
  `k = 0`);
* `frameKernel_weighted` (`interframev4:weighted`, squared):
  `∫_0^∞ (1 + y)^k|𝓕_z(x, y)|²/m(y)dy ≤ 3·2¹⁶(k + 4)!(1 + x)^{k+4}√R/m(x)`, and
  `frameKernel_separated`: restricted to `y > B ≥ x` it gains `e^{-c√R(B - x)}`;
* `frameKernel_compact` (`interframev4:compact`, integral part): for `0 ≤ x ≤ B` and `aB ≤ c√R/2`,
  `∫_0^B|𝓕_z(x, y)|dy ≤ 2¹⁶(1 + x)²`.

Here `c = 1/65`. The weight `e^{c√R|x-y|}` is half of the Agmon weight of the row bounds, the other
half absorbs the polynomial factors (`poly_absorb`).
-/
import ThermoBlowup.AgmonFrameK3

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate Nat

namespace ThermoBlowup.AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Elementary absorption -/

/-- `(1 + t)ⁿ ≤ 3n!eᵗ` for `t ≥ 0`. -/
lemma one_add_pow_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ n ≤ 3 * n ! * Real.exp t := by
  have h1 := Real.pow_div_factorial_le_exp (1 + t) (by linarith) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h1
  have h2 : Real.exp (1 + t) ≤ 3 * Real.exp t := by
    rw [Real.exp_add]
    have := Real.exp_one_lt_d9
    have := Real.exp_pos t
    nlinarith
  calc (1 + t) ^ n ≤ Real.exp (1 + t) * n ! := h1
    _ ≤ 3 * Real.exp t * n ! := mul_le_mul_of_nonneg_right h2 hf.le
    _ = 3 * n ! * Real.exp t := by ring

/-- **Polynomial absorption**: for `x, y ≥ 0` and `c ≥ 1`,
`(1 + y)ⁿe^{c|y - x|} ≤ 3n!(1 + x)ⁿe^{2c|y - x|}`. -/
lemma poly_absorb {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ c) (n : ℕ) :
    (1 + y) ^ n * Real.exp (c * |y - x|) ≤
      3 * n ! * (1 + x) ^ n * Real.exp (2 * c * |y - x|) := by
  have hd := abs_nonneg (y - x)
  have h1 : 1 + y ≤ (1 + x) * (1 + |y - x|) := by
    have : y ≤ x + |y - x| := by linarith [le_abs_self (y - x)]
    nlinarith
  have h2 : (1 + y) ^ n ≤ (1 + x) ^ n * (1 + |y - x|) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 n
  have h3 := one_add_pow_le_exp hd n
  have h4 : Real.exp |y - x| * Real.exp (c * |y - x|) ≤ Real.exp (2 * c * |y - x|) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hx1 : 0 ≤ (1 + x) ^ n := by positivity
  calc (1 + y) ^ n * Real.exp (c * |y - x|) ≤
      ((1 + x) ^ n * (3 * n ! * Real.exp |y - x|)) * Real.exp (c * |y - x|) := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 hx1)
    _ = 3 * n ! * (1 + x) ^ n * (Real.exp |y - x| * Real.exp (c * |y - x|)) := by ring
    _ ≤ 3 * n ! * (1 + x) ^ n * Real.exp (2 * c * |y - x|) := by gcongr

/-! ### The frame kernel through the row -/

/-- The bracket `Q` with `𝓕_z(x, y) = e^{ax²/4}m(y)Q(y)`. -/
noncomputable def frameQ (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  ((1 - ν) * z - μ) * conj (ouRep ha ((thermalData ha).row z x) y) -
    (((1 - ν) * a : ℝ) : ℂ) * conj ((y : ℂ) * (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y +
      ouRep ha ((thermalData ha).row z x) y -
        (a : ℂ) * ((y : ℂ) * ((y : ℂ) * ouRep ha ((thermalData ha).row z x) y)))

lemma frameKernel_eq (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (x y : ℝ) :
    frameKernel ha ν μ z x y =
      (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) * frameQ ha ν μ z x y := by
  rw [frameKernel, thermalPhys_dil_eq, thermalPhys_eq, frameQ]
  ring

/-- `m(x)|𝓕_z(x, y)|²/m(y) = m(y)|Q(y)|²`. -/
lemma frameKernel_norm_sq (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (x y : ℝ) :
    ouW a x / ouW a y * ‖frameKernel ha ν μ z x y‖ ^ 2 = ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2 := by
  rw [frameKernel_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (ouW_pos a y)]
  have hx : ouW a x * Real.exp (a * x ^ 2 / 4) ^ 2 = 1 := by
    rw [ouW, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast
    have : -(a * x ^ 2 / 2) + 2 * (a * x ^ 2 / 4) = 0 := by ring
    rw [this, Real.exp_zero]
  have hy := ouW_pos a y
  have e : ouW a x / ouW a y * (Real.exp (a * x ^ 2 / 4) * ouW a y * ‖frameQ ha ν μ z x y‖) ^ 2 =
      (ouW a x * Real.exp (a * x ^ 2 / 4) ^ 2) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by
    field_simp
  rw [e, hx, one_mul]

/-- The pointwise bound `|Q|² ≤ 8R²(1 + y)⁴|k̂_x|² + 2R(1 + y)⁴|k̂_x'|²`. -/
lemma frameQ_bound (ha : 0 < a) {ν μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) {z : ℂ} (hR2 : 2 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖) (haR' : a ≤ ‖z‖) {x y : ℝ}
    (hy : 0 ≤ y) :
    ‖frameQ ha ν μ z x y‖ ^ 2 ≤
      8 * ‖z‖ ^ 2 * (1 + y) ^ 4 * ‖ouRep ha ((thermalData ha).row z x) y‖ ^ 2 +
        2 * ‖z‖ * (1 + y) ^ 4 * ‖(wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y‖ ^ 2 := by
  set r := ouRep ha ((thermalData ha).row z x) y with hr
  set d := (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y with hd
  set R := ‖z‖ with hRdef
  have hνa : 0 ≤ (1 - ν) * a := by nlinarith
  have hνa' : (1 - ν) * a ≤ a := by nlinarith
  have hc1 : ‖(1 - ν) * z - μ‖ ≤ R := by
    have h1 : ‖(1 - (ν : ℂ)) * z‖ = (1 - ν) * R := by
      rw [norm_mul, show (1 - (ν : ℂ)) = ((1 - ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h2 : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    calc ‖(1 - ν) * z - μ‖ ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * R + μ := by rw [h1, h2]
      _ ≤ R := by nlinarith
  have hB : ‖(y : ℂ) * d + r - (a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ ≤
      y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖ := by
    have e1 : ‖(y : ℂ) * d‖ = y * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    have e2 : ‖(a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ = a * y ^ 2 * ‖r‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha, abs_of_nonneg hy]; ring
    calc _ ≤ ‖(y : ℂ) * d + r‖ + ‖(a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ := norm_sub_le _ _
      _ ≤ ‖(y : ℂ) * d‖ + ‖r‖ + ‖(a : ℂ) * ((y : ℂ) * ((y : ℂ) * r))‖ := by
          gcongr; exact norm_add_le _ _
      _ = y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖ := by rw [e1, e2]; ring
  have hQ : ‖frameQ ha ν μ z x y‖ ≤ R * ‖r‖ + a * (y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖) := by
    simp only [frameQ]
    rw [← hr, ← hd]
    calc _ ≤ ‖((1 - ν) * z - μ) * conj r‖ + ‖(((1 - ν) * a : ℝ) : ℂ) *
          conj ((y : ℂ) * d + r - (a : ℂ) * ((y : ℂ) * ((y : ℂ) * r)))‖ := norm_sub_le _ _
      _ ≤ R * ‖r‖ + a * (y * ‖d‖ + (1 + a * y ^ 2) * ‖r‖) := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hνa]
          gcongr
  have hr0 := norm_nonneg r
  have hd0 := norm_nonneg d
  have hy1 : 1 ≤ 1 + y := by linarith
  have ha0 := ha.le
  -- `R + a(1 + ay²) ≤ 2R(1 + y)²` and `ay ≤ √R(1 + y)`
  have k1 : R + a * (1 + a * y ^ 2) ≤ 2 * R * (1 + y) ^ 2 := by nlinarith
  have hQ' : ‖frameQ ha ν μ z x y‖ ≤ 2 * R * (1 + y) ^ 2 * ‖r‖ + a * (1 + y) * ‖d‖ := by
    calc ‖frameQ ha ν μ z x y‖ ≤ (R + a * (1 + a * y ^ 2)) * ‖r‖ + a * y * ‖d‖ := by
          nlinarith
      _ ≤ 2 * R * (1 + y) ^ 2 * ‖r‖ + a * (1 + y) * ‖d‖ := by
          gcongr; linarith
  have hsq : ‖frameQ ha ν μ z x y‖ ^ 2 ≤
      2 * (2 * R * (1 + y) ^ 2 * ‖r‖) ^ 2 + 2 * (a * (1 + y) * ‖d‖) ^ 2 := by
    have h0 := norm_nonneg (frameQ ha ν μ z x y)
    nlinarith [sq_nonneg (2 * R * (1 + y) ^ 2 * ‖r‖ - a * (1 + y) * ‖d‖)]
  have hy2 : (1 + y) ^ 2 ≤ (1 + y) ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
  calc ‖frameQ ha ν μ z x y‖ ^ 2 ≤
      2 * (2 * R * (1 + y) ^ 2 * ‖r‖) ^ 2 + 2 * (a * (1 + y) * ‖d‖) ^ 2 := hsq
    _ = 8 * R ^ 2 * ((1 + y) ^ 2) ^ 2 * ‖r‖ ^ 2 + 2 * a ^ 2 * (1 + y) ^ 2 * ‖d‖ ^ 2 := by ring
    _ ≤ 8 * R ^ 2 * (1 + y) ^ 4 * ‖r‖ ^ 2 + 2 * R * (1 + y) ^ 4 * ‖d‖ ^ 2 := by
        rw [← pow_mul]
        gcongr

/-! ### The master estimate -/

section Master

variable (ha : 0 < a) {ν μ : ℝ} {z : ℂ} {x : ℝ}

/-- Measurability of `Q` on `(0, ∞)`. -/
lemma aesm_frameQ (hr : (thermalData ha).row z x ∈ formDomain ha) :
    AEStronglyMeasurable (frameQ ha ν μ z x) (volume.restrict (Ioi 0)) := by
  have h1 : AEStronglyMeasurable (fun y => ouRep ha ((thermalData ha).row z x) y)
      (volume.restrict (Ioi 0)) :=
    ((ouRep_spec ha hr).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have h2 : AEStronglyMeasurable (fun y => (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y)
      (volume.restrict (Ioi 0)) :=
    (Lp.aestronglyMeasurable _).mono_ac (ouMeasure_ac a)
  have hI : AEStronglyMeasurable (fun y : ℝ => (y : ℂ)) (volume.restrict (Ioi 0)) :=
    continuous_ofReal.aestronglyMeasurable
  unfold frameQ
  refine (aestronglyMeasurable_const.mul (continuous_conj.comp_aestronglyMeasurable h1)).sub
    (aestronglyMeasurable_const.mul (continuous_conj.comp_aestronglyMeasurable ?_))
  exact ((hI.mul h2).add h1).sub (aestronglyMeasurable_const.mul (hI.mul (hI.mul h1)))

/-- **The master estimate**: for `k ∈ ℕ`,
`∫_0^∞ (1 + y)^k e^{c√R|y - x|}m(y)|Q(y)|²dy ≤ 3·2¹⁶(k + 4)!(1 + x)^{k+4}√R`. -/
theorem frameQ_master (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (h : (thermalData ha).Good z) (hR : 4225 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖) (hx : 0 ≤ x) (k : ℕ) :
    IntegrableOn (fun y => (1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) (Ioi 0) ∧
    ∫ y in Ioi 0, (1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤
        3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √‖z‖ := by
  have hr := thermal_row_form ha h hx
  set R := ‖z‖ with hRdef
  have hRpos : 0 < R := by linarith
  set c : ℝ := √R / 65 with hc
  have hsR : 65 ≤ √R := by
    rw [show (65 : ℝ) = √4225 by rw [show (4225 : ℝ) = 65 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt hR
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ (by norm_num)]; linarith
  have haR' : a ≤ R := by linarith [h.2, ha]
  set r := ouRep ha ((thermalData ha).row z x) with hrdef
  set d : ℝ → ℂ := (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) with hddef
  obtain ⟨i0, b0⟩ := thermal_row_M0 ha h hx
  obtain ⟨i1, b1⟩ := thermal_row_M1 ha h hx
  -- replace the class by the representative in `M0`
  have hae : ∀ᵐ t ∂(ouMeasure a), Real.exp (2 * c * |t - x|) *
      ‖((thermalData ha).row z x : ℝ → ℂ) t‖ ^ 2 = Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2 := by
    filter_upwards [(ouRep_spec ha hr).2.1] with t ht
    rw [ht]
  have i0' : Integrable (fun t => Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2) (ouMeasure a) :=
    i0.congr hae
  have b0' : ∫ t, Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2 ∂(ouMeasure a) ≤ 2 ^ 12 / (R * √R) := by
    rw [← integral_congr_ae hae]; exact b0
  -- the dominating function
  set A : ℝ → ℝ := fun y => Real.exp (2 * c * |y - x|) * ‖r y‖ ^ 2 with hA
  set Bd : ℝ → ℝ := fun y => Real.exp (2 * c * |y - x|) * ‖d y‖ ^ 2 with hBd
  have iA := integrableOn_ouW_mul ha i0'
  have iB := integrableOn_ouW_mul ha i1
  set K : ℝ := 3 * (k + 4)! * (1 + x) ^ (k + 4) with hK
  have hK0 : 0 ≤ K := by positivity
  have iDom : IntegrableOn (fun y => K * (8 * R ^ 2 * (ouW a y * A y) + 2 * R * (ouW a y * Bd y)))
      (Ioi 0) := ((iA.const_mul (8 * R ^ 2)).add (iB.const_mul (2 * R))).const_mul K
  have hpt : ∀ y ∈ Ioi (0 : ℝ), (1 + y) ^ k * Real.exp (c * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤
        K * (8 * R ^ 2 * (ouW a y * A y) + 2 * R * (ouW a y * Bd y)) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    have hq := frameQ_bound ha hν1 hν2 hμ0 hμ1 (by linarith) haR haR' (x := x) hy0
    have hab := poly_absorb hx hy0 hc1 (k + 4)
    have hw := ouW_pos a y
    have hE := Real.exp_pos (c * |y - x|)
    have e : (1 + y) ^ k * (1 + y) ^ 4 = (1 + y) ^ (k + 4) := by rw [pow_add]
    calc (1 + y) ^ k * Real.exp (c * |y - x|) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤
        (1 + y) ^ k * Real.exp (c * |y - x|) * (ouW a y *
          (8 * R ^ 2 * (1 + y) ^ 4 * ‖r y‖ ^ 2 + 2 * R * (1 + y) ^ 4 * ‖d y‖ ^ 2)) := by
          gcongr
      _ = ((1 + y) ^ (k + 4) * Real.exp (c * |y - x|)) *
          (ouW a y * (8 * R ^ 2 * ‖r y‖ ^ 2 + 2 * R * ‖d y‖ ^ 2)) := by rw [← e]; ring
      _ ≤ (3 * (k + 4)! * (1 + x) ^ (k + 4) * Real.exp (2 * c * |y - x|)) *
          (ouW a y * (8 * R ^ 2 * ‖r y‖ ^ 2 + 2 * R * ‖d y‖ ^ 2)) := by gcongr
      _ = K * (8 * R ^ 2 * (ouW a y * A y) + 2 * R * (ouW a y * Bd y)) := by
          simp only [hK, hA, hBd]; ring
  have hmeasL : AEStronglyMeasurable (fun y => (1 + y) ^ k * Real.exp (c * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) (volume.restrict (Ioi 0)) := by
    refine ((((continuous_const.add continuous_id).pow k).aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).mul
      ((continuous_ouW a).aestronglyMeasurable.mul ((aesm_frameQ ha hr).norm.pow 2))
  have iL : IntegrableOn (fun y => (1 + y) ^ k * Real.exp (c * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) (Ioi 0) := by
    refine Integrable.mono' iDom hmeasL ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy => ?_))
    have hy0 : (0 : ℝ) ≤ 1 + y := by linarith [show (0 : ℝ) < y from hy]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hy0 _)
      (Real.exp_pos _).le) (mul_nonneg (ouW_pos a y).le (sq_nonneg _)))]
    exact hpt y hy
  refine ⟨iL, ?_⟩
  refine (setIntegral_mono_on iL iDom measurableSet_Ioi hpt).trans ?_
  -- evaluate the dominating integral
  have eA : ∫ y in Ioi 0, ouW a y * A y = ∫ t, A t ∂(ouMeasure a) :=
    (integral_ouMeasure_real a A).symm
  have eB : ∫ y in Ioi 0, ouW a y * Bd y = ∫ t, Bd t ∂(ouMeasure a) :=
    (integral_ouMeasure_real a Bd).symm
  rw [integral_const_mul, integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul,
    integral_const_mul, eA, eB]
  have hb1 : ∫ t, Bd t ∂(ouMeasure a) ≤ 2 ^ 14 / √R := b1
  have hsR0 : 0 < √R := by linarith
  have hmain : 8 * R ^ 2 * ∫ t, A t ∂(ouMeasure a) + 2 * R * ∫ t, Bd t ∂(ouMeasure a) ≤
      2 ^ 16 * √R := by
    have e1 : 8 * R ^ 2 * (2 ^ 12 / (R * √R)) = 2 ^ 15 * √R := by
      field_simp; rw [Real.sq_sqrt hRpos.le]; ring
    have e2 : 2 * R * (2 ^ 14 / √R) = 2 ^ 15 * √R := by
      field_simp; rw [Real.sq_sqrt hRpos.le]
    calc 8 * R ^ 2 * ∫ t, A t ∂(ouMeasure a) + 2 * R * ∫ t, Bd t ∂(ouMeasure a) ≤
        8 * R ^ 2 * (2 ^ 12 / (R * √R)) + 2 * R * (2 ^ 14 / √R) := by gcongr
      _ = 2 ^ 16 * √R := by rw [e1, e2]; ring
  calc K * (8 * R ^ 2 * ∫ t, A t ∂(ouMeasure a) + 2 * R * ∫ t, Bd t ∂(ouMeasure a)) ≤
      K * (2 ^ 16 * √R) := mul_le_mul_of_nonneg_left hmain hK0
    _ = 3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √R := by simp only [hK]; ring

end Master

/-! ### The bounds of Lemma `interframev4:kernel` -/

section Bounds

variable (ha : 0 < a) {ν μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
  {z : ℂ} (h : (thermalData ha).Good z) (hR : 4225 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖) {x : ℝ}
  (hx : 0 ≤ x)

include hν1 hν2 hμ0 hμ1 h hR haR hx

/-- **Equation `interframev4:globalkernel` in `L²` form**:
`∫_0^∞ e^{c√R|y - x|}(m(x)/m(y))|𝓕_z(x, y)|²dy ≤ 3·2¹⁶·4!(1 + x)⁴√R` (`c = 1/65`). -/
theorem frameKernel_global :
    IntegrableOn (fun y => Real.exp (√‖z‖ / 65 * |y - x|) *
      (ouW a x / ouW a y * ‖frameKernel ha ν μ z x y‖ ^ 2)) (Ioi 0) ∧
    ∫ y in Ioi 0, Real.exp (√‖z‖ / 65 * |y - x|) *
      (ouW a x / ouW a y * ‖frameKernel ha ν μ z x y‖ ^ 2) ≤
        3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √‖z‖ := by
  obtain ⟨i, b⟩ := frameQ_master ha hν1 hν2 hμ0 hμ1 h hR haR hx 0
  simp only [pow_zero, one_mul, zero_add] at i b
  simp only [frameKernel_norm_sq]
  exact ⟨i, b⟩

/-- **Equation `interframev4:weighted`** (squared, for `(1 + y)^k`):
`∫_0^∞ (1 + y)^k|𝓕_z(x, y)|²/m(y)dy ≤ 3·2¹⁶(k + 4)!(1 + x)^{k+4}√R/m(x)`. -/
theorem frameKernel_weighted (k : ℕ) :
    IntegrableOn (fun y => (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) (Ioi 0) ∧
    ∫ y in Ioi 0, (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y ≤
      3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √‖z‖ / ouW a x := by
  obtain ⟨i, b⟩ := frameQ_master ha hν1 hν2 hμ0 hμ1 h hR haR hx k
  have hwx := ouW_pos a x
  have e : ∀ y, (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y =
      (ouW a x)⁻¹ * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) := by
    intro y
    rw [← frameKernel_norm_sq]
    field_simp
  have hle : ∀ y ∈ Ioi (0 : ℝ), (ouW a x)⁻¹ * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) ≤
      (ouW a x)⁻¹ * ((1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) := by
    intro y hy
    have hy0 : (0 : ℝ) ≤ 1 + y := by linarith [show (0 : ℝ) < y from hy]
    have h1 : 1 ≤ Real.exp (√‖z‖ / 65 * |y - x|) := Real.one_le_exp (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hwx).le
    calc (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) =
        (1 + y) ^ k * 1 * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by ring
      _ ≤ (1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
          (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg hy0 _))
          (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
  have iR : IntegrableOn (fun y => (ouW a x)⁻¹ * ((1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2))) (Ioi 0) := i.const_mul _
  have hm : AEStronglyMeasurable (fun y => (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 /
      ouW a y) (volume.restrict (Ioi 0)) := by
    simp only [e]
    exact aestronglyMeasurable_const.mul ((((continuous_const.add continuous_id).pow k)
      ).aestronglyMeasurable.mul ((continuous_ouW a).aestronglyMeasurable.mul
        ((aesm_frameQ ha (thermal_row_form ha h hx)).norm.pow 2)))
  have iL : IntegrableOn (fun y => (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y)
      (Ioi 0) := by
    refine Integrable.mono' iR hm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, e, abs_of_nonneg (mul_nonneg (inv_pos.mpr hwx).le
      (mul_nonneg (pow_nonneg (by linarith [show (0 : ℝ) < y from hy]) _)
        (mul_nonneg (ouW_pos a y).le (sq_nonneg _))))]
    exact hle y hy
  refine ⟨iL, ?_⟩
  calc ∫ y in Ioi 0, (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y ≤
      ∫ y in Ioi 0, (ouW a x)⁻¹ * ((1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) :=
        setIntegral_mono_on iL iR measurableSet_Ioi fun y hy => by rw [e]; exact hle y hy
    _ = (ouW a x)⁻¹ * ∫ y in Ioi 0, (1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := integral_const_mul _ _
    _ ≤ (ouW a x)⁻¹ * (3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √‖z‖) :=
        mul_le_mul_of_nonneg_left b (inv_pos.mpr hwx).le
    _ = _ := by rw [div_eq_inv_mul]

/-- **The separated weighted row** (`interframev4:weighted` for `y > B ≥ x`): the bound gains
`e^{-c√R(B - x)}`. -/
theorem frameKernel_separated (k : ℕ) {B : ℝ} (hxB : x ≤ B) :
    IntegrableOn (fun y => (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) (Ioi B) ∧
    ∫ y in Ioi B, (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y ≤
      Real.exp (-(√‖z‖ / 65 * (B - x))) *
        (3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √‖z‖ / ouW a x) := by
  obtain ⟨i, b⟩ := frameQ_master ha hν1 hν2 hμ0 hμ1 h hR haR hx k
  obtain ⟨iW, -⟩ := frameKernel_weighted ha hν1 hν2 hμ0 hμ1 h hR haR hx k
  have hB0 : 0 ≤ B := hx.trans hxB
  have hsub : Ioi B ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hB0
  have hwx := ouW_pos a x
  refine ⟨iW.mono_set hsub, ?_⟩
  set E := Real.exp (-(√‖z‖ / 65 * (B - x))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e : ∀ y, (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y =
      (ouW a x)⁻¹ * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) := by
    intro y
    rw [← frameKernel_norm_sq]
    field_simp
  have hle : ∀ y ∈ Ioi B, (1 + y) ^ k * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y ≤
      E * ((ouW a x)⁻¹ * ((1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2))) := by
    intro y hy
    rw [e]
    have hy0 : (0 : ℝ) ≤ 1 + y := by linarith [show B < y from hy]
    have h2 : 0 ≤ (1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) :=
      mul_nonneg (pow_nonneg hy0 _) (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
    have h1 : 1 ≤ E * Real.exp (√‖z‖ / 65 * |y - x|) := by
      rw [hE, ← Real.exp_add]
      apply Real.one_le_exp
      have : B - x ≤ |y - x| := by
        have : B - x ≤ y - x := by linarith [show B < y from hy]
        exact this.trans (le_abs_self _)
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ √‖z‖ / 65)
      linarith
    have hinv := (inv_pos.mpr hwx).le
    calc (ouW a x)⁻¹ * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) =
        (ouW a x)⁻¹ * (1 * ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2))) := by ring
      _ ≤ (ouW a x)⁻¹ * ((E * Real.exp (√‖z‖ / 65 * |y - x|)) *
          ((1 + y) ^ k * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2))) := by gcongr
      _ = _ := by ring
  have iR : IntegrableOn (fun y => E * ((ouW a x)⁻¹ * ((1 + y) ^ k *
      Real.exp (√‖z‖ / 65 * |y - x|) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)))) (Ioi B) :=
    IntegrableOn.mono_set ((i.const_mul _).const_mul E) hsub
  refine (setIntegral_mono_on (iW.mono_set hsub) iR measurableSet_Ioi hle).trans ?_
  rw [integral_const_mul, integral_const_mul]
  have hmono : ∫ y in Ioi B, (1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
      (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) ≤ ∫ y in Ioi 0, (1 + y) ^ k *
        Real.exp (√‖z‖ / 65 * |y - x|) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by
    refine setIntegral_mono_set i ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy => ?_)) (Eventually.of_forall fun y hy => hsub hy)
    have hy0 : (0 : ℝ) ≤ 1 + y := by linarith [show (0 : ℝ) < y from hy]
    exact mul_nonneg (mul_nonneg (pow_nonneg hy0 _) (Real.exp_pos _).le)
      (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
  have hfin := mul_le_mul_of_nonneg_left (hmono.trans b) (inv_pos.mpr hwx).le
  calc E * ((ouW a x)⁻¹ * ∫ y in Ioi B, (1 + y) ^ k * Real.exp (√‖z‖ / 65 * |y - x|) *
        (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2)) ≤
      E * ((ouW a x)⁻¹ * (3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √‖z‖)) :=
        mul_le_mul_of_nonneg_left hfin hE0.le
    _ = E * (3 * 2 ^ 16 * (k + 4)! * (1 + x) ^ (k + 4) * √‖z‖ / ouW a x) := by
        rw [div_eq_inv_mul]

/-- **Equation `interframev4:compact`, the integral part**: for `0 ≤ x ≤ B` and `2aB ≤ c√R`
(`c = 1/65`), `∫_0^B|𝓕_z(x, y)|dy ≤ 2¹⁶(1 + x)²`. -/
theorem frameKernel_compact {B : ℝ} (hxB : x ≤ B) (haB : 2 * (a * B) ≤ √‖z‖ / 65) :
    IntegrableOn (fun y => ‖frameKernel ha ν μ z x y‖) (Ioc 0 B) ∧
    ∫ y in Ioc 0 B, ‖frameKernel ha ν μ z x y‖ ≤ 2 ^ 16 * (1 + x) ^ 2 := by
  obtain ⟨i, b⟩ := frameQ_master ha hν1 hν2 hμ0 hμ1 h hR haR hx 0
  simp only [pow_zero, one_mul, zero_add] at i b
  have hr := thermal_row_form ha h hx
  have hRpos : 0 < ‖z‖ := by linarith
  have hsR : 0 < √‖z‖ := Real.sqrt_pos.mpr hRpos
  set c : ℝ := √‖z‖ / 65 with hc
  have hcpos : 0 < c := by positivity
  have hB0 : 0 ≤ B := hx.trans hxB
  set u : ℝ → ℝ := fun y => Real.exp (c / 2 * |y - x|) * √(ouW a y) * ‖frameQ ha ν μ z x y‖
    with hu
  set v : ℝ → ℝ := fun y => Real.exp (-(c / 2 * |y - x|)) * Real.exp (a * x ^ 2 / 4) *
    √(ouW a y) with hv
  have hsq : ∀ y, √(ouW a y) ^ 2 = ouW a y := fun y => Real.sq_sqrt (ouW_pos a y).le
  have huv : ∀ y, ‖frameKernel ha ν μ z x y‖ = u y * v y := by
    intro y
    rw [frameKernel_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (ouW_pos a y)]
    simp only [hu, hv]
    have e1 : Real.exp (c / 2 * |y - x|) * Real.exp (-(c / 2 * |y - x|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : √(ouW a y) * √(ouW a y) = ouW a y := Real.mul_self_sqrt (ouW_pos a y).le
    calc Real.exp (a * x ^ 2 / 4) * ouW a y * ‖frameQ ha ν μ z x y‖ =
        Real.exp (a * x ^ 2 / 4) * (√(ouW a y) * √(ouW a y)) * ‖frameQ ha ν μ z x y‖ := by
          rw [e2]
      _ = (Real.exp (c / 2 * |y - x|) * Real.exp (-(c / 2 * |y - x|))) *
          Real.exp (a * x ^ 2 / 4) * (√(ouW a y) * √(ouW a y)) * ‖frameQ ha ν μ z x y‖ := by
          rw [e1, one_mul]
      _ = _ := by ring
  have hu2 : ∀ y, u y ^ 2 = Real.exp (c * |y - x|) * (ouW a y * ‖frameQ ha ν μ z x y‖ ^ 2) := by
    intro y
    simp only [hu]
    rw [mul_pow, mul_pow, hsq, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hv2 : ∀ y, v y ^ 2 =
      Real.exp (2 * (a * x ^ 2 / 4 + -(c / 2 * |x - y|) + -(a * y ^ 2) / 4)) := by
    intro y
    simp only [hv]
    rw [mul_pow, mul_pow, hsq, ouW, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add, abs_sub_comm y x]
    congr 1
    push_cast; ring
  -- measurability
  have hmQ : AEStronglyMeasurable (frameQ ha ν μ z x) (volume.restrict (Ioc 0 B)) :=
    (aesm_frameQ ha hr).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hcu : Continuous fun y => Real.exp (c / 2 * |y - x|) * √(ouW a y) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const)))).mul (Real.continuous_sqrt.comp (continuous_ouW a))
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 B)) :=
    hcu.aestronglyMeasurable.mul hmQ.norm
  have hcv : Continuous v :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const))).neg).mul continuous_const).mul
        (Real.continuous_sqrt.comp (continuous_ouW a))
  have hvm : AEStronglyMeasurable v (volume.restrict (Ioc 0 B)) := hcv.aestronglyMeasurable
  have iu2 : IntegrableOn (fun y => u y ^ 2) (Ioc 0 B) := by
    simp only [hu2]
    exact i.mono_set Ioc_subset_Ioi_self
  have hvb : ∀ y ∈ Ioc 0 B, v y ^ 2 ≤ Real.exp (-(c / 2 * |x - y|)) := by
    intro y hy
    rw [hv2]
    apply Real.exp_le_exp.mpr
    have := gauss_absorb (c := c / 2) ha.le hx hxB hy.1.le hy.2 (by linarith)
    linarith
  have hce : Continuous fun y => Real.exp (-(c / 2 * |x - y|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      (continuous_const.sub continuous_id))).neg
  have iv2 : IntegrableOn (fun y => v y ^ 2) (Ioc 0 B) := by
    refine Integrable.mono' (hce.integrableOn_Ioc) (hvm.pow 2)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hvb y hy
  have hu0 : ∀ y, 0 ≤ u y := fun y => by simp only [hu]; positivity
  have hv0 : ∀ y, 0 ≤ v y := fun y => by simp only [hv]; positivity
  have hcs := integral_mul_le_sqrt hu0 hv0 hum hvm iu2 iv2
  have iL : IntegrableOn (fun y => ‖frameKernel ha ν μ z x y‖) (Ioc 0 B) := by
    simp only [huv]
    have h1 : Integrable (fun y => u y * v y) (volume.restrict (Ioc 0 B)) := by
      have hm1 : MemLp u 2 (volume.restrict (Ioc 0 B)) :=
        (memLp_two_iff_integrable_sq hum).mpr iu2
      have hm2 : MemLp v 2 (volume.restrict (Ioc 0 B)) :=
        (memLp_two_iff_integrable_sq hvm).mpr iv2
      exact hm1.integrable_mul hm2
    exact h1
  refine ⟨iL, ?_⟩
  simp only [huv]
  refine hcs.trans ?_
  -- the two factors
  have h1 : ∫ y in Ioc 0 B, u y ^ 2 ≤ 3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √‖z‖ := by
    simp only [hu2]
    refine le_trans ?_ b
    refine setIntegral_mono_set i ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (ouW_pos a y).le (sq_nonneg _))))
      (Eventually.of_forall fun y hy => Ioc_subset_Ioi_self hy)
  have h2 : ∫ y in Ioc 0 B, v y ^ 2 ≤ 2 / (c / 2) := by
    calc ∫ y in Ioc 0 B, v y ^ 2 ≤ ∫ y in Ioc 0 B, Real.exp (-(c / 2 * |x - y|)) :=
          setIntegral_mono_on iv2 hce.integrableOn_Ioc measurableSet_Ioc hvb
      _ = ∫ y in (0 : ℝ)..B, Real.exp (-(c / 2 * |x - y|)) :=
          (intervalIntegral.integral_of_le hB0).symm
      _ ≤ 2 / (c / 2) := integral_exp_abs_le (by positivity) hx hxB
  have hI1 := Real.sqrt_le_sqrt h1
  have hI2 := Real.sqrt_le_sqrt h2
  calc √(∫ y in Ioc 0 B, u y ^ 2) * √(∫ y in Ioc 0 B, v y ^ 2) ≤
      √(3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √‖z‖) * √(2 / (c / 2)) := by
        gcongr
    _ = √(3 * 2 ^ 16 * 4 ! * 260) * (1 + x) ^ 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have e : 3 * 2 ^ 16 * 4 ! * (1 + x) ^ 4 * √‖z‖ * (2 / (c / 2)) =
            (3 * 2 ^ 16 * 4 ! * 260) * ((1 + x) ^ 2) ^ 2 := by
          rw [hc]; field_simp; ring
        rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ 2 ^ 16 * (1 + x) ^ 2 := by
        gcongr
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num [Nat.factorial]

end Bounds

/-- **Equation `interframev4:derivative` in integrated form**: for `z ∈ Good`, `R = |z| ≥ 4225`,
`x ≥ 0`, `∫_0^∞ e^{c√R|y - x|}|∂_yĜ_z(x, y)|²dy ≤ (2¹⁵ + 3·2¹²a²(1 + x)²/R)/√R`
(`c = 1/65`; the paper's pointwise `|∂_yĜ_z| ≤ C(1 + a(1 + y)/√R)e^{-c√R|x - y|}` squared and
integrated against `e^{c√R|x-y|}` gives the same order). -/
theorem thermalGD_weighted (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    (hR : 4225 ≤ ‖z‖) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => Real.exp (√‖z‖ / 65 * |y - x|) * ‖thermalGD ha z x y‖ ^ 2) (Ioi 0) ∧
    ∫ y in Ioi 0, Real.exp (√‖z‖ / 65 * |y - x|) * ‖thermalGD ha z x y‖ ^ 2 ≤
      (2 ^ 15 + 3 * 2 ^ 12 * a ^ 2 * (1 + x) ^ 2 / ‖z‖) / √‖z‖ := by
  have hr := thermal_row_form ha h hx
  set R := ‖z‖ with hRdef
  have hRpos : 0 < R := by linarith
  set c : ℝ := √R / 65 with hc
  have hsR : 65 ≤ √R := by
    rw [show (65 : ℝ) = √4225 by rw [show (4225 : ℝ) = 65 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt hR
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ (by norm_num)]; linarith
  set r := ouRep ha ((thermalData ha).row z x) with hrdef
  set d : ℝ → ℂ := (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) with hddef
  obtain ⟨i0, b0⟩ := thermal_row_M0 ha h hx
  obtain ⟨i1, b1⟩ := thermal_row_M1 ha h hx
  have hae : ∀ᵐ t ∂(ouMeasure a), Real.exp (2 * c * |t - x|) *
      ‖((thermalData ha).row z x : ℝ → ℂ) t‖ ^ 2 = Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2 := by
    filter_upwards [(ouRep_spec ha hr).2.1] with t ht
    rw [ht]
  have i0' : Integrable (fun t => Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2) (ouMeasure a) :=
    i0.congr hae
  have b0' : ∫ t, Real.exp (2 * c * |t - x|) * ‖r t‖ ^ 2 ∂(ouMeasure a) ≤ 2 ^ 12 / (R * √R) := by
    rw [← integral_congr_ae hae]; exact b0
  set A : ℝ → ℝ := fun y => Real.exp (2 * c * |y - x|) * ‖r y‖ ^ 2 with hA
  set Bd : ℝ → ℝ := fun y => Real.exp (2 * c * |y - x|) * ‖d y‖ ^ 2 with hBd
  have iA := integrableOn_ouW_mul ha i0'
  have iB := integrableOn_ouW_mul ha i1
  have hnorm : ∀ y, ‖thermalGD ha z x y‖ ^ 2 =
      ouW a y * ‖d y - ((a * y / 2 : ℝ) : ℂ) * r y‖ ^ 2 := by
    intro y
    rw [thermalGD, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← exp_quarter_mul]
    ring
  set K : ℝ := 3 * a ^ 2 * (1 + x) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have iDom : IntegrableOn (fun y => 2 * (ouW a y * Bd y) + K * (ouW a y * A y)) (Ioi 0) :=
    (iB.const_mul 2).add (iA.const_mul K)
  have hpt : ∀ y ∈ Ioi (0 : ℝ), Real.exp (c * |y - x|) * ‖thermalGD ha z x y‖ ^ 2 ≤
      2 * (ouW a y * Bd y) + K * (ouW a y * A y) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    rw [hnorm]
    have hw := ouW_pos a y
    have h1 : ‖d y - ((a * y / 2 : ℝ) : ℂ) * r y‖ ^ 2 ≤
        2 * ‖d y‖ ^ 2 + a ^ 2 / 2 * ((1 + y) ^ 2 * ‖r y‖ ^ 2) := by
      have e : ‖((a * y / 2 : ℝ) : ℂ) * r y‖ = a * y / 2 * ‖r y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := norm_sub_le (d y) (((a * y / 2 : ℝ) : ℂ) * r y)
      rw [e] at this
      have h0 := norm_nonneg (d y - ((a * y / 2 : ℝ) : ℂ) * r y)
      have hr0 := norm_nonneg (r y)
      have hd0 := norm_nonneg (d y)
      have hyy : y ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (‖d y‖ - a * y / 2 * ‖r y‖), mul_le_mul_of_nonneg_left hyy
        (by positivity : (0 : ℝ) ≤ a ^ 2 / 2 * ‖r y‖ ^ 2)]
    have hab := poly_absorb hx hy0 hc1 2
    have hE : Real.exp (c * |y - x|) ≤ Real.exp (2 * c * |y - x|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (y - x)])
    have hf2 : ((2 : ℕ) ! : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at hab
    calc Real.exp (c * |y - x|) * (ouW a y * ‖d y - ((a * y / 2 : ℝ) : ℂ) * r y‖ ^ 2) ≤
        Real.exp (c * |y - x|) * (ouW a y * (2 * ‖d y‖ ^ 2 +
          a ^ 2 / 2 * ((1 + y) ^ 2 * ‖r y‖ ^ 2))) := by gcongr
      _ = 2 * (ouW a y * (Real.exp (c * |y - x|) * ‖d y‖ ^ 2)) +
          a ^ 2 / 2 * (ouW a y * (((1 + y) ^ 2 * Real.exp (c * |y - x|)) * ‖r y‖ ^ 2)) := by ring
      _ ≤ 2 * (ouW a y * (Real.exp (2 * c * |y - x|) * ‖d y‖ ^ 2)) +
          a ^ 2 / 2 * (ouW a y * ((3 * 2 * (1 + x) ^ 2 * Real.exp (2 * c * |y - x|)) *
            ‖r y‖ ^ 2)) := by gcongr
      _ = 2 * (ouW a y * Bd y) + K * (ouW a y * A y) := by simp only [hK, hA, hBd]; ring
  have hmeas : AEStronglyMeasurable (fun y => Real.exp (c * |y - x|) * ‖thermalGD ha z x y‖ ^ 2)
      (volume.restrict (Ioi 0)) := by
    have h1 : AEStronglyMeasurable (fun y => r y) (volume.restrict (Ioi 0)) :=
      ((ouRep_spec ha hr).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have h2 : AEStronglyMeasurable d (volume.restrict (Ioi 0)) :=
      (Lp.aestronglyMeasurable _).mono_ac (ouMeasure_ac a)
    have h3 : AEStronglyMeasurable (fun y => thermalGD ha z x y) (volume.restrict (Ioi 0)) := by
      unfold thermalGD
      refine continuous_conj.comp_aestronglyMeasurable ?_
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (h2.sub ((Continuous.aestronglyMeasurable (by fun_prop)).mul h1))
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (h3.norm.pow 2)
  have iL : IntegrableOn (fun y => Real.exp (c * |y - x|) * ‖thermalGD ha z x y‖ ^ 2) (Ioi 0) := by
    refine Integrable.mono' iDom hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt y hy
  refine ⟨iL, (setIntegral_mono_on iL iDom measurableSet_Ioi hpt).trans ?_⟩
  have eA : ∫ y in Ioi 0, ouW a y * A y = ∫ t, A t ∂(ouMeasure a) :=
    (integral_ouMeasure_real a A).symm
  have eB : ∫ y in Ioi 0, ouW a y * Bd y = ∫ t, Bd t ∂(ouMeasure a) :=
    (integral_ouMeasure_real a Bd).symm
  rw [integral_add (iB.const_mul _) (iA.const_mul _), integral_const_mul, integral_const_mul, eA,
    eB]
  have hb1 : ∫ t, Bd t ∂(ouMeasure a) ≤ 2 ^ 14 / √R := b1
  have hsR0 : 0 < √R := by linarith
  calc 2 * ∫ t, Bd t ∂(ouMeasure a) + K * ∫ t, A t ∂(ouMeasure a) ≤
      2 * (2 ^ 14 / √R) + K * (2 ^ 12 / (R * √R)) := by gcongr
    _ = (2 ^ 15 + 3 * 2 ^ 12 * a ^ 2 * (1 + x) ^ 2 / R) / √R := by
        simp only [hK]; field_simp

end ThermoBlowup.AgmonScalar
