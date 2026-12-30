/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The heat semigroup on bounded functions: derivatives

`S(T)φ(x) = ∫G(T, x - y) φ(y) dy`. This file proves the differentiation formulas used to show
that mild solutions of the thermo-diffusive system are classical:

* `hasDerivAt_heatSG_x`: for bounded measurable `φ`, `∂ₓS(T)φ = ∫∂ₓG(T, x - y) φ(y) dy`, and
  `abs_heatSGx_le`: `|∂ₓS(T)φ| ≤ sup|φ| (πT)^{-1/2}`;
* `hasDerivAt_heatSG_of_deriv`: for `C¹` `φ` with bounded derivative, `∂ₓS(T)φ = S(T)φ'`;
* `hasDerivAt_heatSG_time`: `∂_T S(T)φ = ∫∂ₓ²G(T, x - y) φ(y) dy`;
* `heatSG_time_deriv_eq`: for `C¹` `φ` with bounded derivative, `∂_T S(T)φ = ∂ₓS(T)φ'`.
-/
import ThermoBlowup.ThermoDuhamel

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Definitions -/

/-- The heat semigroup `S(T)φ(x) = ∫G(T, x - y) φ(y) dy`. -/
noncomputable def heatSG (T : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, heatKernel T (x - y) * φ y

/-- The spatial derivative of the kernel, `∂ₓG(T, z) = -(z/(2T)) G(T, z)`. -/
noncomputable def heatKernelX (T z : ℝ) : ℝ := -(z / (2 * T)) * heatKernel T z

/-- `∂ₓS(T)φ(x) = ∫∂ₓG(T, x - y) φ(y) dy`. -/
noncomputable def heatSGx (T : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, heatKernelX T (x - y) * φ y

lemma heatSG_translate (T : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    heatSG T φ x = ∫ z, heatKernel T z * φ (x - z) := by
  have h := integral_sub_left_eq_self (fun y => heatKernel T (x - y) * φ y) volume x
  simp only [sub_sub_cancel] at h
  unfold heatSG
  exact h.symm

lemma heatKernelX_continuous {T : ℝ} : Continuous (heatKernelX T) := by
  unfold heatKernelX
  exact ((continuous_id.div_const _).neg).mul heatKernel_continuous

lemma abs_heatKernelX (T z : ℝ) (hT : 0 < T) : |heatKernelX T z| = |z| / (2 * T) * heatKernel T z := by
  unfold heatKernelX
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * T),
    abs_of_nonneg (heatKernel_nonneg _ _)]

/-! ### Gaussian majorants -/

/-- `e^{-w²/c} ≤ e^{1/c} e^{-z²/(2c)}` for `|w - z| ≤ 1`. -/
lemma exp_neg_sq_shift {c z w : ℝ} (hc : 0 < c) (h : |w - z| ≤ 1) :
    Real.exp (-w ^ 2 / c) ≤ Real.exp (1 / c) * Real.exp (-(1 / (2 * c)) * z ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (w - z) ^ 2 ≤ 1 := by
    have := sq_abs (w - z)
    nlinarith [abs_nonneg (w - z)]
  have h2 : z ^ 2 ≤ 2 * w ^ 2 + 2 := by nlinarith [sq_nonneg (w + (w - z)), sq_nonneg (w - z)]
  have e : 1 / c + -(1 / (2 * c)) * z ^ 2 - -w ^ 2 / c = (2 + 2 * w ^ 2 - z ^ 2) / (2 * c) := by
    field_simp
    ring
  have : 0 ≤ (2 + 2 * w ^ 2 - z ^ 2) / (2 * c) := div_nonneg (by linarith) (by positivity)
  linarith

/-- The shifted majorant: for `|w - z| ≤ 1` and `σ ≤ T ≤ S`,
`G(T, w) ≤ e^{1/(4S)} (4πσ)^{-1/2} e^{-z²/(8S)}`. -/
lemma heatKernel_shift_le {σ S T z w : ℝ} (hσ : 0 < σ) (h1 : σ ≤ T) (h2 : T ≤ S)
    (h : |w - z| ≤ 1) :
    heatKernel T w ≤
      Real.exp (1 / (4 * S)) * ((√(4 * π * σ))⁻¹ * Real.exp (-(1 / (8 * S)) * z ^ 2)) := by
  have hS : 0 < S := lt_of_lt_of_le hσ (le_trans h1 h2)
  have hK := heatKernel_le_of_mem hσ h1 h2 w
  have hE : Real.exp (-(1 / (4 * S)) * w ^ 2) ≤
      Real.exp (1 / (4 * S)) * Real.exp (-(1 / (2 * (4 * S))) * z ^ 2) := by
    have := exp_neg_sq_shift (c := 4 * S) (by positivity) h
    rw [show -(1 / (4 * S)) * w ^ 2 = -w ^ 2 / (4 * S) by ring]
    exact this
  have e : 2 * (4 * S) = 8 * S := by ring
  rw [e] at hE
  calc heatKernel T w ≤ (√(4 * π * σ))⁻¹ * Real.exp (-(1 / (4 * S)) * w ^ 2) := hK
    _ ≤ (√(4 * π * σ))⁻¹ * (Real.exp (1 / (4 * S)) * Real.exp (-(1 / (8 * S)) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- `(a + b|z| + c z²) e^{-βz²}` is integrable. -/
lemma integrable_poly_gauss {β : ℝ} (hβ : 0 < β) (a b c : ℝ) :
    Integrable (fun z : ℝ => (a + b * |z| + c * z ^ 2) * Real.exp (-β * z ^ 2)) := by
  have h0 := integrable_exp_neg_mul_sq hβ
  have h1 : Integrable (fun z : ℝ => |z| * Real.exp (-β * z ^ 2)) := by
    refine (integrable_mul_exp_neg_mul_sq hβ).norm.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have h2 : Integrable (fun z : ℝ => z ^ 2 * Real.exp (-β * z ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hβ (s := 2) (by norm_num)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.rpow_two]
  have := ((h0.const_mul a).add (h1.const_mul b)).add (h2.const_mul c)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

/-! ### The space derivative of `S(T)φ` -/

/-- The integrable majorant of `|∂ₓG(T, x' - y)|` for `|x' - x| ≤ 1`. -/
noncomputable def majX (T x y : ℝ) : ℝ :=
  (1 + |x - y|) / (2 * T) *
    (Real.exp (1 / (4 * T)) * ((√(4 * π * T))⁻¹ * Real.exp (-(1 / (8 * T)) * (x - y) ^ 2)))

lemma integrable_majX {T : ℝ} (hT : 0 < T) (x : ℝ) : Integrable (majX T x) := by
  have h := (integrable_poly_gauss (β := 1 / (8 * T)) (by positivity) 1 1 0).comp_sub_left x
  have h' := h.const_mul (Real.exp (1 / (4 * T)) * (√(4 * π * T))⁻¹ / (2 * T))
  refine h'.congr (Eventually.of_forall fun y => ?_)
  unfold majX
  simp only [Function.comp_apply]
  ring

lemma abs_heatKernelX_le_majX {T x x' y : ℝ} (hT : 0 < T) (hx : |x' - x| ≤ 1) :
    |heatKernelX T (x' - y)| ≤ majX T x y := by
  rw [abs_heatKernelX _ _ hT]
  have hw : |(x' - y) - (x - y)| ≤ 1 := by rw [show x' - y - (x - y) = x' - x by ring]; exact hx
  have hK := heatKernel_shift_le hT le_rfl le_rfl hw
  have hz : |x' - y| ≤ 1 + |x - y| := by
    have := abs_sub_le (x' - y) (x - y) 0
    rw [sub_zero, sub_zero] at this
    linarith
  unfold majX
  apply mul_le_mul (div_le_div_of_nonneg_right hz (by positivity)) hK
    (heatKernel_nonneg _ _) (by positivity)

/-- **The derivative of `S(T)φ` for bounded measurable `φ`.** -/
theorem hasDerivAt_heatSG_x {T M : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ volume) (hM : ∀ y, |φ y| ≤ M) (x : ℝ) :
    HasDerivAt (heatSG T φ) (heatSGx T φ x) x := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  unfold heatSG heatSGx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x' y => heatKernel T (x' - y) * φ y)
    (F' := fun x' y => heatKernelX T (x' - y) * φ y) (x₀ := x)
    (bound := fun y => M * majX T x y) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' =>
      ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφm))
    (integrable_heatConv hT hφm hM x)
    ((heatKernelX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφm)
    (Eventually.of_forall fun y x' hx' => ?_) ((integrable_majX hT x).const_mul M)
    (Eventually.of_forall fun y x' _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    have h1 : |x' - x| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      exact hx'.le
    exact mul_le_mul (abs_heatKernelX_le_majX hT h1) (hM y) (abs_nonneg _)
      (le_trans (abs_nonneg _) (abs_heatKernelX_le_majX hT h1))
  · have h := (heatKernel_hasDerivAt_x hT (x' - y)).comp x' ((hasDerivAt_id' x').sub_const y)
    have e : (fun x' => heatKernel T (x' - y)) = heatKernel T ∘ fun x' => x' - y := rfl
    have h2 : HasDerivAt (fun x' => heatKernel T (x' - y)) (heatKernelX T (x' - y)) x' := by
      rw [e]
      convert h using 1
      unfold heatKernelX
      ring
    exact h2.mul_const (φ y)

/-- **`|∂ₓS(T)φ| ≤ sup|φ| (πT)^{-1/2}`.** -/
theorem abs_heatSGx_le {T M : ℝ} (hT : 0 < T) {φ : ℝ → ℝ} (hM : ∀ y, |φ y| ≤ M) (x : ℝ) :
    |heatSGx T φ x| ≤ M * (1 / √(π * T)) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hint : Integrable (fun y => M * (|x - y| / (2 * T) * heatKernel T (x - y))) :=
    ((integrable_abs_heatKernel_x hT).comp_sub_left x).const_mul M
  have hval : ∫ y, M * (|x - y| / (2 * T) * heatKernel T (x - y)) = M * (1 / √(π * T)) := by
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun z => |z| / (2 * T) * heatKernel T z) volume x, integral_abs_heatKernel_x hT]
  rw [← hval, ← Real.norm_eq_abs]
  unfold heatSGx
  refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_heatKernelX _ _ hT, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM y)
    (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _))

/-- **The derivative of `S(T)φ` for `C¹` data with bounded derivative**: `∂ₓS(T)φ = S(T)φ'`. -/
theorem hasDerivAt_heatSG_of_deriv {T M₀ M₁ : ℝ} (hT : 0 < T) {φ φ' : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ'm : Measurable φ')
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |φ' y| ≤ M₁) (x : ℝ) :
    HasDerivAt (heatSG T φ) (heatSG T φ' x) x := by
  have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have e1 : heatSG T φ = fun x => ∫ z, heatKernel T z * φ (x - z) := by
    funext x; exact heatSG_translate T φ x
  rw [e1, heatSG_translate T φ' x]
  have hKi := integrable_heatKernel hT
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x' z => heatKernel T z * φ (x' - z))
    (F' := fun x' z => heatKernel T z * φ' (x' - z)) (x₀ := x)
    (bound := fun z => M₁ * heatKernel T z) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' => (heatKernel_continuous.mul
      (hφc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ?_ ?_ (Eventually.of_forall fun z x' _ => ?_) (hKi.const_mul M₁)
    (Eventually.of_forall fun z x' _ => ?_)).2
  · refine (hKi.const_mul M₀).mono' (heatKernel_continuous.mul
      (hφc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm M₀]
    exact mul_le_mul_of_nonneg_left (hM₀ _) (heatKernel_nonneg _ _)
  · exact heatKernel_continuous.aestronglyMeasurable.mul
      (hφ'm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hM₁ _) (heatKernel_nonneg _ _)
  · have h := (hφ (x' - z)).comp x' ((hasDerivAt_id' x').sub_const z)
    have e : (fun x' => φ (x' - z)) = φ ∘ fun x' => x' - z := rfl
    have h2 : HasDerivAt (fun x' => φ (x' - z)) (φ' (x' - z)) x' := by
      rw [e]; convert h using 1; ring
    exact h2.const_mul (heatKernel T z)

/-- Hence `∂ₓS(T)φ = S(T)φ'` as functions. -/
theorem heatSGx_eq_heatSG_deriv {T M₀ M₁ : ℝ} (hT : 0 < T) {φ φ' : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ'm : Measurable φ')
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |φ' y| ≤ M₁) (x : ℝ) :
    heatSGx T φ x = heatSG T φ' x :=
  (hasDerivAt_heatSG_x hT hφc.aestronglyMeasurable hM₀ x).unique
    (hasDerivAt_heatSG_of_deriv hT hφc hφ hφ'm hM₀ hM₁ x)

/-! ### Second space derivative and time derivative -/

lemma abs_heatKernelXX_le (T z : ℝ) (hT : 0 < T) :
    |heatKernelXX T z| ≤ (z ^ 2 / (4 * T ^ 2) + 1 / (2 * T)) * heatKernel T z := by
  unfold heatKernelXX
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  apply mul_le_mul_of_nonneg_right _ (heatKernel_nonneg _ _)
  have h1 : 0 ≤ z ^ 2 / (4 * T ^ 2) := by positivity
  have h2 : 0 ≤ 1 / (2 * T) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The majorant of `|∂ₓ²G(T, x' - y)|` for `|x' - x| ≤ 1`. -/
noncomputable def majXX (T x y : ℝ) : ℝ :=
  ((2 * (x - y) ^ 2 + 2) / (4 * T ^ 2) + 1 / (2 * T)) *
    (Real.exp (1 / (4 * T)) * ((√(4 * π * T))⁻¹ * Real.exp (-(1 / (8 * T)) * (x - y) ^ 2)))

lemma integrable_majXX {T : ℝ} (hT : 0 < T) (x : ℝ) : Integrable (majXX T x) := by
  have h := (integrable_poly_gauss (β := 1 / (8 * T)) (by positivity)
    (2 / (4 * T ^ 2) + 1 / (2 * T)) 0 (2 / (4 * T ^ 2))).comp_sub_left x
  have h' := h.const_mul (Real.exp (1 / (4 * T)) * (√(4 * π * T))⁻¹)
  refine h'.congr (Eventually.of_forall fun y => ?_)
  unfold majXX
  simp only [Function.comp_apply]
  ring

lemma abs_heatKernelXX_le_majXX {T x x' y : ℝ} (hT : 0 < T) (hx : |x' - x| ≤ 1) :
    |heatKernelXX T (x' - y)| ≤ majXX T x y := by
  refine le_trans (abs_heatKernelXX_le _ _ hT) ?_
  have hw : |(x' - y) - (x - y)| ≤ 1 := by rw [show x' - y - (x - y) = x' - x by ring]; exact hx
  have hK := heatKernel_shift_le hT le_rfl le_rfl hw
  have hz : (x' - y) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 := by
    have h1 : (x' - x) ^ 2 ≤ 1 := by
      have := sq_abs (x' - x); nlinarith [abs_nonneg (x' - x)]
    nlinarith [sq_nonneg ((x' - y) - 2 * (x - y)), sq_nonneg (x' - x - (x - y))]
  unfold majXX
  apply mul_le_mul _ hK (heatKernel_nonneg _ _) (by positivity)
  have : (x' - y) ^ 2 / (4 * T ^ 2) ≤ (2 * (x - y) ^ 2 + 2) / (4 * T ^ 2) :=
    div_le_div_of_nonneg_right hz (by positivity)
  linarith

/-- **The derivative of `∂ₓS(T)φ`**: `∂ₓ²S(T)φ = ∫∂ₓ²G(T, x - y) φ(y) dy`. -/
theorem hasDerivAt_heatSGx_x {T M : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ volume) (hM : ∀ y, |φ y| ≤ M) (x : ℝ) :
    HasDerivAt (heatSGx T φ) (∫ y, heatKernelXX T (x - y) * φ y) x := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  unfold heatSGx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x' y => heatKernelX T (x' - y) * φ y)
    (F' := fun x' y => heatKernelXX T (x' - y) * φ y) (x₀ := x)
    (bound := fun y => M * majXX T x y) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' =>
      ((heatKernelX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφm))
    ?_ ((heatKernelXX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφm)
    (Eventually.of_forall fun y x' hx' => ?_) ((integrable_majXX hT x).const_mul M)
    (Eventually.of_forall fun y x' _ => ?_)).2
  · refine ((integrable_majX hT x).const_mul M).mono'
      ((heatKernelX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφm) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    have h1 : |x - x| ≤ 1 := by simp
    exact mul_le_mul (abs_heatKernelX_le_majX hT h1) (hM y) (abs_nonneg _)
      (le_trans (abs_nonneg _) (abs_heatKernelX_le_majX hT h1))
  · rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    have h1 : |x' - x| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      exact hx'.le
    exact mul_le_mul (abs_heatKernelXX_le_majXX hT h1) (hM y) (abs_nonneg _)
      (le_trans (abs_nonneg _) (abs_heatKernelXX_le_majXX hT h1))
  · have h0 : HasDerivAt (heatKernelX T) (heatKernelXX T (x' - y)) (x' - y) := by
      have h := heatKernel_hasDerivAt_xx hT (x' - y)
      have e : heatKernelX T = fun z => -(z / (2 * T)) * heatKernel T z := by
        funext z; rfl
      have e2 : heatKernelXX T (x' - y) =
          ((x' - y) ^ 2 / (4 * T ^ 2) - 1 / (2 * T)) * heatKernel T (x' - y) := rfl
      rw [e, e2]
      exact h
    have h := h0.comp x' ((hasDerivAt_id' x').sub_const y)
    have e : (fun x' => heatKernelX T (x' - y)) = heatKernelX T ∘ fun x' => x' - y := rfl
    have h2 : HasDerivAt (fun x' => heatKernelX T (x' - y)) (heatKernelXX T (x' - y)) x' := by
      rw [e]; convert h using 1; ring
    exact h2.mul_const (φ y)

/-- The majorant of `|∂_σ G(σ, z)|` for `σ ∈ [T/2, 3T/2]`. -/
noncomputable def majT (T x y : ℝ) : ℝ :=
  ((x - y) ^ 2 / T ^ 2 + 1 / T) *
    ((√(4 * π * (T / 2)))⁻¹ * Real.exp (-(1 / (4 * (3 * T / 2))) * (x - y) ^ 2))

lemma integrable_majT {T : ℝ} (hT : 0 < T) (x : ℝ) : Integrable (majT T x) := by
  have h := (integrable_poly_gauss (β := 1 / (4 * (3 * T / 2))) (by positivity)
    (1 / T) 0 (1 / T ^ 2)).comp_sub_left x
  have h' := h.const_mul (√(4 * π * (T / 2)))⁻¹
  refine h'.congr (Eventually.of_forall fun y => ?_)
  unfold majT
  simp only
  ring

/-- **The time derivative of `S(σ)φ`**: `∂_σ S(σ)φ(x) = ∫∂ₓ²G(σ, x - y) φ(y) dy` at `σ = T > 0`. -/
theorem hasDerivAt_heatSG_time {T M : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ volume) (hM : ∀ y, |φ y| ≤ M) (x : ℝ) :
    HasDerivAt (fun σ => heatSG σ φ x) (∫ y, heatKernelXX T (x - y) * φ y) T := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hball : ∀ σ ∈ Metric.ball T (T / 2), T / 2 ≤ σ ∧ σ ≤ 3 * T / 2 := by
    intro σ hσ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
    constructor <;> linarith [hσ.1, hσ.2]
  unfold heatSG
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun σ y => heatKernel σ (x - y) * φ y)
    (F' := fun σ y => heatKernelXX σ (x - y) * φ y) (x₀ := T)
    (bound := fun y => M * majT T x y) (Metric.ball_mem_nhds T (by positivity : (0 : ℝ) < T / 2))
    (Eventually.of_forall fun σ =>
      ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφm))
    (integrable_heatConv hT hφm hM x)
    ((heatKernelXX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφm)
    (Eventually.of_forall fun y σ hσ => ?_) ((integrable_majT hT x).const_mul M)
    (Eventually.of_forall fun y σ hσ => ?_)).2
  · obtain ⟨h1, h2⟩ := hball σ hσ
    have hσ0 : 0 < σ := by linarith
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    have hb : |heatKernelXX σ (x - y)| ≤ majT T x y := by
      refine le_trans (abs_heatKernelXX_le _ _ hσ0) ?_
      unfold majT
      apply mul_le_mul _ (heatKernel_le_of_mem (by positivity) h1 h2 _)
        (heatKernel_nonneg _ _) (by positivity)
      have e1 : (x - y) ^ 2 / (4 * σ ^ 2) ≤ (x - y) ^ 2 / T ^ 2 := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        nlinarith
      have e2 : 1 / (2 * σ) ≤ 1 / T := one_div_le_one_div_of_le hT (by linarith)
      linarith
    exact mul_le_mul hb (hM y) (abs_nonneg _) (le_trans (abs_nonneg _) hb)
  · obtain ⟨h1, _⟩ := hball σ hσ
    have hσ0 : 0 < σ := by linarith
    exact (heatKernel_hasDerivAt_t hσ0 (x - y)).mul_const (φ y)

/-- For `C¹` data with bounded derivative, `∫∂ₓ²G(T, x - y) φ(y) dy = ∂ₓS(T)φ'(x)`. -/
theorem heatKernelXX_conv_eq {T M₀ M₁ : ℝ} (hT : 0 < T) {φ φ' : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ'm : Measurable φ')
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |φ' y| ≤ M₁) (x : ℝ) :
    (∫ y, heatKernelXX T (x - y) * φ y) = heatSGx T φ' x := by
  have e : heatSGx T φ = heatSG T φ' := by
    funext z; exact heatSGx_eq_heatSG_deriv hT hφc hφ hφ'm hM₀ hM₁ z
  have h1 := hasDerivAt_heatSGx_x hT hφc.aestronglyMeasurable hM₀ x
  rw [e] at h1
  exact h1.unique (hasDerivAt_heatSG_x hT hφ'm.aestronglyMeasurable hM₁ x)

/-- **The heat equation for `S(σ)φ` with `C¹` data**: `∂_σ S(σ)φ = ∂ₓS(σ)φ'`. -/
theorem hasDerivAt_heatSG_time_C1 {T M₀ M₁ : ℝ} (hT : 0 < T) {φ φ' : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ'm : Measurable φ')
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |φ' y| ≤ M₁) (x : ℝ) :
    HasDerivAt (fun σ => heatSG σ φ x) (heatSGx T φ' x) T := by
  rw [← heatKernelXX_conv_eq hT hφc hφ hφ'm hM₀ hM₁ x]
  exact hasDerivAt_heatSG_time hT hφc.aestronglyMeasurable hM₀ x

/-! ### The approximate identity along a general filter -/

/-- **The approximate identity, general form.** Along a filter `l`, let the kernel time
`δ_i → 0⁺`, let `v_i` be measurable with `|v_i| ≤ M`, and let `v_i` be uniformly close to `c` near
`x₀`. Then `∫G(δ_i, x₀ - y) v_i(y) dy → c`. -/
theorem tendsto_heatConv_gen {ι : Type*} {l : Filter ι} {δ : ι → ℝ} {v : ι → ℝ → ℝ}
    {M c x₀ : ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (v i) volume)
    (hM : ∀ᶠ i in l, ∀ y, |v i y| ≤ M)
    (hc : ∀ ε > 0, ∃ η > 0, ∀ᶠ i in l, ∀ y, |y - x₀| < η → |v i y - c| ≤ ε) :
    Tendsto (fun i => ∫ y, heatKernel (δ i) (x₀ - y) * v i y) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hev⟩ := hc (ε / 2) (by positivity)
  set K : ℝ := |M| + |c| + 1 with hK
  have hK0 : 0 < K := by positivity
  have htail : ∀ᶠ i in l, K * (√2 * Real.exp (-η ^ 2 / (8 * δ i))) < ε / 2 := by
    have h := ((tendsto_exp_neg_div hη).comp hδ).const_mul (K * √2)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with i hi
    calc K * (√2 * Real.exp (-η ^ 2 / (8 * δ i))) = K * √2 * Real.exp (-η ^ 2 / (8 * δ i)) := by
          ring
      _ < ε / 2 := hi
  have hpos : ∀ᶠ i in l, 0 < δ i := hδ (self_mem_nhdsWithin)
  filter_upwards [hmeas, hM, hev, htail, hpos] with i him hiM hic hit hiδ
  have hint1 : Integrable (fun y => heatKernel (δ i) (x₀ - y) * v i y) :=
    integrable_heatConv hiδ him hiM x₀
  have hint2 : Integrable (fun y => heatKernel (δ i) (x₀ - y) * c) :=
    (integrable_heatKernel_sub hiδ x₀).mul_const c
  have hc1 : ∫ y, heatKernel (δ i) (x₀ - y) * c = c := by
    rw [integral_mul_const, integral_heatKernel_sub hiδ x₀, one_mul]
  set B : ℝ → ℝ := fun y => ε / 2 * heatKernel (δ i) (x₀ - y) + K * gaussBound (δ i) η (x₀ - y)
    with hB
  have hBint : Integrable B :=
    ((integrable_heatKernel_sub hiδ x₀).const_mul _).add
      (((integrable_gaussBound hiδ η).comp_sub_left x₀).const_mul _)
  have hBval : ∫ y, B y = ε / 2 + K * (√2 * Real.exp (-η ^ 2 / (8 * δ i))) := by
    rw [hB, integral_add ((integrable_heatKernel_sub hiδ x₀).const_mul _)
      (((integrable_gaussBound hiδ η).comp_sub_left x₀).const_mul _),
      integral_const_mul, integral_const_mul, integral_heatKernel_sub hiδ x₀,
      integral_sub_left_eq_self (gaussBound (δ i) η) volume x₀, integral_gaussBound hiδ η, mul_one]
  have hpt : ∀ y, ‖heatKernel (δ i) (x₀ - y) * v i y - heatKernel (δ i) (x₀ - y) * c‖ ≤ B y := by
    intro y
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    have hG := heatKernel_nonneg (δ i) (x₀ - y)
    have hgb : 0 ≤ K * gaussBound (δ i) η (x₀ - y) := mul_nonneg hK0.le (gaussBound_nonneg _ _ _)
    by_cases hy : |y - x₀| < η
    · have h1 := hic y hy
      have h2 : heatKernel (δ i) (x₀ - y) * |v i y - c| ≤ ε / 2 * heatKernel (δ i) (x₀ - y) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hG
      simp only [hB]
      linarith
    · have hy' : η ≤ |x₀ - y| := by rw [abs_sub_comm]; exact le_of_not_gt hy
      have h1 := heatKernel_le_gaussBound hiδ hη.le hy'
      have h2 : |v i y - c| ≤ K := by
        have := hiM y
        have := abs_sub (v i y) c
        linarith [le_abs_self M]
      have h3 : heatKernel (δ i) (x₀ - y) * |v i y - c| ≤ K * gaussBound (δ i) η (x₀ - y) := by
        calc heatKernel (δ i) (x₀ - y) * |v i y - c| ≤ heatKernel (δ i) (x₀ - y) * K :=
              mul_le_mul_of_nonneg_left h2 hG
          _ = K * heatKernel (δ i) (x₀ - y) := by ring
          _ ≤ K * gaussBound (δ i) η (x₀ - y) := mul_le_mul_of_nonneg_left h1 hK0.le
      have h4 : 0 ≤ ε / 2 * heatKernel (δ i) (x₀ - y) := by positivity
      simp only [hB]
      linarith
  have hfinal : ‖∫ y, (heatKernel (δ i) (x₀ - y) * v i y - heatKernel (δ i) (x₀ - y) * c)‖ ≤
      ∫ y, B y := norm_integral_le_of_norm_le hBint (Eventually.of_forall hpt)
  rw [integral_sub hint1 hint2, hc1, hBval, Real.norm_eq_abs] at hfinal
  rw [Real.dist_eq]
  linarith

/-- Translating the integration variable: `S(T)φ(x) = ∫G(T, x₀ - y) φ(y + (x - x₀)) dy`. -/
lemma heatSG_shift (T : ℝ) (φ : ℝ → ℝ) (x x₀ : ℝ) :
    heatSG T φ x = ∫ y, heatKernel T (x₀ - y) * φ (y + (x - x₀)) := by
  have h := integral_add_right_eq_self (fun y => heatKernel T (x - y) * φ y) (μ := volume)
    (x - x₀)
  unfold heatSG
  rw [← h]
  congr 1
  funext y
  congr 2
  ring

/-- **`S(T)φ(x) → φ(x₀)` as `(T, x) → (0⁺, x₀)`** for bounded `φ` continuous at `x₀`. -/
theorem tendsto_heatSG_zero {φ : ℝ → ℝ} {M x₀ : ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hM : ∀ y, |φ y| ≤ M) (hφc : ContinuousAt φ x₀) :
    Tendsto (fun p : ℝ × ℝ => heatSG p.1 φ p.2) (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 (φ x₀)) := by
  have hδ : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_fst.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact hp.1
  have hx : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (𝓝 x₀) :=
    (continuous_snd.tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
  have key := tendsto_heatConv_gen (l := 𝓝[Ioi 0 ×ˢ univ] (0, x₀)) (δ := fun p => p.1)
    (v := fun p y => φ (y + (p.2 - x₀))) (M := M) (c := φ x₀) (x₀ := x₀) hδ
    (Eventually.of_forall fun p => hφm.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (p.2 - x₀)).quasiMeasurePreserving)
    (Eventually.of_forall fun p y => hM _) ?_
  · refine key.congr fun p => ?_
    exact (heatSG_shift p.1 φ p.2 x₀).symm
  · intro ε hε
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hφc ε hε
    refine ⟨η / 2, by positivity, ?_⟩
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), x₀),
        |p.2 - x₀| < η / 2 := by
      have := hx.eventually (Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < η / 2))
      filter_upwards [this] with p hp
      rwa [Real.dist_eq] at hp
    filter_upwards [hev] with p hp y hy
    have hd : dist (y + (p.2 - x₀)) x₀ < η := by
      rw [Real.dist_eq]
      calc |y + (p.2 - x₀) - x₀| = |(y - x₀) + (p.2 - x₀)| := by ring_nf
        _ ≤ |y - x₀| + |p.2 - x₀| := abs_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add hy hp
        _ = η := by ring
    have := hηc hd
    rw [Real.dist_eq] at this
    exact this.le

/-! ### Continuity of heat convolutions in parameters -/

lemma heatKernelX_jointly_continuous :
    ContinuousOn (fun p : ℝ × ℝ => heatKernelX p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hpos : ∀ p ∈ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), 0 < p.1 := fun p hp => hp.1
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 / (2 * p.1)) (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div continuous_snd.continuousOn
      (continuous_const.mul continuous_fst).continuousOn fun p hp =>
        mul_ne_zero two_ne_zero (hpos p hp).ne'
  exact h1.neg.mul heatKernel_jointly_continuous

/-- Eventually near `p`, a continuous positive time stays in `[T(p)/2, 3T(p)/2]` and a continuous
position stays within `1` of its value at `p`. -/
lemma eventually_near {X : Type*} [TopologicalSpace X] {T xx : X → ℝ} {p : X}
    (hT : ContinuousAt T p) (hxx : ContinuousAt xx p) (hTp : 0 < T p) :
    ∀ᶠ q in 𝓝 p, T p / 2 ≤ T q ∧ T q ≤ 3 * T p / 2 ∧ |xx q - xx p| ≤ 1 := by
  have h1 := hT.eventually (Metric.ball_mem_nhds (T p) (by positivity : (0 : ℝ) < T p / 2))
  have h2 := hxx.eventually (Metric.ball_mem_nhds (xx p) one_pos)
  filter_upwards [h1, h2] with q hq1 hq2
  rw [Real.dist_eq, abs_lt] at hq1
  rw [Real.dist_eq] at hq2
  exact ⟨by linarith [hq1.1], by linarith [hq1.2], hq2.le⟩

/-- **Continuity of heat convolutions in parameters.** If the kernel time `T(q) > 0`, the position
`x(q)` and the integrand `g(q, y)` depend continuously on `q` (and `|g| ≤ M`), then
`q ↦ ∫G(T(q), x(q) - y) g(q, y) dy` is continuous at `p`. -/
theorem continuousAt_heatConv_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T xx : X → ℝ} {g : X → ℝ → ℝ} {M : ℝ} {p : X} (hT : ContinuousAt T p)
    (hxx : ContinuousAt xx p) (hTp : 0 < T p)
    (hgm : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (g q) volume)
    (hgM : ∀ᶠ q in 𝓝 p, ∀ y, |g q y| ≤ M) (hgc : ∀ y, ContinuousAt (fun q => g q y) p) :
    ContinuousAt (fun q => ∫ y, heatKernel (T q) (xx q - y) * g q y) p := by
  set σ := T p / 2 with hσ
  set S := 3 * T p / 2 with hS
  have hσ0 : 0 < σ := by positivity
  refine continuousAt_of_dominated (bound := fun y => M * (Real.exp (1 / (4 * S)) *
    ((√(4 * π * σ))⁻¹ * Real.exp (-(1 / (8 * S)) * (xx p - y) ^ 2)))) ?_ ?_ ?_ ?_
  · filter_upwards [hgm] with q hq
    exact (heatKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hq
  · filter_upwards [hgM, eventually_near hT hxx hTp] with q hq hq'
    refine Eventually.of_forall fun y => ?_
    have hw : |(xx q - y) - (xx p - y)| ≤ 1 := by
      rw [show xx q - y - (xx p - y) = xx q - xx p by ring]; exact hq'.2.2
    have hK := heatKernel_shift_le hσ0 hq'.1 hq'.2.1 hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm M]
    exact mul_le_mul hK (hq y) (abs_nonneg _) (le_trans (heatKernel_nonneg _ _) hK)
  · exact ((((integrable_exp_neg_mul_sq (b := 1 / (8 * S)) (by positivity)).comp_sub_left
      (xx p)).const_mul _).const_mul _).const_mul M
  · refine Eventually.of_forall fun y => ?_
    have hk : ContinuousAt (fun q => heatKernel (T q) (xx q - y)) p := by
      have hmap : ContinuousAt (fun q => (T q, xx q - y)) p := hT.prodMk (hxx.sub continuousAt_const)
      have hmem : ((T p, xx p - y) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hTp, mem_univ _⟩
      have hg : ContinuousAt (fun r : ℝ × ℝ => heatKernel r.1 r.2) (T p, xx p - y) :=
        heatKernel_jointly_continuous.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
      exact ContinuousAt.comp (g := fun r : ℝ × ℝ => heatKernel r.1 r.2)
        (f := fun q => (T q, xx q - y)) hg hmap
    exact hk.mul (hgc y)

/-- The same for the derivative kernel `∂ₓG`. -/
theorem continuousAt_heatConvX_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T xx : X → ℝ} {g : X → ℝ → ℝ} {M : ℝ} {p : X} (hT : ContinuousAt T p)
    (hxx : ContinuousAt xx p) (hTp : 0 < T p)
    (hgm : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (g q) volume)
    (hgM : ∀ᶠ q in 𝓝 p, ∀ y, |g q y| ≤ M) (hgc : ∀ y, ContinuousAt (fun q => g q y) p) :
    ContinuousAt (fun q => ∫ y, heatKernelX (T q) (xx q - y) * g q y) p := by
  set σ := T p / 2 with hσ
  set S := 3 * T p / 2 with hS
  have hσ0 : 0 < σ := by positivity
  refine continuousAt_of_dominated (bound := fun y => M * ((1 + |xx p - y|) / (2 * σ) *
    (Real.exp (1 / (4 * S)) * ((√(4 * π * σ))⁻¹ *
      Real.exp (-(1 / (8 * S)) * (xx p - y) ^ 2))))) ?_ ?_ ?_ ?_
  · filter_upwards [hgm] with q hq
    exact (heatKernelX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hq
  · filter_upwards [hgM, eventually_near hT hxx hTp] with q hq hq'
    refine Eventually.of_forall fun y => ?_
    have hTq : 0 < T q := lt_of_lt_of_le hσ0 hq'.1
    have hw : |(xx q - y) - (xx p - y)| ≤ 1 := by
      rw [show xx q - y - (xx p - y) = xx q - xx p by ring]; exact hq'.2.2
    have hK := heatKernel_shift_le hσ0 hq'.1 hq'.2.1 hw
    have hz : |xx q - y| ≤ 1 + |xx p - y| := by
      have := abs_sub_le (xx q - y) (xx p - y) 0
      rw [sub_zero, sub_zero] at this
      linarith
    have hX : |heatKernelX (T q) (xx q - y)| ≤ (1 + |xx p - y|) / (2 * σ) *
        (Real.exp (1 / (4 * S)) * ((√(4 * π * σ))⁻¹ *
          Real.exp (-(1 / (8 * S)) * (xx p - y) ^ 2))) := by
      rw [abs_heatKernelX _ _ hTq]
      apply mul_le_mul _ hK (heatKernel_nonneg _ _) (by positivity)
      calc |xx q - y| / (2 * T q) ≤ (1 + |xx p - y|) / (2 * T q) :=
            div_le_div_of_nonneg_right hz (by positivity)
        _ ≤ (1 + |xx p - y|) / (2 * σ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hq'.1])
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul hX (hq y) (abs_nonneg _) (le_trans (abs_nonneg _) hX)
  · have h := (integrable_poly_gauss (β := 1 / (8 * S)) (by positivity) 1 1 0).comp_sub_left (xx p)
    refine (h.const_mul (Real.exp (1 / (4 * S)) * (√(4 * π * σ))⁻¹ / (2 * σ))).const_mul M |>.congr
      (Eventually.of_forall fun y => ?_)
    simp only
    ring
  · refine Eventually.of_forall fun y => ?_
    have hk : ContinuousAt (fun q => heatKernelX (T q) (xx q - y)) p := by
      have hmap : ContinuousAt (fun q => (T q, xx q - y)) p := hT.prodMk (hxx.sub continuousAt_const)
      have hmem : ((T p, xx p - y) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hTp, mem_univ _⟩
      have hg : ContinuousAt (fun r : ℝ × ℝ => heatKernelX r.1 r.2) (T p, xx p - y) :=
        heatKernelX_jointly_continuous.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
      exact ContinuousAt.comp (g := fun r : ℝ × ℝ => heatKernelX r.1 r.2)
        (f := fun q => (T q, xx q - y)) hg hmap
    exact hk.mul (hgc y)

end ThermoBlowup
