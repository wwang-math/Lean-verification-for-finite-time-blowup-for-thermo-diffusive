/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The heat kernel on the line

The paper uses the heat kernel `G(t, x) = (4πt)^{-1/2} e^{-x²/(4t)}` throughout: in the
localized heat formulas of `hottempgradv5:localheat`, `coldgradv5:strip`, `coldgradv5:theorem`,
in the cold thermal representation of `coldtrajv5:scalarcut`, and in the free heat evolution of
the fuel (`evo:terminal`). This file proves the facts about it that those arguments use.

* `heatKernel_pos`, `integral_heatKernel`: `G > 0` and `∫G(t, ·) = 1`.
* `heatKernel_hasDerivAt_x`, `heatKernel_hasDerivAt_xx`, `heatKernel_hasDerivAt_t`: the
  derivatives, hence the heat equation `G_t = G_xx`.
* `integral_abs_heatKernel_x`: `∫|∂ₓG(t, ·)| = (πt)^{-1/2}`.
* `heatKernel_le_gaussBound`, `integral_gaussBound`: the Gaussian tail
  `G(t, z) ≤ e^{-η²/(8t)} (4πt)^{-1/2} e^{-z²/(8t)}` for `|z| ≥ η`, with total mass
  `√2 e^{-η²/(8t)}`.
* `abs_heatConv_le`: `|∫G(t, x - y) f(y) dy| ≤ M` when `|f| ≤ M`.
* `tendsto_heatConv`: the approximate identity, `∫G(δ, x₀ - y) v_δ(y) dy → c` as `δ ↓ 0` when
  `v_δ` is uniformly bounded and uniformly close to `c` near `x₀`.
-/
import ThermoBlowup.ParabolicComparison
import ThermoBlowup.HotGradients
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### The kernel -/

/-- The heat kernel `G(t, x) = (4πt)^{-1/2} e^{-x²/(4t)}`. -/
noncomputable def heatKernel (t x : ℝ) : ℝ := (√(4 * π * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t))

lemma heatKernel_def' (t x : ℝ) :
    heatKernel t x = (√(4 * π * t))⁻¹ * Real.exp (-(1 / (4 * t)) * x ^ 2) := by
  unfold heatKernel
  congr 2
  ring

lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernel t x := by
  unfold heatKernel
  have : 0 < √(4 * π * t) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma heatKernel_nonneg (t x : ℝ) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  positivity

lemma heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  unfold heatKernel
  rw [neg_sq]

lemma sqrt_four_pi_pos {t : ℝ} (ht : 0 < t) : 0 < √(4 * π * t) :=
  Real.sqrt_pos.mpr (by positivity)

lemma sq_sqrt_four_pi {t : ℝ} (ht : 0 < t) : √(4 * π * t) ^ 2 = 4 * π * t :=
  Real.sq_sqrt (by positivity)

theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).const_mul
    (√(4 * π * t))⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [heatKernel_def']

/-- **The heat kernel has unit mass.** -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel t x = 1 := by
  simp only [heatKernel_def']
  rw [integral_const_mul, integral_gaussian]
  have h1 : π / (1 / (4 * t)) = 4 * π * t := by field_simp
  rw [h1]
  have := sqrt_four_pi_pos ht
  field_simp

/-- Translates of the kernel have unit mass. -/
theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y, heatKernel t (x - y) = 1 := by
  rw [integral_sub_left_eq_self (heatKernel t) volume x]
  exact integral_heatKernel ht

theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y)) :=
  (integrable_heatKernel ht).comp_sub_left x

/-! ### Derivatives and the heat equation -/

/-- `∂ₓG = -(x/(2t)) G`. -/
theorem heatKernel_hasDerivAt_x {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatKernel t) (-(x / (2 * t)) * heatKernel t x) x := by
  unfold heatKernel
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (4 * t)) (-(2 * x) / (4 * t)) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hp.neg.div_const (4 * t)
  have h2 := (HasDerivAt.exp h1).const_mul (√(4 * π * t))⁻¹
  convert h2 using 1
  field_simp
  ring

/-- `∂ₓ[-(x/(2t)) G] = (x²/(4t²) - 1/(2t)) G`. -/
theorem heatKernel_hasDerivAt_xx {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => -(y / (2 * t)) * heatKernel t y)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y / (2 * t))) (-(1 / (2 * t))) x := by
    have := (hasDerivAt_id' x).const_mul (-(1 / (2 * t)))
    convert this using 1
    · funext y; ring
    · ring
  have h2 := h1.mul (heatKernel_hasDerivAt_x ht x)
  convert h2 using 1
  field_simp
  ring

/-- **The time derivative of the kernel**, `∂ₜG = (x²/(4t²) - 1/(2t)) G = ∂ₓ²G`. -/
theorem heatKernel_hasDerivAt_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel s x) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) t := by
  have hq0 := sqrt_four_pi_pos ht
  have hsq := sq_sqrt_four_pi ht
  -- derivative of `√(4πs)`
  have hq : HasDerivAt (fun s => √(4 * π * s)) (2 * π / √(4 * π * t)) t := by
    have h := ((hasDerivAt_id' t).const_mul (4 * π)).sqrt (by positivity)
    convert h using 1
    field_simp
    ring
  have hqi : HasDerivAt (fun s => (√(4 * π * s))⁻¹) (-(1 / (2 * t)) * (√(4 * π * t))⁻¹) t := by
    have h := hq.inv hq0.ne'
    convert h using 1
    rw [hsq]
    field_simp
    norm_num
  have he : HasDerivAt (fun s => Real.exp (-x ^ 2 / (4 * s)))
      (Real.exp (-x ^ 2 / (4 * t)) * (x ^ 2 / (4 * t ^ 2))) t := by
    have h1 : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
      have h := ((hasDerivAt_id' t).const_mul 4).inv (by positivity : (4 * t) ≠ 0)
      have h' := h.const_mul (-x ^ 2)
      convert h' using 1
      · funext s; simp [div_eq_mul_inv]
      · field_simp
    exact h1.exp
  have h := hqi.mul he
  unfold heatKernel
  convert h using 1
  ring

/-- The **heat equation** for the kernel: `∂ₜG(t, x)` equals the second space derivative. -/
theorem heatKernel_heat_equation {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => heatKernel s x) t = deriv (deriv (heatKernel t)) x := by
  have hd : deriv (heatKernel t) = fun y => -(y / (2 * t)) * heatKernel t y := by
    funext y
    exact (heatKernel_hasDerivAt_x ht y).deriv
  rw [hd, (heatKernel_hasDerivAt_xx ht x).deriv, (heatKernel_hasDerivAt_t ht x).deriv]

/-! ### `L¹` norm of the space derivative -/

/-- **`∫|∂ₓG(t, ·)| = (πt)^{-1/2}`.** -/
theorem integral_abs_heatKernel_x {t : ℝ} (ht : 0 < t) :
    ∫ z, |z| / (2 * t) * heatKernel t z = 1 / √(π * t) := by
  have hq0 := sqrt_four_pi_pos ht
  have key : ∫ z, |z| / (2 * t) * heatKernel t z = 2 * ∫ w in Ioi (0 : ℝ),
      w / (2 * t) * ((√(4 * π * t))⁻¹ * Real.exp (-(1 / (4 * t)) * w ^ 2)) := by
    have h := integral_comp_abs (f := fun w : ℝ =>
      w / (2 * t) * ((√(4 * π * t))⁻¹ * Real.exp (-(1 / (4 * t)) * w ^ 2)))
    simp only [sq_abs] at h
    rw [← h]
    congr 1
    funext z
    rw [heatKernel_def']
  rw [key]
  have h := half_gaussian_moment (c := 1 / (4 * t)) (by positivity)
  have e2 : (fun w : ℝ => w / (2 * t) * ((√(4 * π * t))⁻¹ * Real.exp (-(1 / (4 * t)) * w ^ 2))) =
      fun w => (1 / (2 * t) * (√(4 * π * t))⁻¹) * (w * Real.exp (-(1 / (4 * t)) * w ^ 2)) := by
    funext w; ring
  rw [e2, integral_const_mul, h]
  have hs : √(4 * π * t) = 2 * √(π * t) := by
    rw [show 4 * π * t = 2 ^ 2 * (π * t) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  have : 0 < √(π * t) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

theorem integrable_abs_heatKernel_x {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => |z| / (2 * t) * heatKernel t z) := by
  have h := ((integrable_mul_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).norm).const_mul
    ((√(4 * π * t))⁻¹ / (2 * t))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [heatKernel_def', Real.norm_eq_abs, abs_mul, Real.abs_exp]
  ring

/-! ### Gaussian tails -/

/-- The Gaussian tail majorant `e^{-η²/(8t)} (4πt)^{-1/2} e^{-z²/(8t)}`. -/
noncomputable def gaussBound (t η z : ℝ) : ℝ :=
  Real.exp (-η ^ 2 / (8 * t)) * ((√(4 * π * t))⁻¹ * Real.exp (-(1 / (8 * t)) * z ^ 2))

lemma gaussBound_nonneg (t η z : ℝ) : 0 ≤ gaussBound t η z := by
  unfold gaussBound; positivity

/-- On `|z| ≥ η`, `G(t, z) ≤ e^{-η²/(8t)} (4πt)^{-1/2} e^{-z²/(8t)}`. -/
theorem heatKernel_le_gaussBound {t η z : ℝ} (ht : 0 < t) (hη : 0 ≤ η) (hz : η ≤ |z|) :
    heatKernel t z ≤ gaussBound t η z := by
  unfold heatKernel gaussBound
  have hη2 : η ^ 2 ≤ z ^ 2 := by
    have := pow_le_pow_left₀ hη hz 2
    rwa [sq_abs] at this
  have hexp : Real.exp (-z ^ 2 / (4 * t)) ≤
      Real.exp (-η ^ 2 / (8 * t)) * Real.exp (-(1 / (8 * t)) * z ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : -z ^ 2 / (4 * t) - (-η ^ 2 / (8 * t) + -(1 / (8 * t)) * z ^ 2) =
        (η ^ 2 - z ^ 2) / (8 * t) := by
      field_simp
      ring
    have hle : (η ^ 2 - z ^ 2) / (8 * t) ≤ 0 :=
      div_nonpos_iff.mpr (Or.inr ⟨by linarith, by positivity⟩)
    linarith
  have hq : 0 ≤ (√(4 * π * t))⁻¹ := by positivity
  calc (√(4 * π * t))⁻¹ * Real.exp (-z ^ 2 / (4 * t))
      ≤ (√(4 * π * t))⁻¹ * (Real.exp (-η ^ 2 / (8 * t)) * Real.exp (-(1 / (8 * t)) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp hq
    _ = Real.exp (-η ^ 2 / (8 * t)) * ((√(4 * π * t))⁻¹ * Real.exp (-(1 / (8 * t)) * z ^ 2)) := by
        ring

theorem integrable_gaussBound {t : ℝ} (ht : 0 < t) (η : ℝ) : Integrable (gaussBound t η) := by
  unfold gaussBound
  exact ((integrable_exp_neg_mul_sq (b := 1 / (8 * t)) (by positivity)).const_mul _).const_mul _

/-- `∫ e^{-η²/(8t)} (4πt)^{-1/2} e^{-z²/(8t)} dz = √2 e^{-η²/(8t)}`. -/
theorem integral_gaussBound {t : ℝ} (ht : 0 < t) (η : ℝ) :
    ∫ z, gaussBound t η z = √2 * Real.exp (-η ^ 2 / (8 * t)) := by
  unfold gaussBound
  rw [integral_const_mul, integral_const_mul, integral_gaussian]
  have h1 : π / (1 / (8 * t)) = 2 * (4 * π * t) := by field_simp; ring
  rw [h1, Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) (4 * π * t)]
  have := sqrt_four_pi_pos ht
  field_simp

/-- The tail factor `e^{-η²/(8δ)}` tends to zero as `δ ↓ 0` for `η > 0`. -/
theorem tendsto_exp_neg_div {η : ℝ} (hη : 0 < η) :
    Tendsto (fun δ : ℝ => Real.exp (-η ^ 2 / (8 * δ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => 8 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    have hc : Tendsto (fun δ : ℝ => 8 * δ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (8 : ℝ)).tendsto 0
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_pos (by norm_num : (0 : ℝ) < 8) hδ
  have h2 : Tendsto (fun δ : ℝ => (8 * δ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun δ : ℝ => -η ^ 2 / (8 * δ)) (𝓝[>] 0) atBot := by
    have h4 := Tendsto.const_mul_atTop (pow_pos hη 2) h2
    have h5 := tendsto_neg_atTop_atBot.comp h4
    refine h5.congr (fun δ => ?_)
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  exact Real.tendsto_exp_atBot.comp h3

/-! ### Convolution with the kernel -/

/-- `|∫G(t, x - y) f(y) dy| ≤ M` when `|f| ≤ M`. -/
theorem abs_heatConv_le {t M : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (_hf : AEStronglyMeasurable f volume)
    (hM : ∀ y, |f y| ≤ M) (x : ℝ) : |∫ y, heatKernel t (x - y) * f y| ≤ M := by
  have hint : Integrable (fun y => M * heatKernel t (x - y)) :=
    (integrable_heatKernel_sub ht x).const_mul M
  have h := norm_integral_le_of_norm_le (f := fun y => heatKernel t (x - y) * f y) hint
    (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _))
  rw [Real.norm_eq_abs, integral_const_mul, integral_heatKernel_sub ht x, mul_one] at h
  exact h

theorem integrable_heatConv {t M : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ y, |f y| ≤ M) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * f y) := by
  refine ((integrable_heatKernel_sub ht x).const_mul M).mono'
    ((integrable_heatKernel_sub ht x).aestronglyMeasurable.mul hf) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _)

/-- **The approximate identity.** Let `v_δ` be measurable with `|v_δ| ≤ M` for small `δ > 0`,
and suppose that for every `ε > 0` there is `η > 0` with `|v_δ(y) - c| ≤ ε` for `|y - x₀| < η`
and all small `δ > 0`. Then `∫G(δ, x₀ - y) v_δ(y) dy → c` as `δ ↓ 0`. -/
theorem tendsto_heatConv {v : ℝ → ℝ → ℝ} {M c x₀ : ℝ}
    (hmeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (v δ) volume)
    (hM : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y, |v δ y| ≤ M)
    (hc : ∀ ε > 0, ∃ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y, |y - x₀| < η → |v δ y - c| ≤ ε) :
    Tendsto (fun δ => ∫ y, heatKernel δ (x₀ - y) * v δ y) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hev⟩ := hc (ε / 2) (by positivity)
  set K : ℝ := |M| + |c| + 1 with hK
  have hK0 : 0 < K := by positivity
  -- the tail term is eventually small
  have htail : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * (√2 * Real.exp (-η ^ 2 / (8 * δ))) < ε / 2 := by
    have h := (tendsto_exp_neg_div hη).const_mul (K * √2)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with δ hδ
    calc K * (√2 * Real.exp (-η ^ 2 / (8 * δ))) = K * √2 * Real.exp (-η ^ 2 / (8 * δ)) := by
          ring
      _ < ε / 2 := hδ
  filter_upwards [hmeas, hM, hev, htail, self_mem_nhdsWithin] with δ hδm hδM hδc hδt hδpos
  have hδ : (0 : ℝ) < δ := hδpos
  have hint1 : Integrable (fun y => heatKernel δ (x₀ - y) * v δ y) :=
    integrable_heatConv hδ hδm hδM x₀
  have hint2 : Integrable (fun y => heatKernel δ (x₀ - y) * c) :=
    (integrable_heatKernel_sub hδ x₀).mul_const c
  have hc1 : ∫ y, heatKernel δ (x₀ - y) * c = c := by
    rw [integral_mul_const, integral_heatKernel_sub hδ x₀, one_mul]
  -- the majorant
  set B : ℝ → ℝ := fun y => ε / 2 * heatKernel δ (x₀ - y) + K * gaussBound δ η (x₀ - y)
    with hB
  have hBint : Integrable B :=
    ((integrable_heatKernel_sub hδ x₀).const_mul _).add
      (((integrable_gaussBound hδ η).comp_sub_left x₀).const_mul _)
  have hBval : ∫ y, B y = ε / 2 + K * (√2 * Real.exp (-η ^ 2 / (8 * δ))) := by
    rw [hB, integral_add ((integrable_heatKernel_sub hδ x₀).const_mul _)
      (((integrable_gaussBound hδ η).comp_sub_left x₀).const_mul _),
      integral_const_mul, integral_const_mul, integral_heatKernel_sub hδ x₀,
      integral_sub_left_eq_self (gaussBound δ η) volume x₀, integral_gaussBound hδ η, mul_one]
  have hpt : ∀ y, ‖heatKernel δ (x₀ - y) * v δ y - heatKernel δ (x₀ - y) * c‖ ≤ B y := by
    intro y
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    have hG := heatKernel_nonneg δ (x₀ - y)
    have hgb : 0 ≤ K * gaussBound δ η (x₀ - y) := mul_nonneg hK0.le (gaussBound_nonneg _ _ _)
    by_cases hy : |y - x₀| < η
    · have h1 := hδc y hy
      have h2 : heatKernel δ (x₀ - y) * |v δ y - c| ≤ ε / 2 * heatKernel δ (x₀ - y) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hG
      simp only [hB]
      linarith
    · have hy' : η ≤ |x₀ - y| := by rw [abs_sub_comm]; exact le_of_not_gt hy
      have h1 := heatKernel_le_gaussBound hδ hη.le hy'
      have h2 : |v δ y - c| ≤ K := by
        have := hδM y
        have := abs_sub (v δ y) c
        linarith [le_abs_self M]
      have h3 : heatKernel δ (x₀ - y) * |v δ y - c| ≤ K * gaussBound δ η (x₀ - y) := by
        calc heatKernel δ (x₀ - y) * |v δ y - c| ≤ heatKernel δ (x₀ - y) * K :=
              mul_le_mul_of_nonneg_left h2 hG
          _ = K * heatKernel δ (x₀ - y) := by ring
          _ ≤ K * gaussBound δ η (x₀ - y) := mul_le_mul_of_nonneg_left h1 hK0.le
      have h4 : 0 ≤ ε / 2 * heatKernel δ (x₀ - y) := by positivity
      simp only [hB]
      linarith
  have hfinal : ‖∫ y, (heatKernel δ (x₀ - y) * v δ y - heatKernel δ (x₀ - y) * c)‖ ≤ ∫ y, B y :=
    norm_integral_le_of_norm_le hBint (Eventually.of_forall hpt)
  rw [integral_sub hint1 hint2, hc1, hBval, Real.norm_eq_abs] at hfinal
  rw [Real.dist_eq]
  linarith

end ThermoBlowup
