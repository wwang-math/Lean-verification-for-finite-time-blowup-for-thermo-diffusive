/-
Copyright (c) 2026. All rights reserved.

# The connection coefficients in the Hilbert normalization

* `weight_deriv`: the derivative of `∫(e^{−a₀x²/2} − e^{−a(β)x²/2})f_β²`;
* **`SmoothModes.gam_formula`**: for a mode normalized by `‖φ_i‖ = 1` in `X_β²` (weak and fast),
  `γ_i = ψ_i(φ̇_i)` is real and `γ_i = (ȧ/4)‖xφ_i‖² − ⟨φ_i, S_i𝓛̇φ_i⟩`.
-/
import ThermoBlowup.ExactSplit

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-- `|e^x − e^y| ≤ max(e^x, e^y)|x − y|`. -/
lemma abs_exp_sub_exp_le (x y : ℝ) : |Real.exp x - Real.exp y| ≤ max (Real.exp x) (Real.exp y) * |x - y| := by
  have key : ∀ x y : ℝ, y ≤ x → |Real.exp x - Real.exp y| ≤ max (Real.exp x) (Real.exp y) * |x - y| := by
    intro x y h
    have h1 := Real.exp_le_exp.mpr h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left h1]
    have h2 := Real.add_one_le_exp (-(x - y))
    have h3 : Real.exp y = Real.exp x * Real.exp (-(x - y)) := by rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le
    linarith
  rcases le_total y x with h | h
  · exact key x y h
  · rw [abs_sub_comm, max_comm, abs_sub_comm x y]; exact key y x h

/-- **The derivative of the weight defect** `∫_0^∞(e^{−a₀x²/2} − e^{−a(β)x²/2})f_β(x)²dx` at `β₀`, `a(β₀) = a₀`,
for a family with a common polynomial envelope that is pointwise continuous at `β₀`. -/
lemma weight_deriv {a₀ : ℝ} (ha₀ : 0 < a₀) {a : ℝ → ℝ} {a' β₀ : ℝ} (ha : HasDerivAt a a' β₀)
    (haβ : a β₀ = a₀) {f : ℝ → ℝ → ℝ} {A : ℝ} {k : ℕ}
    (hf : ∀ᶠ β in 𝓝 β₀, ContinuousOn (f β) (Ici 0) ∧ ∀ x, 0 < x → |f β x| ≤ A * (1 + x) ^ k)
    (hfc : ∀ x, 0 < x → ContinuousAt (fun β => f β x) β₀) :
    HasDerivAt (fun β => ∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (a β) x) * f β x ^ 2)
      (a' / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * f β₀ x ^ 2)) β₀ := by
  have hD0 : (∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (a β₀) x) * f β₀ x ^ 2) = 0 := by
    rw [haβ]; simp
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl : ∀ β, slope (fun β => ∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (a β) x) * f β x ^ 2) β₀ β =
      ∫ x in Ioi (0 : ℝ), (β - β₀)⁻¹ * ((ouW a₀ x - ouW (a β) x) * f β x ^ 2) := by
    intro β
    rw [slope_def_field, hD0, sub_zero, integral_const_mul, div_eq_inv_mul]
  have hlim : a' / 2 * ∫ x in Ioi (0 : ℝ), ouW a₀ x * (x ^ 2 * f β₀ x ^ 2) =
      ∫ x in Ioi (0 : ℝ), a' / 2 * (ouW a₀ x * (x ^ 2 * f β₀ x ^ 2)) := (integral_const_mul _ _).symm
  rw [show slope (fun β => ∫ x in Ioi (0 : ℝ), (ouW a₀ x - ouW (a β) x) * f β x ^ 2) β₀ = _ from
    funext hsl, hlim]
  -- near `β₀`
  have hca := ha.continuousAt
  have e1 : ∀ᶠ β in 𝓝 β₀, a₀ / 2 < a β := hca.eventually (lt_mem_nhds (by rw [haβ]; linarith))
  have e2 : ∀ᶠ β in 𝓝[≠] β₀, |(β - β₀)⁻¹ * (a β - a₀)| ≤ |a'| + 1 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp ha).abs
    filter_upwards [h1.eventually (gt_mem_nhds (show |a'| < |a'| + 1 by linarith))] with β hβ
    rw [slope_def_field, haβ, div_eq_inv_mul] at hβ
    exact hβ.le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (|a'| + 1) * (x ^ 2 / 2) * Real.exp (-(a₀ / 2 * x ^ 2 / 2)) * (A * (1 + x) ^ k) ^ 2) ?_ ?_ ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hf] with β hβ
    refine AEStronglyMeasurable.const_mul ?_ _
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact ((continuous_ouW a₀).sub (continuous_ouW (a β))).aestronglyMeasurable
    · exact ((hβ.1.pow 2).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [nhdsWithin_le_nhds hf, nhdsWithin_le_nhds e1, e2] with β h1 h2 h3
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have h4 := abs_exp_sub_exp_le (-(a₀ * x ^ 2 / 2)) (-(a β * x ^ 2 / 2))
    have h5 : max (Real.exp (-(a₀ * x ^ 2 / 2))) (Real.exp (-(a β * x ^ 2 / 2))) ≤
        Real.exp (-(a₀ / 2 * x ^ 2 / 2)) := by
      refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
      · have := mul_le_mul_of_nonneg_right (by linarith : a₀ / 2 ≤ a₀) (sq_nonneg x)
        linarith
      · have := mul_le_mul_of_nonneg_right h2.le (sq_nonneg x)
        linarith
    have h6 : |-(a₀ * x ^ 2 / 2) - -(a β * x ^ 2 / 2)| = |a β - a₀| * (x ^ 2 / 2) := by
      rw [show -(a₀ * x ^ 2 / 2) - -(a β * x ^ 2 / 2) = (a β - a₀) * (x ^ 2 / 2) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    rw [h6] at h4
    have h7 : |f β x| ^ 2 ≤ (A * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h1.2 x hx0) 2
    rw [abs_mul] at h3
    have h8 : |(β - β₀)⁻¹| * |ouW a₀ x - ouW (a β) x| ≤
        (|a'| + 1) * (x ^ 2 / 2) * Real.exp (-(a₀ / 2 * x ^ 2 / 2)) := by
      have h9 : |ouW a₀ x - ouW (a β) x| ≤ Real.exp (-(a₀ / 2 * x ^ 2 / 2)) * (|a β - a₀| * (x ^ 2 / 2)) :=
        h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
      calc _ ≤ |(β - β₀)⁻¹| * (Real.exp (-(a₀ / 2 * x ^ 2 / 2)) * (|a β - a₀| * (x ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left h9 (abs_nonneg _)
        _ = (|(β - β₀)⁻¹| * |a β - a₀|) * ((x ^ 2 / 2) * Real.exp (-(a₀ / 2 * x ^ 2 / 2))) := by ring
        _ ≤ (|a'| + 1) * ((x ^ 2 / 2) * Real.exp (-(a₀ / 2 * x ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    rw [← mul_assoc]
    exact mul_le_mul h8 h7 (by positivity) (by positivity)
  · have h1 := (integrableOn_poly_mul_gaussWeight (by linarith : 0 < a₀ / 2) (2 + 2 * k)).const_mul
      ((|a'| + 1) * A ^ 2)
    refine h1.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have h2 : 0 ≤ (|a'| + 1) * (x ^ 2 / 2) * Real.exp (-(a₀ / 2 * x ^ 2 / 2)) * (A * (1 + x) ^ k) ^ 2 := by
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h2]
      have h3 : x ^ 2 / 2 ≤ (1 + x) ^ 2 := by nlinarith
      have h4 : KummerFrame.gaussWeight (a₀ / 2) x = Real.exp (-(a₀ / 2 * x ^ 2 / 2)) := by
        unfold KummerFrame.gaussWeight; congr 1
      rw [h4]
      calc _ = (|a'| + 1) * A ^ 2 * ((x ^ 2 / 2) * ((1 + x) ^ k) ^ 2 * Real.exp (-(a₀ / 2 * x ^ 2 / 2))) := by
            ring
        _ ≤ (|a'| + 1) * A ^ 2 * ((1 + x) ^ 2 * ((1 + x) ^ k) ^ 2 * Real.exp (-(a₀ / 2 * x ^ 2 / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by rw [pow_add, pow_mul']
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have d1 : HasDerivAt (fun β => ouW a₀ x - ouW (a β) x) (a' * (x ^ 2 / 2) * ouW a₀ x) β₀ := by
      have h1 : HasDerivAt (fun β => -(a β * x ^ 2 / 2)) (-(a' * x ^ 2 / 2)) β₀ :=
        ((ha.mul_const (x ^ 2)).div_const 2).neg
      have h2 := (h1.exp.const_sub (ouW a₀ x))
      refine h2.congr_deriv ?_
      rw [haβ]
      show -(Real.exp (-(a₀ * x ^ 2 / 2)) * -(a' * x ^ 2 / 2)) = a' * (x ^ 2 / 2) * Real.exp (-(a₀ * x ^ 2 / 2))
      ring
    have h3 := hasDerivAt_iff_tendsto_slope.mp d1
    have h4 : Tendsto (fun β => f β x ^ 2) (𝓝[≠] β₀) (𝓝 (f β₀ x ^ 2)) :=
      ((hfc x hx0).pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have h5 := h3.mul h4
    refine (h5.congr fun β => ?_).trans (by rw [show a' * (x ^ 2 / 2) * ouW a₀ x * f β₀ x ^ 2 =
      a' / 2 * (ouW a₀ x * (x ^ 2 * f β₀ x ^ 2)) by ring])
    rw [slope_def_field, haβ, sub_self, sub_zero, div_eq_inv_mul, mul_assoc]

section Gauge

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- Squares of functions with a polynomial envelope. -/
lemma sq_int {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} {A : ℝ} {k : ℕ} (hg : ContinuousOn g (Ici 0))
    (hA : ∀ x, 0 < x → |g x| ≤ A * (1 + x) ^ k) :
    IntegrableOn (fun x => ouW b x * g x ^ 2) (Ioi 0) ∧
      ‖R10.toLpOU b (fun x => (g x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ouW b x * g x ^ 2 := by
  have h1 : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b) :=
    memLp_poly hb (Complex.continuous_ofReal.comp_continuousOn hg) fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hA x hx
  have h2 : Integrable (fun x => g x ^ 2) (ouMeasure b) := by
    have := h1.integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    show ‖(g x : ℂ)‖ ^ 2 = g x ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨integrableOn_ouW_mul hb h2, ?_⟩
  rw [norm_toLpOU_sq h1, integral_ouMeasure_real]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  show ouW b x * ‖(g x : ℂ)‖ ^ 2 = ouW b x * g x ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The Hilbert inner product of `X²`. -/
noncomputable def hip {a : ℝ} (U V : H2Space a) : ℂ := inner ℂ U.1 V.1 + inner ℂ U.2 V.2

lemma norm_hip_le {a : ℝ} (U V : H2Space a) : ‖hip U V‖ ≤ 2 * (‖U‖ * ‖V‖) := by
  unfold hip
  have h1 := norm_inner_le_norm (𝕜 := ℂ) U.1 V.1
  have h2 := norm_inner_le_norm (𝕜 := ℂ) U.2 V.2
  have h3 : ‖U.1‖ * ‖V.1‖ ≤ ‖U‖ * ‖V‖ :=
    mul_le_mul (norm_fst_le U) (norm_fst_le V) (norm_nonneg _) (norm_nonneg _)
  have h4 : ‖U.2‖ * ‖V.2‖ ≤ ‖U‖ * ‖V‖ :=
    mul_le_mul (norm_snd_le U) (norm_snd_le V) (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  linarith

set_option maxHeartbeats 1000000 in
/-- **The derivative of the Hilbert normalization**: if `g_i²(‖φ_{i,u}‖² + ‖φ_{i,v}‖²) = 1` in `X_β²` for all
`β`, then `Re⟨φ_i, φ̇_i⟩ = (ȧ/4)‖xφ_i‖²` in `X_{β₀}²`, `ȧ = β₀a'(β₀)`. -/
theorem SmoothModes.norm_deriv (h : IsNamed PF lam) (G : SmoothModes PF lam) {i : ModeIdx}
    (hG : ∀ β (hβ : βmin ≤ β), G.g i β ^ 2 * (‖((PF.five β hβ).phi i : H2Space (refA ν β)).1‖ ^ 2 +
      ‖((PF.five β hβ).phi i : H2Space (refA ν β)).2‖ ^ 2) = 1) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ →
      (hip (G.phi i h₀) (dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀))).re =
        β₀ * deriv (refA ν) β₀ / 4 * ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 *
          ((G.g i β₀ * (PF.five β₀ h₀).phiU i x) ^ 2 + (G.g i β₀ * (PF.five β₀ h₀).phiV i x) ^ 2)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Cb, n, β₁, hCb, h1⟩ := h.mode_bounds
  obtain ⟨β₂, h2⟩ := h.columns_transfer
  obtain ⟨β₃, ⟨hA, -, -⟩, h3⟩ := scale_locally_bounded hνI
  obtain ⟨β₄, h4⟩ := h.columns_classical
  refine ⟨max G.βs (max (max β₁ β₂) (max β₃ β₄)), le_max_left _ _, fun β₀ h₀ hβ₀ => ?_⟩
  have hb : G.βs < β₀ := (le_max_left _ _).trans_lt hβ₀
  simp only [max_lt_iff] at hβ₀
  obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hβ₀
  have ha₀ := (PF.coupled β₀ h₀).ha
  have da : HasDerivAt (refA ν) (deriv (refA ν) β₀) β₀ :=
    ((hA.contDiffAt (Ici_mem_nhds b3)).differentiableAt one_ne_zero).hasDerivAt
  classical
  obtain ⟨fu, hfu⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun β x => if hβ : βmin ≤ β then
      G.g i β * (PF.five β hβ).phiU i x else 0 := ⟨_, rfl⟩
  obtain ⟨fv, hfv⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun β x => if hβ : βmin ≤ β then
      G.g i β * (PF.five β hβ).phiV i x else 0 := ⟨_, rfl⟩
  have eu : ∀ β (hβ : βmin ≤ β) x, fu β x = G.g i β * (PF.five β hβ).phiU i x := fun β hβ x => by
    rw [hfu]; exact dite_eq_left hβ
  have ev : ∀ β (hβ : βmin ≤ β) x, fv β x = G.g i β * (PF.five β hβ).phiV i x := fun β hβ x => by
    rw [hfv]; exact dite_eq_left hβ
  -- large parameters near `β₀`
  have hnear : ∀ᶠ β in 𝓝 β₀, βmin ≤ β ∧ β₁ < β ∧ β₂ < β ∧ β₄ < β := by
    filter_upwards [lt_mem_nhds hb, lt_mem_nhds b1, lt_mem_nhds b2, lt_mem_nhds b4] with β q0 q1 q2 q4
    exact ⟨G.hβs.trans (le_of_lt q0), q1, q2, q4⟩
  -- envelopes
  obtain ⟨B, hB⟩ := G.g_bdd i β₀ hb
  obtain ⟨A', hA'0, hA'⟩ := h3 β₀ b3 Cb n 1
  have henv : ∀ᶠ β in 𝓝 β₀, (ContinuousOn (fu β) (Ici 0) ∧ ∀ x, 0 < x → |fu β x| ≤ (|B| * A') * (1 + x) ^ 1) ∧
      ContinuousOn (fv β) (Ici 0) ∧ ∀ x, 0 < x → |fv β x| ≤ (|B| * A') * (1 + x) ^ 1 := by
    filter_upwards [hnear, hB, hA'] with β ⟨q0, q1, q2, q4⟩ r1 r2
    obtain ⟨c1, c2⟩ := h4 β q0 q4.le i
    have hbd : ∀ x, 0 < x → |(PF.five β q0).phiU i x| ≤ A' * (1 + x) ∧
        |(PF.five β q0).phiV i x| ≤ A' * (1 + x) := fun x hx => by
      have h5 := (h1 β q0 q1.le i x hx.le).1
      rw [pow_one] at r2
      have h6 : Cb * refA ν β ^ n * Dyn.refP ν β * (1 + x) ≤ A' * (1 + x) :=
        mul_le_mul_of_nonneg_right r2 (by linarith)
      have h7 := abs_nonneg ((PF.five β q0).phiU i x)
      have h8 := abs_nonneg ((PF.five β q0).phiV i x)
      exact ⟨by linarith, by linarith⟩
    have r1' : |G.g i β| ≤ |B| := r1.trans (le_abs_self B)
    refine ⟨⟨?_, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩
    · rw [show fu β = fun x => G.g i β * (PF.five β q0).phiU i x from funext (eu β q0)]
      exact continuousOn_const.mul c1.cont0
    · rw [eu β q0, abs_mul, pow_one, mul_assoc]
      exact mul_le_mul r1' (hbd x hx).1 (abs_nonneg _) (abs_nonneg _)
    · rw [show fv β = fun x => G.g i β * (PF.five β q0).phiV i x from funext (ev β q0)]
      exact continuousOn_const.mul c2.cont0
    · rw [ev β q0, abs_mul, pow_one, mul_assoc]
      exact mul_le_mul r1' (hbd x hx).2 (abs_nonneg _) (abs_nonneg _)
  -- the curve in the fixed space
  obtain ⟨W, hW⟩ : ∃ W : ℝ → H2Space (refA ν β₀), W = fun β => dom0Incl ha₀ (G.Φ i β₀ h₀ β) := ⟨_, rfl⟩
  have hWe : ∀ᶠ β in 𝓝 β₀, W β = toX2 (refA ν β₀) (fu β) (fv β) := by
    filter_upwards [G.Φ_rep i β₀ h₀ hb, hnear] with β q ⟨q0, _, q2, _⟩
    rw [hW]
    show dom0Incl ha₀ (G.Φ i β₀ h₀ β) = _
    obtain ⟨m1, m2, -⟩ := (h2 β q0 q2.le (refA ν β₀) ha₀).1 i
    have z : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure (refA ν β₀)) := by
      simp only [Complex.ofReal_zero]; exact MemLp.zero'
    have e1 := toX2_add_smul (G.g i β) z z m1 m2
    have e0 : toX2 (refA ν β₀) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) = 0 := by
      refine Prod.ext ?_ ?_ <;>
      · show R10.toLpOU (refA ν β₀) (fun _ => ((0 : ℝ) : ℂ)) = 0
        rw [R10.toLpOU_eq_of_memLp z]
        have : (fun _ : ℝ => ((0 : ℝ) : ℂ)) = 0 := by funext; simp
        simp only [this]; exact MemLp.toLp_zero _
    rw [e0, zero_add] at e1
    rw [q q0, show fu β = fun x => 0 + G.g i β * (PF.five β q0).phiU i x from funext fun x => by
      rw [eu β q0, zero_add], show fv β = fun x => 0 + G.g i β * (PF.five β q0).phiV i x from
      funext fun x => by rw [ev β q0, zero_add], e1]
    rfl
  have dW : HasDerivAt W (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀)) β₀ := by
    rw [hW]; exact hasDerivAt_clm_const (T := dom0Incl ha₀) (G.hasDerivAt_Φ i h₀ hb)
  -- pointwise continuity
  have hcW : ∀ x, 0 < x → ContinuousAt (fun β => fu β x) β₀ ∧ ContinuousAt (fun β => fv β x) β₀ := by
    intro x hx
    have cΦ : ContinuousAt (G.Φ i β₀ h₀) β₀ := (G.Φ_C1 i β₀ h₀ hb).continuousAt
    have key : ∀ᶠ β in 𝓝 β₀, fu β x = (dom0EvU ha₀ hx.le (G.Φ i β₀ h₀ β)).re ∧
        fv β x = (dom0EvV ha₀ hx.le (G.Φ i β₀ h₀ β)).re := by
      filter_upwards [G.Φ_rep i β₀ h₀ hb, hnear] with β q ⟨q0, _, _, q4⟩
      obtain ⟨c1, c2⟩ := h4 β q0 q4.le i
      obtain ⟨r1, r2⟩ := ouRep_smul_colIn (PF.five β q0) i ha₀ c1 c2 (G.g i β : ℂ) x hx.le
      rw [dom0EvU_apply, dom0EvV_apply, q q0, r1, r2, eu β q0, ev β q0]
      constructor
      · rw [← Complex.ofReal_mul, Complex.ofReal_re]
      · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    constructor
    · refine ContinuousAt.congr ?_ (key.mono fun β hβ => hβ.1.symm)
      exact Complex.continuous_re.continuousAt.comp ((dom0EvU ha₀ hx.le).continuous.continuousAt.comp cΦ)
    · refine ContinuousAt.congr ?_ (key.mono fun β hβ => hβ.2.symm)
      exact Complex.continuous_re.continuousAt.comp ((dom0EvV ha₀ hx.le).continuous.continuousAt.comp cΦ)
  -- the two sides
  have dW1 : HasDerivAt (fun β => (W β).1) (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀)).1 β₀ :=
    hasDerivAt_clm_const (T := ContinuousLinearMap.fst ℂ (HSpace (refA ν β₀)) (HSpace (refA ν β₀))) dW
  have dW2 : HasDerivAt (fun β => (W β).2) (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀)).2 β₀ :=
    hasDerivAt_clm_const (T := ContinuousLinearMap.snd ℂ (HSpace (refA ν β₀)) (HSpace (refA ν β₀))) dW
  have nsq : ∀ {w : ℝ → HSpace (refA ν β₀)} {w' : HSpace (refA ν β₀)}, HasDerivAt w w' β₀ →
      HasDerivAt (fun β => ‖w β‖ ^ 2) (2 * (inner ℂ (w β₀) w').re) β₀ := by
    intro w w' hw
    have h5 := HasDerivAt.inner ℂ hw hw
    have h6 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ h5
    have e1 : (fun β => ‖w β‖ ^ 2) = fun β => Complex.reCLM (inner ℂ (w β) (w β)) := by
      funext β
      show ‖w β‖ ^ 2 = (inner ℂ (w β) (w β)).re
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    rw [e1]
    refine h6.congr_deriv ?_
    show (inner ℂ (w β₀) w' + inner ℂ w' (w β₀)).re = _
    rw [Complex.add_re, ← inner_conj_symm w' (w β₀), Complex.conj_re]
    ring
  have dF := (nsq dW1).add (nsq dW2)
  have dfu : ∀ x, 0 < x → ContinuousAt (fun β => fu β x) β₀ := fun x hx => (hcW x hx).1
  have dfv : ∀ x, 0 < x → ContinuousAt (fun β => fv β x) β₀ := fun x hx => (hcW x hx).2
  have g1 := weight_deriv ha₀ da rfl (henv.mono fun β q => q.1) dfu
  have g2 := weight_deriv ha₀ da rfl (henv.mono fun β q => q.2) dfv
  have hFe : (fun β => ‖(W β).1‖ ^ 2 + ‖(W β).2‖ ^ 2) =ᶠ[𝓝 β₀] fun β =>
      1 + ((∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fu β x ^ 2) +
        ∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fv β x ^ 2) := by
    filter_upwards [hWe, henv, hnear] with β q1 ⟨⟨c1, r1⟩, c2, r2⟩ ⟨q0, _, _, _⟩
    have haβ := (PF.coupled β q0).ha
    obtain ⟨i1, n1⟩ := sq_int ha₀ c1 r1
    obtain ⟨i2, n2⟩ := sq_int ha₀ c2 r2
    obtain ⟨i3, n3⟩ := sq_int haβ c1 r1
    obtain ⟨i4, n4⟩ := sq_int haβ c2 r2
    have e1 : (W β).1 = R10.toLpOU (refA ν β₀) (fun x => (fu β x : ℂ)) := by rw [q1]; rfl
    have e2 : (W β).2 = R10.toLpOU (refA ν β₀) (fun x => (fv β x : ℂ)) := by rw [q1]; rfl
    have hone : (∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fu β x ^ 2) +
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fv β x ^ 2 = 1 := by
      have h5 := hG β q0
      have hsm : ∀ {g : ℝ → ℝ}, G.g i β ^ 2 * ‖R10.toLpOU (refA ν β) (fun x => (g x : ℂ))‖ ^ 2 =
          ‖R10.toLpOU (refA ν β) (fun x => ((G.g i β * g x : ℝ) : ℂ))‖ ^ 2 := by
        intro g
        by_cases hm : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure (refA ν β))
        · have hm' : MemLp (fun x => ((G.g i β * g x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
            simp only [Complex.ofReal_mul]; exact hm.const_mul _
          rw [norm_toLpOU_sq hm, norm_toLpOU_sq hm', ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show G.g i β ^ 2 * ‖(g x : ℂ)‖ ^ 2 = ‖((G.g i β * g x : ℝ) : ℂ)‖ ^ 2
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          ring
        · have hm' : ¬ MemLp (fun x => ((G.g i β * g x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
            intro h6
            apply hm
            have h7 := h6.const_mul ((G.g i β : ℂ)⁻¹)
            refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp h7
            show (G.g i β : ℂ)⁻¹ * ((G.g i β * g x : ℝ) : ℂ) = (g x : ℂ)
            have := Complex.ofReal_ne_zero.mpr (G.g_ne i β)
            push_cast; field_simp
          have z : ∀ {f : ℝ → ℂ}, ¬ MemLp f 2 (ouMeasure (refA ν β)) → R10.toLpOU (refA ν β) f = 0 :=
            fun hf => by unfold R10.toLpOU; exact dite_eq_right hf
          rw [z hm, z hm', norm_zero]; ring
      have e3 := phi_eq_toX2 (PF.five β q0) i
      have e4 : ((PF.five β q0).phi i : H2Space (refA ν β)).1 =
          R10.toLpOU (refA ν β) (fun x => ((PF.five β q0).phiU i x : ℂ)) := by rw [e3]; rfl
      have e5 : ((PF.five β q0).phi i : H2Space (refA ν β)).2 =
          R10.toLpOU (refA ν β) (fun x => ((PF.five β q0).phiV i x : ℂ)) := by rw [e3]; rfl
      rw [e4, e5, mul_add, hsm, hsm] at h5
      rw [← n3, ← n4]
      rw [show (fun x => (fu β x : ℂ)) = fun x => ((G.g i β * (PF.five β q0).phiU i x : ℝ) : ℂ) from
        funext fun x => by rw [eu β q0], show (fun x => (fv β x : ℂ)) =
          fun x => ((G.g i β * (PF.five β q0).phiV i x : ℝ) : ℂ) from funext fun x => by rw [ev β q0]]
      exact h5
    have s1 : (∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fu β x ^ 2) =
        (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * fu β x ^ 2) - ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fu β x ^ 2 := by
      rw [← integral_sub i1 i3]
      exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ - _; ring)
    have s2 : (∫ x in Ioi (0 : ℝ), (ouW (refA ν β₀) x - ouW (refA ν β) x) * fv β x ^ 2) =
        (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * fv β x ^ 2) - ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * fv β x ^ 2 := by
      rw [← integral_sub i2 i4]
      exact integral_congr_ae (Eventually.of_forall fun x => by show _ = _ - _; ring)
    rw [e1, e2, n1, n2, s1, s2]
    linarith
  have dR := ((g1.add g2).const_add 1).congr_of_eventuallyEq hFe
  have huniq := dF.unique dR
  -- the statement
  have hφ : G.phi i h₀ = W β₀ := by rw [hW]; rfl
  have hφ' : dom0Incl ha₀ (G.phiDot i h₀) = ((β₀ : ℝ) : ℂ) • dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀) := by
    unfold SmoothModes.phiDot; rw [map_smul]
  rw [hφ, hφ']
  unfold hip
  show (inner ℂ (W β₀).1 (((β₀ : ℝ) : ℂ) • (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀)).1) +
    inner ℂ (W β₀).2 (((β₀ : ℝ) : ℂ) • (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀)).2)).re = _
  rw [inner_smul_right, inner_smul_right, ← mul_add, Complex.re_ofReal_mul, Complex.add_re]
  have i5 : IntegrableOn (fun x => ouW (refA ν β₀) x * (x ^ 2 * fu β₀ x ^ 2)) (Ioi 0) := by
    obtain ⟨⟨c1, r1⟩, -⟩ := henv.self_of_nhds
    have := (sq_int ha₀ (g := fun x => x * fu β₀ x) (A := |B| * A') (k := 2)
      (continuousOn_id.mul c1) fun x hx => by
        rw [abs_mul, abs_of_pos hx, pow_succ]
        have h6 : x ≤ 1 + x := by linarith
        calc x * |fu β₀ x| ≤ (1 + x) * (|B| * A' * (1 + x) ^ 1) :=
              mul_le_mul h6 (r1 x hx) (abs_nonneg _) (by linarith)
          _ = _ := by ring).1
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show ouW (refA ν β₀) x * (x * fu β₀ x) ^ 2 = _
    ring
  have i6 : IntegrableOn (fun x => ouW (refA ν β₀) x * (x ^ 2 * fv β₀ x ^ 2)) (Ioi 0) := by
    obtain ⟨-, c1, r1⟩ := henv.self_of_nhds
    have := (sq_int ha₀ (g := fun x => x * fv β₀ x) (A := |B| * A') (k := 2)
      (continuousOn_id.mul c1) fun x hx => by
        rw [abs_mul, abs_of_pos hx, pow_succ]
        have h6 : x ≤ 1 + x := by linarith
        calc x * |fv β₀ x| ≤ (1 + x) * (|B| * A' * (1 + x) ^ 1) :=
              mul_le_mul h6 (r1 x hx) (abs_nonneg _) (by linarith)
          _ = _ := by ring).1
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show ouW (refA ν β₀) x * (x * fv β₀ x) ^ 2 = _
    ring
  have e6 : (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 *
      ((G.g i β₀ * (PF.five β₀ h₀).phiU i x) ^ 2 + (G.g i β₀ * (PF.five β₀ h₀).phiV i x) ^ 2))) =
      (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * fu β₀ x ^ 2)) +
        ∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 * fv β₀ x ^ 2) := by
    rw [← integral_add i5 i6]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = ouW (refA ν β₀) x * (x ^ 2 * fu β₀ x ^ 2) + ouW (refA ν β₀) x * (x ^ 2 * fv β₀ x ^ 2)
    rw [eu β₀ h₀, ev β₀ h₀]; ring
  rw [e6]
  linear_combination (β₀ / 2) * huniq

lemma hip_add_smul {a : ℝ} (U V V' : H2Space a) (c : ℂ) : hip U (V + c • V') = hip U V + c * hip U V' := by
  unfold hip
  show inner ℂ U.1 (V.1 + c • V'.1) + inner ℂ U.2 (V.2 + c • V'.2) = _
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- **The connection coefficient in the Hilbert normalization** (weak and fast mode): `γ_i = ψ_i(φ̇_i)` is real
and `γ_i = (ȧ/4)‖xφ_i‖² − Re⟨φ_i, S_i𝓛̇φ_i⟩`. -/
theorem SmoothModes.gam_formula (h : IsNamed PF lam) (G : SmoothModes PF lam) {i : ModeIdx}
    (hG : ∀ β (hβ : βmin ≤ β), G.g i β ^ 2 * (‖((PF.five β hβ).phi i : H2Space (refA ν β)).1‖ ^ 2 +
      ‖((PF.five β hβ).phi i : H2Space (refA ν β)).2‖ ^ 2) = 1) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → (G.gam i h₀).im = 0 ∧
      (G.gam i h₀).re = β₀ * deriv (refA ν) β₀ / 4 * (∫ x in Ioi (0 : ℝ), ouW (refA ν β₀) x * (x ^ 2 *
          ((G.g i β₀ * (PF.five β₀ h₀).phiU i x) ^ 2 + (G.g i β₀ * (PF.five β₀ h₀).phiV i x) ^ 2))) -
        (hip (G.phi i h₀) (G.redS i h₀ (opDot (PF.coupled β₀ h₀) (G.phiD i h₀)))).re := by
  obtain ⟨β₁, hβ₁, h1⟩ := SmoothModes.norm_deriv h G hG
  obtain ⟨β₂, -, h2⟩ := SmoothModes.deriv_formulas h G
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), fun β₀ h₀ hβ₀ => ?_⟩
  simp only [max_lt_iff] at hβ₀
  have hb : G.βs < β₀ := hβ₁.trans_lt hβ₀.1
  have ha₀ := (PF.coupled β₀ h₀).ha
  constructor
  · -- `γ` is real
    have hreal : ∀ᶠ β in 𝓝 β₀, (G.psi i h₀ (dom0Incl ha₀ (G.Φ i β₀ h₀ β))).im = 0 := by
      filter_upwards [G.Φ_rep i β₀ h₀ hb, lt_mem_nhds hb] with β q r
      have hβ : βmin ≤ β := G.hβs.trans (le_of_lt r)
      rw [q hβ, map_smul, G.psi_eq i h₀ hb]
      unfold colIn
      rw [psi_toX2_real, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    have d1 : HasDerivAt (fun β => G.psi i h₀ (dom0Incl ha₀ (G.Φ i β₀ h₀ β)))
        (G.psi i h₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀))) β₀ :=
      hasDerivAt_clm_const (T := G.psi i h₀) (hasDerivAt_clm_const (T := dom0Incl ha₀) (G.hasDerivAt_Φ i h₀ hb))
    have d2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt β₀ d1
    have d3 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (G.psi i h₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β₀))).im β₀ :=
      d2.congr_of_eventuallyEq (hreal.mono fun β q => q.symm)
    have e1 := d3.unique (hasDerivAt_const β₀ (0 : ℝ))
    unfold SmoothModes.gam SmoothModes.phiDot
    rw [map_smul, map_smul, smul_eq_mul, Complex.im_ofReal_mul, e1, mul_zero]
  · have k1 := h1 β₀ h₀ hβ₀.1
    have k2 := (h2 β₀ h₀ hβ₀.2 i).2
    rw [k2, hip_add_smul] at k1
    have k3 : hip (G.phi i h₀) (G.phi i h₀) = 1 := by
      have h5 := hG β₀ h₀
      unfold hip
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, G.phi_eq i h₀ hb]
      show ((‖(G.g i β₀ : ℂ) • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)).1‖ : ℝ) : ℂ) ^ 2 +
        ((‖(G.g i β₀ : ℂ) • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)).2‖ : ℝ) : ℂ) ^ 2 = 1
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h6 : (|G.g i β₀| * ‖((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)).1‖) ^ 2 +
          (|G.g i β₀| * ‖((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)).2‖) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, sq_abs, ← mul_add]; exact h5
      exact_mod_cast h6
    rw [k3, mul_one, Complex.add_re] at k1
    linarith

end Gauge

end ThermoBlowup.Exact
