/-
Copyright (c) 2026. All rights reserved.

# Norms with a moving Gaussian weight are `C¹`

* `toLpOU_continuousAt`: continuity in `L²(e^{−bx²/2}dx)` of families with a growth envelope
  `A(1 + x)^ke^{bx²/8}`;
* **`weighted_norm_C1`**: if `β ↦ f_β` is `C¹` in `L²(e^{−a₀x²/2}dx)` near `β₀`, polynomially bounded
  uniformly and pointwise continuous in `β`, and `a(β)` is `C¹` with `a(β₀) = a₀`, then
  `β ↦ ∫_0^∞|f_β|²e^{−a(β)x²/2}dx` is `C¹` near `β₀` (the normalizations in Lemma `rc9:reg`).
-/
import ThermoBlowup.RegPin

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- Square integrability from the envelope `A(1 + x)^ke^{bx²/8}`. -/
lemma memLp_of_envelope {b : ℝ} (hb : 0 < b) {A : ℝ} {k : ℕ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0))
    (hbd : ∀ x, 0 < x → ‖f x‖ ≤ A * (1 + x) ^ k * Real.exp (b * x ^ 2 / 8)) :
    MemLp f 2 (ouMeasure b) ∧ Integrable (fun x => (A * (1 + |x|) ^ k * Real.exp (b * x ^ 2 / 8)) ^ 2)
      (ouMeasure b) := by
  have hm : AEStronglyMeasurable f (ouMeasure b) :=
    (hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.mono_ac (ouMeasure_ac' b)
  have hg : Integrable (fun x => (A * (1 + |x|) ^ k * Real.exp (b * x ^ 2 / 8)) ^ 2) (ouMeasure b) := by
    have hb2 : 0 < b / 2 := by linarith
    have := isFiniteMeasure_ouMeasure hb2
    have h1 : MemLp (fun x : ℝ => A * (1 + |x|) ^ k) 2 (ouMeasure (b / 2)) :=
      memLp_of_poly_growth hb2 (by fun_prop) (C := |A|) (k := k) fun x hx => by
        rw [abs_of_pos hx, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + x) ^ k)]
    have h2 := h1.integrable_sq
    refine integrable_ouMeasure_of_integrableOn ?_
    have h3 : IntegrableOn (fun x => ouW (b / 2) x * (A * (1 + |x|) ^ k) ^ 2) (Ioi 0) := by
      have h4 := h2
      unfold ouMeasure at h4
      rw [integrable_withDensity_iff (measurable_ouDensity (b / 2))
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h4
      refine h4.congr (ae_of_all _ fun x => ?_)
      show (A * (1 + |x|) ^ k) ^ 2 * (ENNReal.ofReal (ouW (b / 2) x)).toReal = _
      rw [ENNReal.toReal_ofReal (ouW_pos _ x).le]; ring
    refine h3.congr (ae_of_all _ fun x => ?_)
    show ouW (b / 2) x * (A * (1 + |x|) ^ k) ^ 2 =
      ouW b x * (A * (1 + |x|) ^ k * Real.exp (b * x ^ 2 / 8)) ^ 2
    have e : ouW (b / 2) x = ouW b x * Real.exp (b * x ^ 2 / 8) ^ 2 := by
      unfold ouW
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ?_, hg⟩
  refine Integrable.mono' hg (hm.norm.pow 2) ((ae_pos_ouMeasure b).mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h5 := hbd x hx
  rw [abs_of_pos hx]
  exact pow_le_pow_left₀ (norm_nonneg _) h5 2

/-- **Continuity in the Gaussian space** of a pointwise continuous family with the envelope
`A(1 + x)^ke^{bx²/8}`. -/
theorem toLpOU_continuousAt {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ → ℂ} {β δ A : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hF : ∀ t ∈ ball β δ, ContinuousOn (F t) (Ici 0))
    (hbd : ∀ t ∈ ball β δ, ∀ x, 0 < x → ‖F t x‖ ≤ A * (1 + x) ^ k * Real.exp (b * x ^ 2 / 8))
    (hc : ∀ x, 0 < x → ContinuousAt (fun t => F t x) β) :
    ContinuousAt (fun t => R10.toLpOU b (F t)) β := by
  classical
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hbd β (mem_ball_self hδ) 1 one_pos)
    have h2 : 0 < (1 + 1 : ℝ) ^ k * Real.exp (b * 1 ^ 2 / 8) := by positivity
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℂ, G = fun t x => if t ∈ ball β δ ∧ 0 < x then F t x else 0 := ⟨_, rfl⟩
  have hmem : ∀ t, MemLp (G t) 2 (ouMeasure b) := by
    intro t
    by_cases ht : t ∈ ball β δ
    · refine (memLp_congr_ae ((ae_pos_ouMeasure b).mono fun x hx => ?_)).mpr
        (memLp_of_envelope hb (hF t ht) (hbd t ht)).1
      rw [hG]; exact ite_eq_left ⟨ht, hx⟩
    · have e : G t = fun _ => 0 := by
        funext x; rw [hG]; exact ite_eq_right fun h => ht h.1
      rw [e]; exact MemLp.zero
  have key := lp_continuousAt_of_dominated (μ := ouMeasure b) (G := G)
    (g := fun x => A * (1 + |x|) ^ k * Real.exp (b * x ^ 2 / 8)) (β₀ := β) hδ hmem (fun x => ?_)
    (fun x t ht => ?_) (memLp_of_envelope hb (hF β (mem_ball_self hδ)) (hbd β (mem_ball_self hδ))).2
  · refine key.congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with t ht
    rw [R10.toLpOU_eq_of_memLp (memLp_of_envelope hb (hF t ht) (hbd t ht)).1]
    refine (MemLp.toLp_eq_toLp_iff _ _).mpr ((ae_pos_ouMeasure b).mono fun x hx => ?_)
    rw [hG]; exact ite_eq_left ⟨ht, hx⟩
  · rw [hG]
    by_cases hx : 0 < x
    · refine (hc x hx).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with t ht
      exact (ite_eq_left ⟨ht, hx⟩).symm
    · have e : (fun t => (if t ∈ ball β δ ∧ 0 < x then F t x else 0)) = fun _ => 0 := by
        funext t; exact ite_eq_right fun h => hx h.2
      show ContinuousAt (fun t => (if t ∈ ball β δ ∧ 0 < x then F t x else 0)) β
      rw [e]; exact continuousAt_const
  · rw [hG]
    show ‖(if t ∈ ball β δ ∧ 0 < x then F t x else 0)‖ ≤ _
    split_ifs with h
    · rw [abs_of_pos h.2]; exact hbd t ht x h.2
    · rw [norm_zero]; positivity

/-- The real part of the inner product of two classes. -/
lemma re_inner_toLpOU {b : ℝ} {f g : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure b))
    (hg : MemLp g 2 (ouMeasure b)) :
    (inner ℂ (R10.toLpOU b f) (R10.toLpOU b g)).re =
      ∫ x in Ioi 0, ouW b x * (inner ℂ (f x) (g x)).re := by
  rw [L2.inner_def]
  have e : ∫ x, inner ℂ ((R10.toLpOU b f : ℝ → ℂ) x) ((R10.toLpOU b g : ℝ → ℂ) x) ∂(ouMeasure b) =
      ∫ x, inner ℂ (f x) (g x) ∂(ouMeasure b) := by
    refine integral_congr_ae ?_
    filter_upwards [R10.toLpOU_coeFn_of_memLp hf, R10.toLpOU_coeFn_of_memLp hg] with x h1 h2
    rw [h1, h2]
  rw [e]
  have hi : Integrable (fun x => inner ℂ (f x) (g x)) (ouMeasure b) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (R10.toLpOU b f) (R10.toLpOU b g)).congr ?_
    filter_upwards [R10.toLpOU_coeFn_of_memLp hf, R10.toLpOU_coeFn_of_memLp hg] with x h1 h2
    rw [h1, h2]
  have h1 := Complex.reCLM.integral_comp_comm hi
  have h2 : Complex.reCLM (∫ x, inner ℂ (f x) (g x) ∂(ouMeasure b)) =
      (∫ x, inner ℂ (f x) (g x) ∂(ouMeasure b)).re := rfl
  rw [← h2, ← h1, integral_ouMeasure_real]
  rfl

/-- The derivative of a pairing with a factor that vanishes at the point. -/
lemma hasDerivAt_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W Z : ℝ → H}
    {W' : H} {β : ℝ} (hW : HasDerivAt W W' β) (hZ : ContinuousAt Z β) :
    HasDerivAt (fun t => (inner ℂ (W t - W β) (Z t)).re) (inner ℂ W' (Z β)).re β := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hasDerivAt_iff_tendsto_slope.mp hW
  have h2 : Tendsto (fun t => (inner ℂ (slope W β t) (Z t)).re) (𝓝[≠] β)
      (𝓝 (inner ℂ W' (Z β)).re) :=
    (Complex.continuous_re.tendsto _).comp (h1.inner (hZ.tendsto.mono_left nhdsWithin_le_nhds))
  refine h2.congr fun t => ?_
  rw [slope_def_module, slope_def_module, sub_self, inner_zero_left, Complex.zero_re, sub_zero]
  have e : inner ℂ ((t - β)⁻¹ • (W t - W β)) (Z t) =
      (((t - β)⁻¹ : ℝ) : ℂ) * inner ℂ (W t - W β) (Z t) := by
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
  rw [e, Complex.re_ofReal_mul, smul_eq_mul]

/-- The Gaussian integral of a fixed polynomially bounded density as a function of the weight. -/
lemma gauss_weight_hasDerivAt {f : ℝ → ℂ} {A : ℝ} {k : ℕ} (hf : ContinuousOn f (Ici 0))
    (hbd : ∀ x, 0 < x → ‖f x‖ ≤ A * (1 + x) ^ k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => ∫ x in Ioi 0, ouW s x * ‖f x‖ ^ 2)
      (∫ x in Ioi 0, -(x ^ 2 / 2) * (ouW r x * ‖f x‖ ^ 2)) r := by
  have hr2 : 0 < r / 2 := by linarith
  have := isFiniteMeasure_ouMeasure hr2
  have hfm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (volume.restrict (Ioi 0)) :=
    ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).norm.pow 2
  have hwm : ∀ s : ℝ, Continuous (ouW s) := fun s => by unfold ouW; fun_prop
  -- polynomial moments against the weaker weight
  have hint : ∀ m : ℕ, IntegrableOn (fun x => ouW (r / 2) x * (|A| * (1 + x) ^ m)) (Ioi 0) := by
    intro m
    have h1 : MemLp (fun x : ℝ => |A| * (1 + x) ^ m) 2 (ouMeasure (r / 2)) :=
      memLp_of_poly_growth hr2 (by fun_prop) (C := |A|) (k := m) fun x hx => by
        rw [abs_mul, abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + x) ^ m)]
    exact integrableOn_ouW_mul hr2 (h1.integrable one_le_two)
  have hsq : ∀ x, 0 < x → ‖f x‖ ^ 2 ≤ |A| * (|A| * (1 + x) ^ (2 * k)) := by
    intro x hx
    have h1 : ‖f x‖ ≤ |A| * (1 + x) ^ k := (hbd x hx).trans
      (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    calc ‖f x‖ ^ 2 ≤ (|A| * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = |A| * (|A| * (1 + x) ^ (2 * k)) := by ring
  have hmono : ∀ s ∈ ball r (r / 2), ∀ x : ℝ, ouW s x ≤ ouW (r / 2) x := by
    intro s hs x
    rw [mem_ball, Real.dist_eq] at hs
    have h1 := (abs_lt.mp hs).1
    unfold ouW
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (show r / 2 ≤ s by linarith) (sq_nonneg x)
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun s x => ouW s x * ‖f x‖ ^ 2) (F' := fun s x => -(x ^ 2 / 2) * (ouW s x * ‖f x‖ ^ 2))
    (x₀ := r) (s := ball r (r / 2)) (bound := fun x => |A| * (ouW (r / 2) x * (|A| * (1 + x) ^ (2 * k + 2))))
    (ball_mem_nhds r hr2) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s => (hwm s).aestronglyMeasurable.mul hfm
  · refine Integrable.mono' ((hint (2 * k)).const_mul |A|) ((hwm r).aestronglyMeasurable.mul hfm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hw := ouW_pos r x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ouW r x * ‖f x‖ ^ 2 ≤ ouW (r / 2) x * (|A| * (|A| * (1 + x) ^ (2 * k))) :=
          mul_le_mul (hmono r (mem_ball_self hr2) x) (hsq x hx0) (by positivity) (ouW_pos _ _).le
      _ = |A| * (ouW (r / 2) x * (|A| * (1 + x) ^ (2 * k))) := by ring
  · exact ((by fun_prop : Continuous fun x : ℝ => -(x ^ 2 / 2)).aestronglyMeasurable).mul
      ((hwm r).aestronglyMeasurable.mul hfm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx0 : (0 : ℝ) < x := hx
    have hw := ouW_pos s x
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 2),
      abs_of_nonneg (by positivity)]
    have h1 : x ^ 2 / 2 ≤ (1 + x) ^ 2 := by nlinarith
    calc x ^ 2 / 2 * (ouW s x * ‖f x‖ ^ 2) ≤
          (1 + x) ^ 2 * (ouW (r / 2) x * (|A| * (|A| * (1 + x) ^ (2 * k)))) :=
          mul_le_mul h1 (mul_le_mul (hmono s hs x) (hsq x hx0) (by positivity) (ouW_pos _ _).le)
            (by positivity) (by positivity)
      _ = |A| * (ouW (r / 2) x * (|A| * (1 + x) ^ (2 * k + 2))) := by ring
  · exact (hint (2 * k + 2)).const_mul |A|
  · filter_upwards with x s _
    have h1 : HasDerivAt (fun s : ℝ => ouW s x) (ouW s x * (-(x ^ 2 / 2))) s := by
      unfold ouW
      have h2 : HasDerivAt (fun s : ℝ => -(s * x ^ 2 / 2)) (-(x ^ 2 / 2)) s := by
        exact ((((hasDerivAt_id s).mul_const (x ^ 2)).div_const 2).neg).congr_deriv (by ring)
      exact h2.exp
    exact (h1.mul_const (‖f x‖ ^ 2)).congr_deriv (by ring)

set_option maxHeartbeats 1000000 in
/-- **Norms with a moving Gaussian weight are `C¹`**: let `β ↦ W_β = [f_β]` be `C¹` near `β₀` in
`L²(e^{−a₀x²/2}dx)`, with `|f_β| ≤ A(1 + x)^k` uniformly and `β ↦ f_β(x)` continuous for every `x > 0`, and
let `a(β)` be `C¹` near `β₀` with `a(β₀) = a₀`. Then `β ↦ ∫_0^∞|f_β|²e^{−a(β)x²/2}dx` is `C¹` near `β₀`. -/
theorem weighted_norm_C1 {a₀ : ℝ} (ha₀ : 0 < a₀) {a : ℝ → ℝ} {β₀ : ℝ} (ha : ContDiffAt ℝ 1 a β₀)
    (haβ : a β₀ = a₀) {W : ℝ → Lp ℂ 2 (ouMeasure a₀)} (hW : ContDiffAt ℝ 1 W β₀) {f : ℝ → ℝ → ℂ}
    {A : ℝ} {k : ℕ}
    (hf : ∀ᶠ β in 𝓝 β₀, W β = R10.toLpOU a₀ (f β) ∧ ContinuousOn (f β) (Ici 0) ∧
      (∀ x, 0 < x → ‖f β x‖ ≤ A * (1 + x) ^ k) ∧ ∀ x, 0 < x → ContinuousAt (fun t => f t x) β) :
    ContDiffAt ℝ 1 (fun β => ∫ x in Ioi 0, ouW (a β) x * ‖f β x‖ ^ 2) β₀ := by
  have ha' := eventually_of_contDiffAt_one ha
  have hW' := eventually_of_contDiffAt_one hW
  have hac : ∀ᶠ β in 𝓝 β₀, |a β - a₀| < a₀ / 8 := by
    have h1 : ContinuousAt (fun β => |a β - a₀|) β₀ := (ha.continuousAt.sub continuousAt_const).abs
    refine h1.eventually (gt_mem_nhds ?_)
    show |a β₀ - a₀| < a₀ / 8
    rw [haβ, sub_self, abs_zero]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hac).and (ha'.and hW'))
  -- the relative weights
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ → ℝ → ℝ, w = fun c t x => Real.exp (-((a t - a₀) * x ^ 2 / c)) :=
    ⟨_, rfl⟩
  have hwb : ∀ c : ℝ, 2 ≤ c → ∀ t ∈ ball β₀ δ, ∀ x, w c t x ≤ Real.exp (a₀ * x ^ 2 / 8) := by
    intro c hc t ht x
    rw [hw]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (hball t ht).1.2
    have h2 : -((a t - a₀) * x ^ 2 / c) ≤ |a t - a₀| * x ^ 2 / c := by
      rw [← neg_div, ← neg_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg x))
        (by linarith)
    have h3 : |a t - a₀| * x ^ 2 / c ≤ a₀ / 8 * x ^ 2 / c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le (sq_nonneg x)) (by linarith)
    have h4 : a₀ / 8 * x ^ 2 / c ≤ a₀ / 8 * x ^ 2 :=
      div_le_self (by positivity) (by linarith)
    calc _ ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ _ := h4
      _ = a₀ * x ^ 2 / 8 := by ring
  have hw0 : ∀ c t x, 0 < w c t x := fun c t x => by rw [hw]; exact Real.exp_pos _
  have hwx : ∀ c t, Continuous (w c t) := fun c t => by rw [hw]; fun_prop
  have hwt : ∀ c, ∀ β ∈ ball β₀ δ, ∀ x, ContinuousAt (fun t => w c t x) β := by
    intro c β hβ x
    have h1 : ContinuousAt a β := (hball β hβ).2.1.1.continuousAt
    rw [hw]
    exact Real.continuous_exp.continuousAt.comp
      (((((h1.sub continuousAt_const).mul continuousAt_const)).div_const c).neg)
  have hwW : ∀ t x, ouW a₀ x * w 2 t x = ouW (a t) x := by
    intro t x
    rw [hw]; unfold ouW
    rw [← Real.exp_add]; congr 1; ring
  -- envelopes for products with polynomially bounded functions
  have henv : ∀ (c : ℝ), 2 ≤ c → ∀ t ∈ ball β₀ δ, ∀ {g : ℝ → ℂ} {B : ℝ} {m : ℕ},
      (∀ x, 0 < x → ‖g x‖ ≤ B * (1 + x) ^ m) → ∀ x, 0 < x →
      ‖(w c t x : ℂ) * g x‖ ≤ B * (1 + x) ^ m * Real.exp (a₀ * x ^ 2 / 8) := by
    intro c hc t ht g B m hg x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 c t x), mul_comm]
    exact mul_le_mul (hg x hx) (hwb c hc t ht x) (hw0 c t x).le ((norm_nonneg _).trans (hg x hx))
  have hcont2 : ∀ (c : ℝ) (t : ℝ) {g : ℝ → ℂ}, ContinuousOn g (Ici 0) →
      ContinuousOn (fun x => (w c t x : ℂ) * g x) (Ici 0) := fun c t g hg =>
    (Complex.continuous_ofReal.comp (hwx c t)).continuousOn.mul hg
  -- the class `Z_t = [w_tf_t]`
  have hZc : ∀ β ∈ ball β₀ δ,
      ContinuousAt (fun t => R10.toLpOU a₀ (fun x => (w 2 t x : ℂ) * f t x)) β := by
    intro β hβ
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball β hβ
    refine toLpOU_continuousAt ha₀ hε (A := A) (k := k) (fun t ht => hcont2 2 t (hball t (hsub ht)).1.1.2.1)
      (fun t ht => henv 2 le_rfl t (hsub ht) (hball t (hsub ht)).1.1.2.2.1) fun x hx => ?_
    exact (Complex.continuous_ofReal.continuousAt.comp (hwt 2 β hβ x)).mul ((hball β hβ).1.1.2.2.2 x hx)
  have hYc : ∀ β ∈ ball β₀ δ,
      ContinuousAt (fun t => R10.toLpOU a₀ (fun x => (w 2 t x : ℂ) * f β x)) β := by
    intro β hβ
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball β hβ
    refine toLpOU_continuousAt ha₀ hε (A := A) (k := k) (fun t ht => hcont2 2 t (hball β hβ).1.1.2.1)
      (fun t ht => henv 2 le_rfl t (hsub ht) (hball β hβ).1.1.2.2.1) fun x hx => ?_
    exact (Complex.continuous_ofReal.continuousAt.comp (hwt 2 β hβ x)).mul continuousAt_const
  have hmem : ∀ β ∈ ball β₀ δ, MemLp (f β) 2 (ouMeasure a₀) := fun β hβ =>
    (memLp_of_envelope ha₀ (A := A) (k := k) (hball β hβ).1.1.2.1 fun x hx => by
      have h1 := (hball β hβ).1.1.2.2.1 x hx
      have h2 : 1 ≤ Real.exp (a₀ * x ^ 2 / 8) := Real.one_le_exp (by positivity)
      exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) h2)).1
  have hmemZ : ∀ β ∈ ball β₀ δ, ∀ t ∈ ball β₀ δ,
      MemLp (fun x => (w 2 t x : ℂ) * f β x) 2 (ouMeasure a₀) := fun β hβ t ht =>
    (memLp_of_envelope ha₀ (hcont2 2 t (hball β hβ).1.1.2.1)
      (henv 2 le_rfl t ht (hball β hβ).1.1.2.2.1)).1
  -- the inner products
  have hin : ∀ β ∈ ball β₀ δ, ∀ s ∈ ball β₀ δ, ∀ t ∈ ball β₀ δ,
      (inner ℂ (W β) (R10.toLpOU a₀ (fun x => (w 2 t x : ℂ) * f s x))).re =
        ∫ x in Ioi 0, ouW (a t) x * (inner ℂ (f β x) (f s x)).re := by
    intro β hβ s hs t ht
    rw [(hball β hβ).1.1.1, re_inner_toLpOU (hmem β hβ) (hmemZ s hs t ht)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show ouW a₀ x * (inner ℂ (f β x) ((w 2 t x : ℂ) * f s x)).re = _
    have e : inner ℂ (f β x) ((w 2 t x : ℂ) * f s x) = (w 2 t x : ℂ) * inner ℂ (f β x) (f s x) := by
      rw [← smul_eq_mul, inner_smul_right]
    rw [e, Complex.re_ofReal_mul, ← mul_assoc, hwW]
  have hself : ∀ z : ℂ, (inner ℂ z z).re = ‖z‖ ^ 2 := fun z => by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) z
    exact this
  have hsymm : ∀ z z' : ℂ, (inner ℂ z z').re = (inner ℂ z' z).re := fun z z' => by
    rw [← inner_conj_symm z z', Complex.conj_re]
  -- the derivative
  have hder : ∀ β ∈ ball β₀ δ, HasDerivAt (fun β => ∫ x in Ioi 0, ouW (a β) x * ‖f β x‖ ^ 2)
      (2 * (inner ℂ (deriv W β) (R10.toLpOU a₀ (fun x => (w 2 β x : ℂ) * f β x))).re +
        (∫ x in Ioi 0, -(x ^ 2 / 2) * (ouW (a β) x * ‖f β x‖ ^ 2)) * deriv a β) β := by
    intro β hβ
    have haβ0 : 0 < a β := by
      have := (abs_lt.mp (hball β hβ).1.2).1; linarith
    have d1 := hasDerivAt_pairing (hball β hβ).2.2.1 (hZc β hβ)
    have d2 := hasDerivAt_pairing (hball β hβ).2.2.1 (hYc β hβ)
    have d3 : HasDerivAt (fun t => ∫ x in Ioi 0, ouW (a t) x * ‖f β x‖ ^ 2)
        ((∫ x in Ioi 0, -(x ^ 2 / 2) * (ouW (a β) x * ‖f β x‖ ^ 2)) * deriv a β) β :=
      (gauss_weight_hasDerivAt (hball β hβ).1.1.2.1 (hball β hβ).1.1.2.2.1 haβ0).comp β
        (hball β hβ).2.1.1
    refine (((d1.add d2).add d3).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
    show _ = (inner ℂ (W t - W β) (R10.toLpOU a₀ (fun x => (w 2 t x : ℂ) * f t x))).re +
      (inner ℂ (W t - W β) (R10.toLpOU a₀ (fun x => (w 2 t x : ℂ) * f β x))).re +
      ∫ x in Ioi 0, ouW (a t) x * ‖f β x‖ ^ 2
    rw [inner_sub_left, inner_sub_left, Complex.sub_re, Complex.sub_re, hin t ht t ht t ht,
      hin β hβ t ht t ht, hin t ht β hβ t ht, hin β hβ β hβ t ht]
    simp only [hself]
    have e : (∫ x in Ioi 0, ouW (a t) x * (inner ℂ (f β x) (f t x)).re) =
        ∫ x in Ioi 0, ouW (a t) x * (inner ℂ (f t x) (f β x)).re :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        show ouW (a t) x * _ = ouW (a t) x * _
        rw [hsymm]
    rw [e]; ring
  -- its continuity
  have hdc : ∀ β ∈ ball β₀ δ, ContinuousAt (fun β =>
      2 * (inner ℂ (deriv W β) (R10.toLpOU a₀ (fun x => (w 2 β x : ℂ) * f β x))).re +
        (∫ x in Ioi 0, -(x ^ 2 / 2) * (ouW (a β) x * ‖f β x‖ ^ 2)) * deriv a β) β := by
    intro β hβ
    have c1 : ContinuousAt (fun β =>
        (inner ℂ (deriv W β) (R10.toLpOU a₀ (fun x => (w 2 β x : ℂ) * f β x))).re) β :=
      Complex.continuous_re.continuousAt.comp ((hball β hβ).2.2.2.inner (hZc β hβ))
    -- the second moment as a norm in the fixed space
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball β hβ
    have hx1 : ∀ t ∈ ball β₀ δ, ∀ x : ℝ, 0 < x → ‖(x : ℂ) * f t x‖ ≤ A * (1 + x) ^ (k + 1) := by
      intro t ht x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      have h1 := (hball t ht).1.1.2.2.1 x hx
      calc x * ‖f t x‖ ≤ (1 + x) * (A * (1 + x) ^ k) :=
            mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
        _ = A * (1 + x) ^ (k + 1) := by ring
    have hc1 : ∀ t ∈ ball β₀ δ, ContinuousOn (fun x : ℝ => (x : ℂ) * f t x) (Ici 0) := fun t ht =>
      (Complex.continuous_ofReal).continuousOn.mul (hball t ht).1.1.2.1
    have c2 : ContinuousAt (fun t => R10.toLpOU a₀ (fun x => (w 4 t x : ℂ) * ((x : ℂ) * f t x))) β := by
      refine toLpOU_continuousAt ha₀ hε (A := A) (k := k + 1)
        (fun t ht => hcont2 4 t (hc1 t (hsub ht)))
        (fun t ht => henv 4 (by norm_num) t (hsub ht) (hx1 t (hsub ht))) fun x hx => ?_
      exact (Complex.continuous_ofReal.continuousAt.comp (hwt 4 β hβ x)).mul
        (continuousAt_const.mul ((hball β hβ).1.1.2.2.2 x hx))
    have c3 : ContinuousAt (fun t => ∫ x in Ioi 0, -(x ^ 2 / 2) * (ouW (a t) x * ‖f t x‖ ^ 2)) β := by
      have c4 : ContinuousAt (fun t => -(1 / 2) *
          ‖R10.toLpOU a₀ (fun x => (w 4 t x : ℂ) * ((x : ℂ) * f t x))‖ ^ 2) β :=
        continuousAt_const.mul (c2.norm.pow 2)
      refine c4.congr ?_
      filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
      have hm4 := (memLp_of_envelope ha₀ (hcont2 4 t (hc1 t ht))
        (henv 4 (by norm_num) t ht (hx1 t ht))).1
      rw [norm_toLpOU_sq hm4, integral_ouMeasure_real, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : (0 : ℝ) < x := hx
      show -(1 / 2) * (ouW a₀ x * ‖(w 4 t x : ℂ) * ((x : ℂ) * f t x)‖ ^ 2) =
        -(x ^ 2 / 2) * (ouW (a t) x * ‖f t x‖ ^ 2)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hw0 4 t x), abs_of_pos hx0, ← hwW t x]
      have e : w 2 t x = w 4 t x ^ 2 := by
        rw [hw]
        show Real.exp _ = Real.exp _ ^ 2
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e]; ring
    exact (continuousAt_const.mul c1).add (c3.mul (hball β hβ).2.1.2)
  have hnb : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (mem_ball_self hδ)
  exact contDiffAt_one_of_eventually (eventually_of_mem hnb hder) (eventually_of_mem hnb hdc)

end ThermoBlowup.Reg
