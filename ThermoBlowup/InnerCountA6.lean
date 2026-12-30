/-
# Track I, Part A6: Holomorphic Hilbert–Schmidt Extension `S_ext` and Lemma `innercountv4:analytic`

Constructs the continued convolution kernel `CKer k s x y` and Birman–Schwinger kernel
`SKer k s (x, y) = w(x) (RKer (s*k) x y + CKer k s x y) w(y)` on the polydisc
`ball 0 deltaS ×ˢ ball 1 deltaS` (`deltaS = min (deltaR / 2) (1 / 128)`), proves:
1. 1D/2D Cauchy remainder estimates and a general `L²(ℝ²)` holomorphy engine from separate
   holomorphy + `L²` domination (`hasFDerivAt_L2R2_of_separately_holomorphic`).
2. Joint holomorphy of `(k, s) ↦ SKerLp k s ∈ L2R2` and `S_ext k s = kerOpLp (SKerLp k s)`
   in operator norm and Hilbert–Schmidt norm (`BasisTrace.IsHS` & `BasisTrace.hsNorm`).
3. Exact agreement `S_ext k (Real.sqrt L) = S_raw k L` for `0 < k.re`, `0 < L`, `(k, √L) ∈ U`.
4. Conjugation symmetry `SKer (conj k) s p = conj (SKer k s p)` for real `s`.
5. Identity 2: `S_ext 0 s = thresholdOp + ((s - 1) / 2) • (innerSL ℂ vL).smulRight uL`.
6. Identity 3: `HasDerivAt (fun k => S_ext k 1) (-((innerSL ℂ vL).smulRight vL)) 0`.
7. Headline theorem **`innercountv4_analytic`** packaging all four assertions of Lemma
   `innercountv4:analytic` (paper lines 4899–4922).
-/
import ThermoBlowup.InnerCountA1
import ThermoBlowup.InnerCountA2
import ThermoBlowup.InnerCountA3
import ThermoBlowup.InnerCountA4
import ThermoBlowup.InnerCountA5
import Mathlib.Analysis.Complex.CauchyIntegral

open scoped ComplexOrder ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
open Complex (slitPlane)
open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup.InnerCount

/-! ### Section 1: 1D & 2D Cauchy Remainder Lemmas and `L²(ℝ²)` Holomorphy Engine -/

/-- 1D Cauchy derivative bound on `ball z₀ (r / 2)` from `‖f‖ ≤ M` on `ball z₀ r`. -/
lemma cauchy_deriv_le {f : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ r))
    (hb : ∀ z ∈ Metric.ball z₀ r, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ Metric.ball z₀ (r / 2)) :
    ‖deriv f z‖ ≤ 2 * M / r := by
  have hsub : Metric.closedBall z (r / 2) ⊆ Metric.ball z₀ r := fun w hw => by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball] at hz
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt hw hz
      _ = r := add_halves r
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hf.diffContOnCl_ball hsub) (fun w hw => hb w (hsub (Metric.sphere_subset_closedBall hw)))
  calc ‖deriv f z‖ ≤ M / (r / 2) := h1
    _ = 2 * M / r := by ring

/-- 1D Cauchy quadratic remainder bound on `ball z₀ (r / 4)`:
`‖f (z₀ + h) - f z₀ - h * deriv f z₀‖ ≤ (8 * M / r ^ 2) * ‖h‖ ^ 2`. -/
lemma cauchy_quad_remainder {f : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ r))
    (hb : ∀ z ∈ Metric.ball z₀ r, ‖f z‖ ≤ M) {h : ℂ} (hh : ‖h‖ < r / 4) :
    ‖f (z₀ + h) - f z₀ - h * deriv f z₀‖ ≤ (8 * M / r ^ 2) * ‖h‖ ^ 2 := by
  have hf' : DifferentiableOn ℂ (deriv f) (Metric.ball z₀ (r / 2)) :=
    (hf.mono (Metric.ball_subset_ball (by linarith))).deriv Metric.isOpen_ball
  have hf'_bd : ∀ z ∈ Metric.ball z₀ (r / 2), ‖deriv f z‖ ≤ 2 * M / r := fun z hz =>
    cauchy_deriv_le hr hf hb hz
  have hf''_bd : ∀ z ∈ Metric.ball z₀ (r / 4), ‖deriv (deriv f) z‖ ≤ 8 * M / r ^ 2 := fun z hz => by
    have h1 := cauchy_deriv_le (half_pos hr) hf' hf'_bd
      (by rwa [show (r / 2) / 2 = r / 4 by ring])
    calc ‖deriv (deriv f) z‖ ≤ 2 * (2 * M / r) / (r / 2) := h1
      _ = 8 * M / r ^ 2 := by field_simp; ring
  have hlip : ∀ z ∈ Metric.ball z₀ (r / 4), ‖deriv f z - deriv f z₀‖ ≤ (8 * M / r ^ 2) * ‖z - z₀‖ := fun z hz => by
    have hdiff : ∀ w ∈ Metric.ball z₀ (r / 4), DifferentiableAt ℂ (deriv f) w := fun w hw =>
      (hf'.mono (Metric.ball_subset_ball (by linarith))).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    have hmvt := (convex_ball z₀ (r / 4)).norm_image_sub_le_of_norm_deriv_le hdiff hf''_bd
      (Metric.mem_ball_self (by positivity)) hz
    exact hmvt
  let g : ℂ → ℂ := fun z => f z - deriv f z₀ * z
  have hsub : Metric.closedBall z₀ ‖h‖ ⊆ Metric.ball z₀ (r / 4) := fun w hw => by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hw; linarith
  have hgd : ∀ w ∈ Metric.closedBall z₀ ‖h‖, DifferentiableAt ℂ g w := fun w hw =>
    ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith) (hsub hw)))).sub
      (differentiableAt_id.const_mul (deriv f z₀)))
  have hg'_bd : ∀ w ∈ Metric.closedBall z₀ ‖h‖, ‖deriv g w‖ ≤ (8 * M / r ^ 2) * ‖h‖ := fun w hw => by
    have hw_ball : w ∈ Metric.ball z₀ (r / 4) := hsub hw
    have hfd : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hw_ball))).hasDerivAt
    have hgd' : HasDerivAt g (deriv f w - deriv f z₀) w := by
      have := hfd.fun_sub ((hasDerivAt_id' w).const_mul (deriv f z₀))
      simpa using this
    rw [hgd'.deriv]
    have hwn : ‖w - z₀‖ ≤ ‖h‖ := by rwa [← dist_eq_norm]
    calc ‖deriv f w - deriv f z₀‖ ≤ (8 * M / r ^ 2) * ‖w - z₀‖ := hlip w hw_ball
      _ ≤ (8 * M / r ^ 2) * ‖h‖ := by gcongr
  have hmvt := (convex_closedBall z₀ ‖h‖).norm_image_sub_le_of_norm_deriv_le hgd hg'_bd
    (Metric.mem_closedBall_self (norm_nonneg h))
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have heq : g (z₀ + h) - g z₀ = f (z₀ + h) - f z₀ - h * deriv f z₀ := by unfold g; ring
  rw [heq, add_sub_cancel_left] at hmvt
  calc ‖f (z₀ + h) - f z₀ - h * deriv f z₀‖ ≤ (8 * M / r ^ 2) * ‖h‖ * ‖h‖ := hmvt
    _ = (8 * M / r ^ 2) * ‖h‖ ^ 2 := by ring

/-- 2D Cauchy quadratic remainder from separate holomorphy and uniform bound `‖F (k, s)‖ ≤ M`
on `ball k₀ r ×ˢ ball s₀ r`: for `‖h‖ < r / 4`,
`‖F (k₀ + h.1, s₀ + h.2) - F (k₀, s₀) - (h.1 * ∂₁ F + h.2 * ∂₂ F)‖ ≤ (20 * M / r ^ 2) * ‖h‖ ^ 2`. -/
lemma cauchy_quad_remainder_2d {F : ℂ → ℂ → ℂ} {k₀ s₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hFk : ∀ s ∈ Metric.ball s₀ r, DifferentiableOn ℂ (fun k => F k s) (Metric.ball k₀ r))
    (hFs : ∀ k ∈ Metric.ball k₀ r, DifferentiableOn ℂ (fun s => F k s) (Metric.ball s₀ r))
    (hb : ∀ k ∈ Metric.ball k₀ r, ∀ s ∈ Metric.ball s₀ r, ‖F k s‖ ≤ M)
    {h : ℂ × ℂ} (hh : ‖h‖ < r / 4) :
    ‖F (k₀ + h.1) (s₀ + h.2) - F k₀ s₀ -
      (h.1 * deriv (fun k => F k s₀) k₀ + h.2 * deriv (fun s => F k₀ s) s₀)‖ ≤
      (20 * M / r ^ 2) * ‖h‖ ^ 2 := by
  have hh1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have hh2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hh1' : ‖h.1‖ < r / 4 := lt_of_le_of_lt hh1 hh
  have hh2' : ‖h.2‖ < r / 4 := lt_of_le_of_lt hh2 hh
  have hk1_mem : k₀ + h.1 ∈ Metric.ball k₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hs0_mem : s₀ ∈ Metric.ball s₀ r := Metric.mem_ball_self hr
  -- Term 1: 1D remainder in `s` at `k₀ + h.1`
  have ht1 : ‖F (k₀ + h.1) (s₀ + h.2) - F (k₀ + h.1) s₀ - h.2 * deriv (fun s => F (k₀ + h.1) s) s₀‖ ≤
      (8 * M / r ^ 2) * ‖h.2‖ ^ 2 :=
    cauchy_quad_remainder hr hM (hFs (k₀ + h.1) hk1_mem) (fun s hs => hb (k₀ + h.1) hk1_mem s hs) hh2'
  -- Term 3: 1D remainder in `k` at `s₀`
  have ht3 : ‖F (k₀ + h.1) s₀ - F k₀ s₀ - h.1 * deriv (fun k => F k s₀) k₀‖ ≤
      (8 * M / r ^ 2) * ‖h.1‖ ^ 2 :=
    cauchy_quad_remainder hr hM (hFk s₀ hs0_mem) (fun k hk => hb k hk s₀ hs0_mem) hh1'
  -- Term 2: `‖deriv (fun s => F (k₀ + h.1) s) s₀ - deriv (fun s => F k₀ s) s₀‖ ≤ (4 * M / r ^ 2) * ‖h.1‖`
  let D : ℂ → ℂ := fun s => F (k₀ + h.1) s - F k₀ s
  have hDd : DifferentiableOn ℂ D (Metric.ball s₀ r) :=
    (hFs (k₀ + h.1) hk1_mem).sub (hFs k₀ (Metric.mem_ball_self hr))
  have hDb : ∀ s ∈ Metric.ball s₀ r, ‖D s‖ ≤ (2 * M / r) * ‖h.1‖ := fun s hs => by
    have hdiff : ∀ k ∈ Metric.ball k₀ (r / 2), DifferentiableAt ℂ (fun k => F k s) k := fun k hk =>
      (hFk s hs).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hk))
    have hdbd : ∀ k ∈ Metric.ball k₀ (r / 2), ‖deriv (fun k => F k s) k‖ ≤ 2 * M / r := fun k hk =>
      cauchy_deriv_le hr (hFk s hs) (fun k' hk' => hb k' hk' s hs) hk
    have hk1_half : k₀ + h.1 ∈ Metric.ball k₀ (r / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hmvt := (convex_ball k₀ (r / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hdbd
      (Metric.mem_ball_self (half_pos hr)) hk1_half
    rwa [add_sub_cancel_left] at hmvt
  have hD'_eq : deriv D s₀ = deriv (fun s => F (k₀ + h.1) s) s₀ - deriv (fun s => F k₀ s) s₀ :=
    deriv_sub ((hFs (k₀ + h.1) hk1_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_mem))
      ((hFs k₀ (Metric.mem_ball_self hr)).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_mem))
  have hD'_bd : ‖deriv (fun s => F (k₀ + h.1) s) s₀ - deriv (fun s => F k₀ s) s₀‖ ≤
      (4 * M / r ^ 2) * ‖h.1‖ := by
    rw [← hD'_eq]
    have h1 := cauchy_deriv_le hr hDd hDb (Metric.mem_ball_self (half_pos hr))
    calc ‖deriv D s₀‖ ≤ 2 * ((2 * M / r) * ‖h.1‖) / r := h1
      _ = (4 * M / r ^ 2) * ‖h.1‖ := by ring
  have ht2 : ‖h.2 * (deriv (fun s => F (k₀ + h.1) s) s₀ - deriv (fun s => F k₀ s) s₀)‖ ≤
      (4 * M / r ^ 2) * ‖h‖ ^ 2 := by
    rw [norm_mul]
    calc ‖h.2‖ * ‖deriv (fun s => F (k₀ + h.1) s) s₀ - deriv (fun s => F k₀ s) s₀‖ ≤
          ‖h.2‖ * ((4 * M / r ^ 2) * ‖h.1‖) := mul_le_mul_of_nonneg_left hD'_bd (norm_nonneg _)
      _ = (4 * M / r ^ 2) * (‖h.1‖ * ‖h.2‖) := by ring
      _ ≤ (4 * M / r ^ 2) * (‖h‖ * ‖h‖) := by gcongr
      _ = (4 * M / r ^ 2) * ‖h‖ ^ 2 := by ring
  set T1 : ℂ := F (k₀ + h.1) (s₀ + h.2) - F (k₀ + h.1) s₀ - h.2 * deriv (fun s => F (k₀ + h.1) s) s₀
  set T2 : ℂ := h.2 * (deriv (fun s => F (k₀ + h.1) s) s₀ - deriv (fun s => F k₀ s) s₀)
  set T3 : ℂ := F (k₀ + h.1) s₀ - F k₀ s₀ - h.1 * deriv (fun k => F k s₀) k₀
  have hsplit : F (k₀ + h.1) (s₀ + h.2) - F k₀ s₀ -
      (h.1 * deriv (fun k => F k s₀) k₀ + h.2 * deriv (fun s => F k₀ s) s₀) = T1 + T2 + T3 := by
    unfold T1 T2 T3; ring
  rw [hsplit]
  have h1sq : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh1 2
  have h2sq : ‖h.2‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh2 2
  have htri : ‖T1 + T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    linarith [norm_add_le T1 T2, norm_add_le (T1 + T2) T3]
  have hM_nn : 0 ≤ 8 * M / r ^ 2 := by positivity
  calc ‖T1 + T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := htri
    _ ≤ (8 * M / r ^ 2) * ‖h.2‖ ^ 2 + (4 * M / r ^ 2) * ‖h‖ ^ 2 + (8 * M / r ^ 2) * ‖h.1‖ ^ 2 :=
          add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ (8 * M / r ^ 2) * ‖h‖ ^ 2 + (4 * M / r ^ 2) * ‖h‖ ^ 2 + (8 * M / r ^ 2) * ‖h‖ ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left h2sq hM_nn
          have hb := mul_le_mul_of_nonneg_left h1sq hM_nn
          linarith
    _ = (20 * M / r ^ 2) * ‖h‖ ^ 2 := by ring

/-- Pointwise limit of difference quotients gives `AEStronglyMeasurable` of `t ↦ deriv (F · t) z₀`. -/
lemma aestronglyMeasurable_deriv_of_holo {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (F z) μ)
    (hholo : ∀ᵐ t ∂μ, DifferentiableAt ℂ (fun z => F z t) z₀) :
    AEStronglyMeasurable (fun t => deriv (fun z => F z t) z₀) μ := by
  let seq : ℕ → α → ℂ := fun n t =>
    (((n : ℂ) + 1) / ((r / 2 : ℝ) : ℂ)) * (F (z₀ + ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) t - F z₀ t)
  have hseq_m : ∀ n : ℕ, AEStronglyMeasurable (seq n) μ := fun n => by
    have hmem : z₀ + ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      have hn1 : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
        have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
        have := Complex.re_le_norm ((n : ℂ) + 1)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      calc r / 2 / ‖(n : ℂ) + 1‖ ≤ r / 2 / 1 := div_le_div_of_nonneg_left (half_pos hr).le one_pos hn1
        _ = r / 2 := div_one _
        _ < r := half_lt_self hr
    exact ((hmeas _ hmem).sub (hmeas z₀ (Metric.mem_ball_self hr))).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq_m ?_
  filter_upwards [hholo] with t ht
  have hd := hasDerivAt_iff_tendsto_slope.mp ht.hasDerivAt
  have hstep : Tendsto (fun n : ℕ => z₀ + ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) atTop (𝓝[≠] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        rw [Complex.ofReal_zero] at h2
        refine h2.congr fun n => ?_
        simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one]
      simpa using tendsto_const_nhds.add h0
    · have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
      simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, div_eq_zero_iff, not_or]
      refine ⟨hr2, ?_⟩
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (hd.comp hstep).congr fun n => ?_
  simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul, seq]
  have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  have hn0 : (n : ℂ) + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  congr 1
  field_simp [hr2, hn0]

/-- Differentiation under a set integral via 1D Cauchy quadratic remainder: if `F z t` is
measurable in `t ∈ S`, holomorphic in `z ∈ ball z₀ r`, and uniformly dominated by `B ∈ L¹(S)`,
then `z ↦ ∫ t in S, F z t` has derivative `∫ t in S, deriv (F · t) z₀` at `z₀`. -/
lemma hasDerivAt_setIntegral_of_holo_bound {S : Set ℝ} (hSm : MeasurableSet S)
    {F : ℂ → ℝ → ℂ} {B : ℝ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hB_int : IntegrableOn B S volume) (hB_nn : ∀ t ∈ S, 0 ≤ B t)
    (hmeas : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (F z) (volume.restrict S))
    (hholo : ∀ t ∈ S, DifferentiableOn ℂ (fun z => F z t) (Metric.ball z₀ r))
    (hbd : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ S, ‖F z t‖ ≤ B t) :
    HasDerivAt (fun z => ∫ t in S, F z t) (∫ t in S, deriv (fun z => F z t) z₀) z₀ := by
  have hF_int : ∀ z ∈ Metric.ball z₀ r, IntegrableOn (F z) S volume := fun z hz =>
    hB_int.mono' (hmeas z hz) (by
      filter_upwards [ae_restrict_mem hSm] with t ht
      exact hbd z hz t ht)
  have hD_meas : AEStronglyMeasurable (fun t => deriv (fun z => F z t) z₀) (volume.restrict S) := by
    refine aestronglyMeasurable_deriv_of_holo hr hmeas ?_
    filter_upwards [ae_restrict_mem hSm] with t ht
    exact (hholo t ht).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hD_int : IntegrableOn (fun t => deriv (fun z => F z t) z₀) S volume := by
    refine (hB_int.const_mul (2 / r)).mono' hD_meas ?_
    filter_upwards [ae_restrict_mem hSm] with t ht
    have h1 := cauchy_deriv_le hr (hholo t ht) (fun z hz => hbd z hz t ht)
      (Metric.mem_ball_self (half_pos hr))
    calc ‖deriv (fun z => F z t) z₀‖ ≤ 2 * B t / r := h1
      _ = (2 / r) * B t := by ring
  have hIB_nn : 0 ≤ ∫ t in S, B t := setIntegral_nonneg hSm hB_nn
  refine hasDerivAt_of_quadratic_remainder (r := r / 4) (C := (8 / r ^ 2) * ∫ t in S, B t)
    (by positivity) (by positivity) fun h hh => ?_
  have hz_mem : z₀ + h ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hi1 := hF_int (z₀ + h) hz_mem
  have hi2 := hF_int z₀ (Metric.mem_ball_self hr)
  have hi3 := hD_int.const_mul h
  have hi12 : IntegrableOn (fun t => F (z₀ + h) t - F z₀ t) S volume := hi1.sub hi2
  rw [smul_eq_mul, ← MeasureTheory.integral_const_mul, ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  have hsub_int : IntegrableOn (fun t => F (z₀ + h) t - F z₀ t - h * deriv (fun z => F z t) z₀) S volume :=
    hi12.sub hi3
  calc ‖∫ t in S, (F (z₀ + h) t - F z₀ t - h * deriv (fun z => F z t) z₀)‖ ≤
        ∫ t in S, ‖F (z₀ + h) t - F z₀ t - h * deriv (fun z => F z t) z₀‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in S, ((8 / r ^ 2) * ‖h‖ ^ 2) * B t := by
          refine setIntegral_mono_on hsub_int.norm (hB_int.const_mul _) hSm fun t ht => ?_
          have hrem := cauchy_quad_remainder hr (hB_nn t ht) (hholo t ht)
            (fun z hz => hbd z hz t ht) hh
          calc ‖F (z₀ + h) t - F z₀ t - h * deriv (fun z => F z t) z₀‖ ≤
                (8 * B t / r ^ 2) * ‖h‖ ^ 2 := hrem
            _ = ((8 / r ^ 2) * ‖h‖ ^ 2) * B t := by ring
    _ = ((8 / r ^ 2) * ∫ t in S, B t) * ‖h‖ ^ 2 := by
          rw [MeasureTheory.integral_const_mul]; ring

/-- Helper: `L²` norm bound from pointwise a.e. domination `‖f p‖ ≤ c * B p`. -/
lemma norm_toLp_le_mul_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {B : α → ℝ} (hf : MemLp f 2 μ) (hB : MemLp B 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ᵐ p ∂μ, ‖f p‖ ≤ c * B p) :
    ‖hf.toLp f‖ ≤ c * ‖hB.toLp B‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have h1 : eLpNorm f 2 μ ≤ eLpNorm (c • B) 2 μ := by
    refine eLpNorm_mono_ae hf.aestronglyMeasurable ?_
    filter_upwards [hle] with p hp
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact hp.trans (le_abs_self _)
  have h2 : eLpNorm (c • B) 2 μ = ‖c‖ₑ * eLpNorm B 2 μ := eLpNorm_const_smul c B 2 μ
  have h3 : ENNReal.toReal (eLpNorm f 2 μ) ≤ ENNReal.toReal (‖c‖ₑ * eLpNorm B 2 μ) :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.eLpNorm_ne_top) (h2 ▸ h1)
  rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg hc] at h3
  exact h3

/-- **2D `L²(ℝ²)` Holomorphy Engine**: if `K k s p` is measurable in `p ∈ ℝ²`, separately
holomorphic in `k ∈ ball k₀ r` and `s ∈ ball s₀ r`, and uniformly dominated by `B ∈ L²(ℝ²)`,
then `KLp : ℂ × ℂ → L2R2` is jointly Fréchet differentiable at `(k₀, s₀)` with exact partial
derivatives `D₁, D₂ ∈ L²(ℝ²)`. -/
theorem hasFDerivAt_L2R2_of_separately_holomorphic
    {K : ℂ → ℂ → ℝ × ℝ → ℂ} {KLp : ℂ × ℂ → L2R2} {B : ℝ × ℝ → ℝ}
    {k₀ s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hB2 : MemLp B 2 (volume.prod volume)) (hB_nn : ∀ p, 0 ≤ B p)
    (hmeas : ∀ k ∈ Metric.ball k₀ r, ∀ s ∈ Metric.ball s₀ r,
      AEStronglyMeasurable (K k s) (volume.prod volume))
    (hFk : ∀ p, ∀ s ∈ Metric.ball s₀ r, DifferentiableOn ℂ (fun k => K k s p) (Metric.ball k₀ r))
    (hFs : ∀ p, ∀ k ∈ Metric.ball k₀ r, DifferentiableOn ℂ (fun s => K k s p) (Metric.ball s₀ r))
    (hbd : ∀ k ∈ Metric.ball k₀ r, ∀ s ∈ Metric.ball s₀ r, ∀ p, ‖K k s p‖ ≤ B p)
    (hKLp : ∀ k ∈ Metric.ball k₀ r, ∀ s ∈ Metric.ball s₀ r,
      (KLp (k, s) : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume] K k s) :
    ∃ (hD1 : MemLp (fun p => deriv (fun k => K k s₀ p) k₀) 2 (volume.prod volume))
      (hD2 : MemLp (fun p => deriv (fun s => K k₀ s p) s₀) 2 (volume.prod volume)),
      HasFDerivAt KLp
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (hD1.toLp _) +
          (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (hD2.toLp _))
        (k₀, s₀) := by
  set μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hk0 : k₀ ∈ Metric.ball k₀ r := Metric.mem_ball_self hr
  have hs0 : s₀ ∈ Metric.ball s₀ r := Metric.mem_ball_self hr
  let D1 : ℝ × ℝ → ℂ := fun p => deriv (fun k => K k s₀ p) k₀
  let D2 : ℝ × ℝ → ℂ := fun p => deriv (fun s => K k₀ s p) s₀
  have hD1_m : AEStronglyMeasurable D1 μ :=
    aestronglyMeasurable_deriv_of_holo hr (fun k hk => hmeas k hk s₀ hs0)
      (Eventually.of_forall fun p => (hFk p s₀ hs0).differentiableAt (Metric.isOpen_ball.mem_nhds hk0))
  have hD2_m : AEStronglyMeasurable D2 μ :=
    aestronglyMeasurable_deriv_of_holo hr (fun s hs => hmeas k₀ hk0 s hs)
      (Eventually.of_forall fun p => (hFs p k₀ hk0).differentiableAt (Metric.isOpen_ball.mem_nhds hs0))
  have hD1 : MemLp D1 2 μ := by
    refine (hB2.const_mul (2 / r)).mono' hD1_m (Eventually.of_forall fun p => ?_)
    have h1 := cauchy_deriv_le hr (hFk p s₀ hs0) (fun k hk => hbd k hk s₀ hs0 p)
      (Metric.mem_ball_self (half_pos hr))
    calc ‖D1 p‖ ≤ 2 * B p / r := h1
      _ = (2 / r) * B p := by ring
  have hD2 : MemLp D2 2 μ := by
    refine (hB2.const_mul (2 / r)).mono' hD2_m (Eventually.of_forall fun p => ?_)
    have h1 := cauchy_deriv_le hr (hFs p k₀ hk0) (fun s hs => hbd k₀ hk0 s hs p)
      (Metric.mem_ball_self (half_pos hr))
    calc ‖D2 p‖ ≤ 2 * B p / r := h1
      _ = (2 / r) * B p := by ring
  refine ⟨hD1, hD2, ?_⟩
  set L : (ℂ × ℂ) →L[ℂ] L2R2 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (hD1.toLp D1) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (hD2.toLp D2)
  set C : ℝ := (20 / r ^ 2) * ‖hB2.toLp B‖
  have hC_nn : 0 ≤ C := by positivity
  have hquad : ∀ h : ℂ × ℂ, ‖h‖ < r / 4 →
      ‖KLp ((k₀, s₀) + h) - KLp (k₀, s₀) - L h‖ ≤ C * ‖h‖ ^ 2 := by
    intro h hh
    have hk1 : k₀ + h.1 ∈ Metric.ball k₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt (norm_fst_le h) (by linarith)
    have hs1 : s₀ + h.2 ∈ Metric.ball s₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt (norm_snd_le h) (by linarith)
    set Rvec : L2R2 := KLp ((k₀, s₀) + h) - KLp (k₀, s₀) - L h
    have hR_ae : (Rvec : ℝ × ℝ → ℂ) =ᵐ[μ] fun p =>
        K (k₀ + h.1) (s₀ + h.2) p - K k₀ s₀ p - (h.1 * D1 p + h.2 * D2 p) := by
      have hLh : L h = h.1 • hD1.toLp D1 + h.2 • hD2.toLp D2 := rfl
      filter_upwards [Lp.coeFn_sub (KLp ((k₀, s₀) + h) - KLp (k₀, s₀)) (L h),
        Lp.coeFn_sub (KLp ((k₀, s₀) + h)) (KLp (k₀, s₀)),
        hKLp (k₀ + h.1) hk1 (s₀ + h.2) hs1, hKLp k₀ hk0 s₀ hs0,
        Lp.coeFn_add (h.1 • hD1.toLp D1) (h.2 • hD2.toLp D2),
        Lp.coeFn_smul h.1 (hD1.toLp D1), Lp.coeFn_smul h.2 (hD2.toLp D2),
        hD1.coeFn_toLp, hD2.coeFn_toLp] with p h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hpair : (k₀, s₀) + h = (k₀ + h.1, s₀ + h.2) := rfl
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, hpair, h3, h4, hLh, h5, Pi.add_apply, h6, Pi.smul_apply,
        smul_eq_mul, h7, Pi.smul_apply, smul_eq_mul, h8, h9]
    have hR_eq : Rvec = (Lp.memLp Rvec).toLp (Rvec : ℝ × ℝ → ℂ) := (Lp.toLp_coeFn Rvec _).symm
    have hR_le : ‖Rvec‖ ≤ ((20 / r ^ 2) * ‖h‖ ^ 2) * ‖hB2.toLp B‖ := by
      rw [hR_eq]
      refine norm_toLp_le_mul_norm (Lp.memLp Rvec) hB2 (by positivity) ?_
      filter_upwards [hR_ae] with p hp
      rw [hp]
      have hrem := cauchy_quad_remainder_2d hr (hB_nn p) (hFk p) (hFs p)
        (fun k hk s hs => hbd k hk s hs p) hh
      calc ‖K (k₀ + h.1) (s₀ + h.2) p - K k₀ s₀ p - (h.1 * D1 p + h.2 * D2 p)‖ ≤
            (20 * B p / r ^ 2) * ‖h‖ ^ 2 := hrem
        _ = ((20 / r ^ 2) * ‖h‖ ^ 2) * B p := by ring
    calc ‖Rvec‖ ≤ ((20 / r ^ 2) * ‖h‖ ^ 2) * ‖hB2.toLp B‖ := hR_le
      _ = C * ‖h‖ ^ 2 := by ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (r / 4) (ε / (C + 1)), lt_min (by positivity) (by positivity), fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have h1 := hquad h (lt_of_lt_of_le hh (min_le_left _ _))
  have h2 : C * ‖h‖ ≤ ε := by
    have h3 : ‖h‖ * (C + 1) ≤ ε := (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le hh (min_le_right _ _)) |>.le
    nlinarith [norm_nonneg h]
  calc ‖KLp ((k₀, s₀) + h) - KLp (k₀, s₀) - L h‖ ≤ C * ‖h‖ ^ 2 := h1
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)

/-! ### Section 2: The Continued Convolution Kernel `CKer` on `ball 0 deltaS ×ˢ ball 1 deltaS` -/

/-- Polydisc radius `deltaS = min (deltaR / 2) (1 / 128)`. -/
noncomputable def deltaS : ℝ := min (deltaR / 2) (1 / 128)

lemma deltaS_pos : 0 < deltaS := lt_min (half_pos deltaR_pos) (by norm_num)

lemma deltaS_le_128 : deltaS ≤ 1 / 128 := min_le_right _ _

lemma deltaS_le_half_deltaR : deltaS ≤ deltaR / 2 := min_le_left _ _

lemma norm_mul_le_deltaR_of_mem {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) : ‖s * k‖ ≤ deltaR := by
  rw [Metric.mem_ball, dist_zero_right] at hk
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hs_le : ‖s‖ ≤ 2 := by
    have h1 : ‖s‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (s - 1) 1
    rw [norm_one] at h1
    linarith [deltaS_le_128]
  rw [norm_mul]
  calc ‖s‖ * ‖k‖ ≤ 2 * deltaS := by gcongr
    _ ≤ deltaR := by linarith [deltaS_le_half_deltaR]

lemma norm_mul_lt_32_of_mem {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) : ‖s * k‖ < 1 / 32 :=
  lt_of_le_of_lt (norm_mul_le_deltaR_of_mem hk hs) (lt_of_le_of_lt deltaR_le (by norm_num))

lemma norm_one_add_mul_lt_32_of_mem {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) : ‖(1 + s) * k‖ < 1 / 32 := by
  rw [Metric.mem_ball, dist_zero_right] at hk
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have h1s : ‖(1 : ℂ) + s‖ ≤ 3 := by
    have h1 : ‖(1 : ℂ) + s‖ ≤ ‖(2 : ℂ)‖ + ‖s - 1‖ := by
      calc ‖(1 : ℂ) + s‖ = ‖(2 : ℂ) + (s - 1)‖ := by congr 1; ring
        _ ≤ ‖(2 : ℂ)‖ + ‖s - 1‖ := norm_add_le _ _
    rw [Complex.norm_ofNat] at h1
    linarith [deltaS_le_128]
  rw [norm_mul]
  calc ‖(1 : ℂ) + s‖ * ‖k‖ ≤ 3 * ‖k‖ := mul_le_mul_of_nonneg_right h1s (norm_nonneg _)
    _ < 3 * deltaS := by linarith
    _ ≤ 3 * (1 / 128) := by linarith [deltaS_le_128]
    _ < 1 / 32 := by norm_num

lemma norm_sq_sub_one_le_one {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    ‖s ^ 2 - 1‖ ≤ 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have h1s : ‖s + 1‖ ≤ 3 := by
    have h1 : ‖s + 1‖ ≤ ‖(2 : ℂ)‖ + ‖s - 1‖ := by
      calc ‖s + 1‖ = ‖(2 : ℂ) + (s - 1)‖ := by congr 1; ring
        _ ≤ ‖(2 : ℂ)‖ + ‖s - 1‖ := norm_add_le _ _
    rw [Complex.norm_ofNat] at h1
    linarith [deltaS_le_128]
  rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, norm_mul]
  calc ‖s - 1‖ * ‖s + 1‖ ≤ deltaS * 3 := mul_le_mul hs.le h1s (norm_nonneg _) deltaS_pos.le
    _ ≤ (1 / 128) * 3 := by linarith [deltaS_le_128]
    _ ≤ 1 := by norm_num

/-- Principal part of the continued convolution `(s² - 1) k² G_{k²} R_{(sk)²}`. -/
noncomputable def CKerP (k s : ℂ) (x y : ℝ) : ℂ :=
  ((s - 1) / 2) * Complex.exp (-k * (x : ℂ) + (1 + s) * k * ((min (min x y) xLeft : ℝ) : ℂ)) *
    uPlusH (s * k) y / wronskH (s * k)

/-- Left-tail remainder of the continued convolution on `(-∞, min(x, y, xLeft)]`. -/
noncomputable def CKerL (k s : ℂ) (x y : ℝ) : ℂ :=
  (s ^ 2 - 1) * (k / 2) * (Complex.exp (-k * (x : ℂ)) * uPlusH (s * k) y / wronskH (s * k)) *
    ∫ t in Iic (min (min x y) xLeft),
      Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)

/-- Middle finite-interval piece of the continued convolution on `(min(x, y, xLeft), max(x, y, xRight)]`. -/
noncomputable def CKerM (k s : ℂ) (x y : ℝ) : ℂ :=
  (s ^ 2 - 1) * (k / 2) *
    ∫ t in Ioc (min (min x y) xLeft) (max (max x y) xRight),
      Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y

/-- Right-tail piece of the continued convolution on `[max(x, y, xRight), ∞)`. -/
noncomputable def CKerR (k s : ℂ) (x y : ℝ) : ℂ :=
  (s ^ 2 - 1) * (k / 2) * Complex.exp (k * (x : ℂ)) *
    ∫ t in Ici (max (max x y) xRight), Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y

/-- **The continued convolution kernel** `C(k, s; x, y)` extending `((s² - 1) k²) (G_{k²} R_{(sk)²})(x, y)`. -/
noncomputable def CKer (k s : ℂ) (x y : ℝ) : ℂ :=
  CKerP k s x y + CKerL k s x y + CKerM k s x y + CKerR k s x y

lemma CKer_zero_k (s : ℂ) (x y : ℝ) : CKer 0 s x y = ((s - 1) / 2) * (innerTheta y : ℂ) := by
  unfold CKer CKerP CKerL CKerM CKerR
  simp [mul_zero, zero_div, zero_mul, add_zero, (uPlusH_zero y).1, wronskH_zero]

lemma CKer_one_s (k : ℂ) (x y : ℝ) : CKer k 1 x y = 0 := by
  unfold CKer CKerP CKerL CKerM CKerR
  simp

/-- Integrability & norm bound on the left-tail integrand `exp((1 + s)k t) (h_{sk}(t) - 1)`. -/
lemma leftTail_integrand_bound {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) {t : ℝ} (ht : t ≤ xLeft) :
    ‖Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)‖ ≤
      (12 * CqLeft) * Real.exp ((31 / 32 : ℝ) * t) := by
  have hsk : ‖s * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hsk_re : -(1 / 8 : ℝ) ≤ (s * k).re := by
    have := (Complex.abs_re_le_norm (s * k)).trans (hsk.trans deltaR_le)
    linarith [(abs_le.mp this).1]
  have h1sk : ‖(1 + s) * k‖ < 1 / 32 := norm_one_add_mul_lt_32_of_mem hk hs
  have ht0 : t ≤ 0 := le_trans ht xLeft_neg.le
  rw [norm_mul, Complex.norm_exp]
  have hre : ((1 + s) * k * (t : ℂ)).re ≤ -(1 / 32 : ℝ) * t := by
    have hr : ((1 + s) * k * (t : ℂ)).re = ((1 + s) * k).re * t := by simp [Complex.mul_re]
    rw [hr]
    have habs : |((1 + s) * k).re| ≤ 1 / 32 := (Complex.abs_re_le_norm _).trans h1sk.le
    nlinarith [(abs_le.mp habs).1]
  have h1 : Real.exp ((1 + s) * k * (t : ℂ)).re ≤ Real.exp (-(1 / 32 : ℝ) * t) :=
    Real.exp_le_exp.mpr hre
  have h2 : ‖extIic (leftH (s * k)) t - 1‖ ≤ 12 * CqLeft * Real.exp t := leftH_sub_one_le hsk_re ht
  have h3 : Real.exp (-(1 / 32 : ℝ) * t) * Real.exp t = Real.exp ((31 / 32 : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hCq := CqLeft_pos
  calc Real.exp ((1 + s) * k * (t : ℂ)).re * ‖extIic (leftH (s * k)) t - 1‖ ≤
        Real.exp (-(1 / 32 : ℝ) * t) * (12 * CqLeft * Real.exp t) := by gcongr
    _ = (12 * CqLeft) * (Real.exp (-(1 / 32 : ℝ) * t) * Real.exp t) := by ring
    _ = (12 * CqLeft) * Real.exp ((31 / 32 : ℝ) * t) := by rw [h3]

lemma integrableOn_exp_31_32 (b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp ((31 / 32 : ℝ) * t)) (Iic b) volume ∧
      ∫ t in Iic b, Real.exp ((31 / 32 : ℝ) * t) = (32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * b) := by
  have hd : ∀ t ≤ b, HasDerivAt (fun s : ℝ => (32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * s))
      (Real.exp ((31 / 32 : ℝ) * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp ((31 / 32 : ℝ) * s))
        ((31 / 32 : ℝ) * Real.exp ((31 / 32 : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (31 / 32 : ℝ)).exp
    refine (h1.const_mul (32 / 31 : ℝ)).congr_deriv ?_; ring
  have hbot : Tendsto (fun s : ℝ => (32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * s)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (31 / 32 : ℝ) * s) atBot atBot :=
      Tendsto.const_mul_atBot (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (32 / 31 : ℝ)
  have hint : IntegrableOn (fun t : ℝ => Real.exp ((31 / 32 : ℝ) * t)) (Iic b) volume :=
    integrableOn_Iic_of_deriv_nonneg hd (by fun_prop : Continuous fun t => Real.exp ((31 / 32 : ℝ) * t)).continuousOn
      (fun _ _ => (Real.exp_pos _).le) hbot
  refine ⟨hint, ?_⟩
  have htop := intervalIntegral_tendsto_integral_Iic b hint tendsto_id
  have hdiff : Tendsto (fun a => (32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * b) -
      (32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * a)) atBot
      (𝓝 ((32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * b) - 0)) :=
    tendsto_const_nhds.sub hbot
  rw [sub_zero] at hdiff
  exact tendsto_nhds_unique htop (hdiff.congr' (by
    filter_upwards [eventually_le_atBot b] with a ha
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by rw [uIcc_of_le ha] at ht; exact ht.2))
      ((by fun_prop : Continuous fun t => Real.exp ((31 / 32 : ℝ) * t)).intervalIntegrable a b)
    exact h.symm))

lemma integrableOn_exp_neg_half (c : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - c))) (Ici c) volume ∧
      ∫ t in Ici c, Real.exp (-(1 / 2 : ℝ) * (t - c)) = 2 := by
  have hd : ∀ t ∈ Ioi c, HasDerivAt (fun s : ℝ => -2 * Real.exp (-(1 / 2 : ℝ) * (s - c)))
      (Real.exp (-(1 / 2 : ℝ) * (t - c))) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (s - c)))
        (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - c))) t := by
      have := (((hasDerivAt_id' t).sub_const c).const_mul (-(1 / 2 : ℝ))).exp
      refine this.congr_deriv ?_; ring
    refine (h1.const_mul (-2)).congr_deriv ?_; ring
  have htop : Tendsto (fun s : ℝ => -2 * Real.exp (-(1 / 2 : ℝ) * (s - c))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(1 / 2 : ℝ) * (s - c)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-2)
  have hint_oi : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - c))) (Ioi c) volume :=
    integrableOn_Ioi_deriv_of_nonneg (by fun_prop : Continuous fun s => -2 * Real.exp (-(1 / 2 : ℝ) * (s - c))).continuousWithinAt
      hd (fun _ _ => (Real.exp_pos _).le) htop
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - c))) (Ici c) volume :=
    hint_oi.congr_set_ae Ioi_ae_eq_Ici.symm
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlim := intervalIntegral_tendsto_integral_Ioi c hint_oi tendsto_id
  have hdiff : Tendsto (fun b => -2 * Real.exp (-(1 / 2 : ℝ) * (b - c)) -
      (-2 * Real.exp (-(1 / 2 : ℝ) * (c - c)))) atTop (𝓝 (0 - -2)) := by
    have := htop.sub (tendsto_const_nhds (x := -2 * Real.exp (-(1 / 2 : ℝ) * (c - c))))
    simpa using this
  rw [zero_sub, neg_neg] at hdiff
  exact tendsto_nhds_unique hlim (hdiff.congr' (by
    filter_upwards [eventually_ge_atTop c] with b hb
    have hd_all : ∀ t ∈ uIcc c b, HasDerivAt (fun s : ℝ => -2 * Real.exp (-(1 / 2 : ℝ) * (s - c)))
        (Real.exp (-(1 / 2 : ℝ) * (t - c))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (s - c)))
          (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - c))) t := by
        have := (((hasDerivAt_id' t).sub_const c).const_mul (-(1 / 2 : ℝ))).exp
        refine this.congr_deriv ?_; ring
      refine (h1.const_mul (-2)).congr_deriv ?_; ring
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all
      ((by fun_prop : Continuous fun t => Real.exp (-(1 / 2 : ℝ) * (t - c))).intervalIntegrable c b)).symm))

/-- Helper: continuity of `t ↦ RKer ℓ t y` for fixed `ℓ` and `y`. -/
lemma RKer_continuous_left {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (y : ℝ) :
    Continuous fun t : ℝ => RKer ℓ t y := by
  have heq : (fun t : ℝ => RKer ℓ t y) = fun t : ℝ => RKer ℓ y t :=
    funext fun t => RKer_symm ℓ t y
  rw [heq]
  exact RKer_continuous_right hℓ y

/-- Helper: holomorphy of `z ↦ RKer (g z) x y` for holomorphic `g` with `‖g z₀‖ ≤ deltaR`. -/
lemma RKer_comp_differentiableAt {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : DifferentiableAt ℂ g z₀) (hnorm : ‖g z₀‖ ≤ deltaR) (x y : ℝ) :
    DifferentiableAt ℂ (fun z => RKer (g z) x y) z₀ :=
  (RKer_differentiableAt hnorm x y).comp z₀ hg

/-- Helper: holomorphy of `ℓ ↦ extIic (leftH ℓ) t` for `‖ℓ‖ < 1/32` and `t ≤ xLeft`. -/
lemma extIic_leftH_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) {t : ℝ} (ht : t ≤ xLeft) :
    DifferentiableAt ℂ (fun z => extIic (leftH z) t) ℓ := by
  have heq : (fun z => extIic (leftH z) t) = fun z => bcfEvalCLM (⟨t, ht⟩ : Iic xLeft) (leftH z) :=
    funext fun z => by unfold extIic; simp [ht, bcfEvalCLM]
  rw [heq]
  exact (bcfEvalCLM (⟨t, ht⟩ : Iic xLeft)).differentiableAt.comp ℓ (leftH_differentiableAt hℓ)

/-- Helper: holomorphy of `z ↦ extIic (leftH (g z)) t - 1` for holomorphic `g` with `‖g z₀‖ < 1/32`. -/
lemma extIic_leftH_sub_one_comp_differentiableAt {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : DifferentiableAt ℂ g z₀) (hnorm : ‖g z₀‖ < 1 / 32) {t : ℝ} (ht : t ≤ xLeft) :
    DifferentiableAt ℂ (fun z => extIic (leftH (g z)) t - 1) z₀ :=
  ((extIic_leftH_differentiableAt hnorm ht).sub_const 1).comp z₀ hg

set_option maxHeartbeats 600000 in
/-- Uniform exponential bound on `CKer k s x y` for `(k, s) ∈ ball 0 deltaS ×ˢ ball 1 deltaS`:
`‖CKer k s x y‖ ≤ CC * exp ((|x| + |y|) / 4)`. -/
theorem exists_CKer_bound :
    ∃ CC : ℝ, 0 < CC ∧ ∀ k ∈ Metric.ball (0 : ℂ) deltaS, ∀ s ∈ Metric.ball (1 : ℂ) deltaS,
      ∀ x y : ℝ, ‖CKer k s x y‖ ≤ CC * Real.exp ((|x| + |y|) / 4) := by
  obtain ⟨CuP, hCuP4, hCuP⟩ := exists_uPlusH_bounds
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
  have hCuP_pos : 0 < CuP := by linarith
  have hCq := CqLeft_pos
  have hxL_abs : 0 ≤ |xLeft| := abs_nonneg xLeft
  have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
  set C1 := 2 * CuP * Real.exp (|xLeft| / 32)
  set C2 := 2 * CuP * (12 * CqLeft * (32 / 31))
  set C3 := CR * 32 * Real.exp ((|xLeft| + xRight) / 8)
  set C4 := 2 * CR * Real.exp (xRight / 128)
  set CC := C1 + C2 + C3 + C4
  have hCC_pos : 0 < CC := by positivity
  refine ⟨CC, hCC_pos, fun k hk s hs x y => ?_⟩
  have hk_norm : ‖k‖ < 1 / 128 := lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_zero_right] at hk) deltaS_le_128
  have hsk : ‖s * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hsk128 : ‖s * k‖ ≤ 1 / 128 := hsk.trans deltaR_le
  have h1sk : ‖(1 + s) * k‖ < 1 / 32 := norm_one_add_mul_lt_32_of_mem hk hs
  have hs1 : ‖s - 1‖ < 1 / 128 := lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_eq_norm] at hs) deltaS_le_128
  have hW : (1 / 2 : ℝ) ≤ ‖wronskH (s * k)‖ := half_le_norm_wronskH hsk
  have hsq1 : ‖s ^ 2 - 1‖ ≤ 1 := norm_sq_sub_one_le_one hs
  have hfac : ‖(s ^ 2 - 1) * (k / 2)‖ ≤ 1 := by
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    have : ‖k‖ / 2 ≤ 1 := by linarith
    calc ‖s ^ 2 - 1‖ * (‖k‖ / 2) ≤ 1 * 1 := mul_le_mul hsq1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have huP_bd : ‖uPlusH (s * k) y‖ ≤ CuP * Real.exp (|y| / 32) := by
    by_cases hyR : y ≤ xRight
    · exact (hCuP (s * k) hsk128).2.2.2 y hyR
    · have hyL : xLeft ≤ y := le_trans xLeft_le_xRight (le_of_lt (lt_of_not_ge hyR))
      have h1 := (hCuP (s * k) hsk128).2.1 y hyL
      have he1 : (1 : ℝ) ≤ Real.exp (|y| / 32) := Real.one_le_exp (by positivity)
      calc ‖uPlusH (s * k) y‖ ≤ CuP := h1
        _ = CuP * 1 := (mul_one CuP).symm
        _ ≤ CuP * Real.exp (|y| / 32) := by gcongr
  set b := min (min x y) xLeft with hbdef
  set c := max (max x y) xRight with hcdef
  have hbL : b ≤ xLeft := min_le_right _ _
  have hcR : xRight ≤ c := le_max_right _ _
  have hb_abs : |b| ≤ |x| + |y| + |xLeft| := by
    have hb0 : b ≤ 0 := le_trans hbL xLeft_neg.le
    rw [abs_of_nonpos hb0]
    have h1 : -|x| - |y| - |xLeft| ≤ b := le_min (le_min (by linarith [neg_abs_le x, abs_nonneg y, abs_nonneg xLeft])
      (by linarith [neg_abs_le y, abs_nonneg x, abs_nonneg xLeft]))
      (by linarith [neg_abs_le xLeft, abs_nonneg x, abs_nonneg y])
    linarith
  have hc_abs : |c| ≤ |x| + |y| + xRight := by
    have hc0 : 0 ≤ c := le_trans hxR0 hcR
    rw [abs_of_nonneg hc0]
    exact max_le (max_le (by linarith [le_abs_self x, abs_nonneg y]) (by linarith [le_abs_self y, abs_nonneg x]))
      (by linarith [abs_nonneg x, abs_nonneg y])
  -- Bound 1: `CKerP`
  have hB1 : ‖CKerP k s x y‖ ≤ C1 * Real.exp ((|x| + |y|) / 4) := by
    unfold CKerP
    rw [norm_div, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_exp,
      div_le_iff₀ (by linarith : (0 : ℝ) < ‖wronskH (s * k)‖)]
    have hre : (-k * (x : ℂ) + (1 + s) * k * (b : ℂ)).re ≤ |x| / 128 + |b| / 32 := by
      have h1 : (-k * (x : ℂ)).re ≤ |x| / 128 := by
        calc (-k * (x : ℂ)).re ≤ ‖-k * (x : ℂ)‖ := Complex.re_le_norm _
          _ = ‖k‖ * |x| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (1 / 128) * |x| := mul_le_mul_of_nonneg_right hk_norm.le (abs_nonneg x)
          _ = |x| / 128 := by ring
      have h2 : ((1 + s) * k * (b : ℂ)).re ≤ |b| / 32 := by
        calc ((1 + s) * k * (b : ℂ)).re ≤ ‖(1 + s) * k * (b : ℂ)‖ := Complex.re_le_norm _
          _ = ‖(1 + s) * k‖ * |b| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (1 / 32) * |b| := mul_le_mul_of_nonneg_right h1sk.le (abs_nonneg b)
          _ = |b| / 32 := by ring
      rw [Complex.add_re]; linarith
    have hexp : Real.exp (-k * (x : ℂ) + (1 + s) * k * (b : ℂ)).re * Real.exp (|y| / 32) ≤
        Real.exp (|xLeft| / 32) * Real.exp ((|x| + |y|) / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by have := abs_nonneg x; have := abs_nonneg y; linarith)
    have hcoeff : ‖s - 1‖ / 2 ≤ 1 := by linarith
    have hprod : ‖s - 1‖ / 2 * Real.exp (-k * (x : ℂ) + (1 + s) * k * (b : ℂ)).re * ‖uPlusH (s * k) y‖ ≤
        CuP * Real.exp (|xLeft| / 32) * Real.exp ((|x| + |y|) / 4) := by
      calc ‖s - 1‖ / 2 * Real.exp (-k * (x : ℂ) + (1 + s) * k * (b : ℂ)).re * ‖uPlusH (s * k) y‖ ≤
            1 * Real.exp (-k * (x : ℂ) + (1 + s) * k * (b : ℂ)).re * (CuP * Real.exp (|y| / 32)) := by
              gcongr
        _ = CuP * (Real.exp (-k * (x : ℂ) + (1 + s) * k * (b : ℂ)).re * Real.exp (|y| / 32)) := by ring
        _ ≤ CuP * (Real.exp (|xLeft| / 32) * Real.exp ((|x| + |y|) / 4)) := by gcongr
        _ = CuP * Real.exp (|xLeft| / 32) * Real.exp ((|x| + |y|) / 4) := by ring
    have hnn : 0 ≤ CuP * Real.exp (|xLeft| / 32) * Real.exp ((|x| + |y|) / 4) := by positivity
    unfold C1; nlinarith
  -- Bound 2: `CKerL`
  have hB2 : ‖CKerL k s x y‖ ≤ C2 * Real.exp ((|x| + |y|) / 4) := by
    unfold CKerL
    have hpre_norm : ‖Complex.exp (-k * (x : ℂ)) * uPlusH (s * k) y / wronskH (s * k)‖ =
        Real.exp (-k * (x : ℂ)).re * ‖uPlusH (s * k) y‖ / ‖wronskH (s * k)‖ := by
      rw [norm_div, norm_mul, Complex.norm_exp]
    rw [norm_mul, norm_mul, hpre_norm]
    have hkx : (-k * (x : ℂ)).re ≤ |x| / 128 := by
      calc (-k * (x : ℂ)).re ≤ ‖-k * (x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖k‖ * |x| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (1 / 128) * |x| := mul_le_mul_of_nonneg_right hk_norm.le (abs_nonneg x)
        _ = |x| / 128 := by ring
    have hint_bd : ‖∫ t in Iic b, Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)‖ ≤
        12 * CqLeft * (32 / 31) := by
      have hcont : Continuous fun t : ℝ =>
          Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1) :=
        (by fun_prop : Continuous fun t : ℝ => Complex.exp ((1 + s) * k * (t : ℂ))).mul
          ((continuous_extIic (leftH (s * k))).sub continuous_const)
      have hint_f : IntegrableOn (fun t : ℝ =>
          Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)) (Iic b) volume := by
        refine ((integrableOn_exp_31_32 b).1.const_mul (12 * CqLeft)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        exact leftTail_integrand_bound hk hs (le_trans ht hbL)
      have hb0 : b ≤ 0 := le_trans hbL xLeft_neg.le
      have he_b : Real.exp ((31 / 32 : ℝ) * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖∫ t in Iic b, Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)‖ ≤
            ∫ t in Iic b, ‖Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ t in Iic b, (12 * CqLeft) * Real.exp ((31 / 32 : ℝ) * t) :=
              setIntegral_mono_on hint_f.norm ((integrableOn_exp_31_32 b).1.const_mul _)
                measurableSet_Iic fun t ht => leftTail_integrand_bound hk hs (le_trans ht hbL)
        _ = (12 * CqLeft) * ((32 / 31 : ℝ) * Real.exp ((31 / 32 : ℝ) * b)) := by
              rw [MeasureTheory.integral_const_mul, (integrableOn_exp_31_32 b).2]
        _ ≤ (12 * CqLeft) * ((32 / 31 : ℝ) * 1) := by gcongr
        _ = 12 * CqLeft * (32 / 31) := by ring
    have hfrac : Real.exp (-k * (x : ℂ)).re * ‖uPlusH (s * k) y‖ / ‖wronskH (s * k)‖ ≤
        2 * CuP * Real.exp ((|x| + |y|) / 4) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖wronskH (s * k)‖)]
      have h1 : Real.exp (-k * (x : ℂ)).re * ‖uPlusH (s * k) y‖ ≤ CuP * Real.exp ((|x| + |y|) / 4) := by
        calc Real.exp (-k * (x : ℂ)).re * ‖uPlusH (s * k) y‖ ≤
              Real.exp (|x| / 128) * (CuP * Real.exp (|y| / 32)) := by gcongr
          _ = CuP * Real.exp (|x| / 128 + |y| / 32) := by rw [Real.exp_add]; ring
          _ ≤ CuP * Real.exp ((|x| + |y|) / 4) := by
                gcongr; have := abs_nonneg x; have := abs_nonneg y; linarith
      have hnn : 0 ≤ CuP * Real.exp ((|x| + |y|) / 4) := by positivity
      nlinarith
    calc ‖(s ^ 2 - 1) * (k / 2)‖ * (Real.exp (-k * (x : ℂ)).re * ‖uPlusH (s * k) y‖ / ‖wronskH (s * k)‖) *
          ‖∫ t in Iic b, Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)‖ ≤
        1 * (2 * CuP * Real.exp ((|x| + |y|) / 4)) * (12 * CqLeft * (32 / 31)) := by gcongr
      _ = C2 * Real.exp ((|x| + |y|) / 4) := by unfold C2; ring
  -- Bound 3: `CKerM`
  have hB3 : ‖CKerM k s x y‖ ≤ C3 * Real.exp ((|x| + |y|) / 4) := by
    unfold CKerM
    rw [norm_mul]
    have hbc : b ≤ c := le_trans hbL (le_trans xLeft_le_xRight hcR)
    have hlen : c - b ≤ 2 * (|x| + |y|) + (|xLeft| + xRight) := by
      have : c ≤ |c| := le_abs_self c
      have : -b ≤ |b| := neg_le_abs b
      linarith
    have hlin_exp : c - b ≤ 32 * Real.exp ((c - b) / 32) := by
      linarith [Real.add_one_le_exp ((c - b) / 32)]
    set M3 : ℝ := CR * Real.exp ((|x| + |y|) / 8 + (|xLeft| + xRight) / 16)
    have hM3_pt : ∀ t ∈ Ioc b c,
        ‖Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y‖ ≤ M3 := fun t ht => by
      have ht_abs : |t| ≤ max |b| |c| := by
        rw [abs_le]
        have h1 : -|b| ≤ b := neg_abs_le b
        have h2 : c ≤ |c| := le_abs_self c
        constructor
        · exact le_trans (neg_le_neg (le_max_left |b| |c|)) (le_trans h1 ht.1.le)
        · exact le_trans ht.2 (le_trans h2 (le_max_right |b| |c|))
      have ht_le : |t| ≤ |x| + |y| + (|xLeft| + xRight) :=
        ht_abs.trans (max_le (by linarith) (by linarith))
      have hxt : |x - t| ≤ |x| + |t| := by
        calc |x - t| = |x + -t| := by rw [sub_eq_add_neg]
          _ ≤ |x| + |-t| := abs_add_le x (-t)
          _ = |x| + |t| := by rw [abs_neg]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-k * ((|x - t| : ℝ) : ℂ)).re ≤ (|x| + |t|) / 128 := by
        calc (-k * ((|x - t| : ℝ) : ℂ)).re ≤ ‖-k * ((|x - t| : ℝ) : ℂ)‖ := Complex.re_le_norm _
          _ = ‖k‖ * |x - t| := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          _ ≤ (1 / 128) * (|x| + |t|) := mul_le_mul hk_norm.le hxt (abs_nonneg _) (by norm_num)
          _ = (|x| + |t|) / 128 := by ring
      have hR := (hCR (s * k) hsk).1 t y
      calc Real.exp (-k * ((|x - t| : ℝ) : ℂ)).re * ‖RKer (s * k) t y‖ ≤
            Real.exp ((|x| + |t|) / 128) * (CR * Real.exp ((|t| + |y|) / 32)) := by gcongr
        _ = CR * (Real.exp ((|x| + |t|) / 128) * Real.exp ((|t| + |y|) / 32)) := by ring
        _ = CR * Real.exp ((|x| + |t|) / 128 + (|t| + |y|) / 32) := by rw [← Real.exp_add]
        _ ≤ CR * Real.exp ((|x| + |y|) / 8 + (|xLeft| + xRight) / 16) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCR_pos.le
              have := abs_nonneg x; have := abs_nonneg y
              linarith
    have hcontM : Continuous fun t : ℝ =>
        Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * ((|x - t| : ℝ) : ℂ))).mul
        (RKer_continuous_left (by linarith [hsk128]) y)
    have hintM : IntegrableOn (fun t : ℝ =>
        Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y) (Ioc b c) volume :=
      (hcontM.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_bd : ‖∫ t in Ioc b c, Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y‖ ≤
        C3 * Real.exp ((|x| + |y|) / 4) := by
      have hvol : volume.real (Ioc b c) = c - b := by
        rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hbc)]
      have hconst_int : IntegrableOn (fun _ : ℝ => M3) (Ioc b c) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      calc ‖∫ t in Ioc b c, Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y‖ ≤
            ∫ t in Ioc b c, ‖Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc b c, M3 := setIntegral_mono_on hintM.norm hconst_int measurableSet_Ioc hM3_pt
        _ = (c - b) * M3 := by rw [setIntegral_const, smul_eq_mul, hvol]
        _ ≤ (32 * Real.exp ((c - b) / 32)) * M3 := by gcongr
        _ = CR * 32 * (Real.exp ((c - b) / 32) * Real.exp ((|x| + |y|) / 8 + (|xLeft| + xRight) / 16)) := by
              unfold M3; ring
        _ = CR * 32 * Real.exp ((c - b) / 32 + ((|x| + |y|) / 8 + (|xLeft| + xRight) / 16)) := by
              rw [← Real.exp_add]
        _ ≤ CR * 32 * Real.exp ((|xLeft| + xRight) / 8 + (|x| + |y|) / 4) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have := abs_nonneg x; have := abs_nonneg y; linarith
        _ = C3 * Real.exp ((|x| + |y|) / 4) := by unfold C3; rw [Real.exp_add]; ring
    calc ‖(s ^ 2 - 1) * (k / 2)‖ *
          ‖∫ t in Ioc b c, Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y‖ ≤
        1 * (C3 * Real.exp ((|x| + |y|) / 4)) := by gcongr
      _ = C3 * Real.exp ((|x| + |y|) / 4) := one_mul _
  -- Bound 4: `CKerR`
  have hB4 : ‖CKerR k s x y‖ ≤ C4 * Real.exp ((|x| + |y|) / 4) := by
    unfold CKerR
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hkx : (k * (x : ℂ)).re ≤ |x| / 128 := by
      calc (k * (x : ℂ)).re ≤ ‖k * (x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖k‖ * |x| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (1 / 128) * |x| := mul_le_mul_of_nonneg_right hk_norm.le (abs_nonneg x)
        _ = |x| / 128 := by ring
    set M4 : ℝ := CR * Real.exp ((|x| + |y| + xRight) / 128 + |y| / 32)
    have hM4_pt : ∀ t ∈ Ici c,
        ‖Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y‖ ≤
          M4 * Real.exp (-(1 / 2 : ℝ) * (t - c)) := fun t ht => by
      have ht_c : c ≤ t := ht
      have ht0 : 0 ≤ t := le_trans (le_trans hxR0 hcR) ht_c
      have hc0 : 0 ≤ c := le_trans hxR0 hcR
      have hmax_le_c : max y xRight ≤ c :=
        max_le (le_trans (le_max_right x y) (le_max_left _ _)) hcR
      have hR := (hCR (s * k) hsk).2.1 t y (le_trans hmax_le_c ht_c)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-k * (t : ℂ)).re ≤ (t - c) / 128 + (|x| + |y| + xRight) / 128 := by
        have hc_le : c ≤ |x| + |y| + xRight := by rwa [abs_of_nonneg hc0] at hc_abs
        calc (-k * (t : ℂ)).re ≤ ‖-k * (t : ℂ)‖ := Complex.re_le_norm _
          _ = ‖k‖ * |t| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          _ = ‖k‖ * t := by rw [abs_of_nonneg ht0]
          _ ≤ (1 / 128) * t := mul_le_mul_of_nonneg_right hk_norm.le ht0
          _ = (t - c) / 128 + c / 128 := by ring
          _ ≤ (t - c) / 128 + (|x| + |y| + xRight) / 128 := by linarith
      calc Real.exp (-k * (t : ℂ)).re * ‖RKer (s * k) t y‖ ≤
            Real.exp ((t - c) / 128 + (|x| + |y| + xRight) / 128) *
              (CR * Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by gcongr
        _ = CR * (Real.exp ((t - c) / 128 + (|x| + |y| + xRight) / 128) *
              Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by ring
        _ = CR * Real.exp (((t - c) / 128 + -(3 / 5 : ℝ) * (t - max y xRight)) +
              ((|x| + |y| + xRight) / 128 + |y| / 32)) := by
              rw [← Real.exp_add]; exact congrArg (CR * Real.exp ·) (by ring)
        _ ≤ CR * Real.exp (-(1 / 2 : ℝ) * (t - c) + ((|x| + |y| + xRight) / 128 + |y| / 32)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCR_pos.le
              linarith
        _ = M4 * Real.exp (-(1 / 2 : ℝ) * (t - c)) := by
              unfold M4; rw [Real.exp_add]; ring
    have hcontR : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ))).mul
        (RKer_continuous_left (by linarith [hsk128]) y)
    have hintR : IntegrableOn (fun t : ℝ => Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y) (Ici c) volume := by
      refine ((integrableOn_exp_neg_half c).1.const_mul M4).mono' hcontR.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hM4_pt t ht
    have hint_bd : ‖∫ t in Ici c, Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y‖ ≤ 2 * M4 := by
      calc ‖∫ t in Ici c, Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y‖ ≤
            ∫ t in Ici c, ‖Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ici c, M4 * Real.exp (-(1 / 2 : ℝ) * (t - c)) :=
              setIntegral_mono_on hintR.norm ((integrableOn_exp_neg_half c).1.const_mul M4)
                measurableSet_Ici hM4_pt
        _ = M4 * 2 := by rw [MeasureTheory.integral_const_mul, (integrableOn_exp_neg_half c).2]
        _ = 2 * M4 := by ring
    calc ‖(s ^ 2 - 1) * (k / 2)‖ * Real.exp (k * (x : ℂ)).re *
          ‖∫ t in Ici c, Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y‖ ≤
        1 * Real.exp (|x| / 128) * (2 * M4) := by gcongr
      _ = 2 * CR * (Real.exp (|x| / 128) * Real.exp ((|x| + |y| + xRight) / 128 + |y| / 32)) := by
            unfold M4; ring
      _ = 2 * CR * Real.exp (|x| / 128 + ((|x| + |y| + xRight) / 128 + |y| / 32)) := by
            rw [← Real.exp_add]
      _ ≤ 2 * CR * Real.exp (xRight / 128 + (|x| + |y|) / 4) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have := abs_nonneg x; have := abs_nonneg y; linarith
      _ = C4 * Real.exp ((|x| + |y|) / 4) := by unfold C4; rw [Real.exp_add]; ring
  -- Combine all four bounds
  have htri4 : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    linarith [norm_add_le a b, norm_add_le (a + b) c, norm_add_le (a + b + c) d]
  unfold CKer
  calc ‖CKerP k s x y + CKerL k s x y + CKerM k s x y + CKerR k s x y‖ ≤
        ‖CKerP k s x y‖ + ‖CKerL k s x y‖ + ‖CKerM k s x y‖ + ‖CKerR k s x y‖ := htri4 _ _ _ _
    _ ≤ C1 * Real.exp ((|x| + |y|) / 4) + C2 * Real.exp ((|x| + |y|) / 4) +
          C3 * Real.exp ((|x| + |y|) / 4) + C4 * Real.exp ((|x| + |y|) / 4) := by linarith
    _ = CC * Real.exp ((|x| + |y|) / 4) := by unfold CC; ring

set_option maxHeartbeats 600000 in
/-- Conjugation symmetry of `CKer` for real `s` in `ball 1 deltaS`. -/
lemma CKer_conj {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    {s : ℝ} (hs : (s : ℂ) ∈ Metric.ball (1 : ℂ) deltaS) (x y : ℝ) :
    CKer (conj k) (s : ℂ) x y = conj (CKer k (s : ℂ) x y) := by
  have hsk : ‖(s : ℂ) * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hsk128 : ‖(s : ℂ) * k‖ ≤ 1 / 128 := hsk.trans deltaR_le
  have hsk_re : -(1 / 8 : ℝ) ≤ ((s : ℂ) * k).re := by
    have := (Complex.abs_re_le_norm ((s : ℂ) * k)).trans hsk128
    linarith [(abs_le.mp this).1]
  have hconj_sk : (s : ℂ) * conj k = conj ((s : ℂ) * k) := by
    rw [map_mul, Complex.conj_ofReal]
  set b := min (min x y) xLeft
  set c := max (max x y) xRight
  have hbL : b ≤ xLeft := min_le_right _ _
  have hcR : xRight ≤ c := le_max_right _ _
  have hP : CKerP (conj k) (s : ℂ) x y = conj (CKerP k (s : ℂ) x y) := by
    unfold CKerP
    rw [hconj_sk, (uPlusH_conj (by linarith) y).1, wronskH_conj (by linarith)]
    simp only [map_div₀, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat,
      Complex.conj_ofReal, ← Complex.exp_conj]
  have hL : CKerL (conj k) (s : ℂ) x y = conj (CKerL k (s : ℂ) x y) := by
    unfold CKerL
    have hint_L : IntegrableOn (fun t : ℝ =>
        Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) * (extIic (leftH ((s : ℂ) * k)) t - 1))
        (Iic b) volume := by
      have hcont : Continuous fun t : ℝ =>
          Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) * (extIic (leftH ((s : ℂ) * k)) t - 1) :=
        (by fun_prop : Continuous fun t : ℝ => Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ))).mul
          ((continuous_extIic (leftH ((s : ℂ) * k))).sub continuous_const)
      refine ((integrableOn_exp_31_32 b).1.const_mul (12 * CqLeft)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      exact leftTail_integrand_bound hk hs (le_trans ht hbL)
    rw [hconj_sk, (uPlusH_conj (by linarith) y).1, wronskH_conj (by linarith),
      leftH_conj hsk_re]
    simp only [map_mul, map_div₀, map_sub, map_pow, map_one, map_ofNat, map_neg,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hI : ∫ t in Iic b, Complex.exp ((1 + (s : ℂ)) * conj k * (t : ℂ)) *
          (extIic (bcfConj (leftH ((s : ℂ) * k))) t - 1) =
        conj (∫ t in Iic b, Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) *
          (extIic (leftH ((s : ℂ) * k)) t - 1)) := by
      rw [conj_integral hint_L]
      refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
      rw [extIic_conj]
      simp only [map_mul, map_sub, map_add, map_one, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [hI]
  have hM : CKerM (conj k) (s : ℂ) x y = conj (CKerM k (s : ℂ) x y) := by
    unfold CKerM
    have hcontM : Continuous fun t : ℝ =>
        Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer ((s : ℂ) * k) t y :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * ((|x - t| : ℝ) : ℂ))).mul
        (RKer_continuous_left (by linarith) y)
    have hintM : IntegrableOn (fun t : ℝ =>
        Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer ((s : ℂ) * k) t y) (Ioc b c) volume :=
      (hcontM.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    simp only [map_mul, map_div₀, map_sub, map_pow, map_one, map_ofNat, Complex.conj_ofReal]
    have hI : ∫ t in Ioc b c, Complex.exp (-conj k * ((|x - t| : ℝ) : ℂ)) *
          RKer ((s : ℂ) * conj k) t y =
        conj (∫ t in Ioc b c, Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer ((s : ℂ) * k) t y) := by
      rw [conj_integral hintM]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [hconj_sk, RKer_conj (by linarith) t y]
      simp only [map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [hI]
  have hR : CKerR (conj k) (s : ℂ) x y = conj (CKerR k (s : ℂ) x y) := by
    unfold CKerR
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    have hk_norm : ‖k‖ < 1 / 128 :=
      lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_zero_right] at hk) deltaS_le_128
    have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
    have hc0 : 0 ≤ c := le_trans hxR0 hcR
    have hmax_le_c : max y xRight ≤ c :=
      max_le (le_trans (le_max_right x y) (le_max_left _ _)) hcR
    have hcontR : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ)) * RKer ((s : ℂ) * k) t y :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ))).mul
        (RKer_continuous_left (by linarith) y)
    set M4 : ℝ := CR * Real.exp (c / 128 + |y| / 32)
    have hintR : IntegrableOn (fun t : ℝ =>
        Complex.exp (-k * (t : ℂ)) * RKer ((s : ℂ) * k) t y) (Ici c) volume := by
      refine ((integrableOn_exp_neg_half c).1.const_mul M4).mono' hcontR.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have htc : c ≤ t := ht
      have ht0 : 0 ≤ t := le_trans hc0 htc
      rw [norm_mul, Complex.norm_exp]
      have hre : (-k * (t : ℂ)).re ≤ (t - c) / 128 + c / 128 := by
        calc (-k * (t : ℂ)).re ≤ ‖-k * (t : ℂ)‖ := Complex.re_le_norm _
          _ = ‖k‖ * |t| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          _ = ‖k‖ * t := by rw [abs_of_nonneg ht0]
          _ ≤ (1 / 128) * t := mul_le_mul_of_nonneg_right hk_norm.le ht0
          _ = (t - c) / 128 + c / 128 := by ring
      have hRbd := (hCR ((s : ℂ) * k) hsk).2.1 t y (le_trans hmax_le_c ht)
      calc Real.exp (-k * (t : ℂ)).re * ‖RKer ((s : ℂ) * k) t y‖ ≤
            Real.exp ((t - c) / 128 + c / 128) *
              (CR * Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by gcongr
        _ = CR * (Real.exp ((t - c) / 128 + c / 128) *
              Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by ring
        _ = CR * Real.exp (((t - c) / 128 + -(3 / 5 : ℝ) * (t - max y xRight)) + (c / 128 + |y| / 32)) := by
              rw [← Real.exp_add]; exact congrArg (CR * Real.exp ·) (by ring)
        _ ≤ CR * Real.exp (-(1 / 2 : ℝ) * (t - c) + (c / 128 + |y| / 32)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCR_pos.le
              linarith
        _ = M4 * Real.exp (-(1 / 2 : ℝ) * (t - c)) := by unfold M4; rw [Real.exp_add]; ring
    simp only [map_mul, map_div₀, map_sub, map_pow, map_one, map_ofNat, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hI : ∫ t in Ici c, Complex.exp (-conj k * (t : ℂ)) * RKer ((s : ℂ) * conj k) t y =
        conj (∫ t in Ici c, Complex.exp (-k * (t : ℂ)) * RKer ((s : ℂ) * k) t y) := by
      rw [conj_integral hintR]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [hconj_sk, RKer_conj (by linarith) t y]
      simp only [map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [hI]
  unfold CKer
  rw [hP, hL, hM, hR, map_add, map_add, map_add]

set_option maxHeartbeats 600000 in
/-- Joint continuity of `(x, y) ↦ CKer k s x y` on `ℝ × ℝ` for `(k, s) ∈ ball 0 deltaS ×ˢ ball 1 deltaS`. -/
lemma CKer_continuous {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    Continuous fun p : ℝ × ℝ => CKer k s p.1 p.2 := by
  have hk_norm : ‖k‖ < 1 / 128 :=
    lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_zero_right] at hk) deltaS_le_128
  have hsk : ‖s * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hsk128 : ‖s * k‖ ≤ 1 / 128 := hsk.trans deltaR_le
  have hRK_cont : Continuous fun p : ℝ × ℝ => RKer (s * k) p.1 p.2 := RKer_continuous (by linarith)
  have huP_cont : Continuous fun y : ℝ => uPlusH (s * k) y :=
    continuous_iff_continuousAt.mpr fun y => (uPlusH_spec (by linarith) y).1.continuousAt
  have hb_cont : Continuous fun p : ℝ × ℝ => min (min p.1 p.2) xLeft :=
    (continuous_fst.min continuous_snd).min continuous_const
  have hc_cont : Continuous fun p : ℝ × ℝ => max (max p.1 p.2) xRight :=
    (continuous_fst.max continuous_snd).max continuous_const
  -- Piece 1: `CKerP`
  have hP : Continuous fun p : ℝ × ℝ => CKerP k s p.1 p.2 := by
    unfold CKerP
    refine ((continuous_const.mul ?_).mul (huP_cont.comp continuous_snd)).div_const _
    refine Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hb_cont)))
  -- Piece 2: `CKerL`
  have hL : Continuous fun p : ℝ × ℝ => CKerL k s p.1 p.2 := by
    unfold CKerL
    let FL : ℝ → ℂ := fun t => Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)
    have hFL_cont : Continuous FL :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp ((1 + s) * k * (t : ℂ))).mul
        ((continuous_extIic (leftH (s * k))).sub continuous_const)
    have hFL_int : IntegrableOn FL (Iic xLeft) volume := by
      refine ((integrableOn_exp_31_32 xLeft).1.const_mul (12 * CqLeft)).mono' hFL_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      exact leftTail_integrand_bound hk hs ht
    have hprim_cont : Continuous fun b : ℝ => ∫ t in xLeft..b, FL t :=
      continuous_iff_continuousAt.mpr fun b =>
        (intervalIntegral.integral_hasDerivAt_right (hFL_cont.intervalIntegrable xLeft b)
          (hFL_cont.stronglyMeasurableAtFilter _ _) hFL_cont.continuousAt).continuousAt
    have hI_eq : ∀ p : ℝ × ℝ,
        ∫ t in Iic (min (min p.1 p.2) xLeft), FL t =
          (∫ t in Iic xLeft, FL t) + ∫ t in xLeft..(min (min p.1 p.2) xLeft), FL t := fun p => by
      set b := min (min p.1 p.2) xLeft
      have hbL : b ≤ xLeft := min_le_right _ _
      have hunion : Iic b ∪ Ioc b xLeft = Iic xLeft := Iic_union_Ioc_eq_Iic hbL
      have hdisj : Disjoint (Iic b) (Ioc b xLeft) := Iic_disjoint_Ioc le_rfl
      have hsplit : ∫ t in Iic xLeft, FL t = (∫ t in Iic b, FL t) + ∫ t in Ioc b xLeft, FL t := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc (hFL_int.mono_set (Iic_subset_Iic.mpr hbL))
          (hFL_int.mono_set (Ioc_subset_Iic_self))]
      have hiv : ∫ t in xLeft..b, FL t = -∫ t in Ioc b xLeft, FL t := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hbL]
      rw [hiv, hsplit]; ring
    have hI_cont : Continuous fun p : ℝ × ℝ => ∫ t in Iic (min (min p.1 p.2) xLeft), FL t := by
      have hrew : (fun p : ℝ × ℝ => ∫ t in Iic (min (min p.1 p.2) xLeft), FL t) =
          fun p => (∫ t in Iic xLeft, FL t) + ∫ t in xLeft..(min (min p.1 p.2) xLeft), FL t :=
        funext hI_eq
      rw [hrew]
      exact continuous_const.add (hprim_cont.comp hb_cont)
    refine (continuous_const.mul ?_).mul hI_cont
    refine ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst))).mul (huP_cont.comp continuous_snd)).div_const _
  -- Piece 3: `CKerM`
  have hM : Continuous fun p : ℝ × ℝ => CKerM k s p.1 p.2 := by
    unfold CKerM
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun p₀ => ?_)
    let F : ℝ × ℝ → ℝ → ℂ := fun p t =>
      (Ioc (min (min p.1 p.2) xLeft) (max (max p.1 p.2) xRight)).indicator
        (fun t => Complex.exp (-k * ((|p.1 - t| : ℝ) : ℂ)) * RKer (s * k) t p.2) t
    have hrew : (fun p : ℝ × ℝ =>
        ∫ t in Ioc (min (min p.1 p.2) xLeft) (max (max p.1 p.2) xRight),
          Complex.exp (-k * ((|p.1 - t| : ℝ) : ℂ)) * RKer (s * k) t p.2) =
        fun p => ∫ t, F p t := funext fun p => (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    rw [hrew]
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    set B0 := -(|p₀.1| + |p₀.2| + 2 + |xLeft|)
    set C0 := |p₀.1| + |p₀.2| + 2 + xRight
    set M0 := CR * Real.exp ((|p₀.1| + 1 + max |B0| |C0|) / 128 + (max |B0| |C0| + (|p₀.2| + 1)) / 32)
    let bound : ℝ → ℝ := (Ioc B0 C0).indicator (fun _ => M0)
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun p =>
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * ((|p.1 - t| : ℝ) : ℂ))).mul
          (hRK_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable.indicator measurableSet_Ioc
    · refine Filter.Eventually.mono (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp => ?_
      have h1 : |p.1| ≤ |p₀.1| + 1 := by
        have hd : ‖p.1 - p₀.1‖ < 1 := lt_of_le_of_lt (norm_fst_le (p - p₀)) (by rwa [dist_eq_norm] at hp)
        rw [Real.norm_eq_abs] at hd; linarith [abs_sub_abs_le_abs_sub p.1 p₀.1]
      have h2 : |p.2| ≤ |p₀.2| + 1 := by
        have hd : ‖p.2 - p₀.2‖ < 1 := lt_of_le_of_lt (norm_snd_le (p - p₀)) (by rwa [dist_eq_norm] at hp)
        rw [Real.norm_eq_abs] at hd; linarith [abs_sub_abs_le_abs_sub p.2 p₀.2]
      have hB0_le : B0 ≤ min (min p.1 p.2) xLeft := by
        refine le_min (le_min ?_ ?_) ?_
        · linarith [neg_abs_le p.1, abs_nonneg p₀.2, abs_nonneg xLeft]
        · linarith [neg_abs_le p.2, abs_nonneg p₀.1, abs_nonneg xLeft]
        · linarith [neg_abs_le xLeft, abs_nonneg p₀.1, abs_nonneg p₀.2]
      have hC0_ge : max (max p.1 p.2) xRight ≤ C0 := by
        have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
        refine max_le (max_le ?_ ?_) ?_
        · linarith [le_abs_self p.1, abs_nonneg p₀.2]
        · linarith [le_abs_self p.2, abs_nonneg p₀.1]
        · linarith [abs_nonneg p₀.1, abs_nonneg p₀.2]
      refine Eventually.of_forall fun t => ?_
      unfold F bound
      by_cases ht : t ∈ Ioc (min (min p.1 p.2) xLeft) (max (max p.1 p.2) xRight)
      · have ht_big : t ∈ Ioc B0 C0 := ⟨lt_of_le_of_lt hB0_le ht.1, le_trans ht.2 hC0_ge⟩
        rw [indicator_of_mem ht, indicator_of_mem ht_big, norm_mul, Complex.norm_exp]
        have ht_abs : |t| ≤ max |B0| |C0| := by
          rw [abs_le]; constructor
          · exact le_trans (neg_le_neg (le_max_left |B0| |C0|)) (le_trans (neg_abs_le B0) ht_big.1.le)
          · exact le_trans ht_big.2 (le_trans (le_abs_self C0) (le_max_right |B0| |C0|))
        have hre : (-k * ((|p.1 - t| : ℝ) : ℂ)).re ≤ (|p₀.1| + 1 + max |B0| |C0|) / 128 := by
          have hxt : |p.1 - t| ≤ |p.1| + |t| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le p.1 (-t)
          calc (-k * ((|p.1 - t| : ℝ) : ℂ)).re ≤ ‖-k * ((|p.1 - t| : ℝ) : ℂ)‖ := Complex.re_le_norm _
            _ = ‖k‖ * |p.1 - t| := by
                  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            _ ≤ (1 / 128) * (|p₀.1| + 1 + max |B0| |C0|) := by
                  refine mul_le_mul hk_norm.le (by linarith) (abs_nonneg _) (by norm_num)
            _ = (|p₀.1| + 1 + max |B0| |C0|) / 128 := by ring
        have hR := (hCR (s * k) hsk).1 t p.2
        calc Real.exp (-k * ((|p.1 - t| : ℝ) : ℂ)).re * ‖RKer (s * k) t p.2‖ ≤
              Real.exp ((|p₀.1| + 1 + max |B0| |C0|) / 128) * (CR * Real.exp ((|t| + |p.2|) / 32)) := by gcongr
          _ = CR * (Real.exp ((|p₀.1| + 1 + max |B0| |C0|) / 128) * Real.exp ((|t| + |p.2|) / 32)) := by ring
          _ = CR * Real.exp ((|p₀.1| + 1 + max |B0| |C0|) / 128 + (|t| + |p.2|) / 32) := by rw [← Real.exp_add]
          _ ≤ M0 := by unfold M0; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCR_pos.le
      · rw [indicator_of_notMem ht, norm_zero]
        by_cases ht_big : t ∈ Ioc B0 C0
        · rw [indicator_of_mem ht_big]; unfold M0; positivity
        · rw [indicator_of_notMem ht_big]
    · set b₀ := min (min p₀.1 p₀.2) xLeft
      set c₀ := max (max p₀.1 p₀.2) xRight
      have hne : ∀ᵐ t : ℝ, t ≠ b₀ ∧ t ≠ c₀ := by
        have h1 : ({b₀, c₀} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact (Set.to_countable ({b₀, c₀} : Set ℝ)).measure_zero volume
        filter_upwards [h1] with t ht
        exact ⟨fun h => ht (by simp [h]), fun h => ht (by simp [h])⟩
      filter_upwards [hne] with t ⟨htb, htc⟩
      have hf_cont : ContinuousAt (fun p : ℝ × ℝ =>
          Complex.exp (-k * ((|p.1 - t| : ℝ) : ℂ)) * RKer (s * k) t p.2) p₀ :=
        ((by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (-k * ((|p.1 - t| : ℝ) : ℂ))).mul
          (hRK_cont.comp (continuous_const.prodMk continuous_snd))).continuousAt
      by_cases hmem : t ∈ Ioc b₀ c₀
      · have hlt1 : b₀ < t := hmem.1
        have hlt2 : t < c₀ := lt_of_le_of_ne hmem.2 htc
        have hev : ∀ᶠ p in 𝓝 p₀, F p t = Complex.exp (-k * ((|p.1 - t| : ℝ) : ℂ)) * RKer (s * k) t p.2 := by
          have ho1 : ∀ᶠ p in 𝓝 p₀, min (min p.1 p.2) xLeft < t :=
            hb_cont.continuousAt.eventually (Iio_mem_nhds hlt1)
          have ho2 : ∀ᶠ p in 𝓝 p₀, t < max (max p.1 p.2) xRight :=
            hc_cont.continuousAt.eventually (Ioi_mem_nhds hlt2)
          filter_upwards [ho1, ho2] with p h1 h2
          exact indicator_of_mem (show t ∈ Ioc (min (min p.1 p.2) xLeft) (max (max p.1 p.2) xRight) from ⟨h1, h2.le⟩) _
        exact hf_cont.congr (hev.mono fun p hp => hp.symm)
      · have hor : t < b₀ ∨ c₀ < t := by
          by_contra hcon
          push Not at hcon
          exact hmem ⟨lt_of_le_of_ne hcon.1 htb.symm, hcon.2⟩
        have hev : ∀ᶠ p in 𝓝 p₀, F p t = 0 := by
          rcases hor with hlt | hgt
          · refine (hb_cont.continuousAt.eventually (Ioi_mem_nhds hlt)).mono fun p hp => ?_
            exact indicator_of_notMem (fun (hm : t ∈ Ioc (min (min p.1 p.2) xLeft) (max (max p.1 p.2) xRight)) =>
              not_lt.mpr hm.1.le hp) _
          · refine (hc_cont.continuousAt.eventually (Iio_mem_nhds hgt)).mono fun p hp => ?_
            exact indicator_of_notMem (fun (hm : t ∈ Ioc (min (min p.1 p.2) xLeft) (max (max p.1 p.2) xRight)) =>
              not_lt.mpr hm.2 hp) _
        exact continuousAt_const.congr (hev.mono fun p hp => hp.symm)
  -- Piece 4: `CKerR`
  have hR : Continuous fun p : ℝ × ℝ => CKerR k s p.1 p.2 := by
    unfold CKerR
    refine ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst))))).mul (continuous_iff_continuousAt.mpr fun p₀ => ?_)
    let F : ℝ × ℝ → ℝ → ℂ := fun p t =>
      (Ici (max (max p.1 p.2) xRight)).indicator
        (fun t => Complex.exp (-k * (t : ℂ)) * RKer (s * k) t p.2) t
    have hrew : (fun p : ℝ × ℝ =>
        ∫ t in Ici (max (max p.1 p.2) xRight), Complex.exp (-k * (t : ℂ)) * RKer (s * k) t p.2) =
        fun p => ∫ t, F p t := funext fun p => (MeasureTheory.integral_indicator measurableSet_Ici).symm
    rw [hrew]
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
    set M0 := CR * Real.exp (xRight / 128 + (3 / 5 : ℝ) * (|p₀.2| + 1) + (|p₀.2| + 1) / 32)
    let bound : ℝ → ℝ := (Ici xRight).indicator (fun t => M0 * Real.exp (-(1 / 2 : ℝ) * (t - xRight)))
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff measurableSet_Ici]
      exact (integrableOn_exp_neg_half xRight).1.const_mul M0
    refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun p =>
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ))).mul
          (hRK_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable.indicator measurableSet_Ici
    · refine Filter.Eventually.mono (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp => ?_
      have h2 : |p.2| ≤ |p₀.2| + 1 := by
        have hd : ‖p.2 - p₀.2‖ < 1 := lt_of_le_of_lt (norm_snd_le (p - p₀)) (by rwa [dist_eq_norm] at hp)
        rw [Real.norm_eq_abs] at hd; linarith [abs_sub_abs_le_abs_sub p.2 p₀.2]
      refine Eventually.of_forall fun t => ?_
      unfold F bound
      by_cases ht : t ∈ Ici (max (max p.1 p.2) xRight)
      · have htR : xRight ≤ t := le_trans (le_max_right _ _) ht
        have ht0 : 0 ≤ t := le_trans hxR0 htR
        have hmax_t : max p.2 xRight ≤ t :=
          le_trans (max_le (le_trans (le_max_right p.1 p.2) (le_max_left _ _)) (le_max_right _ _)) ht
        have hmax_le : max p.2 xRight - xRight ≤ |p₀.2| + 1 := by
          have : max p.2 xRight ≤ |p.2| + xRight := max_le (by linarith [le_abs_self p.2]) (by linarith [abs_nonneg p.2])
          linarith
        rw [indicator_of_mem ht, indicator_of_mem htR, norm_mul, Complex.norm_exp]
        have hre : (-k * (t : ℂ)).re ≤ (t - xRight) / 128 + xRight / 128 := by
          calc (-k * (t : ℂ)).re ≤ ‖-k * (t : ℂ)‖ := Complex.re_le_norm _
            _ = ‖k‖ * |t| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            _ = ‖k‖ * t := by rw [abs_of_nonneg ht0]
            _ ≤ (1 / 128) * t := mul_le_mul_of_nonneg_right hk_norm.le ht0
            _ = (t - xRight) / 128 + xRight / 128 := by ring
        have hRbd := (hCR (s * k) hsk).2.1 t p.2 hmax_t
        calc Real.exp (-k * (t : ℂ)).re * ‖RKer (s * k) t p.2‖ ≤
              Real.exp ((t - xRight) / 128 + xRight / 128) *
                (CR * Real.exp (-(3 / 5 : ℝ) * (t - max p.2 xRight) + |p.2| / 32)) := by gcongr
          _ = CR * (Real.exp ((t - xRight) / 128 + xRight / 128) *
                Real.exp (-(3 / 5 : ℝ) * (t - max p.2 xRight) + |p.2| / 32)) := by ring
          _ = CR * Real.exp ((t - xRight) / 128 + xRight / 128 +
                (-(3 / 5 : ℝ) * (t - max p.2 xRight) + |p.2| / 32)) := by rw [← Real.exp_add]
          _ ≤ CR * Real.exp ((xRight / 128 + (3 / 5 : ℝ) * (|p₀.2| + 1) + (|p₀.2| + 1) / 32) +
                -(1 / 2 : ℝ) * (t - xRight)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCR_pos.le
          _ = M0 * Real.exp (-(1 / 2 : ℝ) * (t - xRight)) := by unfold M0; rw [Real.exp_add]; ring
      · rw [indicator_of_notMem ht, norm_zero]
        by_cases htR : t ∈ Ici xRight
        · rw [indicator_of_mem htR]; unfold M0; positivity
        · rw [indicator_of_notMem htR]
    · set c₀ := max (max p₀.1 p₀.2) xRight
      have hne : ∀ᵐ t : ℝ, t ≠ c₀ := by
        have h1 : ({c₀} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton c₀
        filter_upwards [h1] with t ht
        exact fun h => ht h
      filter_upwards [hne] with t htc
      have hf_cont : ContinuousAt (fun p : ℝ × ℝ => Complex.exp (-k * (t : ℂ)) * RKer (s * k) t p.2) p₀ :=
        (continuous_const.mul (hRK_cont.comp (continuous_const.prodMk continuous_snd))).continuousAt
      rcases lt_or_gt_of_ne htc with hlt | hgt
      · have hev : ∀ᶠ p in 𝓝 p₀, F p t = 0 :=
          (hc_cont.continuousAt.eventually (Ioi_mem_nhds hlt)).mono fun p hp =>
            indicator_of_notMem (fun hm => not_lt.mpr hm hp) _
        exact continuousAt_const.congr (hev.mono fun p hp => hp.symm)
      · have hev : ∀ᶠ p in 𝓝 p₀, F p t = Complex.exp (-k * (t : ℂ)) * RKer (s * k) t p.2 :=
          (hc_cont.continuousAt.eventually (Iio_mem_nhds hgt)).mono fun p hp =>
            indicator_of_mem hp.le _
        exact hf_cont.congr (hev.mono fun p hp => hp.symm)
  unfold CKer
  exact ((hP.add hL).add hM).add hR

set_option maxHeartbeats 600000 in
/-- Holomorphy of `k ↦ CKer k s x y` on `ball 0 deltaS` for fixed `s ∈ ball 1 deltaS` and `x, y : ℝ`. -/
lemma CKer_differentiableOn_k {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) deltaS) (x y : ℝ) :
    DifferentiableOn ℂ (fun k => CKer k s x y) (Metric.ball (0 : ℂ) deltaS) := by
  intro k₀ hk₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hsk0 : ‖s * k₀‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk₀ hs
  have hsk0_128 : ‖s * k₀‖ ≤ 1 / 128 := hsk0.trans deltaR_le
  have hW0_ne : wronskH (s * k₀) ≠ 0 := by
    have := half_le_norm_wronskH hsk0; intro h0; rw [h0, norm_zero] at this; linarith
  have hmul_d : DifferentiableAt ℂ (fun k => s * k) k₀ := differentiableAt_id.const_mul s
  have huP_d : DifferentiableAt ℂ (fun k => uPlusH (s * k) y) k₀ :=
    (uPlusH_differentiableAt (by linarith) y).comp k₀ hmul_d
  have hW_d : DifferentiableAt ℂ (fun k => wronskH (s * k)) k₀ :=
    (wronskH_differentiableAt (by linarith)).comp k₀ hmul_d
  set b := min (min x y) xLeft
  set c := max (max x y) xRight
  have hbL : b ≤ xLeft := min_le_right _ _
  have hcR : xRight ≤ c := le_max_right _ _
  -- Choose a sub-ball `ball k₀ r ⊆ ball 0 deltaS`
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_ball.mem_nhds hk₀ |> Metric.mem_nhds_iff.mp
  -- Piece 1: `CKerP`
  have hP : DifferentiableAt ℂ (fun k => CKerP k s x y) k₀ := by
    unfold CKerP
    refine (((differentiableAt_const _).fun_mul ?_).fun_mul huP_d).fun_div hW_d hW0_ne
    exact ((((differentiableAt_id.fun_neg).mul_const (x : ℂ)).fun_add
      ((differentiableAt_id.const_mul (1 + s)).mul_const (b : ℂ)))).cexp
  -- Piece 2: `CKerL`
  have hL : DifferentiableAt ℂ (fun k => CKerL k s x y) k₀ := by
    unfold CKerL
    have hpre : DifferentiableAt ℂ (fun k =>
        (s ^ 2 - 1) * (k / 2) * (Complex.exp (-k * (x : ℂ)) * uPlusH (s * k) y / wronskH (s * k))) k₀ :=
      ((differentiableAt_id.div_const 2).const_mul (s ^ 2 - 1)).fun_mul
        (((((differentiableAt_id.fun_neg).mul_const (x : ℂ)).cexp).fun_mul huP_d).fun_div hW_d hW0_ne)
    have hint_d : DifferentiableAt ℂ (fun k =>
        ∫ t in Iic b, Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)) k₀ := by
      refine (hasDerivAt_setIntegral_of_holo_bound measurableSet_Iic hr_pos
        ((integrableOn_exp_31_32 b).1.const_mul (12 * CqLeft))
        (fun t _ => by have := CqLeft_pos; positivity)
        (fun k hk => ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((1 + s) * k * (t : ℂ))).mul
          ((continuous_extIic (leftH (s * k))).sub continuous_const)).aestronglyMeasurable)
        (fun t ht k hk => ?_)
        (fun k hk t ht => leftTail_integrand_bound (hr_sub hk) hs (le_trans ht hbL))).differentiableAt
      refine DifferentiableAt.differentiableWithinAt ?_
      have hsk_lt : ‖s * k‖ < 1 / 32 := norm_mul_lt_32_of_mem (hr_sub hk) hs
      have h1 : DifferentiableAt ℂ (fun z => Complex.exp ((1 + s) * z * (t : ℂ))) k :=
        ((differentiableAt_id.const_mul (1 + s)).mul_const (t : ℂ)).cexp
      have htL : t ≤ xLeft := le_trans ht hbL
      have h2 : DifferentiableAt ℂ (fun z => extIic (leftH (s * z)) t - 1) k :=
        extIic_leftH_sub_one_comp_differentiableAt (g := fun z => s * z)
          (differentiableAt_fun_id.const_mul s) hsk_lt htL
      exact h1.fun_mul h2
    exact hpre.fun_mul hint_d
  -- Piece 3: `CKerM`
  have hM : DifferentiableAt ℂ (fun k => CKerM k s x y) k₀ := by
    unfold CKerM
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    have hpre : DifferentiableAt ℂ (fun k => (s ^ 2 - 1) * (k / 2)) k₀ :=
      (differentiableAt_id.div_const 2).const_mul (s ^ 2 - 1)
    set M3 := CR * Real.exp ((|x| + max |b| |c|) / 128 + (max |b| |c| + |y|) / 32)
    have hB_int : IntegrableOn (fun _ : ℝ => M3) (Ioc b c) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hint_d : DifferentiableAt ℂ (fun k =>
        ∫ t in Ioc b c, Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y) k₀ := by
      refine (hasDerivAt_setIntegral_of_holo_bound measurableSet_Ioc hr_pos hB_int
        (fun _ _ => by unfold M3; positivity)
        (fun k hk => by
          have hsk_k : ‖s * k‖ ≤ 1 / 128 := (norm_mul_le_deltaR_of_mem (hr_sub hk) hs).trans deltaR_le
          exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * ((|x - t| : ℝ) : ℂ))).mul
            (RKer_continuous_left (by linarith) y)).aestronglyMeasurable)
        (fun t _ k hk => by
          refine DifferentiableAt.differentiableWithinAt ?_
          have h1 : DifferentiableAt ℂ (fun z => Complex.exp (-z * ((|x - t| : ℝ) : ℂ))) k :=
            (differentiableAt_id.fun_neg.mul_const _).cexp
          have h2 : DifferentiableAt ℂ (fun z => RKer (s * z) t y) k :=
            RKer_comp_differentiableAt (g := fun z => s * z) (differentiableAt_fun_id.const_mul s)
              (norm_mul_le_deltaR_of_mem (hr_sub hk) hs) t y
          exact h1.fun_mul h2)
        (fun k hk t ht => by
          have hk_n : ‖k‖ < 1 / 128 :=
            lt_of_lt_of_le (by have := hr_sub hk; rwa [Metric.mem_ball, dist_zero_right] at this) deltaS_le_128
          have ht_abs : |t| ≤ max |b| |c| := by
            rw [abs_le]; constructor
            · exact le_trans (neg_le_neg (le_max_left |b| |c|)) (le_trans (neg_abs_le b) ht.1.le)
            · exact le_trans ht.2 (le_trans (le_abs_self c) (le_max_right |b| |c|))
          have hxt : |x - t| ≤ |x| + |t| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-t)
          rw [norm_mul, Complex.norm_exp]
          have hre : (-k * ((|x - t| : ℝ) : ℂ)).re ≤ (|x| + max |b| |c|) / 128 := by
            calc (-k * ((|x - t| : ℝ) : ℂ)).re ≤ ‖-k * ((|x - t| : ℝ) : ℂ)‖ := Complex.re_le_norm _
              _ = ‖k‖ * |x - t| := by
                    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
              _ ≤ (1 / 128) * (|x| + max |b| |c|) :=
                    mul_le_mul hk_n.le (by linarith) (abs_nonneg _) (by norm_num)
              _ = (|x| + max |b| |c|) / 128 := by ring
          have hR := (hCR (s * k) (norm_mul_le_deltaR_of_mem (hr_sub hk) hs)).1 t y
          calc Real.exp (-k * ((|x - t| : ℝ) : ℂ)).re * ‖RKer (s * k) t y‖ ≤
                Real.exp ((|x| + max |b| |c|) / 128) * (CR * Real.exp ((|t| + |y|) / 32)) := by gcongr
            _ = CR * (Real.exp ((|x| + max |b| |c|) / 128) * Real.exp ((|t| + |y|) / 32)) := by ring
            _ = CR * Real.exp ((|x| + max |b| |c|) / 128 + (|t| + |y|) / 32) := by rw [← Real.exp_add]
            _ ≤ M3 := by unfold M3; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCR_pos.le)).differentiableAt
    exact hpre.fun_mul hint_d
  -- Piece 4: `CKerR`
  have hR : DifferentiableAt ℂ (fun k => CKerR k s x y) k₀ := by
    unfold CKerR
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    have hpre : DifferentiableAt ℂ (fun k => (s ^ 2 - 1) * (k / 2) * Complex.exp (k * (x : ℂ))) k₀ :=
      ((differentiableAt_id.div_const 2).const_mul (s ^ 2 - 1)).fun_mul
        ((differentiableAt_id.mul_const (x : ℂ)).cexp)
    have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
    have hc0 : 0 ≤ c := le_trans hxR0 hcR
    have hmax_le_c : max y xRight ≤ c :=
      max_le (le_trans (le_max_right x y) (le_max_left _ _)) hcR
    set M4 := CR * Real.exp (c / 128 + |y| / 32)
    have hint_d : DifferentiableAt ℂ (fun k =>
        ∫ t in Ici c, Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y) k₀ := by
      refine (hasDerivAt_setIntegral_of_holo_bound measurableSet_Ici hr_pos
        ((integrableOn_exp_neg_half c).1.const_mul M4)
        (fun _ _ => by unfold M4; positivity)
        (fun k hk => by
          have hsk_k : ‖s * k‖ ≤ 1 / 128 := (norm_mul_le_deltaR_of_mem (hr_sub hk) hs).trans deltaR_le
          exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ))).mul
            (RKer_continuous_left (by linarith) y)).aestronglyMeasurable)
        (fun t _ k hk => by
          refine DifferentiableAt.differentiableWithinAt ?_
          have h1 : DifferentiableAt ℂ (fun z => Complex.exp (-z * (t : ℂ))) k :=
            (differentiableAt_id.fun_neg.mul_const (t : ℂ)).cexp
          have h2 : DifferentiableAt ℂ (fun z => RKer (s * z) t y) k :=
            RKer_comp_differentiableAt (g := fun z => s * z) (differentiableAt_fun_id.const_mul s)
              (norm_mul_le_deltaR_of_mem (hr_sub hk) hs) t y
          exact h1.fun_mul h2)
        (fun k hk t ht => by
          have hk_n : ‖k‖ < 1 / 128 :=
            lt_of_lt_of_le (by have := hr_sub hk; rwa [Metric.mem_ball, dist_zero_right] at this) deltaS_le_128
          have htc : c ≤ t := ht
          have ht0 : 0 ≤ t := le_trans hc0 htc
          rw [norm_mul, Complex.norm_exp]
          have hre : (-k * (t : ℂ)).re ≤ (t - c) / 128 + c / 128 := by
            calc (-k * (t : ℂ)).re ≤ ‖-k * (t : ℂ)‖ := Complex.re_le_norm _
              _ = ‖k‖ * |t| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
              _ = ‖k‖ * t := by rw [abs_of_nonneg ht0]
              _ ≤ (1 / 128) * t := mul_le_mul_of_nonneg_right hk_n.le ht0
              _ = (t - c) / 128 + c / 128 := by ring
          have hRbd := (hCR (s * k) (norm_mul_le_deltaR_of_mem (hr_sub hk) hs)).2.1 t y (le_trans hmax_le_c ht)
          calc Real.exp (-k * (t : ℂ)).re * ‖RKer (s * k) t y‖ ≤
                Real.exp ((t - c) / 128 + c / 128) *
                  (CR * Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by gcongr
            _ = CR * (Real.exp ((t - c) / 128 + c / 128) *
                  Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by ring
            _ = CR * Real.exp (((t - c) / 128 + -(3 / 5 : ℝ) * (t - max y xRight)) + (c / 128 + |y| / 32)) := by
                  rw [← Real.exp_add]; exact congrArg (CR * Real.exp ·) (by ring)
            _ ≤ CR * Real.exp (-(1 / 2 : ℝ) * (t - c) + (c / 128 + |y| / 32)) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCR_pos.le
            _ = M4 * Real.exp (-(1 / 2 : ℝ) * (t - c)) := by unfold M4; rw [Real.exp_add]; ring)).differentiableAt
    exact hpre.fun_mul hint_d
  unfold CKer
  exact ((hP.fun_add hL).fun_add hM).fun_add hR

set_option maxHeartbeats 600000 in
/-- Holomorphy of `s ↦ CKer k s x y` on `ball 1 deltaS` for fixed `k ∈ ball 0 deltaS` and `x, y : ℝ`. -/
lemma CKer_differentiableOn_s {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS) (x y : ℝ) :
    DifferentiableOn ℂ (fun s => CKer k s x y) (Metric.ball (1 : ℂ) deltaS) := by
  intro s₀ hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hsk0 : ‖s₀ * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs₀
  have hsk0_128 : ‖s₀ * k‖ ≤ 1 / 128 := hsk0.trans deltaR_le
  have hW0_ne : wronskH (s₀ * k) ≠ 0 := by
    have := half_le_norm_wronskH hsk0; intro h0; rw [h0, norm_zero] at this; linarith
  have hmul_d : DifferentiableAt ℂ (fun s => s * k) s₀ := differentiableAt_fun_id.mul_const k
  have huP_d : DifferentiableAt ℂ (fun s => uPlusH (s * k) y) s₀ :=
    (uPlusH_differentiableAt (by linarith) y).comp s₀ hmul_d
  have hW_d : DifferentiableAt ℂ (fun s => wronskH (s * k)) s₀ :=
    (wronskH_differentiableAt (by linarith)).comp s₀ hmul_d
  set b := min (min x y) xLeft
  set c := max (max x y) xRight
  have hbL : b ≤ xLeft := min_le_right _ _
  have hcR : xRight ≤ c := le_max_right _ _
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_ball.mem_nhds hs₀ |> Metric.mem_nhds_iff.mp
  -- Piece 1: `CKerP`
  have hP : DifferentiableAt ℂ (fun s => CKerP k s x y) s₀ := by
    unfold CKerP
    refine ((((differentiableAt_id.sub_const 1).div_const 2).fun_mul ?_).fun_mul huP_d).fun_div hW_d hW0_ne
    exact ((differentiableAt_const _).fun_add
      ((((differentiableAt_const (1 : ℂ)).fun_add differentiableAt_id).mul_const k).mul_const (b : ℂ))).cexp
  -- Piece 2: `CKerL`
  have hL : DifferentiableAt ℂ (fun s => CKerL k s x y) s₀ := by
    unfold CKerL
    have hpre : DifferentiableAt ℂ (fun s =>
        (s ^ 2 - 1) * (k / 2) * (Complex.exp (-k * (x : ℂ)) * uPlusH (s * k) y / wronskH (s * k))) s₀ :=
      (((differentiableAt_id.pow 2).sub_const 1).mul_const (k / 2)).fun_mul
        (((differentiableAt_const _).fun_mul huP_d).fun_div hW_d hW0_ne)
    have hint_d : DifferentiableAt ℂ (fun s =>
        ∫ t in Iic b, Complex.exp ((1 + s) * k * (t : ℂ)) * (extIic (leftH (s * k)) t - 1)) s₀ := by
      refine (hasDerivAt_setIntegral_of_holo_bound measurableSet_Iic hr_pos
        ((integrableOn_exp_31_32 b).1.const_mul (12 * CqLeft))
        (fun _ _ => by have := CqLeft_pos; positivity)
        (fun s hs => ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((1 + s) * k * (t : ℂ))).mul
          ((continuous_extIic (leftH (s * k))).sub continuous_const)).aestronglyMeasurable)
        (fun t ht s hs => ?_)
        (fun s hs t ht => leftTail_integrand_bound hk (hr_sub hs) (le_trans ht hbL))).differentiableAt
      refine DifferentiableAt.differentiableWithinAt ?_
      have hsk_lt : ‖s * k‖ < 1 / 32 := norm_mul_lt_32_of_mem hk (hr_sub hs)
      have h1 : DifferentiableAt ℂ (fun z => Complex.exp ((1 + z) * k * (t : ℂ))) s :=
        ((((differentiableAt_const (1 : ℂ)).fun_add differentiableAt_id).mul_const k).mul_const (t : ℂ)).cexp
      have htL : t ≤ xLeft := le_trans ht hbL
      have h2 : DifferentiableAt ℂ (fun z => extIic (leftH (z * k)) t - 1) s :=
        extIic_leftH_sub_one_comp_differentiableAt (g := fun z => z * k)
          (differentiableAt_fun_id.mul_const k) hsk_lt htL
      exact h1.fun_mul h2
    exact hpre.fun_mul hint_d
  -- Piece 3: `CKerM`
  have hM : DifferentiableAt ℂ (fun s => CKerM k s x y) s₀ := by
    unfold CKerM
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    have hk_n : ‖k‖ < 1 / 128 :=
      lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_zero_right] at hk) deltaS_le_128
    have hpre : DifferentiableAt ℂ (fun s => (s ^ 2 - 1) * (k / 2)) s₀ :=
      ((differentiableAt_id.pow 2).sub_const 1).mul_const (k / 2)
    set M3 := CR * Real.exp ((|x| + max |b| |c|) / 128 + (max |b| |c| + |y|) / 32)
    have hB_int : IntegrableOn (fun _ : ℝ => M3) (Ioc b c) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hint_d : DifferentiableAt ℂ (fun s =>
        ∫ t in Ioc b c, Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer (s * k) t y) s₀ := by
      refine (hasDerivAt_setIntegral_of_holo_bound measurableSet_Ioc hr_pos hB_int
        (fun _ _ => by unfold M3; positivity)
        (fun s hs => by
          have hsk_s : ‖s * k‖ ≤ 1 / 128 := (norm_mul_le_deltaR_of_mem hk (hr_sub hs)).trans deltaR_le
          exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * ((|x - t| : ℝ) : ℂ))).mul
            (RKer_continuous_left (by linarith) y)).aestronglyMeasurable)
        (fun t _ s hs => by
          refine DifferentiableAt.differentiableWithinAt ?_
          have h2 : DifferentiableAt ℂ (fun z => RKer (z * k) t y) s :=
            RKer_comp_differentiableAt (g := fun z => z * k) (differentiableAt_fun_id.mul_const k)
              (norm_mul_le_deltaR_of_mem hk (hr_sub hs)) t y
          exact h2.const_mul _)
        (fun s hs t ht => by
          have ht_abs : |t| ≤ max |b| |c| := by
            rw [abs_le]; constructor
            · exact le_trans (neg_le_neg (le_max_left |b| |c|)) (le_trans (neg_abs_le b) ht.1.le)
            · exact le_trans ht.2 (le_trans (le_abs_self c) (le_max_right |b| |c|))
          have hxt : |x - t| ≤ |x| + |t| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-t)
          rw [norm_mul, Complex.norm_exp]
          have hre : (-k * ((|x - t| : ℝ) : ℂ)).re ≤ (|x| + max |b| |c|) / 128 := by
            calc (-k * ((|x - t| : ℝ) : ℂ)).re ≤ ‖-k * ((|x - t| : ℝ) : ℂ)‖ := Complex.re_le_norm _
              _ = ‖k‖ * |x - t| := by
                    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
              _ ≤ (1 / 128) * (|x| + max |b| |c|) :=
                    mul_le_mul hk_n.le (by linarith) (abs_nonneg _) (by norm_num)
              _ = (|x| + max |b| |c|) / 128 := by ring
          have hR := (hCR (s * k) (norm_mul_le_deltaR_of_mem hk (hr_sub hs))).1 t y
          calc Real.exp (-k * ((|x - t| : ℝ) : ℂ)).re * ‖RKer (s * k) t y‖ ≤
                Real.exp ((|x| + max |b| |c|) / 128) * (CR * Real.exp ((|t| + |y|) / 32)) := by gcongr
            _ = CR * (Real.exp ((|x| + max |b| |c|) / 128) * Real.exp ((|t| + |y|) / 32)) := by ring
            _ = CR * Real.exp ((|x| + max |b| |c|) / 128 + (|t| + |y|) / 32) := by rw [← Real.exp_add]
            _ ≤ M3 := by unfold M3; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCR_pos.le)).differentiableAt
    exact hpre.fun_mul hint_d
  -- Piece 4: `CKerR`
  have hR : DifferentiableAt ℂ (fun s => CKerR k s x y) s₀ := by
    unfold CKerR
    obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
    have hk_n : ‖k‖ < 1 / 128 :=
      lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_zero_right] at hk) deltaS_le_128
    have hpre : DifferentiableAt ℂ (fun s => (s ^ 2 - 1) * (k / 2) * Complex.exp (k * (x : ℂ))) s₀ :=
      (((differentiableAt_id.pow 2).sub_const 1).mul_const (k / 2)).mul_const _
    have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
    have hc0 : 0 ≤ c := le_trans hxR0 hcR
    have hmax_le_c : max y xRight ≤ c :=
      max_le (le_trans (le_max_right x y) (le_max_left _ _)) hcR
    set M4 := CR * Real.exp (c / 128 + |y| / 32)
    have hint_d : DifferentiableAt ℂ (fun s =>
        ∫ t in Ici c, Complex.exp (-k * (t : ℂ)) * RKer (s * k) t y) s₀ := by
      refine (hasDerivAt_setIntegral_of_holo_bound measurableSet_Ici hr_pos
        ((integrableOn_exp_neg_half c).1.const_mul M4)
        (fun _ _ => by unfold M4; positivity)
        (fun s hs => by
          have hsk_s : ‖s * k‖ ≤ 1 / 128 := (norm_mul_le_deltaR_of_mem hk (hr_sub hs)).trans deltaR_le
          exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * (t : ℂ))).mul
            (RKer_continuous_left (by linarith) y)).aestronglyMeasurable)
        (fun t _ s hs => by
          refine DifferentiableAt.differentiableWithinAt ?_
          have h2 : DifferentiableAt ℂ (fun z => RKer (z * k) t y) s :=
            RKer_comp_differentiableAt (g := fun z => z * k) (differentiableAt_fun_id.mul_const k)
              (norm_mul_le_deltaR_of_mem hk (hr_sub hs)) t y
          exact h2.const_mul _)
        (fun s hs t ht => by
          have htc : c ≤ t := ht
          have ht0 : 0 ≤ t := le_trans hc0 htc
          rw [norm_mul, Complex.norm_exp]
          have hre : (-k * (t : ℂ)).re ≤ (t - c) / 128 + c / 128 := by
            calc (-k * (t : ℂ)).re ≤ ‖-k * (t : ℂ)‖ := Complex.re_le_norm _
              _ = ‖k‖ * |t| := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
              _ = ‖k‖ * t := by rw [abs_of_nonneg ht0]
              _ ≤ (1 / 128) * t := mul_le_mul_of_nonneg_right hk_n.le ht0
              _ = (t - c) / 128 + c / 128 := by ring
          have hRbd := (hCR (s * k) (norm_mul_le_deltaR_of_mem hk (hr_sub hs))).2.1 t y (le_trans hmax_le_c ht)
          calc Real.exp (-k * (t : ℂ)).re * ‖RKer (s * k) t y‖ ≤
                Real.exp ((t - c) / 128 + c / 128) *
                  (CR * Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by gcongr
            _ = CR * (Real.exp ((t - c) / 128 + c / 128) *
                  Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) := by ring
            _ = CR * Real.exp (((t - c) / 128 + -(3 / 5 : ℝ) * (t - max y xRight)) + (c / 128 + |y| / 32)) := by
                  rw [← Real.exp_add]; exact congrArg (CR * Real.exp ·) (by ring)
            _ ≤ CR * Real.exp (-(1 / 2 : ℝ) * (t - c) + (c / 128 + |y| / 32)) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCR_pos.le
            _ = M4 * Real.exp (-(1 / 2 : ℝ) * (t - c)) := by unfold M4; rw [Real.exp_add]; ring)).differentiableAt
    exact hpre.fun_mul hint_d
  unfold CKer
  exact ((hP.fun_add hL).fun_add hM).fun_add hR

/-- Helper: `∫ t in Iic b, exp (α * t) = exp (α * b) / α` whenever `0 < α.re`. -/
lemma integral_Iic_cexp {α : ℂ} (hα : 0 < α.re) (b : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (α * (t : ℂ))) (Iic b) volume ∧
      ∫ t in Iic b, Complex.exp (α * (t : ℂ)) = Complex.exp (α * (b : ℂ)) / α := by
  have hα_ne : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; exact lt_irrefl 0 hα
  have hint_r : IntegrableOn (fun t : ℝ => Real.exp (α.re * t)) (Iic b) volume := by
    have hd : ∀ t ≤ b, HasDerivAt (fun s : ℝ => α.re⁻¹ * Real.exp (α.re * s))
        (Real.exp (α.re * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (α.re * s)) (α.re * Real.exp (α.re * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul α.re).exp
      refine (h1.const_mul α.re⁻¹).congr_deriv ?_; field_simp [hα.ne']
    have hbot : Tendsto (fun s : ℝ => α.re⁻¹ * Real.exp (α.re * s)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hα tendsto_id)).const_mul α.re⁻¹
    exact integrableOn_Iic_of_deriv_nonneg hd (by fun_prop : Continuous fun t => Real.exp (α.re * t)).continuousOn
      (fun _ _ => (Real.exp_pos _).le) hbot
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (α * (t : ℂ))) (Iic b) volume := by
    refine hint_r.mono' (by fun_prop : Continuous fun t : ℝ => Complex.exp (α * (t : ℂ))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun t => ?_
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  refine ⟨hint, ?_⟩
  have hlim := intervalIntegral_tendsto_integral_Iic b hint tendsto_id
  have hbot_c : Tendsto (fun a : ℝ => Complex.exp (α * (a : ℂ)) / α) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun a : ℝ => Real.exp (α.re * a) / ‖α‖) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hα tendsto_id)).div_const ‖α‖
    refine hre.congr fun a => ?_
    rw [norm_div, Complex.norm_exp]; simp [Complex.mul_re]
  have hdiff : Tendsto (fun a : ℝ => Complex.exp (α * (b : ℂ)) / α - Complex.exp (α * (a : ℂ)) / α)
      atBot (𝓝 (Complex.exp (α * (b : ℂ)) / α - 0)) :=
    tendsto_const_nhds.sub hbot_c
  rw [sub_zero] at hdiff
  exact tendsto_nhds_unique hlim (hdiff.congr' (by
    filter_upwards [eventually_le_atBot b] with a _
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)) / α)
        (Complex.exp (α * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ))) (Complex.exp (α * (t : ℂ)) * α) t :=
        h1.cexp
      refine (h2.div_const α).congr_deriv ?_
      field_simp [hα_ne]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (α * (t : ℂ))).intervalIntegrable a b)).symm))

set_option maxHeartbeats 600000 in
/-- Exact agreement of `CKer k s x y` with the convolution `((s² - 1) k²) (G_{k²} R_{(sk)²})(x, y)`
for `0 < k.re` and real `s > 0` inside the polydisc. -/
theorem CKer_eq_conv {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS) (hk_re : 0 < k.re)
    {s : ℝ} (hs_pos : 0 < s) (hs : (s : ℂ) ∈ Metric.ball (1 : ℂ) deltaS) (x y : ℝ) :
    CKer k (s : ℂ) x y =
      (((s : ℂ) ^ 2 - 1) * k ^ 2) * ∫ t : ℝ, freeGKer k x t * RKer ((s : ℂ) * k) t y := by
  have hk_ne : k ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hk_re; exact lt_irrefl 0 hk_re
  have hsk : ‖(s : ℂ) * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hsk128 : ‖(s : ℂ) * k‖ ≤ 1 / 128 := hsk.trans deltaR_le
  have hsk_re : 0 ≤ ((s : ℂ) * k).re := by
    have : ((s : ℂ) * k).re = s * k.re := by simp [Complex.mul_re]
    rw [this]; positivity
  have h1sk_re : 0 < ((1 + (s : ℂ)) * k).re := by
    have : ((1 + (s : ℂ)) * k).re = (1 + s) * k.re := by simp [Complex.mul_re]
    rw [this]; positivity
  have h1s_ne : (1 : ℂ) + (s : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  -- Rewrite integrand as `((s^2 - 1) * (k / 2)) * f t`
  let f : ℝ → ℂ := fun t => Complex.exp (-k * ((|x - t| : ℝ) : ℂ)) * RKer ((s : ℂ) * k) t y
  have hrew_int : (fun t : ℝ => freeGKer k x t * RKer ((s : ℂ) * k) t y) =
      fun t => (2 * k)⁻¹ * f t := funext fun t => by
    unfold freeGKer f; ring
  rw [hrew_int, MeasureTheory.integral_const_mul, ← mul_assoc]
  have hcoeff : ((s : ℂ) ^ 2 - 1) * k ^ 2 * (2 * k)⁻¹ = ((s : ℂ) ^ 2 - 1) * (k / 2) := by
    field_simp [hk_ne]
  rw [hcoeff]
  -- Integrability of `f` on `ℝ` using `exists_RKer_bounds` part 3
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
  have hf_cont : Continuous f :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (-k * ((|x - t| : ℝ) : ℂ))).mul
      (RKer_continuous_left (by linarith) y)
  have hf_int : Integrable f volume := by
    set C0 := Real.exp (k.re * |x|) * (CR * Real.exp (|y| / 32))
    refine ((integrable_exp_neg_mul_abs hk_re).const_mul C0).mono' hf_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t => ?_
    unfold f
    rw [norm_mul, Complex.norm_exp]
    have hre : (-k * ((|x - t| : ℝ) : ℂ)).re = -k.re * |x - t| := by simp [Complex.mul_re]
    rw [hre]
    have htri : |t| - |x| ≤ |x - t| := by
      have := abs_sub_abs_le_abs_sub t x
      rw [abs_sub_comm] at this; exact this
    have hexp : Real.exp (-k.re * |x - t|) ≤ Real.exp (k.re * |x|) * Real.exp (-k.re * |t|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hR := (hCR ((s : ℂ) * k) hsk).2.2 hsk_re t y
    calc Real.exp (-k.re * |x - t|) * ‖RKer ((s : ℂ) * k) t y‖ ≤
          (Real.exp (k.re * |x|) * Real.exp (-k.re * |t|)) * (CR * Real.exp (|y| / 32)) := by gcongr
      _ = C0 * Real.exp (-k.re * |t|) := by unfold C0; ring
  -- Split `∫ t, f t` into `Iic b`, `Ioc b c`, `Ici c`
  set b := min (min x y) xLeft
  set c := max (max x y) xRight
  have hbL : b ≤ xLeft := min_le_right _ _
  have hcR : xRight ≤ c := le_max_right _ _
  have hbc : b ≤ c := le_trans hbL (le_trans xLeft_le_xRight hcR)
  have hsplit1 : ∫ t, f t = (∫ t in Iic b, f t) + ∫ t in Ioi b, f t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := b),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  have hsplit2 : ∫ t in Ioi b, f t = (∫ t in Ioc b c, f t) + ∫ t in Ioi c, f t := by
    rw [← Ioc_union_Ioi_eq_Ioi hbc,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  rw [hsplit1, hsplit2, ← MeasureTheory.integral_Ici_eq_integral_Ioi]
  -- Evaluate the right piece (`Ici c`)
  have hR_eq : ((s : ℂ) ^ 2 - 1) * (k / 2) * ∫ t in Ici c, f t = CKerR k (s : ℂ) x y := by
    unfold CKerR
    have hcongr : ∫ t in Ici c, f t =
        ∫ t in Ici c, Complex.exp (k * (x : ℂ)) * (Complex.exp (-k * (t : ℂ)) * RKer ((s : ℂ) * k) t y) := by
      refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      have hxt : x ≤ t := le_trans (le_trans (le_max_left x y) (le_max_left _ _)) ht
      have habs : |x - t| = t - x := by rw [abs_of_nonpos (sub_nonpos.mpr hxt)]; ring
      unfold f
      rw [habs, Complex.ofReal_sub, ← mul_assoc, ← Complex.exp_add]
      exact congrArg (· * RKer ((s : ℂ) * k) t y) (congrArg Complex.exp (by ring))
    rw [hcongr, MeasureTheory.integral_const_mul]; ring
  -- Evaluate the left piece (`Iic b`)
  have hPL_eq : ((s : ℂ) ^ 2 - 1) * (k / 2) * ∫ t in Iic b, f t =
      CKerP k (s : ℂ) x y + CKerL k (s : ℂ) x y := by
    set pre : ℂ := Complex.exp (-k * (x : ℂ)) * uPlusH ((s : ℂ) * k) y / wronskH ((s : ℂ) * k)
    have hcongr : ∫ t in Iic b, f t =
        ∫ t in Iic b, pre * (Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) +
          Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) * (extIic (leftH ((s : ℂ) * k)) t - 1)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
      have htx : t ≤ x := le_trans ht (le_trans (min_le_left _ _) (min_le_left _ _))
      have hty : t ≤ y := le_trans ht (le_trans (min_le_left _ _) (min_le_right _ _))
      have htL : t ≤ xLeft := le_trans ht hbL
      have habs : |x - t| = x - t := abs_of_nonneg (sub_nonneg.mpr htx)
      have huM : uMinusH ((s : ℂ) * k) t =
          Complex.exp ((s : ℂ) * k * (t : ℂ)) * extIic (leftH ((s : ℂ) * k)) t := by
        unfold uMinusH leftU; simp only [htL, ↓reduceIte]
      unfold f RKer pre
      rw [habs, min_eq_left hty, max_eq_right hty, huM, Complex.ofReal_sub]
      have hexp1 : Complex.exp (-k * ((x : ℂ) - (t : ℂ))) * Complex.exp ((s : ℂ) * k * (t : ℂ)) =
          Complex.exp (-k * (x : ℂ)) * Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; exact congrArg Complex.exp (by ring)
      have halg : ∀ a1 a2 a3 a4 uP W hL : ℂ, a1 * a2 = a3 * a4 →
          a1 * (a2 * hL * uP / W) = (a3 * uP / W) * (a4 + a4 * (hL - 1)) := fun a1 a2 a3 a4 uP W hL h => by
        calc a1 * (a2 * hL * uP / W) = (a1 * a2) * hL * uP / W := by ring
          _ = (a3 * a4) * hL * uP / W := by rw [h]
          _ = (a3 * uP / W) * (a4 + a4 * (hL - 1)) := by ring
      exact halg _ _ _ _ _ _ _ hexp1
    have hint1 := (integral_Iic_cexp h1sk_re b).1
    have hval1 := (integral_Iic_cexp h1sk_re b).2
    have hint2 : IntegrableOn (fun t : ℝ =>
        Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) * (extIic (leftH ((s : ℂ) * k)) t - 1))
        (Iic b) volume := by
      have hcont : Continuous fun t : ℝ =>
          Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ)) * (extIic (leftH ((s : ℂ) * k)) t - 1) :=
        (by fun_prop : Continuous fun t : ℝ => Complex.exp ((1 + (s : ℂ)) * k * (t : ℂ))).mul
          ((continuous_extIic (leftH ((s : ℂ) * k))).sub continuous_const)
      refine ((integrableOn_exp_31_32 b).1.const_mul (12 * CqLeft)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      exact leftTail_integrand_bound hk hs (le_trans ht hbL)
    rw [hcongr, MeasureTheory.integral_const_mul, integral_add hint1 hint2, hval1]
    have hP_term : ((s : ℂ) ^ 2 - 1) * (k / 2) * (pre * (Complex.exp ((1 + (s : ℂ)) * k * (b : ℂ)) / ((1 + (s : ℂ)) * k))) =
        CKerP k (s : ℂ) x y := by
      unfold pre CKerP
      have hexp : Complex.exp (-k * (x : ℂ)) * Complex.exp ((1 + (s : ℂ)) * k * (b : ℂ)) =
          Complex.exp (-k * (x : ℂ) + (1 + (s : ℂ)) * k * (b : ℂ)) := (Complex.exp_add _ _).symm
      have hfrac : ((s : ℂ) ^ 2 - 1) * (k / 2) / ((1 + (s : ℂ)) * k) = ((s : ℂ) - 1) / 2 := by
        field_simp [h1s_ne, hk_ne]; ring
      have halg : ∀ a1 e1 e2 d uP W : ℂ,
          a1 * (e1 * uP / W * (e2 / d)) = (a1 / d) * (e1 * e2) * uP / W := fun _ _ _ _ _ _ => by ring
      rw [halg, hfrac, hexp]
    have hdist : ∀ a p t1 t2 : ℂ, a * (p * (t1 + t2)) = a * (p * t1) + a * p * t2 := fun _ _ _ _ => by ring
    rw [hdist, hP_term]
    rfl
  -- Combine all three pieces
  have hsum : ∀ a I1 I2 I3 : ℂ, a * (I1 + (I2 + I3)) = a * I1 + a * I2 + a * I3 := fun _ _ _ _ => by ring
  rw [hsum, hPL_eq, hR_eq]
  rfl

/-! ### Section 3: The Birman–Schwinger Kernel `SKer`, `SKerLp`, and Holomorphic Family `S_ext` -/

/-- The analytically continued Birman–Schwinger kernel `S(k, s; x, y) = w(x)(R_{sk}(x,y) + C(k,s;x,y))w(y)`. -/
noncomputable def SKer (k s : ℂ) (p : ℝ × ℝ) : ℂ :=
  (uVec p.1 : ℂ) * (RKer (s * k) p.1 p.2 + CKer k s p.1 p.2) * (uVec p.2 : ℂ)

/-- Uniform exponential decay bound for `SKer` on `ball 0 deltaS ×ˢ ball 1 deltaS`. -/
theorem exists_SKer_bound :
    ∃ CS : ℝ, 0 < CS ∧ ∀ k ∈ Metric.ball (0 : ℂ) deltaS, ∀ s ∈ Metric.ball (1 : ℂ) deltaS,
      ∀ p : ℝ × ℝ, ‖SKer k s p‖ ≤ CS * Real.exp (-(|p.1| + |p.2|) / 12) := by
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
  obtain ⟨CC, hCC_pos, hCC⟩ := exists_CKer_bound
  have hCw := CwDecay_pos
  set CS := CwDecay ^ 2 * (CR + CC)
  have hCS_pos : 0 < CS := by positivity
  refine ⟨CS, hCS_pos, fun k hk s hs p => ?_⟩
  have hsk : ‖s * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hR : ‖RKer (s * k) p.1 p.2‖ ≤ CR * Real.exp ((|p.1| + |p.2|) / 4) := by
    have h1 := (hCR (s * k) hsk).1 p.1 p.2
    have h2 : Real.exp ((|p.1| + |p.2|) / 32) ≤ Real.exp ((|p.1| + |p.2|) / 4) :=
      Real.exp_le_exp.mpr (by have := abs_nonneg p.1; have := abs_nonneg p.2; linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCR_pos.le)
  have hC : ‖CKer k s p.1 p.2‖ ≤ CC * Real.exp ((|p.1| + |p.2|) / 4) := hCC k hk s hs p.1 p.2
  have hsum : ‖RKer (s * k) p.1 p.2 + CKer k s p.1 p.2‖ ≤ (CR + CC) * Real.exp ((|p.1| + |p.2|) / 4) := by
    calc ‖RKer (s * k) p.1 p.2 + CKer k s p.1 p.2‖ ≤
          ‖RKer (s * k) p.1 p.2‖ + ‖CKer k s p.1 p.2‖ := norm_add_le _ _
      _ ≤ CR * Real.exp ((|p.1| + |p.2|) / 4) + CC * Real.exp ((|p.1| + |p.2|) / 4) := add_le_add hR hC
      _ = (CR + CC) * Real.exp ((|p.1| + |p.2|) / 4) := by ring
  have hw1 : ‖(uVec p.1 : ℂ)‖ ≤ CwDecay * Real.exp (-|p.1| / 3) := by
    have hnn : 0 ≤ uVec p.1 := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact uVec_le_exp_neg_third p.1
  have hw2 : ‖(uVec p.2 : ℂ)‖ ≤ CwDecay * Real.exp (-|p.2| / 3) := by
    have hnn : 0 ≤ uVec p.2 := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact uVec_le_exp_neg_third p.2
  unfold SKer
  rw [norm_mul, norm_mul]
  calc ‖(uVec p.1 : ℂ)‖ * ‖RKer (s * k) p.1 p.2 + CKer k s p.1 p.2‖ * ‖(uVec p.2 : ℂ)‖ ≤
        (CwDecay * Real.exp (-|p.1| / 3)) * ((CR + CC) * Real.exp ((|p.1| + |p.2|) / 4)) *
          (CwDecay * Real.exp (-|p.2| / 3)) := by gcongr
    _ = CS * (Real.exp (-|p.1| / 3) * Real.exp ((|p.1| + |p.2|) / 4) * Real.exp (-|p.2| / 3)) := by
          unfold CS; ring
    _ = CS * Real.exp (-(|p.1| + |p.2|) / 12) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact congrArg (CS * Real.exp ·) (by ring)

lemma memLp_exp_neg_twelfth_2d :
    MemLp (fun p : ℝ × ℝ => Real.exp (-(|p.1| + |p.2|) / 12)) 2 (volume.prod volume) := by
  have hcont : Continuous fun p : ℝ × ℝ => Real.exp (-(|p.1| + |p.2|) / 12) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 / 6 : ℝ) * |p.1|) * Real.exp (-(1 / 6 : ℝ) * |p.2|)) (volume.prod volume) :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 6)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 6))
  refine hprod.congr (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

lemma SKer_continuous {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    Continuous (SKer k s) := by
  have hsk128 : ‖s * k‖ ≤ 1 / 128 := (norm_mul_le_deltaR_of_mem hk hs).trans deltaR_le
  have hu1 : Continuous fun p : ℝ × ℝ => (uVec p.1 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_uVec.comp continuous_fst)
  have hu2 : Continuous fun p : ℝ × ℝ => (uVec p.2 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_uVec.comp continuous_snd)
  unfold SKer
  exact (hu1.mul ((RKer_continuous (by linarith)).add (CKer_continuous hk hs))).mul hu2

lemma SKer_memLp {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    MemLp (SKer k s) 2 (volume.prod volume) := by
  obtain ⟨CS, hCS_pos, hCS⟩ := exists_SKer_bound
  refine (memLp_exp_neg_twelfth_2d.const_mul CS).mono' (SKer_continuous hk hs).aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => hCS k hk s hs p

open Classical in
/-- `L²(ℝ²)` kernel element representing `SKer k s` on the polydisc (and `0` outside). -/
noncomputable def SKerLp (k s : ℂ) : L2R2 :=
  if h : k ∈ Metric.ball (0 : ℂ) deltaS ∧ s ∈ Metric.ball (1 : ℂ) deltaS then
    (SKer_memLp h.1 h.2).toLp (SKer k s)
  else 0

lemma SKerLp_eq_toLp {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    SKerLp k s = (SKer_memLp hk hs).toLp (SKer k s) := by
  classical
  unfold SKerLp; simp only [hk, hs, and_self, ↓reduceDIte]

lemma SKerLp_coeFn_ae {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    (SKerLp k s : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume] SKer k s := by
  rw [SKerLp_eq_toLp hk hs]
  exact MemLp.coeFn_toLp (SKer_memLp hk hs)

/-- **The holomorphic Hilbert–Schmidt extension** `S_ext(k, s)` on `ball 0 deltaS ×ˢ ball 1 deltaS`. -/
noncomputable def S_ext (k s : ℂ) : L2R →L[ℂ] L2R :=
  kerOpLp (SKerLp k s)

lemma S_ext_eq_kerOp {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    S_ext k s = kerOp (μ := volume) (SKer k s) (SKer_continuous hk hs).measurable
      (lintegral_sq_lt_top_of_memLp (SKer_memLp hk hs)) := by
  unfold S_ext
  rw [SKerLp_eq_toLp hk hs]
  exact kerOpLp_toLp (SKer_continuous hk hs).measurable (SKer_memLp hk hs)

lemma S_ext_apply_ae {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) (g : L2R) :
    (S_ext k s g : ℝ → ℂ) =ᵐ[volume] fun x => ∫ y, SKer k s (x, y) * g y := by
  rw [S_ext_eq_kerOp hk hs]
  exact kerOp_apply_ae (μ := volume) (SKer k s) (SKer_continuous hk hs).measurable
    (lintegral_sq_lt_top_of_memLp (SKer_memLp hk hs)) g

theorem S_ext_compact {k s : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    IsCompactOperator (S_ext k s) := by
  rw [S_ext_eq_kerOp hk hs]
  exact kerOp_compact_of_continuous_complex (SKer_continuous hk hs) (SKer_memLp hk hs)

theorem S_ext_isHS_and_hsNorm_le {ι : Type*} (b : HilbertBasis ι ℂ L2R) (k s : ℂ) :
    BasisTrace.IsHS b (S_ext k s) ∧ BasisTrace.hsNorm b (S_ext k s) ≤ ‖SKerLp k s‖ :=
  kerOpLp_isHS_and_hsNorm_le b (SKerLp k s)

lemma SKer_differentiableOn_k {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) deltaS) (p : ℝ × ℝ) :
    DifferentiableOn ℂ (fun k => SKer k s p) (Metric.ball (0 : ℂ) deltaS) := by
  intro k hk
  refine DifferentiableAt.differentiableWithinAt ?_
  have hR : DifferentiableAt ℂ (fun z => RKer (s * z) p.1 p.2) k :=
    RKer_comp_differentiableAt (g := fun z => s * z) (differentiableAt_fun_id.const_mul s)
      (norm_mul_le_deltaR_of_mem hk hs) p.1 p.2
  have hC : DifferentiableAt ℂ (fun z => CKer z s p.1 p.2) k :=
    (CKer_differentiableOn_k hs p.1 p.2).differentiableAt (Metric.isOpen_ball.mem_nhds hk)
  unfold SKer
  exact ((hR.fun_add hC).const_mul (uVec p.1 : ℂ)).mul_const (uVec p.2 : ℂ)

lemma SKer_differentiableOn_s {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS) (p : ℝ × ℝ) :
    DifferentiableOn ℂ (fun s => SKer k s p) (Metric.ball (1 : ℂ) deltaS) := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hR : DifferentiableAt ℂ (fun z => RKer (z * k) p.1 p.2) s :=
    RKer_comp_differentiableAt (g := fun z => z * k) (differentiableAt_fun_id.mul_const k)
      (norm_mul_le_deltaR_of_mem hk hs) p.1 p.2
  have hC : DifferentiableAt ℂ (fun z => CKer k z p.1 p.2) s :=
    (CKer_differentiableOn_s hk p.1 p.2).differentiableAt (Metric.isOpen_ball.mem_nhds hs)
  unfold SKer
  exact ((hR.fun_add hC).const_mul (uVec p.1 : ℂ)).mul_const (uVec p.2 : ℂ)

/-- Joint Fréchet differentiability of `(k, s) ↦ SKerLp k s ∈ L²(ℝ²)` at every `(k₀, s₀)` in the
polydisc, with explicit partial derivative kernels `D₁, D₂ ∈ L²(ℝ²)`. -/
theorem SKerLp_hasFDerivAt {k₀ s₀ : ℂ} (hk₀ : k₀ ∈ Metric.ball (0 : ℂ) deltaS)
    (hs₀ : s₀ ∈ Metric.ball (1 : ℂ) deltaS) :
    ∃ (hD1 : MemLp (fun p => deriv (fun k => SKer k s₀ p) k₀) 2 (volume.prod volume))
      (hD2 : MemLp (fun p => deriv (fun s => SKer k₀ s p) s₀) 2 (volume.prod volume)),
      HasFDerivAt (fun q : ℂ × ℂ => SKerLp q.1 q.2)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (hD1.toLp _) +
          (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (hD2.toLp _))
        (k₀, s₀) := by
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hk₀)
  obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hs₀)
  set r := min r1 r2
  have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
  have hrk : Metric.ball k₀ r ⊆ Metric.ball (0 : ℂ) deltaS :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr1_sub
  have hrs : Metric.ball s₀ r ⊆ Metric.ball (1 : ℂ) deltaS :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr2_sub
  obtain ⟨CS, hCS_pos, hCS⟩ := exists_SKer_bound
  exact hasFDerivAt_L2R2_of_separately_holomorphic
    (K := SKer) (KLp := fun q : ℂ × ℂ => SKerLp q.1 q.2)
    (B := fun p => CS * Real.exp (-(|p.1| + |p.2|) / 12))
    hr_pos (memLp_exp_neg_twelfth_2d.const_mul CS)
    (fun _ => by positivity)
    (fun k hk s hs => (SKer_continuous (hrk hk) (hrs hs)).aestronglyMeasurable)
    (fun p s hs => (SKer_differentiableOn_k (hrs hs) p).mono hrk)
    (fun p k hk => (SKer_differentiableOn_s (hrk hk) p).mono hrs)
    (fun k hk s hs p => hCS k (hrk hk) s (hrs hs) p)
    (fun k hk s hs => SKerLp_coeFn_ae (hrk hk) (hrs hs))

theorem SKerLp_differentiableOn :
    DifferentiableOn ℂ (fun q : ℂ × ℂ => SKerLp q.1 q.2)
      (Metric.ball (0 : ℂ) deltaS ×ˢ Metric.ball (1 : ℂ) deltaS) := fun q hq => by
  obtain ⟨_, _, hfd⟩ := SKerLp_hasFDerivAt hq.1 hq.2
  exact hfd.differentiableAt.differentiableWithinAt

theorem S_ext_differentiableOn :
    DifferentiableOn ℂ (fun q : ℂ × ℂ => S_ext q.1 q.2)
      (Metric.ball (0 : ℂ) deltaS ×ˢ Metric.ball (1 : ℂ) deltaS) := fun q hq => by
  obtain ⟨_, _, hfd⟩ := SKerLp_hasFDerivAt hq.1 hq.2
  have hd : DifferentiableAt ℂ (fun q : ℂ × ℂ => kerOpLp (SKerLp q.1 q.2)) q :=
    kerOpLp.differentiableAt.comp q hfd.differentiableAt
  exact hd.differentiableWithinAt

/-- Conjugation symmetry of `SKer` for real `s` in `ball 1 deltaS`. -/
lemma SKer_conj {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    {s : ℝ} (hs : (s : ℂ) ∈ Metric.ball (1 : ℂ) deltaS) (p : ℝ × ℝ) :
    SKer (conj k) (s : ℂ) p = conj (SKer k (s : ℂ) p) := by
  have hsk128 : ‖(s : ℂ) * k‖ ≤ 1 / 128 := (norm_mul_le_deltaR_of_mem hk hs).trans deltaR_le
  have hconj_sk : (s : ℂ) * conj k = conj ((s : ℂ) * k) := by rw [map_mul, Complex.conj_ofReal]
  unfold SKer
  rw [hconj_sk, RKer_conj (by linarith) p.1 p.2, CKer_conj hk hs p.1 p.2]
  simp only [map_mul, map_add, Complex.conj_ofReal]

/-- Pointwise complex conjugation involution on `L²(ℝ)`. -/
noncomputable def conjL2 (f : L2R) : L2R :=
  Complex.conjCLE.toContinuousLinearMap.compLp f

lemma conjL2_ae (f : L2R) : (conjL2 f : ℝ → ℂ) =ᵐ[volume] fun x => conj (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f

lemma conjL2_invol (f : L2R) : conjL2 (conjL2 f) = f := by
  apply Lp.ext
  filter_upwards [conjL2_ae (conjL2 f), conjL2_ae f] with x h1 h2
  rw [h1, h2, Complex.conj_conj]

lemma conjL2_add (f g : L2R) : conjL2 (f + g) = conjL2 f + conjL2 g := by
  apply Lp.ext
  filter_upwards [conjL2_ae (f + g), Lp.coeFn_add f g, Lp.coeFn_add (conjL2 f) (conjL2 g),
    conjL2_ae f, conjL2_ae g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, map_add, h3, Pi.add_apply, h4, h5]

lemma conjL2_smul (c : ℂ) (f : L2R) : conjL2 (c • f) = conj c • conjL2 f := by
  apply Lp.ext
  filter_upwards [conjL2_ae (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (conj c) (conjL2 f),
    conjL2_ae f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, map_mul, h3, Pi.smul_apply, smul_eq_mul, h4]

lemma conjL2_inner (f g : L2R) : ⟪conjL2 f, conjL2 g⟫_ℂ = conj ⟪f, g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hint : Integrable (fun x : ℝ => ⟪f x, g x⟫_ℂ) volume := L2.integrable_inner f g
  rw [conj_integral hint]
  refine integral_congr_ae ?_
  filter_upwards [conjL2_ae f, conjL2_ae g] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]

lemma conjL2_eL : conjL2 eL = eL := by
  apply Lp.ext
  filter_upwards [conjL2_ae eL, eL_ae] with x h1 h2
  rw [h1, h2, Complex.conj_ofReal]

/-- Operator conjugation symmetry: `S_ext (conj k) s (conjL2 f) = conjL2 (S_ext k s f)` for real `s`. -/
theorem S_ext_conjL2 {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    {s : ℝ} (hs : (s : ℂ) ∈ Metric.ball (1 : ℂ) deltaS) (f : L2R) :
    S_ext (conj k) (s : ℂ) (conjL2 f) = conjL2 (S_ext k (s : ℂ) f) := by
  have hkc : conj k ∈ Metric.ball (0 : ℂ) deltaS := by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_conj, ← dist_zero_right, ← Metric.mem_ball]
  obtain ⟨CS, hCS_pos, hCS⟩ := exists_SKer_bound
  apply Lp.ext
  filter_upwards [S_ext_apply_ae hkc hs (conjL2 f), conjL2_ae (S_ext k (s : ℂ) f),
    S_ext_apply_ae hk hs f] with x h1 h2 h3
  rw [h1, h2, h3]
  have hint_slice : Integrable (fun y : ℝ => SKer k (s : ℂ) (x, y) * f y) volume := by
    have hK_slice : MemLp (fun y : ℝ => SKer k (s : ℂ) (x, y)) 2 volume := by
      have hm : Continuous fun y : ℝ => SKer k (s : ℂ) (x, y) :=
        (SKer_continuous hk hs).comp (continuous_const.prodMk continuous_id)
      refine memLp_two_of_exp_decay hm (C := CS * Real.exp (-|x| / 12)) (a := 1 / 12)
        (by positivity) (by norm_num) fun y => ?_
      have hb := hCS k hk (s : ℂ) hs (x, y)
      calc ‖SKer k (s : ℂ) (x, y)‖ ≤ CS * Real.exp (-(|x| + |y|) / 12) := hb
        _ = (CS * Real.exp (-|x| / 12)) * Real.exp (-(1 / 12 : ℝ) * |y|) := by
              rw [mul_assoc, ← Real.exp_add]; exact congrArg (CS * Real.exp ·) (by ring)
    exact hK_slice.integrable_mul (Lp.memLp f)
  rw [conj_integral hint_slice]
  refine integral_congr_ae ?_
  filter_upwards [conjL2_ae f] with y hy
  rw [hy, SKer_conj hk hs (x, y), map_mul]

set_option maxHeartbeats 600000 in
/-- **Exact agreement** of the holomorphic extension `S_ext` with the Birman–Schwinger operator
`S_raw` on the physical half-plane `0 < k.re`, `0 < L` inside the polydisc. -/
theorem S_ext_eq_S_raw {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS) (hk_re : 0 < k.re)
    {L : ℝ} (hL : 0 < L) (hs : (Real.sqrt L : ℂ) ∈ Metric.ball (1 : ℂ) deltaS) :
    S_ext k (Real.sqrt L : ℂ) = S_raw k L := by
  set s : ℝ := Real.sqrt L
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hL
  have hs_sq : (s : ℂ) ^ 2 = (L : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hL.le]
  have hsk : ‖(s : ℂ) * k‖ ≤ deltaR := norm_mul_le_deltaR_of_mem hk hs
  have hsk128 : ‖(s : ℂ) * k‖ ≤ 1 / 128 := hsk.trans deltaR_le
  have hsk_re : 0 < ((s : ℂ) * k).re := by
    have : ((s : ℂ) * k).re = s * k.re := by simp [Complex.mul_re]
    rw [this]; positivity
  have hLk2 : (L : ℂ) * k ^ 2 = ((s : ℂ) * k) ^ 2 := by
    rw [mul_pow, hs_sq]
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
  have hR_unif : ∀ t y : ℝ, ‖RKer ((s : ℂ) * k) t y‖ ≤ CR * Real.exp (|y| / 32) :=
    (hCR ((s : ℂ) * k) hsk).2.2 hsk_re.le
  ext1 f
  apply Lp.ext
  -- Rewrite `S_raw k L f`
  set u : L2R := RRes (((s : ℂ) * k) ^ 2) (wMult f)
  have hu_eq : ROmega L (k ^ 2) (wMult f) = u := by
    unfold ROmega u; rw [hLk2]
  have hu_ae : (u : ℝ → ℂ) =ᵐ[volume] fun t => ∫ y, RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y) :=
    RRes_sq_wMult_ae hsk hsk_re f
  have hraw_eq : S_raw k L f =
      wMult (u + (((L : ℂ) - 1) * k ^ 2) • freeG k hk_re u) := by
    unfold S_raw S_raw_Omega innerM
    simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self, smul_apply, hu_eq, GRes_eq_freeG hk_re]
  rw [hraw_eq]
  -- Fubini integrability of `(t, y) ↦ freeGKer k x t * (RKer (s*k) t y * (uVec y * f y))`
  have hk_ne : k ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hk_re; exact lt_irrefl 0 hk_re
  have hCw := CwDecay_pos
  have hy_int : Integrable (fun y : ℝ => (CR * CwDecay) * (Real.exp (-(29 / 96 : ℝ) * |y|) * ‖f y‖)) volume := by
    have hdec : MemLp (fun y : ℝ => Real.exp (-(29 / 96 : ℝ) * |y|)) 2 volume := by
      have hcont : Continuous fun y : ℝ => Real.exp (-(29 / 96 : ℝ) * |y|) := by fun_prop
      rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
      refine (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 29 / 48)).congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hfn : MemLp (fun y : ℝ => ‖f y‖) 2 volume := (Lp.memLp f).norm
    exact (hdec.integrable_mul hfn).const_mul (CR * CwDecay)
  have hfub : ∀ x : ℝ, Integrable (fun p : ℝ × ℝ =>
      freeGKer k x p.1 * (RKer ((s : ℂ) * k) p.1 p.2 * ((uVec p.2 : ℂ) * f p.2)))
      (volume.prod volume) := fun x => by
    have hmeas_p : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        freeGKer k x p.1 * (RKer ((s : ℂ) * k) p.1 p.2 * ((uVec p.2 : ℂ) * f p.2)))
        (volume.prod volume) := by
      have h1 : Continuous fun p : ℝ × ℝ => freeGKer k x p.1 := by
        unfold freeGKer; fun_prop
      have h2 : Continuous fun p : ℝ × ℝ => RKer ((s : ℂ) * k) p.1 p.2 := RKer_continuous (by linarith)
      have h3 : Continuous fun p : ℝ × ℝ => (uVec p.2 : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_uVec.comp continuous_snd)
      have h4 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.prod volume) :=
        (Lp.aestronglyMeasurable f).comp_snd
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul (h3.aestronglyMeasurable.mul h4))
    set gx : ℝ → ℝ := fun t => ((2 * ‖k‖)⁻¹ * Real.exp (k.re * |x|)) * Real.exp (-k.re * |t|)
    have hgx_int : Integrable gx volume := (integrable_exp_neg_mul_abs hk_re).const_mul _
    refine (hgx_int.mul_prod hy_int).mono' hmeas_p (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have hG_bd : ‖freeGKer k x p.1‖ ≤ gx p.1 := by
      unfold freeGKer gx
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      have hre : (-k * ((|x - p.1| : ℝ) : ℂ)).re = -k.re * |x - p.1| := by simp [Complex.mul_re]
      rw [hre]
      have htri : |p.1| - |x| ≤ |x - p.1| := by
        have := abs_sub_abs_le_abs_sub p.1 x; rw [abs_sub_comm] at this; exact this
      have hexp : Real.exp (-k.re * |x - p.1|) ≤ Real.exp (k.re * |x|) * Real.exp (-k.re * |p.1|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc (2 * ‖k‖)⁻¹ * Real.exp (-k.re * |x - p.1|) ≤
            (2 * ‖k‖)⁻¹ * (Real.exp (k.re * |x|) * Real.exp (-k.re * |p.1|)) := by gcongr
        _ = (2 * ‖k‖)⁻¹ * Real.exp (k.re * |x|) * Real.exp (-k.re * |p.1|) := by ring
    have hR_bd := hR_unif p.1 p.2
    have hw_bd : ‖(uVec p.2 : ℂ)‖ ≤ CwDecay * Real.exp (-|p.2| / 3) := by
      have hnn : 0 ≤ uVec p.2 := Real.sqrt_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact uVec_le_exp_neg_third p.2
    have hRy_bd : ‖RKer ((s : ℂ) * k) p.1 p.2‖ * (‖(uVec p.2 : ℂ)‖ * ‖f p.2‖) ≤
        (CR * CwDecay) * (Real.exp (-(29 / 96 : ℝ) * |p.2|) * ‖f p.2‖) := by
      calc ‖RKer ((s : ℂ) * k) p.1 p.2‖ * (‖(uVec p.2 : ℂ)‖ * ‖f p.2‖) ≤
            (CR * Real.exp (|p.2| / 32)) * ((CwDecay * Real.exp (-|p.2| / 3)) * ‖f p.2‖) := by gcongr
        _ = (CR * CwDecay) * ((Real.exp (|p.2| / 32) * Real.exp (-|p.2| / 3)) * ‖f p.2‖) := by ring
        _ = (CR * CwDecay) * (Real.exp (-(29 / 96 : ℝ) * |p.2|) * ‖f p.2‖) := by
              rw [← Real.exp_add]
              exact congrArg (fun z => (CR * CwDecay) * (Real.exp z * ‖f p.2‖)) (by ring)
    exact mul_le_mul hG_bd hRy_bd (by positivity) (by unfold gx; positivity)
  -- Compare pointwise a.e.
  filter_upwards [S_ext_apply_ae hk hs f, wMult_ae (u + (((L : ℂ) - 1) * k ^ 2) • freeG k hk_re u),
    Lp.coeFn_add u ((((L : ℂ) - 1) * k ^ 2) • freeG k hk_re u),
    Lp.coeFn_smul (((L : ℂ) - 1) * k ^ 2) (freeG k hk_re u),
    hu_ae, freeG_ae hk_re u] with x hS hw hadd hsmul hu hG
  rw [hS, hw, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hu, hG]
  have hG_rw : ∫ t, freeGKer k x t * u t =
      ∫ t, freeGKer k x t * ∫ y, RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y) := by
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with t ht; rw [ht]
  have hG_fub : ∫ t, freeGKer k x t * ∫ y, RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y) =
      ∫ y, (∫ t, freeGKer k x t * RKer ((s : ℂ) * k) t y) * ((uVec y : ℂ) * f y) := by
    have hpull : ∀ t : ℝ, freeGKer k x t * ∫ y, RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y) =
        ∫ y, freeGKer k x t * (RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y)) := fun t =>
      (MeasureTheory.integral_const_mul _ _).symm
    simp_rw [hpull]
    rw [MeasureTheory.integral_integral_swap (hfub x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hassoc : (fun t : ℝ => freeGKer k x t * (RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y))) =
        fun t => (freeGKer k x t * RKer ((s : ℂ) * k) t y) * ((uVec y : ℂ) * f y) :=
      funext fun t => by ring
    rw [hassoc, MeasureTheory.integral_mul_const]
  rw [hG_rw, hG_fub, ← MeasureTheory.integral_const_mul]
  -- Integrability of the two `y`-integrals
  have hI1_int : Integrable (fun y : ℝ => RKer ((s : ℂ) * k) x y * ((uVec y : ℂ) * f y)) volume := by
    refine hy_int.mono' ((RKer_continuous_right (by linarith) x).aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp continuous_uVec).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul]
    have hR_bd := hR_unif x y
    have hw_bd : ‖(uVec y : ℂ)‖ ≤ CwDecay * Real.exp (-|y| / 3) := by
      have hnn : 0 ≤ uVec y := Real.sqrt_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact uVec_le_exp_neg_third y
    calc ‖RKer ((s : ℂ) * k) x y‖ * (‖(uVec y : ℂ)‖ * ‖f y‖) ≤
          (CR * Real.exp (|y| / 32)) * ((CwDecay * Real.exp (-|y| / 3)) * ‖f y‖) := by gcongr
      _ = (CR * CwDecay) * ((Real.exp (|y| / 32) * Real.exp (-|y| / 3)) * ‖f y‖) := by ring
      _ = (CR * CwDecay) * (Real.exp (-(29 / 96 : ℝ) * |y|) * ‖f y‖) := by
            rw [← Real.exp_add]
            exact congrArg (fun z => (CR * CwDecay) * (Real.exp z * ‖f y‖)) (by ring)
  have hI2_int : Integrable (fun y : ℝ =>
      (((L : ℂ) - 1) * k ^ 2) * ((∫ t, freeGKer k x t * RKer ((s : ℂ) * k) t y) * ((uVec y : ℂ) * f y))) volume := by
    have h_inner : Integrable (fun y : ℝ => ∫ t, freeGKer k x t * (RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y))) volume :=
      (hfub x).integral_prod_right
    refine (h_inner.const_mul (((L : ℂ) - 1) * k ^ 2)).congr (Eventually.of_forall fun y => ?_)
    dsimp only
    refine congrArg ((((L : ℂ) - 1) * k ^ 2) * ·) ?_
    have hassoc : (fun t : ℝ => freeGKer k x t * (RKer ((s : ℂ) * k) t y * ((uVec y : ℂ) * f y))) =
        fun t => (freeGKer k x t * RKer ((s : ℂ) * k) t y) * ((uVec y : ℂ) * f y) :=
      funext fun t => by ring
    rw [hassoc, MeasureTheory.integral_mul_const]
  rw [← integral_add hI1_int hI2_int, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hC := CKer_eq_conv hk hk_re hs_pos hs x y
  rw [hs_sq] at hC
  unfold SKer
  dsimp only
  rw [hC]
  ring

/-! ### Section 4: Identities 2 & 3 and Headline Lemma `innercountv4:analytic` -/

/-- **Identity 2** (paper line 4913): along `k = 0`,
`S_ext 0 s = thresholdOp + ((s - 1) / 2) • w ⟨ϑw, ·⟩`. -/
theorem S_ext_zero_k {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) deltaS) :
    S_ext 0 s = thresholdOp + ((s - 1) / 2) • (innerSL ℂ vL).smulRight uL := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) deltaS := Metric.mem_ball_self deltaS_pos
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
  have hR0_bd : ∀ x y : ℝ, ‖RKer 0 x y‖ ≤ CR * Real.exp (|y| / 32) :=
    (hCR 0 (by simp [deltaR_pos.le])).2.2 (by simp)
  have hCw := CwDecay_pos
  ext1 f
  apply Lp.ext
  have hv_int : Integrable (fun y : ℝ => (vVec y : ℂ) * f y) volume := by
    refine (L2.integrable_inner vL f).congr ?_
    filter_upwards [vL_ae] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hv_val : ⟪vL, f⟫_ℂ = ∫ y : ℝ, (vVec y : ℂ) * f y := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [vL_ae] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hy_dom : Integrable (fun y : ℝ => (CR * CwDecay) * (Real.exp (-(29 / 96 : ℝ) * |y|) * ‖f y‖)) volume := by
    have hdec : MemLp (fun y : ℝ => Real.exp (-(29 / 96 : ℝ) * |y|)) 2 volume := by
      have hcont : Continuous fun y : ℝ => Real.exp (-(29 / 96 : ℝ) * |y|) := by fun_prop
      rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
      refine (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 29 / 48)).congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    exact (hdec.integrable_mul (Lp.memLp f).norm).const_mul (CR * CwDecay)
  have hS0_int : ∀ x : ℝ, Integrable (fun y : ℝ => S0C (x, y) * f y) volume := fun x => by
    have hmeas : AEStronglyMeasurable (fun y : ℝ => S0C (x, y) * f y) volume :=
      (S0C_continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
    refine (hy_dom.const_mul (uVec x)).mono' hmeas (Eventually.of_forall fun y => ?_)
    have hS0_eq : S0C (x, y) = (uVec x : ℂ) * RKer 0 x y * (uVec y : ℂ) := by
      unfold S0C S0 uVec
      rw [RKer_zero]
      push_cast; ring
    rw [hS0_eq, norm_mul, norm_mul, norm_mul]
    have hux : ‖(uVec x : ℂ)‖ = uVec x := by
      have hnn : 0 ≤ uVec x := Real.sqrt_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have huy : ‖(uVec y : ℂ)‖ ≤ CwDecay * Real.exp (-|y| / 3) := by
      have hnn : 0 ≤ uVec y := Real.sqrt_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact uVec_le_exp_neg_third y
    rw [hux]
    have hR := hR0_bd x y
    calc uVec x * ‖RKer 0 x y‖ * ‖(uVec y : ℂ)‖ * ‖f y‖ ≤
          uVec x * (CR * Real.exp (|y| / 32)) * (CwDecay * Real.exp (-|y| / 3)) * ‖f y‖ := by
            have : 0 ≤ uVec x := Real.sqrt_nonneg _
            gcongr
      _ = uVec x * ((CR * CwDecay) * ((Real.exp (|y| / 32) * Real.exp (-|y| / 3)) * ‖f y‖)) := by ring
      _ = uVec x * ((CR * CwDecay) * (Real.exp (-(29 / 96 : ℝ) * |y|) * ‖f y‖)) := by
            rw [← Real.exp_add]
            exact congrArg (fun z => uVec x * ((CR * CwDecay) * (Real.exp z * ‖f y‖))) (by ring)
  have hrhs_eq : (thresholdOp + ((s - 1) / 2) • (innerSL ℂ vL).smulRight uL) f =
      thresholdOp f + ((s - 1) / 2) • (⟪vL, f⟫_ℂ • uL) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [hrhs_eq]
  filter_upwards [S_ext_apply_ae h0 hs f,
    Lp.coeFn_add (thresholdOp f) (((s - 1) / 2) • (⟪vL, f⟫_ℂ • uL)),
    Lp.coeFn_smul ((s - 1) / 2) (⟪vL, f⟫_ℂ • uL),
    Lp.coeFn_smul ⟪vL, f⟫_ℂ uL, thresholdOp_apply_ae f, uL_ae] with x hS hadd hsm1 hsm2 hT hu
  rw [hS, hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul,
    hsm2, Pi.smul_apply, smul_eq_mul, hT, hu, hv_val]
  have hterm2 : (s - 1) / 2 * ((∫ y : ℝ, (vVec y : ℂ) * f y) * (uVec x : ℂ)) =
      ∫ y : ℝ, ((s - 1) / 2 * (uVec x : ℂ)) * ((vVec y : ℂ) * f y) := by
    rw [MeasureTheory.integral_const_mul]; ring
  rw [hterm2, ← integral_add (hS0_int x) (hv_int.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  unfold SKer S0C S0 vVec uVec
  dsimp only
  rw [mul_zero, RKer_zero, CKer_zero_k]
  push_cast; ring

/-- Derivative of an even holomorphic function at `0` vanishes. -/
lemma deriv_even_zero {f : ℂ → ℂ} (hd : DifferentiableAt ℂ f 0) (heven : ∀ z, f (-z) = f z) :
    deriv f 0 = 0 := by
  have h1 : HasDerivAt f (deriv f 0) 0 := hd.hasDerivAt
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).fun_neg
  have h2 : HasDerivAt (f ∘ fun z : ℂ => -z) (deriv f 0 * (-1)) 0 :=
    h1.comp (0 : ℂ) (by simpa using hneg)
  have h2' : HasDerivAt f (-deriv f 0) 0 := by
    have heq : (f ∘ fun z : ℂ => -z) = f := funext heven
    rw [heq] at h2
    refine h2.congr_deriv ?_; ring
  have heq : deriv f 0 = -deriv f 0 := h1.unique h2'
  have h2d : (2 : ℂ) * deriv f 0 = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2d).resolve_left two_ne_zero

lemma deriv_uPlusH_zero (x : ℝ) : deriv (fun ℓ => uPlusH ℓ x) 0 = 0 :=
  deriv_even_zero (uPlusH_differentiableAt (by norm_num) x) fun ℓ => (uPlusH_even ℓ x).1

lemma deriv_uPlusMid_zero_xLeft : deriv (fun ℓ => uPlusMid ℓ xLeft) 0 = 0 :=
  deriv_even_zero (uPlusMid_differentiableAt (by norm_num) xLeft) fun ℓ => (uPlusMid_even ℓ xLeft).1

lemma deriv_uPlusMid'_zero_xLeft : deriv (fun ℓ => uPlusMid' ℓ xLeft) 0 = 0 :=
  deriv_even_zero (uPlusMid'_differentiableAt (by norm_num) ⟨le_rfl, xLeft_le_xRight⟩)
    fun ℓ => (uPlusMid_even ℓ xLeft).2

/-- Global Volterra integral representation of `uMinusH ℓ` anchored at `xLeft`. -/
lemma uMinusH_volterra_eq {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    uMinusH ℓ x = leftU ℓ xLeft + leftU' ℓ xLeft * ((x - xLeft : ℝ) : ℂ) +
      ∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * (((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t) := by
  let g : ℝ → ℂ := fun t => ((x - t : ℝ) : ℂ) * uMinusH' ℓ t + uMinusH ℓ t
  have hgd : ∀ t ∈ uIcc xLeft x, HasDerivAt g
      (((x - t : ℝ) : ℂ) * (((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t)) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => ((x - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ => x - s) (-1 : ℝ) t :=
        ((hasDerivAt_const t x).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
      simpa [Function.comp_def] using hc
    have hu := (uMinusH_spec hℓ t).1
    have hu' := (uMinusH_spec hℓ t).2
    have hprod := (hlin.fun_mul hu').fun_add hu
    refine hprod.congr_deriv ?_; ring
  have hcont : Continuous fun t : ℝ => ((x - t : ℝ) : ℂ) * (((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul (uMinusH_continuous hℓ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd (hcont.intervalIntegrable xLeft x)
  have hgx : g x = uMinusH ℓ x := by simp [g]
  have hgxL : g xLeft = ((x - xLeft : ℝ) : ℂ) * leftU' ℓ xLeft + leftU ℓ xLeft := by
    unfold g uMinusH uMinusH'; simp only [le_refl, ↓reduceIte]
  rw [hftc, hgx, hgxL]; ring

/-- Differentiating `uMinusH_volterra_eq` at `ℓ = 0` gives the Volterra equation for
`v(x) = ∂_ℓ uMinusH(0, x)`. -/
lemma deriv_uMinusH_zero_volterra (x : ℝ) :
    deriv (fun ℓ => uMinusH ℓ x) 0 =
      deriv (fun ℓ => leftU ℓ xLeft) 0 +
      deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((x - xLeft : ℝ) : ℂ) +
      ∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0) := by
  obtain ⟨CuM, hCuM2, hCuM⟩ := exists_uMinusH_bounds
  have hCuM_pos : 0 < CuM := by linarith
  -- Uniform bound on `uMinusH ℓ t` for `‖ℓ‖ ≤ 1/128` and `t ∈ [a, b]`
  set a := min xLeft x
  set b := max xLeft x
  have hab : a ≤ b := min_le_max
  have hM_unif : ∃ M : ℝ, 0 < M ∧ ∀ ℓ ∈ Metric.ball (0 : ℂ) (1 / 128), ∀ t ∈ Ioc a b,
      ‖((x - t : ℝ) : ℂ) * (((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t)‖ ≤ M := by
    set K := max |a| |b|
    set M := (|x| + K + 1) * (1 * (CuM * Real.exp (K + |xRight| + 1)))
    refine ⟨M, by positivity, fun ℓ hℓ t ht => ?_⟩
    have hℓ128 : ‖ℓ‖ ≤ 1 / 128 := by
      rw [Metric.mem_ball, dist_zero_right] at hℓ; exact hℓ.le
    have ht_abs : |t| ≤ K := by
      rw [abs_le]; constructor
      · exact le_trans (neg_le_neg (le_max_left |a| |b|)) (le_trans (neg_abs_le a) ht.1.le)
      · exact le_trans ht.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))
    have hxt : ‖((x - t : ℝ) : ℂ)‖ ≤ |x| + K + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |x - t| ≤ |x| + |t| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-t)
      linarith
    have hqℓ : ‖(innerQ t : ℂ) + ℓ ^ 2‖ ≤ 1 := by
      calc ‖(innerQ t : ℂ) + ℓ ^ 2‖ ≤ ‖(innerQ t : ℂ)‖ + ‖ℓ ^ 2‖ := norm_add_le _ _
        _ = innerQ t + ‖ℓ‖ ^ 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (innerQ_pos' t), norm_pow]
        _ ≤ 1 / 2 + (1 / 128) ^ 2 := add_le_add (innerQ_le_half t) (pow_le_pow_left₀ (norm_nonneg _) hℓ128 2)
        _ ≤ 1 := by norm_num
    have huM : ‖uMinusH ℓ t‖ ≤ CuM * Real.exp (K + |xRight| + 1) := by
      by_cases htR : t ≤ xRight
      · have h1 := (hCuM ℓ hℓ128).2.2.1 t htR
        have h2 : max (-t) 0 / 128 ≤ K + |xRight| + 1 := by
          have : max (-t) 0 ≤ |t| := max_le (neg_le_abs t) (abs_nonneg t)
          have := abs_nonneg t; have := abs_nonneg xRight; linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCuM_pos.le)
      · have htR' : xRight ≤ t := le_of_lt (lt_of_not_ge htR)
        have h1 := (hCuM ℓ hℓ128).2.2.2 t htR'
        have hγ : (gammaL ℓ).re ≤ 1 := by
          have hsq : ‖gammaL ℓ‖ ^ 2 = ‖gammaL ℓ ^ 2‖ := (norm_pow _ 2).symm
          have h1' : ‖gammaL ℓ ^ 2‖ ≤ 1 := by
            rw [gammaL_sq (by linarith)]
            calc ‖(1 / 2 : ℂ) + ℓ ^ 2‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖ℓ ^ 2‖ := norm_add_le _ _
              _ = 1 / 2 + ‖ℓ‖ ^ 2 := by rw [norm_pow]; norm_num
              _ ≤ 1 / 2 + (1 / 128) ^ 2 := by gcongr
              _ ≤ 1 := by norm_num
          have hgn : ‖gammaL ℓ‖ ≤ 1 := by nlinarith [norm_nonneg (gammaL ℓ)]
          exact (Complex.re_le_norm _).trans hgn
        have h2 : (gammaL ℓ).re * (t - xRight) ≤ K + |xRight| + 1 := by
          have htr : 0 ≤ t - xRight := sub_nonneg.mpr htR'
          have htr_le : t - xRight ≤ |t| + |xRight| := by
            linarith [le_abs_self t, neg_abs_le xRight]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCuM_pos.le)
    rw [norm_mul, norm_mul]
    calc ‖((x - t : ℝ) : ℂ)‖ * (‖(innerQ t : ℂ) + ℓ ^ 2‖ * ‖uMinusH ℓ t‖) ≤
          (|x| + K + 1) * (1 * (CuM * Real.exp (K + |xRight| + 1))) := by gcongr
      _ = M := rfl
  obtain ⟨M, hM_pos, hM_bd⟩ := hM_unif
  -- Differentiate the set integral over `Ioc a b` at `ℓ = 0`
  let F : ℂ → ℝ → ℂ := fun ℓ t => ((x - t : ℝ) : ℂ) * (((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t)
  have hB_int : IntegrableOn (fun _ : ℝ => M) (Ioc a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hI_set : HasDerivAt (fun ℓ => ∫ t in Ioc a b, F ℓ t)
      (∫ t in Ioc a b, deriv (fun ℓ => F ℓ t) 0) 0 := by
    refine hasDerivAt_setIntegral_of_holo_bound measurableSet_Ioc (by norm_num : (0 : ℝ) < 1 / 128)
      hB_int (fun _ _ => hM_pos.le) (fun ℓ hℓ => ?_) (fun t _ ℓ hℓ => ?_) hM_bd
    · have hℓ8 : ‖ℓ‖ ≤ 1 / 8 := by rw [Metric.mem_ball, dist_zero_right] at hℓ; linarith
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        (((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul
          (uMinusH_continuous hℓ8))).aestronglyMeasurable
    · refine DifferentiableAt.differentiableWithinAt ?_
      have hℓ32 : ‖ℓ‖ < 1 / 32 := by rw [Metric.mem_ball, dist_zero_right] at hℓ; linarith
      exact (((differentiableAt_const _).fun_add (differentiableAt_fun_id.pow 2)).fun_mul
        (uMinusH_differentiableAt hℓ32 t)).const_mul _
  have hF'_eq : ∀ t : ℝ, deriv (fun ℓ => F ℓ t) 0 =
      ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0) := fun t => by
    have hq0 : HasDerivAt (fun ℓ : ℂ => (innerQ t : ℂ) + ℓ ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun ℓ : ℂ => ℓ ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ))
      exact ((hasDerivAt_const (0 : ℂ) (innerQ t : ℂ)).fun_add hsq).congr_deriv (by ring)
    have hu0 : HasDerivAt (fun ℓ => uMinusH ℓ t) (deriv (fun ℓ => uMinusH ℓ t) 0) 0 :=
      (uMinusH_differentiableAt (by norm_num) t).hasDerivAt
    have hprod := (hq0.fun_mul hu0).const_mul ((x - t : ℝ) : ℂ)
    rw [hprod.deriv]; ring
  have hI_iv : HasDerivAt (fun ℓ => ∫ t in xLeft..x, F ℓ t)
      (∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0)) 0 := by
    rcases le_total xLeft x with hle | hge
    · have ha : a = xLeft := min_eq_left hle
      have hb : b = x := max_eq_right hle
      have heq1 : (fun ℓ => ∫ t in xLeft..x, F ℓ t) = fun ℓ => ∫ t in Ioc a b, F ℓ t :=
        funext fun ℓ => by rw [intervalIntegral.integral_of_le hle, ha, hb]
      have heq2 : ∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0) =
          ∫ t in Ioc a b, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0) := by
        rw [intervalIntegral.integral_of_le hle, ha, hb]
      rw [heq1, heq2]
      refine hI_set.congr_deriv ?_
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ => hF'_eq t
    · have ha : a = x := min_eq_right hge
      have hb : b = xLeft := max_eq_left hge
      have heq1 : (fun ℓ => ∫ t in xLeft..x, F ℓ t) = fun ℓ => -∫ t in Ioc a b, F ℓ t :=
        funext fun ℓ => by rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hge, ha, hb]
      have heq2 : ∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0) =
          -∫ t in Ioc a b, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0) := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hge, ha, hb]
      rw [heq1, heq2]
      refine hI_set.fun_neg.congr_deriv ?_
      rw [neg_inj]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ => hF'_eq t
  -- Differentiate both sides of `uMinusH_volterra_eq` at `0`
  have hL0 : HasDerivAt (fun ℓ => leftU ℓ xLeft) (deriv (fun ℓ => leftU ℓ xLeft) 0) 0 :=
    (leftU_differentiableAt (by norm_num) xLeft).hasDerivAt
  have hL' : HasDerivAt (fun ℓ => leftU' ℓ xLeft) (deriv (fun ℓ => leftU' ℓ xLeft) 0) 0 :=
    (leftU'_xLeft_differentiableAt (by norm_num)).hasDerivAt
  have hrhs : HasDerivAt (fun ℓ => leftU ℓ xLeft + leftU' ℓ xLeft * ((x - xLeft : ℝ) : ℂ) +
      ∫ t in xLeft..x, F ℓ t)
      (deriv (fun ℓ => leftU ℓ xLeft) 0 + deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((x - xLeft : ℝ) : ℂ) +
        ∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * deriv (fun ℓ => uMinusH ℓ t) 0)) 0 :=
    (hL0.add (hL'.mul_const _)).add hI_iv
  have hloc : (fun ℓ => uMinusH ℓ x) =ᶠ[𝓝 (0 : ℂ)]
      fun ℓ => leftU ℓ xLeft + leftU' ℓ xLeft * ((x - xLeft : ℝ) : ℂ) + ∫ t in xLeft..x, F ℓ t := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)) fun ℓ hℓ => ?_
    rw [dist_zero_right] at hℓ
    exact uMinusH_volterra_eq hℓ.le x
  exact (hrhs.congr_of_eventuallyEq hloc).deriv

/-- `v(x) = ∂_ℓ uMinusH(0, x)` is `C²` on `ℝ`, solves `v'' = q v`, with `v'(xLeft) = ∂_ℓ leftU'(0, xLeft)`. -/
lemma deriv_uMinusH_zero_ode :
    let v : ℝ → ℂ := fun x => deriv (fun ℓ => uMinusH ℓ x) 0
    let v' : ℝ → ℂ := fun x => deriv (fun ℓ => leftU' ℓ xLeft) 0 +
      ∫ t in xLeft..x, (innerQ t : ℂ) * v t
    Continuous v ∧ (∀ x : ℝ, HasDerivAt v (v' x) x) ∧
      (∀ x : ℝ, HasDerivAt v' ((innerQ x : ℂ) * v x) x) ∧
      v' xLeft = deriv (fun ℓ => leftU' ℓ xLeft) 0 := by
  intro v v'
  -- Step 1: `v` is locally bounded and measurable, so `q * v` and `t * q * v` are `IntervalIntegrable`
  obtain ⟨CuM, hCuM2, hCuM⟩ := exists_uMinusH_bounds
  have hCuM_pos : 0 < CuM := by linarith
  have hv_meas : AEStronglyMeasurable v volume := by
    refine aestronglyMeasurable_deriv_of_holo (by norm_num : (0 : ℝ) < 1 / 128) (fun ℓ hℓ => ?_)
      (Eventually.of_forall fun t => uMinusH_differentiableAt (by norm_num) t)
    have hℓ8 : ‖ℓ‖ ≤ 1 / 8 := by rw [Metric.mem_ball, dist_zero_right] at hℓ; linarith
    exact (uMinusH_continuous hℓ8).aestronglyMeasurable
  have hv_loc_bd : ∀ a b : ℝ, ∃ M : ℝ, ∀ t ∈ uIcc a b, ‖v t‖ ≤ M := fun a b => by
    set K := max |a| |b|
    set B := CuM * Real.exp (K + |xRight| + 1)
    refine ⟨2 * B / (1 / 128), fun t ht => ?_⟩
    have ht_abs : |t| ≤ K := by
      have ht' : min a b ≤ t ∧ t ≤ max a b := ht
      rw [abs_le]; constructor
      · have : -K ≤ min a b := le_min (le_trans (neg_le_neg (le_max_left |a| |b|)) (neg_abs_le a))
          (le_trans (neg_le_neg (le_max_right |a| |b|)) (neg_abs_le b))
        linarith
      · have : max a b ≤ K := max_le (le_trans (le_abs_self a) (le_max_left |a| |b|))
          (le_trans (le_abs_self b) (le_max_right |a| |b|))
        linarith
    refine cauchy_deriv_le (by norm_num : (0 : ℝ) < 1 / 128)
      (fun ℓ hℓ => (uMinusH_differentiableAt (by rw [Metric.mem_ball, dist_zero_right] at hℓ; linarith) t).differentiableWithinAt)
      (fun ℓ hℓ => ?_) (Metric.mem_ball_self (by norm_num))
    have hℓ128 : ‖ℓ‖ ≤ 1 / 128 := by rw [Metric.mem_ball, dist_zero_right] at hℓ; exact hℓ.le
    by_cases htR : t ≤ xRight
    · have h1 := (hCuM ℓ hℓ128).2.2.1 t htR
      have h2 : max (-t) 0 / 128 ≤ K + |xRight| + 1 := by
        have : max (-t) 0 ≤ |t| := max_le (neg_le_abs t) (abs_nonneg t)
        have := abs_nonneg t; have := abs_nonneg xRight; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCuM_pos.le)
    · have htR' : xRight ≤ t := le_of_lt (lt_of_not_ge htR)
      have h1 := (hCuM ℓ hℓ128).2.2.2 t htR'
      have hγ : (gammaL ℓ).re ≤ 1 := by
        have hsq : ‖gammaL ℓ‖ ^ 2 = ‖gammaL ℓ ^ 2‖ := (norm_pow _ 2).symm
        have h1' : ‖gammaL ℓ ^ 2‖ ≤ 1 := by
          rw [gammaL_sq (by linarith)]
          calc ‖(1 / 2 : ℂ) + ℓ ^ 2‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖ℓ ^ 2‖ := norm_add_le _ _
            _ = 1 / 2 + ‖ℓ‖ ^ 2 := by rw [norm_pow]; norm_num
            _ ≤ 1 / 2 + (1 / 128) ^ 2 := by gcongr
            _ ≤ 1 := by norm_num
        have hgn : ‖gammaL ℓ‖ ≤ 1 := by nlinarith [norm_nonneg (gammaL ℓ)]
        exact (Complex.re_le_norm _).trans hgn
      have h2 : (gammaL ℓ).re * (t - xRight) ≤ K + |xRight| + 1 := by
        have htr : 0 ≤ t - xRight := sub_nonneg.mpr htR'
        have htr_le : t - xRight ≤ |t| + |xRight| := by linarith [le_abs_self t, neg_abs_le xRight]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCuM_pos.le)
  have hqv_int : ∀ a b : ℝ, IntervalIntegrable (fun t => (innerQ t : ℂ) * v t) volume a b := fun a b => by
    obtain ⟨M, hM⟩ := hv_loc_bd a b
    have hM' : ∃ C : ℝ, ∀ t ∈ uIcc a b, ‖(innerQ t : ℂ) * v t‖ ≤ C := ⟨max M 0, fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (innerQ_pos' t)]
      calc innerQ t * ‖v t‖ ≤ 1 * max M 0 := mul_le_mul (by linarith [innerQ_le_half t])
            ((hM t ht).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _⟩
    obtain ⟨C, hC⟩ := hM'
    have hmeas : AEStronglyMeasurable (fun t => (innerQ t : ℂ) * v t) volume :=
      (Complex.continuous_ofReal.comp continuous_innerQ).aestronglyMeasurable.mul hv_meas
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) (C := C)).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hC t (uIoc_subset_uIcc ht)
  have htqv_int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (t : ℂ) * ((innerQ t : ℂ) * v t)) volume a b :=
    fun a b => by
    obtain ⟨M, hM⟩ := hv_loc_bd a b
    set K := max |a| |b|
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) * ((innerQ t : ℂ) * v t)) volume :=
      Complex.continuous_ofReal.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp continuous_innerQ).aestronglyMeasurable.mul hv_meas)
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      (C := K * max M 0)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht' := uIoc_subset_uIcc ht
    have ht_abs : |t| ≤ K := by
      rw [abs_le]; constructor
      · have : -K ≤ min a b := le_min (le_trans (neg_le_neg (le_max_left |a| |b|)) (neg_abs_le a))
          (le_trans (neg_le_neg (le_max_right |a| |b|)) (neg_abs_le b))
        linarith [ht'.1]
      · have : max a b ≤ K := max_le (le_trans (le_abs_self a) (le_max_left |a| |b|))
          (le_trans (le_abs_self b) (le_max_right |a| |b|))
        linarith [ht'.2]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (innerQ_pos' t)]
    calc |t| * (innerQ t * ‖v t‖) ≤ K * (1 * max M 0) :=
          mul_le_mul ht_abs (mul_le_mul (by linarith [innerQ_le_half t])
            ((hM t ht').trans (le_max_left _ _)) (norm_nonneg _) zero_le_one)
            (mul_nonneg (innerQ_pos' t).le (norm_nonneg _))
            (le_trans (abs_nonneg a) (le_max_left _ _))
      _ = K * max M 0 := by ring
  -- Rewrite `v x = vL0 + vL' * (x - xLeft) + x * I1 x - I2 x`
  have hv_split : ∀ x : ℝ, v x =
      deriv (fun ℓ => leftU ℓ xLeft) 0 + deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((x - xLeft : ℝ) : ℂ) +
      (x : ℂ) * (∫ t in xLeft..x, (innerQ t : ℂ) * v t) -
      ∫ t in xLeft..x, (t : ℂ) * ((innerQ t : ℂ) * v t) := fun x => by
    have h := deriv_uMinusH_zero_volterra x
    have hrew : (fun t : ℝ => ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * v t)) =
        fun t => (x : ℂ) * ((innerQ t : ℂ) * v t) - (t : ℂ) * ((innerQ t : ℂ) * v t) :=
      funext fun t => by rw [Complex.ofReal_sub]; ring
    dsimp only [v]
    rw [h]
    change deriv (fun ℓ => leftU ℓ xLeft) 0 + deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((x - xLeft : ℝ) : ℂ) +
        ∫ t in xLeft..x, ((x - t : ℝ) : ℂ) * ((innerQ t : ℂ) * v t) = _
    rw [hrew, intervalIntegral.integral_sub ((hqv_int xLeft x).const_mul (x : ℂ)) (htqv_int xLeft x),
      intervalIntegral.integral_const_mul]
    ring
  -- Continuity of `v` via `continuous_primitive`
  have hI1_cont : Continuous fun x : ℝ => ∫ t in xLeft..x, (innerQ t : ℂ) * v t :=
    intervalIntegral.continuous_primitive (fun a b => hqv_int a b) xLeft
  have hI2_cont : Continuous fun x : ℝ => ∫ t in xLeft..x, (t : ℂ) * ((innerQ t : ℂ) * v t) :=
    intervalIntegral.continuous_primitive (fun a b => htqv_int a b) xLeft
  have hv_cont : Continuous v := by
    have heq : v = fun x => deriv (fun ℓ => leftU ℓ xLeft) 0 +
        deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((x - xLeft : ℝ) : ℂ) +
        (x : ℂ) * (∫ t in xLeft..x, (innerQ t : ℂ) * v t) -
        ∫ t in xLeft..x, (t : ℂ) * ((innerQ t : ℂ) * v t) := funext hv_split
    rw [heq]
    exact ((continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).add
      (Complex.continuous_ofReal.mul hI1_cont)).sub hI2_cont
  -- Differentiate `v` and `v'` via FTC
  have hqv_cont : Continuous fun t : ℝ => (innerQ t : ℂ) * v t :=
    (Complex.continuous_ofReal.comp continuous_innerQ).mul hv_cont
  have htqv_cont : Continuous fun t : ℝ => (t : ℂ) * ((innerQ t : ℂ) * v t) :=
    Complex.continuous_ofReal.mul hqv_cont
  have hd_I1 : ∀ x : ℝ, HasDerivAt (fun r => ∫ t in xLeft..r, (innerQ t : ℂ) * v t)
      ((innerQ x : ℂ) * v x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hqv_cont.intervalIntegrable xLeft x)
      (hqv_cont.stronglyMeasurableAtFilter _ _) hqv_cont.continuousAt
  have hd_I2 : ∀ x : ℝ, HasDerivAt (fun r => ∫ t in xLeft..r, (t : ℂ) * ((innerQ t : ℂ) * v t))
      ((x : ℂ) * ((innerQ x : ℂ) * v x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (htqv_cont.intervalIntegrable xLeft x)
      (htqv_cont.stronglyMeasurableAtFilter _ _) htqv_cont.continuousAt
  refine ⟨hv_cont, fun x => ?_, fun x => ?_, by simp [v']⟩
  · have hlin : HasDerivAt (fun r : ℝ => deriv (fun ℓ => leftU ℓ xLeft) 0 +
        deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((r - xLeft : ℝ) : ℂ))
        (deriv (fun ℓ => leftU' ℓ xLeft) 0) x := by
      have hr : HasDerivAt (fun r : ℝ => ((r - xLeft : ℝ) : ℂ)) 1 x := by
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).sub_const xLeft)
        simpa [Function.comp_def] using hc
      exact ((hasDerivAt_const x (deriv (fun ℓ => leftU ℓ xLeft) 0)).fun_add
        (hr.const_mul (deriv (fun ℓ => leftU' ℓ xLeft) 0))).congr_deriv (by ring)
    have hx_d : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hprod := (hlin.fun_add (hx_d.fun_mul (hd_I1 x))).fun_sub (hd_I2 x)
    have heq : v = fun r => deriv (fun ℓ => leftU ℓ xLeft) 0 +
        deriv (fun ℓ => leftU' ℓ xLeft) 0 * ((r - xLeft : ℝ) : ℂ) +
        (r : ℂ) * (∫ t in xLeft..r, (innerQ t : ℂ) * v t) -
        ∫ t in xLeft..r, (t : ℂ) * ((innerQ t : ℂ) * v t) := funext hv_split
    rw [heq]
    refine hprod.congr_deriv ?_
    dsimp only [v']; ring
  · exact ((hasDerivAt_const x (deriv (fun ℓ => leftU' ℓ xLeft) 0)).fun_add (hd_I1 x)).congr_deriv
      (by ring)

lemma continuous_one_div_uMinus_sq :
    Continuous fun t : ℝ => (1 : ℂ) / (uMinus t : ℂ) ^ 2 := by
  have hu : Continuous fun t : ℝ => (uMinus t : ℂ) ^ 2 :=
    (Complex.continuous_ofReal.comp continuous_uMinus).pow 2
  have hinv : Continuous fun t : ℝ => ((uMinus t : ℂ) ^ 2)⁻¹ :=
    hu.inv₀ fun t => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (uMinus_pos t).ne')
  simpa [one_div] using hinv

set_option maxHeartbeats 600000 in
/-- Exact formula for `∂_ℓ uMinusH(0, x)` and `∂_ℓ leftU'(0, xLeft)`:
there exists `α : ℂ` such that `∂_ℓ uMinusH(0, x) = α u₋(x) - ϑ(x)` everywhere on `ℝ`, and
`∂_ℓ leftU'(0, xLeft) = α u₋'(xLeft) - (-|ϑ'(xLeft)|)`. -/
lemma deriv_uMinusH_zero_form :
    ∃ α : ℂ, (∀ x : ℝ, deriv (fun ℓ => uMinusH ℓ x) 0 = α * (uMinus x : ℂ) - (innerTheta x : ℂ)) ∧
      deriv (fun ℓ => leftU' ℓ xLeft) 0 = α * (uMinus' xLeft : ℂ) - (-absD xLeft : ℂ) := by
  let v : ℝ → ℂ := fun x => deriv (fun ℓ => uMinusH ℓ x) 0
  let v' : ℝ → ℂ := fun x => deriv (fun ℓ => leftU' ℓ xLeft) 0 +
    ∫ t in xLeft..x, (innerQ t : ℂ) * v t
  obtain ⟨hv_cont, hvd, hv'd, hv'L⟩ := deriv_uMinusH_zero_ode
  -- Step 1: Constant Wronskian `W(x) = u₋'(x) v(x) - u₋(x) v'(x) = w₀`
  let W : ℝ → ℂ := fun x => (uMinus' x : ℂ) * v x - (uMinus x : ℂ) * v' x
  have hWd : ∀ x : ℝ, HasDerivAt W 0 x := fun x => by
    have hu : HasDerivAt (fun t : ℝ => (uMinus t : ℂ)) (uMinus' x : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_uMinus x)
    have hu' : HasDerivAt (fun t : ℝ => (uMinus' t : ℂ)) ((innerQ x * uMinus x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_uMinus' x)
    refine ((hu'.mul (hvd x)).sub (hu.mul (hv'd x))).congr_deriv ?_
    rw [Complex.ofReal_mul]; ring
  set w₀ : ℂ := W xLeft
  have hW_const : ∀ x : ℝ, W x = w₀ := fun x =>
    is_const_of_deriv_eq_zero (fun t => (hWd t).differentiableAt) (fun t => (hWd t).deriv) x xLeft
  -- Step 2: Derivative of `v / u₋` is `-w₀ / u₋²`
  have hu_ne : ∀ x : ℝ, (uMinus x : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.mpr (uMinus_pos x).ne'
  have hq_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => v t / (uMinus t : ℂ))
      (-w₀ * (1 / (uMinus x : ℂ) ^ 2)) x := fun x => by
    have hu : HasDerivAt (fun t : ℝ => (uMinus t : ℂ)) (uMinus' x : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_uMinus x)
    refine ((hvd x).div hu (hu_ne x)).congr_deriv ?_
    have hw : (uMinus' x : ℂ) * v x - (uMinus x : ℂ) * v' x = w₀ := hW_const x
    have hnum : v' x * (uMinus x : ℂ) - v x * (uMinus' x : ℂ) = -w₀ := by linear_combination -hw
    rw [hnum]; ring
  -- Step 3: Left-tail asymptotics `‖v x - x‖ ≤ 3072 CqLeft exp((127/128) x)` for `x ≤ xLeft`
  have hv_tail : ∀ x ≤ xLeft, ‖v x - (x : ℂ)‖ ≤ 3072 * CqLeft * Real.exp ((127 / 128 : ℝ) * x) :=
    fun x hx => by
    let g : ℂ → ℂ := fun ℓ => uMinusH ℓ x - Complex.exp (ℓ * (x : ℂ))
    have hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (1 / 128)) := fun ℓ hℓ => by
      have hℓ32 : ‖ℓ‖ < 1 / 32 := by rw [Metric.mem_ball, dist_zero_right] at hℓ; linarith
      exact ((uMinusH_differentiableAt hℓ32 x).fun_sub
        ((differentiableAt_fun_id.mul_const (x : ℂ)).cexp)).differentiableWithinAt
    have hgb : ∀ ℓ ∈ Metric.ball (0 : ℂ) (1 / 128),
        ‖g ℓ‖ ≤ 12 * CqLeft * Real.exp ((127 / 128 : ℝ) * x) := fun ℓ hℓ => by
      rw [Metric.mem_ball, dist_zero_right] at hℓ
      have hℓ_re : -(1 / 8 : ℝ) ≤ ℓ.re := by
        have := (Complex.abs_re_le_norm ℓ).trans hℓ.le
        linarith [(abs_le.mp this).1]
      have hx0 : x ≤ 0 := le_trans hx xLeft_neg.le
      have hg_eq : g ℓ = Complex.exp (ℓ * (x : ℂ)) * (extIic (leftH ℓ) x - 1) := by
        unfold g uMinusH leftU; simp only [hx, ↓reduceIte]; ring
      rw [hg_eq, norm_mul, Complex.norm_exp]
      have hre : (ℓ * (x : ℂ)).re ≤ -(1 / 128 : ℝ) * x := by
        have hr : (ℓ * (x : ℂ)).re = ℓ.re * x := by simp [Complex.mul_re]
        rw [hr]
        have habs : |ℓ.re| ≤ 1 / 128 := (Complex.abs_re_le_norm ℓ).trans hℓ.le
        nlinarith [(abs_le.mp habs).1]
      have h1 : Real.exp (ℓ * (x : ℂ)).re ≤ Real.exp (-(1 / 128 : ℝ) * x) := Real.exp_le_exp.mpr hre
      have h2 : ‖extIic (leftH ℓ) x - 1‖ ≤ 12 * CqLeft * Real.exp x := leftH_sub_one_le hℓ_re hx
      have hCq := CqLeft_pos
      calc Real.exp (ℓ * (x : ℂ)).re * ‖extIic (leftH ℓ) x - 1‖ ≤
            Real.exp (-(1 / 128 : ℝ) * x) * (12 * CqLeft * Real.exp x) := by gcongr
        _ = 12 * CqLeft * (Real.exp (-(1 / 128 : ℝ) * x) * Real.exp x) := by ring
        _ = 12 * CqLeft * Real.exp ((127 / 128 : ℝ) * x) := by
              rw [← Real.exp_add]; exact congrArg (12 * CqLeft * Real.exp ·) (by ring)
    have hdg : deriv g 0 = v x - (x : ℂ) := by
      have h1 : HasDerivAt (fun ℓ => uMinusH ℓ x) (v x) 0 :=
        (uMinusH_differentiableAt (by norm_num) x).hasDerivAt
      have h2 : HasDerivAt (fun ℓ : ℂ => Complex.exp (ℓ * (x : ℂ))) (x : ℂ) 0 := by
        have := ((hasDerivAt_id' (0 : ℂ)).mul_const (x : ℂ)).cexp
        simpa using this
      exact (h1.sub h2).deriv
    rw [← hdg]
    have hc := cauchy_deriv_le (by norm_num : (0 : ℝ) < 1 / 128) hgd hgb (Metric.mem_ball_self (by norm_num))
    calc ‖deriv g 0‖ ≤ 2 * (12 * CqLeft * Real.exp ((127 / 128 : ℝ) * x)) / (1 / 128) := hc
      _ = 3072 * CqLeft * Real.exp ((127 / 128 : ℝ) * x) := by ring
  -- Step 4: Two limits of `(v x / u₋ x) / x` as `x → -∞` give `-w₀ = 1`, hence `w₀ = -1`
  have hlim1 : Tendsto (fun x : ℝ => (v x / (uMinus x : ℂ)) / (x : ℂ)) atBot (𝓝 1) := by
    have hv_div : Tendsto (fun x : ℝ => v x / (x : ℂ)) atBot (𝓝 1) := by
      have hsub : Tendsto (fun x : ℝ => (v x - (x : ℂ)) / (x : ℂ)) atBot (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun x : ℝ => 3072 * CqLeft * Real.exp ((127 / 128 : ℝ) * x)) atBot (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 127 / 128) tendsto_id)).const_mul (3072 * CqLeft)
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
        filter_upwards [eventually_le_atBot (min xLeft (-1))] with x hx
        have hxL : x ≤ xLeft := le_trans hx (min_le_left _ _)
        have hx1 : x ≤ -1 := le_trans hx (min_le_right _ _)
        have hxn : (1 : ℝ) ≤ ‖(x : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
        rw [norm_div]
        calc ‖v x - (x : ℂ)‖ / ‖(x : ℂ)‖ ≤ ‖v x - (x : ℂ)‖ / 1 :=
              div_le_div_of_nonneg_left (norm_nonneg _) one_pos hxn
          _ = ‖v x - (x : ℂ)‖ := div_one _
          _ ≤ 3072 * CqLeft * Real.exp ((127 / 128 : ℝ) * x) := hv_tail x hxL
      have h1 := hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
      field_simp [hx0]; ring
    have hu_lim : Tendsto (fun x : ℝ => (uMinus x : ℂ)) atBot (𝓝 1) := by
      have h := (Complex.continuous_ofReal.tendsto 1).comp tendsto_uMinus_atBot
      rw [Complex.ofReal_one] at h
      exact h
    have hdiv := hv_div.div hu_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun x => by dsimp only [Pi.div_apply]; ring
  have hlim2 : Tendsto (fun x : ℝ => (v x / (uMinus x : ℂ)) / (x : ℂ)) atBot (𝓝 (-w₀)) := by
    -- Express `v x / u₋ x` via FTC from `x` to `xLeft`
    have hftc : ∀ x : ℝ, v xLeft / (uMinus xLeft : ℂ) - v x / (uMinus x : ℂ) =
        -w₀ * ∫ t in x..xLeft, (1 / (uMinus t : ℂ) ^ 2) := fun x => by
      have hcont : Continuous fun t : ℝ => -w₀ * (1 / (uMinus t : ℂ) ^ 2) :=
        continuous_const.mul continuous_one_div_uMinus_sq
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hq_deriv t)
        (hcont.intervalIntegrable x xLeft)
      rw [← h, intervalIntegral.integral_const_mul]
    -- Show `(∫ t in x..xLeft, (1 / (u₋ t)² - 1))` is bounded for `x ≤ xLeft`
    have hdiff_bd : ∀ x ≤ xLeft,
        ‖∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1)‖ ≤ 24 * CqLeft * Real.exp xLeft := fun x hx => by
      have hpt : ∀ t ∈ Icc x xLeft,
          ‖(1 / (uMinus t : ℂ) ^ 2) - 1‖ ≤ 24 * CqLeft * Real.exp t := fun t ht => by
        have htL : t ≤ xLeft := ht.2
        have hu1 : 1 ≤ uMinus t := (uMinus_bounds t).1
        have hu_sub : uMinus t - 1 ≤ 12 * CqLeft * Real.exp t := by
          have h1 := leftH_sub_one_le (ℓ := 0) (by norm_num) htL
          have hu0 : extIic (leftH 0) t = (uMinus t : ℂ) := by
            have := (uMinusH_zero t).1
            unfold uMinusH leftU at this
            simp only [htL, ↓reduceIte, zero_mul, Complex.exp_zero, one_mul] at this
            exact this
          rw [hu0, show (uMinus t : ℂ) - 1 = ((uMinus t - 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
          exact h1
        have hrew : (1 / (uMinus t : ℂ) ^ 2) - 1 =
            ((-(uMinus t - 1) * (uMinus t + 1) / uMinus t ^ 2 : ℝ) : ℂ) := by
          have hne : (uMinus t : ℂ) ≠ 0 := hu_ne t
          push_cast; field_simp [hne]; ring
        rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
          abs_of_nonneg (by linarith : 0 ≤ uMinus t - 1),
          abs_of_pos (by linarith : 0 < uMinus t + 1),
          abs_of_pos (sq_pos_of_pos (uMinus_pos t))]
        have hfrac : (uMinus t + 1) / uMinus t ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos (uMinus_pos t))]
          nlinarith
        calc (uMinus t - 1) * (uMinus t + 1) / uMinus t ^ 2 =
              (uMinus t - 1) * ((uMinus t + 1) / uMinus t ^ 2) := by ring
          _ ≤ (12 * CqLeft * Real.exp t) * 2 := by
                have hCq := CqLeft_pos; gcongr
          _ = 24 * CqLeft * Real.exp t := by ring
      have hint_exp : ∫ t in x..xLeft, 24 * CqLeft * Real.exp t =
          24 * CqLeft * (Real.exp xLeft - Real.exp x) := by
        rw [intervalIntegral.integral_const_mul, integral_exp]
      have hle := intervalIntegral.norm_integral_le_of_norm_le hx
        (Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩)
        ((by fun_prop : Continuous fun t : ℝ => 24 * CqLeft * Real.exp t).intervalIntegrable (μ := volume) x xLeft)
      rw [hint_exp] at hle
      have hCq := CqLeft_pos
      have hex := Real.exp_pos x
      nlinarith
    -- Now divide `(v x / u₋ x)` by `x` and take `x → -∞`
    set R : ℝ → ℂ := fun x => v xLeft / (uMinus xLeft : ℂ) +
      w₀ * ((xLeft : ℂ) + ∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1))
    have hR_bd : ∀ x ≤ xLeft, ‖R x‖ ≤
        ‖v xLeft / (uMinus xLeft : ℂ)‖ + ‖w₀‖ * (|xLeft| + 24 * CqLeft * Real.exp xLeft) := fun x hx => by
      have h1 := hdiff_bd x hx
      have h2 : ‖(xLeft : ℂ) + ∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1)‖ ≤
          |xLeft| + 24 * CqLeft * Real.exp xLeft := by
        calc ‖(xLeft : ℂ) + ∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1)‖ ≤
              ‖(xLeft : ℂ)‖ + ‖∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1)‖ := norm_add_le _ _
          _ ≤ |xLeft| + 24 * CqLeft * Real.exp xLeft := by
                rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      unfold R
      calc ‖v xLeft / (uMinus xLeft : ℂ) +
              w₀ * ((xLeft : ℂ) + ∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1))‖ ≤
            ‖v xLeft / (uMinus xLeft : ℂ)‖ +
              ‖w₀‖ * ‖(xLeft : ℂ) + ∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1)‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖v xLeft / (uMinus xLeft : ℂ)‖ + ‖w₀‖ * (|xLeft| + 24 * CqLeft * Real.exp xLeft) := by gcongr
    have hR_div : Tendsto (fun x : ℝ => R x / (x : ℂ)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set CR0 := ‖v xLeft / (uMinus xLeft : ℂ)‖ + ‖w₀‖ * (|xLeft| + 24 * CqLeft * Real.exp xLeft)
      have hdom : Tendsto (fun x : ℝ => CR0 / (-x)) atBot (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
      filter_upwards [eventually_le_atBot (min xLeft (-1))] with x hx
      have hxL : x ≤ xLeft := le_trans hx (min_le_left _ _)
      have hx1 : x ≤ -1 := le_trans hx (min_le_right _ _)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      exact div_le_div_of_nonneg_right (hR_bd x hxL) (by linarith)
    have hlim := (tendsto_const_nhds (x := -w₀)).add hR_div
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
    have hsplit : ∫ t in x..xLeft, (1 / (uMinus t : ℂ) ^ 2) =
        ((xLeft : ℂ) - (x : ℂ)) + ∫ t in x..xLeft, ((1 / (uMinus t : ℂ) ^ 2) - 1) := by
      have hsub := intervalIntegral.integral_sub (continuous_one_div_uMinus_sq.intervalIntegrable x xLeft)
        ((continuous_const (y := (1 : ℂ))).intervalIntegrable (μ := volume) x xLeft)
      rw [intervalIntegral.integral_const, Complex.real_smul, mul_one, Complex.ofReal_sub] at hsub
      linear_combination -hsub
    have hvx : v x / (uMinus x : ℂ) = -w₀ * (x : ℂ) + R x := by
      have h := hftc x
      rw [hsplit] at h
      unfold R; linear_combination -h
    rw [hvx]
    field_simp [hx0]
  have hw0 : w₀ = -1 := by
    have h := tendsto_nhds_unique hlim1 hlim2
    linear_combination h
  -- Step 5: `W(u₋, v + ϑ) = 0`, so `(v + ϑ) / u₋ = α` is constant
  have hzero_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => (v t + (innerTheta t : ℂ)) / (uMinus t : ℂ)) 0 x := fun x => by
    have hu : HasDerivAt (fun t : ℝ => (uMinus t : ℂ)) (uMinus' x : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_uMinus x)
    have hθ : HasDerivAt (fun t : ℝ => (innerTheta t : ℂ)) ((-absD x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (theta_solves x).1
    refine (((hvd x).fun_add hθ).fun_div hu (hu_ne x)).congr_deriv ?_
    have hw_v : (uMinus' x : ℂ) * v x - (uMinus x : ℂ) * v' x = -1 := by rw [← hw0]; exact hW_const x
    have hw_θ : (uMinus' x : ℂ) * (innerTheta x : ℂ) - (uMinus x : ℂ) * ((-absD x : ℝ) : ℂ) = 1 := by
      exact_mod_cast uMinus_wronskian x
    have hnum : (v' x + ((-absD x : ℝ) : ℂ)) * (uMinus x : ℂ) -
        (v x + (innerTheta x : ℂ)) * (uMinus' x : ℂ) = 0 := by
      linear_combination -hw_v - hw_θ
    change ((v' x + ((-absD x : ℝ) : ℂ)) * (uMinus x : ℂ) -
        (v x + (innerTheta x : ℂ)) * (uMinus' x : ℂ)) / (uMinus x : ℂ) ^ 2 = 0
    rw [hnum, zero_div]
  set α : ℂ := (v xLeft + (innerTheta xLeft : ℂ)) / (uMinus xLeft : ℂ)
  have hconst : ∀ x : ℝ, (v x + (innerTheta x : ℂ)) / (uMinus x : ℂ) = α := fun x =>
    is_const_of_deriv_eq_zero (fun t => (hzero_deriv t).differentiableAt)
      (fun t => (hzero_deriv t).deriv) x xLeft
  have hv_eq : ∀ x : ℝ, v x = α * (uMinus x : ℂ) - (innerTheta x : ℂ) := fun x => by
    have h := (div_eq_iff (hu_ne x)).mp (hconst x)
    linear_combination h
  refine ⟨α, hv_eq, ?_⟩
  have hvd_L : HasDerivAt v (v' xLeft) xLeft := hvd xLeft
  have hvd_L2 : HasDerivAt v (α * (uMinus' xLeft : ℂ) - ((-absD xLeft : ℝ) : ℂ)) xLeft := by
    have hu : HasDerivAt (fun t : ℝ => (uMinus t : ℂ)) (uMinus' xLeft : ℂ) xLeft :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt xLeft (hasDerivAt_uMinus xLeft)
    have hθ : HasDerivAt (fun t : ℝ => (innerTheta t : ℂ)) ((-absD xLeft : ℝ) : ℂ) xLeft :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt xLeft (theta_solves xLeft).1
    have heq : v = fun t => α * (uMinus t : ℂ) - (innerTheta t : ℂ) := funext hv_eq
    rw [heq]
    exact (hu.const_mul α).sub hθ
  have huniq := hvd_L.unique hvd_L2
  have hv'L' : v' xLeft = deriv (fun ℓ => leftU' ℓ xLeft) 0 := hv'L
  rw [hv'L'] at huniq
  simpa using huniq

/-- Exact derivative of the holomorphic Green kernel `RKer` at `ℓ = 0`:
`∂_ℓ RKer(0; x, y) = -ϑ(x) ϑ(y)`. -/
theorem deriv_RKer_zero (x y : ℝ) :
    deriv (fun ℓ => RKer ℓ x y) 0 = -((innerTheta x : ℂ) * (innerTheta y : ℂ)) := by
  obtain ⟨α, hv_eq, hv'_L⟩ := deriv_uMinusH_zero_form
  -- Compute `deriv wronskH 0 = α`
  have huL_eq : (fun ℓ => leftU ℓ xLeft) = fun ℓ => uMinusH ℓ xLeft :=
    funext fun ℓ => by unfold uMinusH; simp only [le_refl, ↓reduceIte]
  have huP_xL : uPlusMid 0 xLeft = (innerTheta xLeft : ℂ) := by
    rw [← uPlusH_eq_mid (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 64) ⟨le_rfl, xLeft_le_xRight⟩]
    exact (uPlusH_zero xLeft).1
  have huP'_xL : uPlusMid' 0 xLeft = (-absD xLeft : ℂ) := by
    rw [← uPlusH'_eq_mid (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 64) ⟨le_rfl, xLeft_le_xRight⟩]
    exact (uPlusH_zero xLeft).2
  have hW_deriv : deriv wronskH 0 = α := by
    have h1 : HasDerivAt (fun ℓ => leftU' ℓ xLeft) (α * (uMinus' xLeft : ℂ) - (-absD xLeft : ℂ)) 0 := by
      rw [← hv'_L]; exact (leftU'_xLeft_differentiableAt (ℓ := 0) (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun ℓ => uPlusMid ℓ xLeft) 0 0 :=
      (uPlusMid_differentiableAt (ℓ := 0) (by norm_num) xLeft).hasDerivAt.congr_deriv
        deriv_uPlusMid_zero_xLeft
    have h3 : HasDerivAt (fun ℓ => leftU ℓ xLeft) (α * (uMinus xLeft : ℂ) - (innerTheta xLeft : ℂ)) 0 := by
      rw [huL_eq]
      exact (uMinusH_differentiableAt (ℓ := 0) (by norm_num) xLeft).hasDerivAt.congr_deriv (hv_eq xLeft)
    have h4 : HasDerivAt (fun ℓ => uPlusMid' ℓ xLeft) 0 0 :=
      (uPlusMid'_differentiableAt (ℓ := 0) (by norm_num) ⟨le_rfl, xLeft_le_xRight⟩).hasDerivAt.congr_deriv
        deriv_uPlusMid'_zero_xLeft
    have hW : HasDerivAt wronskH
        (((α * (uMinus' xLeft : ℂ) - (-absD xLeft : ℂ)) * uPlusMid 0 xLeft + leftU' 0 xLeft * 0) -
         ((α * (uMinus xLeft : ℂ) - (innerTheta xLeft : ℂ)) * uPlusMid' 0 xLeft + leftU 0 xLeft * 0)) 0 :=
      (h1.fun_mul h2).fun_sub (h3.fun_mul h4)
    rw [hW.deriv, huP_xL, huP'_xL]
    have hw : (uMinus' xLeft : ℂ) * (innerTheta xLeft : ℂ) - (uMinus xLeft : ℂ) * (-absD xLeft : ℂ) = 1 := by
      exact_mod_cast uMinus_wronskian xLeft
    linear_combination α * hw
  -- Quotient rule on `RKer ℓ x y = uMinusH ℓ (min x y) * uPlusH ℓ (max x y) / wronskH ℓ`
  have hm : HasDerivAt (fun ℓ => uMinusH ℓ (min x y)) (α * (uMinus (min x y) : ℂ) - (innerTheta (min x y) : ℂ)) 0 :=
    (uMinusH_differentiableAt (ℓ := 0) (by norm_num) (min x y)).hasDerivAt.congr_deriv (hv_eq (min x y))
  have hp : HasDerivAt (fun ℓ => uPlusH ℓ (max x y)) 0 0 :=
    (uPlusH_differentiableAt (ℓ := 0) (by norm_num) (max x y)).hasDerivAt.congr_deriv
      (deriv_uPlusH_zero (max x y))
  have hW : HasDerivAt wronskH α 0 := by
    rw [← hW_deriv]; exact (wronskH_differentiableAt (ℓ := 0) (by norm_num)).hasDerivAt
  have hQ : HasDerivAt (fun ℓ => RKer ℓ x y)
      ((((α * (uMinus (min x y) : ℂ) - (innerTheta (min x y) : ℂ)) * uPlusH 0 (max x y) +
          uMinusH 0 (min x y) * 0) * wronskH 0 -
        (uMinusH 0 (min x y) * uPlusH 0 (max x y)) * α) / wronskH 0 ^ 2) 0 :=
    (hm.fun_mul hp).fun_div hW (by rw [wronskH_zero]; exact one_ne_zero)
  rw [hQ.deriv, (uMinusH_zero (min x y)).1, (uPlusH_zero (max x y)).1, wronskH_zero]
  have hminmax : (innerTheta (min x y) : ℂ) * (innerTheta (max x y) : ℂ) =
      (innerTheta x : ℂ) * (innerTheta y : ℂ) := by
    rcases le_total x y with h | h <;> simp [h, mul_comm]
  linear_combination -hminmax

/-- **Identity 3** (paper line 4916): `∂_k S(0, 1) = -(ϑw) ⟨ϑw, ·⟩`. -/
theorem hasDerivAt_S_ext_zero :
    HasDerivAt (fun k => S_ext k 1) (-((innerSL ℂ vL).smulRight vL)) 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) deltaS := Metric.mem_ball_self deltaS_pos
  have h1 : (1 : ℂ) ∈ Metric.ball (1 : ℂ) deltaS := Metric.mem_ball_self deltaS_pos
  obtain ⟨hD1, hD2, hfd⟩ := SKerLp_hasFDerivAt h0 h1
  -- Compose `(k, s) ↦ S_ext k s = kerOpLp (SKerLp k s)` with `k ↦ (k, 1)`
  have hpair : HasDerivAt (fun k : ℂ => (k, (1 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
    (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  have hker_fd : HasFDerivAt (fun q : ℂ × ℂ => S_ext q.1 q.2)
      (kerOpLp.comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (hD1.toLp _) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (hD2.toLp _))) (0, 1) :=
    kerOpLp.hasFDerivAt.comp (0, 1) hfd
  have hS_deriv : HasDerivAt (fun k : ℂ => S_ext k 1) (kerOpLp (hD1.toLp _)) 0 := by
    have hcomp := hker_fd.comp_hasDerivAt (0 : ℂ) hpair
    refine hcomp.congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply]
  -- Identify `deriv (fun k => SKer k 1 p) 0 = -(vVec p.1 : ℂ) * (vVec p.2 : ℂ)`
  have hD1_eq : ∀ p : ℝ × ℝ, deriv (fun k => SKer k 1 p) 0 = -((vVec p.1 : ℂ) * (vVec p.2 : ℂ)) := fun p => by
    have hfun : (fun k : ℂ => SKer k 1 p) = fun k => (uVec p.1 : ℂ) * RKer k p.1 p.2 * (uVec p.2 : ℂ) :=
      funext fun k => by unfold SKer; rw [one_mul, CKer_one_s, add_zero]
    rw [hfun]
    have hR : HasDerivAt (fun k => RKer k p.1 p.2) (-((innerTheta p.1 : ℂ) * (innerTheta p.2 : ℂ))) 0 := by
      rw [← deriv_RKer_zero p.1 p.2]
      exact (RKer_differentiableAt (by simp [deltaR_pos.le]) p.1 p.2).hasDerivAt
    have hd := (hR.const_mul (uVec p.1 : ℂ)).mul_const (uVec p.2 : ℂ)
    rw [hd.deriv]
    unfold vVec uVec; push_cast; ring
  -- Identify `kerOpLp (hD1.toLp _) = -((innerSL ℂ vL).smulRight vL)`
  refine hS_deriv.congr_deriv ?_
  have hD1_cont : Continuous fun p : ℝ × ℝ => deriv (fun k => SKer k 1 p) 0 := by
    have heq : (fun p : ℝ × ℝ => deriv (fun k => SKer k 1 p) 0) =
        fun p => -((vVec p.1 : ℂ) * (vVec p.2 : ℂ)) := funext hD1_eq
    rw [heq]
    exact ((Complex.continuous_ofReal.comp (continuous_vVec.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (continuous_vVec.comp continuous_snd))).neg
  rw [kerOpLp_toLp hD1_cont.measurable hD1]
  ext1 f
  apply Lp.ext
  have hv_val : ⟪vL, f⟫_ℂ = ∫ y : ℝ, (vVec y : ℂ) * f y := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [vL_ae] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hrhs_eq : (-((innerSL ℂ vL).smulRight vL)) f = -(⟪vL, f⟫_ℂ • vL) := by
    simp only [neg_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [hrhs_eq]
  filter_upwards [kerOp_apply_ae (μ := volume) (fun p => deriv (fun k => SKer k 1 p) 0)
      hD1_cont.measurable (lintegral_sq_lt_top_of_memLp hD1) f,
    Lp.coeFn_neg (⟪vL, f⟫_ℂ • vL),
    Lp.coeFn_smul ⟪vL, f⟫_ℂ vL, vL_ae] with x hK hneg hsm hv
  rw [hK, hneg, Pi.neg_apply, hsm, Pi.smul_apply, smul_eq_mul, hv, hv_val]
  have heq : (fun y : ℝ => deriv (fun k => SKer k 1 (x, y)) 0 * f y) =
      fun y => (-(vVec x : ℂ)) * ((vVec y : ℂ) * f y) := funext fun y => by
    rw [hD1_eq (x, y)]; ring
  rw [heq, MeasureTheory.integral_const_mul]; ring

/-- **Lemma `innercountv4:analytic` (paper lines 4899–4922)**:
Complete formalization of all four assertions:
1. On the open complex polydisc `U = ball 0 deltaS ×ˢ ball 1 deltaS` around `(k, √L) = (0, 1)`,
   `S_ext(k, s) = kerOpLp (SKerLp k s)` is a jointly holomorphic Hilbert–Schmidt family
   (in both `L²(ℝ²)` kernel norm / Hilbert–Schmidt norm for every Hilbert basis and operator norm),
   agreeing with `S(k, L) = w [I + (L - 1) k² G_{k²}] R_{k²} w` whenever `Re k > 0`, `L > 0`,
   and `(k, √L) ∈ U`.
2. Along `k = 0`: `S_ext 0 s = S₀ + ((s - 1) / 2) • w ⟨ϑw, ·⟩` for every `s ∈ ball 1 deltaS`.
3. At `(0, 1)`: `∂_k S_ext(0, 1) = -(ϑw) ⟨ϑw, ·⟩`.
4. For all `L > 0` and `Re k > 0`, `k²` is an eigenvalue of `𝓛_L` iff `I - S(k, L)` is not
   invertible (and for `(k, √L) ∈ U`, iff `I - S_ext(k, √L)` is not invertible). -/
theorem innercountv4_analytic :
    IsOpen (Metric.ball (0 : ℂ) deltaS ×ˢ Metric.ball (1 : ℂ) deltaS) ∧
    ((0 : ℂ), (1 : ℂ)) ∈ Metric.ball (0 : ℂ) deltaS ×ˢ Metric.ball (1 : ℂ) deltaS ∧
    DifferentiableOn ℂ (fun q : ℂ × ℂ => SKerLp q.1 q.2)
      (Metric.ball (0 : ℂ) deltaS ×ˢ Metric.ball (1 : ℂ) deltaS) ∧
    DifferentiableOn ℂ (fun q : ℂ × ℂ => S_ext q.1 q.2)
      (Metric.ball (0 : ℂ) deltaS ×ˢ Metric.ball (1 : ℂ) deltaS) ∧
    (∀ k ∈ Metric.ball (0 : ℂ) deltaS, ∀ s ∈ Metric.ball (1 : ℂ) deltaS,
      IsCompactOperator (S_ext k s) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ L2R),
        BasisTrace.IsHS b (S_ext k s) ∧ BasisTrace.hsNorm b (S_ext k s) ≤ ‖SKerLp k s‖) ∧
    (∀ k ∈ Metric.ball (0 : ℂ) deltaS, 0 < k.re →
      ∀ L : ℝ, 0 < L → (Real.sqrt L : ℂ) ∈ Metric.ball (1 : ℂ) deltaS →
        S_ext k (Real.sqrt L : ℂ) = S_raw k L) ∧
    (∀ s ∈ Metric.ball (1 : ℂ) deltaS,
      S_ext 0 s = thresholdOp + ((s - 1) / 2) • (innerSL ℂ vL).smulRight uL) ∧
    HasDerivAt (fun k => S_ext k 1) (-((innerSL ℂ vL).smulRight vL)) 0 ∧
    (∀ L : ℝ, 0 < L → ∀ k : ℂ, 0 < k.re →
      (IsInnerEigenvalue L (k ^ 2) ↔ ¬ IsUnit (1 - S_raw k L))) ∧
    (∀ L : ℝ, 0 < L → (Real.sqrt L : ℂ) ∈ Metric.ball (1 : ℂ) deltaS →
      ∀ k ∈ Metric.ball (0 : ℂ) deltaS, 0 < k.re →
        (IsInnerEigenvalue L (k ^ 2) ↔ ¬ IsUnit (1 - S_ext k (Real.sqrt L : ℂ)))) := by
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball,
    ⟨Metric.mem_ball_self deltaS_pos, Metric.mem_ball_self deltaS_pos⟩,
    SKerLp_differentiableOn, S_ext_differentiableOn,
    fun k hk s hs => ⟨S_ext_compact hk hs, fun b => S_ext_isHS_and_hsNorm_le b k s⟩,
    fun k hk hre L hL hs => S_ext_eq_S_raw hk hre hL hs,
    fun s hs => S_ext_zero_k hs,
    hasDerivAt_S_ext_zero,
    fun L hL k hre => isInnerEigenvalue_iff_not_isUnit_S_raw hL hre,
    fun L hL hs k hk hre => by
      rw [S_ext_eq_S_raw hk hre hL hs]
      exact isInnerEigenvalue_iff_not_isUnit_S_raw hL hre⟩

end ThermoBlowup.InnerCount

