/-
Copyright (c) 2026. All rights reserved.

# The low-annulus reduction: from the block estimate to the operator norm

`red_opnorm`: under the block hypotheses on `J = [-Z, Z]`, a cut `Z₁ + 1 ≤ Z`, a bound `σ_o` of
`√(F/ν)` off `x([-Z₁, Z₁])` and a global bound `ρ_∞` of `√(F/ν)`,
`‖U Ŝ_z U⁻¹ - S₀ - c_out(z)(v ⊗ u)‖ ≤ ε_B + 2ε_T` with the explicit tail error `ε_T`
(`tailErr`). The proof splits compactly supported `f, h` with a continuous cutoff equal to one on
`[-Z₁, Z₁]`; the inner parts are the block estimate (`red_block`), the tails are bounded by
`√(F/ν)` off the cut (`gauge_tail_norm`), the resolvent sizes (`schur_pair_bound`), the kernel
bound `S₀ ≤ 3g(x)g(y)` and the Gaussian tails `g² ≤ 15e^{-|t|/8}` (`gW_sq_le_exp`); density of
compactly supported continuous functions gives the operator norm (`opNorm_le_of_Cc`).
-/
import ThermoBlowup.RedBlockFinal
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

section Density

lemma toL2_eq_of_supp {f : ℝ → ℂ} (hf : Continuous f) {p q p' q' : ℝ}
    (hs : ∀ t, t ∉ Icc p q → f t = 0) (hs' : ∀ t, t ∉ Icc p' q' → f t = 0) :
    toL2 hf hs = toL2 hf hs' := rfl

/-- A compactly supported function vanishes off some `[-R, R]`. -/
lemma exists_Icc_of_hasCompactSupport {g : ℝ → ℂ} (hg : HasCompactSupport g) :
    ∃ R, 0 ≤ R ∧ ∀ t, t ∉ Icc (-R) R → g t = 0 := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun t ht => image_eq_zero_of_notMem_tsupport fun hts => ht ?_⟩
  have := hr hts
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  have h1 : |t| ≤ max r 0 := this.trans (le_max_left _ _)
  exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

set_option maxHeartbeats 1000000 in
/-- **Density of compactly supported continuous functions**: a bilinear bound on them bounds the
operator norm. -/
theorem opNorm_le_of_Cc {T : L2R →L[ℂ] L2R} {C R₀ : ℝ} (hC : 0 ≤ C)
    (h : ∀ R, R₀ ≤ R → ∀ (f g : ℝ → ℂ) (hf : Continuous f)
      (hfs : ∀ t, t ∉ Icc (-R) R → f t = 0) (hg : Continuous g)
      (hgs : ∀ t, t ∉ Icc (-R) R → g t = 0),
      ‖⟪toL2 hf hfs, T (toL2 hg hgs)⟫_ℂ‖ ≤ C * ‖toL2 hf hfs‖ * ‖toL2 hg hgs‖) :
    ‖T‖ ≤ C := by
  set D : Set L2R := {F | ∃ R, R₀ ≤ R ∧ ∃ (f : ℝ → ℂ) (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc (-R) R → f t = 0), F = toL2 hf hfs} with hD
  have hDd : Dense D := by
    rw [Metric.dense_iff]
    intro F r hr
    obtain ⟨g, hgc, hgL, hgcont, -⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top (Lp.memLp F) (ε := ENNReal.ofReal (r / 2)) (by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)
    obtain ⟨R₁, -, hR₁⟩ := exists_Icc_of_hasCompactSupport hgc
    set R := max R₀ R₁ with hRd
    have hgs : ∀ t, t ∉ Icc (-R) R → g t = 0 := by
      intro t ht
      apply hR₁
      intro hm
      apply ht
      exact ⟨by linarith [hm.1, le_max_right R₀ R₁], by linarith [hm.2, le_max_right R₀ R₁]⟩
    refine ⟨toL2 hgcont hgs, ?_, ⟨R, le_max_left _ _, g, hgcont, hgs, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have e1 : ‖toL2 hgcont hgs - F‖ = (eLpNorm ((F : ℝ → ℂ) - g) 2 volume).toReal := by
      rw [Lp.norm_def, eLpNorm_sub_comm]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (toL2 hgcont hgs) F, toL2_ae hgcont hgs] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
    rw [e1]
    have := ENNReal.toReal_le_of_le_ofReal (by linarith) hgL
    linarith
  have hS : IsClosed {p : L2R × L2R | ‖⟪p.1, T p.2⟫_ℂ‖ ≤ C * ‖p.1‖ * ‖p.2‖} :=
    isClosed_le (continuous_norm.comp (continuous_fst.inner (T.continuous.comp continuous_snd)))
      ((continuous_const.mul (continuous_norm.comp continuous_fst)).mul
        (continuous_norm.comp continuous_snd))
  have hDD : D ×ˢ D ⊆ {p : L2R × L2R | ‖⟪p.1, T p.2⟫_ℂ‖ ≤ C * ‖p.1‖ * ‖p.2‖} := by
    rintro ⟨F, G⟩ ⟨⟨R, hR, f, hf, hfs, rfl⟩, ⟨R', hR', g, hg, hgs, rfl⟩⟩
    set R'' := max R R'
    have hfs' : ∀ t, t ∉ Icc (-R'') R'' → f t = 0 := fun t ht => hfs t fun hm =>
      ht ⟨by linarith [hm.1, le_max_left R R'], by linarith [hm.2, le_max_left R R']⟩
    have hgs' : ∀ t, t ∉ Icc (-R'') R'' → g t = 0 := fun t ht => hgs t fun hm =>
      ht ⟨by linarith [hm.1, le_max_right R R'], by linarith [hm.2, le_max_right R R']⟩
    have key := h R'' (hR.trans (le_max_left _ _)) f g hf hfs' hg hgs'
    rw [← toL2_eq_of_supp hf hfs hfs', ← toL2_eq_of_supp hg hgs hgs'] at key
    exact key
  have hall : ∀ F G : L2R, ‖⟪F, T G⟫_ℂ‖ ≤ C * ‖F‖ * ‖G‖ := by
    intro F G
    have h1 := hS.closure_subset_iff.mpr hDD
    rw [closure_prod_eq, hDd.closure_eq] at h1
    have hmem : (F, G) ∈ (univ : Set L2R) ×ˢ (univ : Set L2R) := ⟨mem_univ _, mem_univ _⟩
    have h2 := h1 hmem
    rw [Set.mem_setOf_eq] at h2
    exact h2
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun G => ?_
  have h1 := hall (T G) G
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp only [norm_pow, RCLike.norm_ofReal, Complex.norm_real, abs_norm, Real.norm_eq_abs] at h1
  rcases (norm_nonneg (T G)).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hC (norm_nonneg _)
  · have : ‖T G‖ * ‖T G‖ ≤ (C * ‖G‖) * ‖T G‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0

end Density

section Tails

/-- `S₀(x, y) ≤ 3g(x)g(y)`. -/
lemma S0_le_gW (x y : ℝ) : S0 x y ≤ 3 * gW x * gW y := by
  unfold S0 gW uVec
  have h1 := R0_le_rho x y
  have hx := Real.sqrt_nonneg (thV x)
  have hy := Real.sqrt_nonneg (thV y)
  calc Real.sqrt (thV x) * R0 x y * Real.sqrt (thV y) ≤
        Real.sqrt (thV x) * (3 * (1 + max (-x) 0) * (1 + max (-y) 0)) * Real.sqrt (thV y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx) hy
    _ = 3 * (Real.sqrt (thV x) * (1 + max (-x) 0)) * (Real.sqrt (thV y) * (1 + max (-y) 0)) := by
        ring

/-- `v ≤ g`. -/
lemma vVec_le_gW (t : ℝ) : vVec t ≤ gW t := by
  unfold vVec gW uVec
  rw [mul_comm (innerTheta t)]
  exact mul_le_mul_of_nonneg_left (innerTheta_le_rho t) (Real.sqrt_nonneg _)

/-- `u ≤ g`. -/
lemma uVec_le_gW (t : ℝ) : uVec t ≤ gW t := by
  unfold gW
  have := Real.sqrt_nonneg (thV t)
  have h : (1 : ℝ) ≤ 1 + max (-t) 0 := by linarith [le_max_right (-t) 0]
  unfold uVec at *
  nlinarith

/-- `s e^{-s} ≤ 2e^{-3s/4}`. -/
lemma mul_exp_neg_le (s : ℝ) : s * Real.exp (-s) ≤ 2 * Real.exp (-(3 * s / 4)) := by
  have h1 : s / 4 ≤ Real.exp (s / 4 - 1) := by linarith [Real.add_one_le_exp (s / 4 - 1)]
  have h2 : Real.exp (s / 4 - 1) = Real.exp (s / 4) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    have := Real.exp_one_gt_d9
    norm_num
    linarith
  have h4 : Real.exp (-s) = Real.exp (-(s / 4)) * Real.exp (-(3 * s / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : Real.exp (s / 4) * Real.exp (-(s / 4)) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-(3 * s / 4))
  have hq := Real.exp_pos (-(s / 4))
  calc s * Real.exp (-s) = 4 * (s / 4) * Real.exp (-(s / 4)) * Real.exp (-(3 * s / 4)) := by
        rw [h4]; ring
    _ ≤ 4 * (Real.exp (s / 4) * Real.exp (-1)) * Real.exp (-(s / 4)) * Real.exp (-(3 * s / 4)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq.le) hE.le
    _ = 4 * Real.exp (-1) * (Real.exp (s / 4) * Real.exp (-(s / 4))) *
          Real.exp (-(3 * s / 4)) := by ring
    _ ≤ 4 * (1 / 2) * 1 * Real.exp (-(3 * s / 4)) := by
        rw [h5]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (by norm_num)) zero_le_one) hE.le
    _ = 2 * Real.exp (-(3 * s / 4)) := by ring

/-- **The Gaussian-free tail of the weight**: `g(t)² ≤ 18e^{-|t|/24}`. -/
lemma gW_sq_le_exp (t : ℝ) : gW t ^ 2 ≤ 18 * Real.exp (-(|t| / 24)) := by
  have hthV : gW t ^ 2 = thV t * (1 + max (-t) 0) ^ 2 := by
    unfold gW uVec; rw [mul_pow, Real.sq_sqrt (thV_pos t).le]
  rw [hthV]
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_right (by linarith : -t ≤ 0), add_zero, one_pow, mul_one, abs_of_nonneg ht]
    have h1 := innerTheta_le_two_exp ht
    have h2 := innerQ_le_half t
    have h3 : thV t ≤ Real.exp (-(t / √2)) := by
      unfold thV
      calc innerQ t * innerTheta t ≤ 1 / 2 * (2 * Real.exp (-(t / √2))) :=
            mul_le_mul h2 h1 (innerTheta_pos t).le (by norm_num)
        _ = Real.exp (-(t / √2)) := by ring
    have hs2 : √2 ≤ 24 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h4 : Real.exp (-(t / √2)) ≤ Real.exp (-(t / 24)) := by
      apply Real.exp_le_exp.mpr
      have : t / 24 ≤ t / √2 :=
        div_le_div_of_nonneg_left ht (Real.sqrt_pos.mpr (by norm_num)) hs2
      linarith
    linarith [Real.exp_pos (-(t / 24))]
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -t), abs_of_neg ht]
    have hϑ := theta_cold_lower ht.le
    have h1 : thV t ≤ Real.exp (-(3 * innerTheta t / 4)) := by
      rw [thV_eq]
      have := mul_exp_neg_le (innerTheta t)
      linarith
    have h2 : Real.exp (-(3 * innerTheta t / 4)) ≤ Real.exp (-(3 * -t / 8)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 := one_add_sq_le_exp (t := -t) (by linarith)
    calc thV t * (1 + -t) ^ 2 ≤ Real.exp (-(3 * -t / 8)) * (18 * Real.exp (-t / 3)) :=
          mul_le_mul (h1.trans h2) h3 (sq_nonneg _) (Real.exp_pos _).le
      _ = 18 * (Real.exp (-(3 * -t / 8)) * Real.exp (-t / 3)) := by ring
      _ = 18 * Real.exp (-(-t / 24)) := by rw [← Real.exp_add]; ring_nf

lemma tail_gW_right {Z₁ R : ℝ} (hZ₁ : 0 ≤ Z₁) (hR : Z₁ ≤ R) :
    ∫ t in Z₁..R, gW t ^ 2 ≤ 432 * Real.exp (-(Z₁ / 24)) := by
  have hd : ∀ t, HasDerivAt (fun t => -432 * Real.exp (-(t / 24))) (18 * Real.exp (-(t / 24))) t := by
    intro t
    have := (((hasDerivAt_id' t).const_mul (-(1 / 24) : ℝ)).exp).const_mul (-432)
    convert this using 1
    · funext x; ring_nf
    · ring_nf
  have hec : Continuous fun t : ℝ => 18 * Real.exp (-(t / 24)) := by fun_prop
  have hint : ∫ t in Z₁..R, 18 * Real.exp (-(t / 24)) =
      432 * (Real.exp (-(Z₁ / 24)) - Real.exp (-(R / 24))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hec.intervalIntegrable _ _)]
    ring
  calc ∫ t in Z₁..R, gW t ^ 2 ≤ ∫ t in Z₁..R, 18 * Real.exp (-(t / 24)) := by
        refine intervalIntegral.integral_mono_on hR ((continuous_gW.pow 2).intervalIntegrable _ _)
          (hec.intervalIntegrable _ _) fun t ht => ?_
        have := gW_sq_le_exp t
        rwa [abs_of_nonneg (by linarith [ht.1])] at this
    _ = _ := hint
    _ ≤ 432 * Real.exp (-(Z₁ / 24)) := by have := Real.exp_pos (-(R / 24)); nlinarith

lemma tail_gW_left {Z₁ R : ℝ} (hZ₁ : 0 ≤ Z₁) (hR : Z₁ ≤ R) :
    ∫ t in (-R)..(-Z₁), gW t ^ 2 ≤ 432 * Real.exp (-(Z₁ / 24)) := by
  have hd : ∀ t, HasDerivAt (fun t => 432 * Real.exp (t / 24)) (18 * Real.exp (t / 24)) t := by
    intro t
    have := (((hasDerivAt_id' t).div_const 24).exp).const_mul 432
    convert this using 1
    ring
  have hec : Continuous fun t : ℝ => 18 * Real.exp (t / 24) := by fun_prop
  have hint : ∫ t in (-R)..(-Z₁), 18 * Real.exp (t / 24) =
      432 * (Real.exp (-Z₁ / 24) - Real.exp (-R / 24)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hec.intervalIntegrable _ _)]
    ring
  calc ∫ t in (-R)..(-Z₁), gW t ^ 2 ≤ ∫ t in (-R)..(-Z₁), 18 * Real.exp (t / 24) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_gW.pow 2).intervalIntegrable _ _) (hec.intervalIntegrable _ _) fun t ht => ?_
        have := gW_sq_le_exp t
        rw [abs_of_nonpos (by linarith [ht.2])] at this
        rwa [show -(-t / 24) = t / 24 by ring] at this
    _ = _ := hint
    _ ≤ 432 * Real.exp (-(Z₁ / 24)) := by
        have := Real.exp_pos (-R / 24)
        rw [show -Z₁ / 24 = -(Z₁ / 24) by ring]
        nlinarith

/-- The square root of the tail. -/
lemma sqrt_tail_le {T Z₁ : ℝ} (hT : T ≤ 432 * Real.exp (-(Z₁ / 24))) :
    Real.sqrt T ≤ 21 * Real.exp (-(Z₁ / 48)) := by
  have h1 : 432 * Real.exp (-(Z₁ / 24)) ≤ (21 * Real.exp (-(Z₁ / 48))) ^ 2 := by
    have e : Real.exp (-(Z₁ / 24)) = Real.exp (-(Z₁ / 48)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e]
    have := sq_nonneg (Real.exp (-(Z₁ / 48)))
    nlinarith
  calc Real.sqrt T ≤ Real.sqrt ((21 * Real.exp (-(Z₁ / 48))) ^ 2) := Real.sqrt_le_sqrt (hT.trans h1)
    _ = 21 * Real.exp (-(Z₁ / 48)) := Real.sqrt_sq (by positivity)

/-- **A tail pairing**: `∫_{-R}^R k|g| ≤ 42e^{-Z₁/48}‖g‖` for `k ≤ g_W` and `g = 0` on `[-Z₁, Z₁]`. -/
lemma pair_tail_le {R Z₁ : ℝ} (hZ₁ : 0 ≤ Z₁) (hR : Z₁ ≤ R) {k : ℝ → ℝ} (hkc : Continuous k)
    (hk0 : ∀ t, 0 ≤ k t) (hkg : ∀ t, k t ≤ gW t) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t ∈ Icc (-Z₁) Z₁, g t = 0) :
    ∫ t in (-R)..R, k t * ‖g t‖ ≤ 42 * Real.exp (-(Z₁ / 48)) *
      Real.sqrt (∫ t in (-R)..R, ‖g t‖ ^ 2) := by
  have hc : Continuous fun t => k t * ‖g t‖ := hkc.mul (continuous_norm.comp hg)
  have hc2 : Continuous fun t => ‖g t‖ ^ 2 := (continuous_norm.comp hg).pow 2
  have hsplit : ∫ t in (-R)..R, k t * ‖g t‖ = (∫ t in (-R)..(-Z₁), k t * ‖g t‖) +
      (∫ t in (-Z₁)..Z₁, k t * ‖g t‖) + ∫ t in Z₁..R, k t * ‖g t‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hmid : ∫ t in (-Z₁)..Z₁, k t * ‖g t‖ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      simp only []
      rw [hg0 t ht, norm_zero, mul_zero]]
    simp
  have hG : ∀ c d, -R ≤ c → c ≤ d → d ≤ R →
      ∫ t in c..d, ‖g t‖ ^ 2 ≤ ∫ t in (-R)..R, ‖g t‖ ^ 2 := by
    intro c d hc' hcd hd
    have e : ∫ t in (-R)..R, ‖g t‖ ^ 2 = (∫ t in (-R)..c, ‖g t‖ ^ 2) + (∫ t in c..d, ‖g t‖ ^ 2) +
        ∫ t in d..R, ‖g t‖ ^ 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have h1 : 0 ≤ ∫ t in (-R)..c, ‖g t‖ ^ 2 := intervalIntegral.integral_nonneg hc' fun t _ =>
      sq_nonneg _
    have h2 : 0 ≤ ∫ t in d..R, ‖g t‖ ^ 2 := intervalIntegral.integral_nonneg hd fun t _ =>
      sq_nonneg _
    linarith
  have hk2 : ∀ c d, c ≤ d → ∫ t in c..d, k t ^ 2 ≤ ∫ t in c..d, gW t ^ 2 := fun c d hcd =>
    intervalIntegral.integral_mono_on hcd ((hkc.pow 2).intervalIntegrable _ _)
      ((continuous_gW.pow 2).intervalIntegrable _ _) fun t _ => pow_le_pow_left₀ (hk0 t) (hkg t) 2
  have hL := integral_mul_le_sqrt (p := -R) (q := -Z₁) (by linarith) hkc.continuousOn
    (continuous_norm.comp hg).continuousOn (fun t _ => hk0 t) (fun t _ => norm_nonneg _)
  have hRt := integral_mul_le_sqrt (p := Z₁) (q := R) hR hkc.continuousOn
    (continuous_norm.comp hg).continuousOn (fun t _ => hk0 t) (fun t _ => norm_nonneg _)
  set G := Real.sqrt (∫ t in (-R)..R, ‖g t‖ ^ 2)
  have hGL : Real.sqrt (∫ t in (-R)..(-Z₁), ‖g t‖ ^ 2) ≤ G :=
    Real.sqrt_le_sqrt (hG _ _ le_rfl (by linarith) (by linarith))
  have hGR : Real.sqrt (∫ t in Z₁..R, ‖g t‖ ^ 2) ≤ G :=
    Real.sqrt_le_sqrt (hG _ _ (by linarith) hR le_rfl)
  have hKL : Real.sqrt (∫ t in (-R)..(-Z₁), k t ^ 2) ≤ 21 * Real.exp (-(Z₁ / 48)) :=
    sqrt_tail_le ((hk2 _ _ (by linarith)).trans (tail_gW_left hZ₁ hR))
  have hKR : Real.sqrt (∫ t in Z₁..R, k t ^ 2) ≤ 21 * Real.exp (-(Z₁ / 48)) :=
    sqrt_tail_le ((hk2 _ _ hR).trans (tail_gW_right hZ₁ hR))
  rw [hsplit, hmid, add_zero]
  have hE := Real.exp_pos (-(Z₁ / 48))
  calc (∫ t in (-R)..(-Z₁), k t * ‖g t‖) + ∫ t in Z₁..R, k t * ‖g t‖
      ≤ Real.sqrt (∫ t in (-R)..(-Z₁), k t ^ 2) * Real.sqrt (∫ t in (-R)..(-Z₁), ‖g t‖ ^ 2) +
          Real.sqrt (∫ t in Z₁..R, k t ^ 2) * Real.sqrt (∫ t in Z₁..R, ‖g t‖ ^ 2) :=
        add_le_add hL hRt
    _ ≤ (21 * Real.exp (-(Z₁ / 48))) * G + (21 * Real.exp (-(Z₁ / 48))) * G :=
        add_le_add (mul_le_mul hKL hGL (Real.sqrt_nonneg _) (by positivity))
          (mul_le_mul hKR hGR (Real.sqrt_nonneg _) (by positivity))
    _ = 42 * Real.exp (-(Z₁ / 48)) * G := by ring

/-- `∫_{-R}^R g_W|f| ≤ √C_ρ‖f‖` on any interval. -/
lemma integral_gW_norm_le' {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (-R)..R, gW t * ‖f t‖ ≤ Real.sqrt Crho * Real.sqrt (∫ t in (-R)..R, ‖f t‖ ^ 2) :=
  integral_gW_norm_le hR hf

/-- **The threshold pairing bound** `|⟨f, S₀h⟩| ≤ 3(∫g|f|)(∫g|h|)`. -/
lemma S0_pair_le {R : ℝ} (hR : 0 ≤ R) {f h : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc (-R) R → f t = 0) (hh : Continuous h)
    (hhs : ∀ t, t ∉ Icc (-R) R → h t = 0) :
    ‖⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ‖ ≤
      3 * (∫ t in (-R)..R, gW t * ‖f t‖) * (∫ t in (-R)..R, gW t * ‖h t‖) := by
  have hRR : -R ≤ R := by linarith
  rw [inner_toL2_threshold hRR hf hfs hh hhs]
  set Ah := ∫ t in (-R)..R, gW t * ‖h t‖
  have hAh : 0 ≤ Ah := intervalIntegral.integral_nonneg hRR fun t _ =>
    mul_nonneg (gW_nonneg t) (norm_nonneg _)
  set I : ℝ → ℂ := fun x => ∫ t in (-R)..R, S0C (x, t) * h t with hId
  have hIc : Continuous I := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (S0C_continuous.comp (continuous_fst.prodMk continuous_snd)).mul (hh.comp continuous_snd)
  have hIb : ∀ x, ‖I x‖ ≤ 3 * gW x * Ah := by
    intro x
    have := norm_integral_le_of_le (k := fun t => S0C (x, t)) (f := h)
      (g := fun t => 3 * gW x * gW t) hRR (fun t _ => by
        rw [S0C, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (S0_pos x t)]
        exact S0_le_gW x t)
      ((S0C_continuous.comp (continuous_const.prodMk continuous_id)).mul hh).continuousOn
      ((continuous_const.mul continuous_gW).mul (continuous_norm.comp hh)).continuousOn
    refine this.trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have e : ∫ η in (-R)..R, conj (f η) * I η = ∫ η in (-R)..R, I η * conj (f η) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [e]
  calc ‖∫ η in (-R)..R, I η * conj (f η)‖ ≤ ∫ η in (-R)..R, (3 * gW η * Ah) * ‖conj (f η)‖ :=
        norm_integral_le_of_le hRR (fun η _ => hIb η)
          (hIc.mul (Complex.continuous_conj.comp hf)).continuousOn
          (((continuous_const.mul continuous_gW).mul continuous_const).mul
            (continuous_norm.comp (Complex.continuous_conj.comp hf))).continuousOn
    _ = ∫ η in (-R)..R, (3 * Ah) * (gW η * ‖f η‖) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [Complex.norm_conj]
        ring
    _ = (3 * Ah) * ∫ η in (-R)..R, gW η * ‖f η‖ := intervalIntegral.integral_const_mul _ _
    _ = 3 * (∫ t in (-R)..R, gW t * ‖f t‖) * Ah := by ring

end Tails

section Gauge

variable {a P c₀ : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma gaugeU_symm_ae_vFun (hP : 0 < P) (h : L2R) {hc : ℝ → ℂ}
    (hhc : (h : ℝ → ℂ) =ᵐ[volume] hc) :
    (((gaugeU (a := a) (c₀ := c₀) hP).symm h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] vFun P c₀ a hc := by
  filter_upwards [gaugeU_symm_ae hP h, ae_comp_gEta (a := a) (c₀ := c₀) hP hhc] with x h1 h2
  rw [h1]; unfold vFun; rw [h2]

/-- **A multiplication bound on the support**: `‖Mφ‖ ≤ σ‖φ‖` when `|M| ≤ σ` where `φ ≠ 0`. -/
lemma mult_op_norm_le_of (M : Mult) {φ : 𝓗} {φr : ℝ → ℂ}
    (hφ : (φ : ℝ → ℂ) =ᵐ[ouMeasure a] φr) {σ : ℝ} (hσ : 0 ≤ σ)
    (hb : ∀ x, 0 < x → |M.f x| * ‖φr x‖ ≤ σ * ‖φr x‖) :
    ‖(M.op φ : 𝓗)‖ ≤ σ * ‖φ‖ := by
  have hM : ((M.op φ : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (M.f x : ℂ) * φr x := by
    filter_upwards [M.op_ae φ, hφ] with x h1 h2
    rw [h1, h2]
  have h1 := norm_sq_eq_setIntegral (M.op φ) hM
  have h2 := norm_sq_eq_setIntegral φ hφ
  have hi1 := memLp_ouW_sq ((Lp.memLp (M.op φ)).ae_eq hM)
  have hi2 := memLp_ouW_sq ((Lp.memLp φ).ae_eq hφ)
  have hsq : ‖(M.op φ : 𝓗)‖ ^ 2 ≤ (σ * ‖φ‖) ^ 2 := by
    rw [h1, mul_pow, h2, ← integral_const_mul]
    refine setIntegral_mono_on hi1 (hi2.const_mul _) measurableSet_Ioi fun x hx => ?_
    have hb' := hb x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ |M.f x| * ‖φr x‖ := by positivity
    have h3 : (|M.f x| * ‖φr x‖) ^ 2 ≤ σ ^ 2 * ‖φr x‖ ^ 2 := by
      have := pow_le_pow_left₀ h0 hb' 2
      rw [mul_pow σ] at this
      exact this
    have hw := (ouW_pos a x).le
    calc ouW a x * (|M.f x| * ‖φr x‖) ^ 2 ≤ ouW a x * (σ ^ 2 * ‖φr x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hw
      _ = σ ^ 2 * (ouW a x * ‖φr x‖ ^ 2) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **The transferred tail**: `‖√rU⁻¹g‖ ≤ σ‖g‖` for `g` vanishing on `[-Z₁, Z₁]`. -/
lemma gauge_tail_norm (hP : 0 < P) (Sr : Mult) {Z₁ σ : ℝ} (hσ : 0 ≤ σ)
    (hx12 : 1 / 2 ≤ xof P c₀ (-Z₁))
    (hSr : ∀ x, 0 < x → (x ≤ xof P c₀ (-Z₁) ∨ xof P c₀ Z₁ ≤ x) → |Sr.f x| ≤ σ)
    {g : ℝ → ℂ} (hg : Continuous g) {p q : ℝ} (hgs : ∀ t, t ∉ Icc p q → g t = 0)
    (hg0 : ∀ t ∈ Icc (-Z₁) Z₁, g t = 0) :
    ‖(Sr.op ((gaugeU (a := a) (c₀ := c₀) hP).symm (toL2 hg hgs)) : 𝓗)‖ ≤ σ * ‖toL2 hg hgs‖ := by
  have hae := gaugeU_symm_ae_vFun (a := a) (c₀ := c₀) hP (toL2 hg hgs) (toL2_ae hg hgs)
  refine (mult_op_norm_le_of Sr hae hσ fun x hx => ?_).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])
  by_cases hout : x ≤ xof P c₀ (-Z₁) ∨ xof P c₀ Z₁ ≤ x
  · exact mul_le_mul_of_nonneg_right (hSr x hx hout) (norm_nonneg _)
  · push_neg at hout
    obtain ⟨h1, h2⟩ := hout
    have hx12' : 1 / 2 ≤ x := by linarith
    have hv : vFun P c₀ a g x = 0 := by
      rw [vFun_of_ge hP g hx12', hg0 _ ?_, mul_zero]
      unfold xof at h1 h2
      constructor
      · have : (-Z₁ - c₀) / P < x - 1 := by linarith
        rw [div_lt_iff₀ hP] at this; linarith
      · have : x - 1 < (Z₁ - c₀) / P := by linarith
        rw [lt_div_iff₀ hP] at this; linarith
    rw [hv, norm_zero, mul_zero, mul_zero]

/-- The global bound `‖√rU⁻¹H‖ ≤ ρ‖H‖`. -/
lemma gauge_norm_le (hP : 0 < P) (Sr : Mult) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x, 0 < x → |Sr.f x| ≤ ρ) (H : L2R) :
    ‖(Sr.op ((gaugeU (a := a) (c₀ := c₀) hP).symm H) : 𝓗)‖ ≤ ρ * ‖H‖ := by
  refine (mult_op_norm_le_of Sr (φr := (((gaugeU (a := a) (c₀ := c₀) hP).symm H : 𝓗) : ℝ → ℂ))
    (ae_of_all _ fun _ => rfl) hρ0 fun x hx =>
      mul_le_mul_of_nonneg_right (hρ x hx) (norm_nonneg _)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]

/-- **The size of the Schur pairing**: `|⟨A, Γ(B - EΦB)⟩| ≤ ‖A‖(2M/a)(1 + K_EK_f)‖B‖` for
`|E| ≤ K_E`, `‖Φ_z‖ ≤ K_f`, `Re z ≥ -a/16` and `a ≤ M|z|`. -/
lemma schur_pair_bound (ha : 0 < a) {ME : Mult} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzre : -(a / 16) ≤ z.re) {M : ℝ} (hM : 1 ≤ M)
    (hzM : a ≤ M * ‖z‖) {Kf : ℝ} (hΦn : ‖Φ z‖ ≤ Kf) {KE : ℝ} (hKE : 0 ≤ KE)
    (hEK : ∀ x, 0 < x → |ME.f x| ≤ KE) (A B : 𝓗) :
    ‖⟪A, Γ z (B - ME.op (Φ z B))⟫_ℂ‖ ≤ ‖A‖ * (2 * M / a * (1 + KE * Kf)) * ‖B‖ := by
  set Y := B - ME.op (Φ z B) with hYd
  have hMpos : 0 < M := by linarith
  have hw8 : -(a / 8) ≤ z.re := by linarith
  have hzn : a / M ≤ ‖z‖ := by rw [div_le_iff₀ hMpos]; linarith
  have haM0 : 0 < a / M := div_pos ha hMpos
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzn; linarith
  have hΓn := therm_norm_gen ha ⟨Γ z Y, HΓ.mem z hzΓ Y⟩ (HΓ.right z hzΓ Y) hw8 hz0
  have hΓ : ‖Γ z Y‖ ≤ 2 * M / a * ‖Y‖ := by
    have h2 : a / M * ‖Γ z Y‖ ≤ 2 * ‖Y‖ :=
      (mul_le_mul_of_nonneg_right hzn (norm_nonneg _)).trans hΓn
    have e : 2 * M / a * ‖Y‖ = (2 * ‖Y‖) / (a / M) := by field_simp
    rw [e, le_div_iff₀ haM0]
    linarith
  have hΦ : ‖Φ z B‖ ≤ Kf * ‖B‖ :=
    ((Φ z).le_opNorm B).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg _))
  have hME : ‖(ME.op (Φ z B) : 𝓗)‖ ≤ KE * ‖Φ z B‖ :=
    mult_op_norm_le_of ME (φr := ((Φ z B : 𝓗) : ℝ → ℂ)) (ae_of_all _ fun _ => rfl) hKE
      fun x hx => mul_le_mul_of_nonneg_right (hEK x hx) (norm_nonneg _)
  have hY : ‖Y‖ ≤ (1 + KE * Kf) * ‖B‖ := by
    calc ‖Y‖ ≤ ‖B‖ + ‖(ME.op (Φ z B) : 𝓗)‖ := norm_sub_le _ _
      _ ≤ ‖B‖ + KE * (Kf * ‖B‖) := by
          have := mul_le_mul_of_nonneg_left hΦ hKE; linarith
      _ = (1 + KE * Kf) * ‖B‖ := by ring
  calc ‖⟪A, Γ z Y⟫_ℂ‖ ≤ ‖A‖ * ‖Γ z Y‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ * (2 * M / a * ((1 + KE * Kf) * ‖B‖)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact hΓ.trans (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = ‖A‖ * (2 * M / a * (1 + KE * Kf)) * ‖B‖ := by ring

end Gauge

section Pieces

lemma inner_T_expand (A S : L2R →L[ℂ] L2R) (c : ℂ) (X Y : L2R) :
    ⟪X, (A - S - c • (innerSL ℂ vL).smulRight uL) Y⟫_ℂ =
      ⟪X, A Y⟫_ℂ - ⟪X, S Y⟫_ℂ - c * (⟪vL, Y⟫_ℂ * ⟪X, uL⟫_ℂ) := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right, inner_smul_right]

lemma toL2_split {p q : ℝ} {f f₁ f₂ : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc p q → f t = 0) (hf₁ : Continuous f₁) (hf₁s : ∀ t, t ∉ Icc p q → f₁ t = 0)
    (hf₂ : Continuous f₂) (hf₂s : ∀ t, t ∉ Icc p q → f₂ t = 0) (he : ∀ t, f t = f₁ t + f₂ t) :
    toL2 hf hfs = toL2 hf₁ hf₁s + toL2 hf₂ hf₂s := by
  apply Lp.ext
  filter_upwards [toL2_ae hf hfs, toL2_ae hf₁ hf₁s, toL2_ae hf₂ hf₂s,
    Lp.coeFn_add (toL2 hf₁ hf₁s) (toL2 hf₂ hf₂s)] with t h0 h1 h2 h3
  rw [h0, h3, Pi.add_apply, h1, h2, he t]

lemma norm_toL2_le_of {p q : ℝ} (hpq : p ≤ q) {f g : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc p q → f t = 0) (hg : Continuous g) (hgs : ∀ t, t ∉ Icc p q → g t = 0)
    (hle : ∀ t, ‖f t‖ ≤ ‖g t‖) : ‖toL2 hf hfs‖ ≤ ‖toL2 hg hgs‖ := by
  rw [norm_toL2 hpq hf hfs, norm_toL2 hpq hg hgs]
  apply Real.sqrt_le_sqrt
  exact intervalIntegral.integral_mono_on hpq (((continuous_norm.comp hf).pow 2).intervalIntegrable _ _)
    (((continuous_norm.comp hg).pow 2).intervalIntegrable _ _) fun t _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hle t) 2

lemma norm_int_real_mul_le {p q : ℝ} (hpq : p ≤ q) {k : ℝ → ℝ} (hkc : Continuous k)
    (hk0 : ∀ t, 0 ≤ k t) {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ t in p..q, (k t : ℂ) * g t‖ ≤ ∫ t in p..q, k t * ‖g t‖ :=
  norm_integral_le_of_le hpq (fun t _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk0 t)])
    ((Complex.continuous_ofReal.comp hkc).mul hg).continuousOn
    (hkc.mul (continuous_norm.comp hg)).continuousOn

lemma norm_int_conj_mul_le {p q : ℝ} (hpq : p ≤ q) {k : ℝ → ℝ} (hkc : Continuous k)
    (hk0 : ∀ t, 0 ≤ k t) {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ t in p..q, conj (g t) * (k t : ℂ)‖ ≤ ∫ t in p..q, k t * ‖g t‖ := by
  have e : ∫ t in p..q, conj (g t) * (k t : ℂ) = ∫ t in p..q, (k t : ℂ) * conj (g t) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [e]
  refine (norm_int_real_mul_le hpq hkc hk0 (Complex.continuous_conj.comp hg)).trans_eq ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Function.comp_apply, Complex.norm_conj]

/-- The cutoff `χ = 1` on `[-Z₁, Z₁]`, `χ = 0` off `[-Z₁ - 1, Z₁ + 1]`. -/
noncomputable def cutχ (Z₁ t : ℝ) : ℝ := max 0 (min 1 (Z₁ + 1 - |t|))

lemma continuous_cutχ (Z₁ : ℝ) : Continuous (cutχ Z₁) := by
  unfold cutχ; fun_prop

lemma cutχ_nonneg (Z₁ t : ℝ) : 0 ≤ cutχ Z₁ t := le_max_left _ _

lemma cutχ_le_one (Z₁ t : ℝ) : cutχ Z₁ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutχ_eq_one {Z₁ t : ℝ} (ht : |t| ≤ Z₁) : cutχ Z₁ t = 1 := by
  unfold cutχ; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutχ_eq_zero {Z₁ t : ℝ} (ht : Z₁ + 1 ≤ |t|) : cutχ Z₁ t = 0 := by
  unfold cutχ; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

end Pieces

section OpNorm

lemma norm_sub_sub_le_of {x y w : ℂ} {X Y W : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hw : ‖w‖ ≤ W) :
    ‖x - y - w‖ ≤ X + Y + W := by
  have h1 := norm_sub_le (x - y) w
  have h2 := norm_sub_le x y
  linarith

lemma norm_add_add_le_of {x y w : ℂ} {X Y W : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hw : ‖w‖ ≤ W) :
    ‖x + y + w‖ ≤ X + Y + W := by
  have h1 := norm_add_le (x + y) w
  have h2 := norm_add_le x y
  linarith

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma blockErr_nonneg {μ : ℝ} {z : ℂ} {E F : ℝ → ℝ}
    (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) : 0 ≤ blockErr a P c₀ Z δ M Qinf ch εE := by
  have hD := fuelD_nonneg B
  have := B.hZ0; have := B.hP0; have := B.ha0; have := B.hεE; have := B.hM; have := B.hδ0
  have := Crho_nonneg
  have ha1 : 0 < a - 3 / 2 := by linarith [B.ha]
  have hMa : 0 ≤ M + a := by linarith
  have hs : 0 ≤ 9 * a * Z / (2 * P) + δ := by positivity
  simp only [blockErr]
  positivity

/-- **The tail error** `ε_T`. -/
noncomputable def tailErr (a M σo ρi KE Kf Z₁ : ℝ) : ℝ :=
  σo * ρi * (2 * M / a * (1 + KE * Kf)) +
    (3 * Real.sqrt Crho + Real.sqrt Cvv + 1) * (42 * Real.exp (-(Z₁ / 48)))

set_option maxHeartbeats 4000000 in
/-- **The operator-norm form of `lowv4:reduction`**:
`‖U Ŝ_z U⁻¹ - S₀ - c_out(z)(v ⊗ u)‖ ≤ ε_B + 2ε_T`. -/
theorem red_opnorm (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hzM : a ≤ M * ‖z‖)
    (hVf : ∀ x ∈ Icc (1 / 2 : ℝ) 1, serSol ν a 0 (z - a - Pr.μ) x ≠ 0 ∧
      serSol 1 a 0 (z - a) x ≠ 0 ∧ ‖evenV ν a (z - a - Pr.μ) x‖ ≤ M ∧ ‖evenV 1 a (z - a) x‖ ≤ M)
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    {Z₁ σo ρi : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z) (hσo : 0 ≤ σo)
    (hσ : ∀ x, 0 < x → (x ≤ xof P c₀ (-Z₁) ∨ xof P c₀ Z₁ ≤ x) →
      Real.sqrt (ν⁻¹ * Pr.F x) ≤ σo)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      blockErr a P c₀ Z δ M Qinf ch εE + 2 * tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have ha64 := B.ha
  have hc1 : ‖cOut a ν Pr.μ z‖ ≤ 1 := by
    rw [cOut_eq_chatC hrec]
    have hV1 := hVf 1 ⟨by norm_num, le_rfl⟩
    exact chatC_le_one B.ha0 B.haM hgU ⟨by norm_num, le_rfl⟩ hV1.2.2.1 hV1.2.2.2
  have hρ0 : 0 ≤ ρi := (Real.sqrt_nonneg _).trans (hρ 1 one_pos)
  have hE0 : 0 ≤ blockErr a P c₀ Z δ M Qinf ch εE := blockErr_nonneg B
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 42 * Real.exp (-(Z₁ / 48)) := ⟨_, rfl⟩
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ, Ks = 2 * M / a * (1 + ν * P ^ 2 * Qinf * P) := ⟨_, rfl⟩
  have hKE0 : 0 ≤ ν * P ^ 2 * Qinf := by have := B.hQinf; positivity
  have hEK : ∀ x, 0 < x → |Pr.ME.f x| ≤ ν * P ^ 2 * Qinf := fun x _ => by
    show |Pr.E x| ≤ _
    rw [abs_of_nonneg (B.hE0 x)]; exact B.hEb x
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hM0 : 0 ≤ M := by linarith [B.hM]
  have hKs0 : 0 ≤ Ks := by rw [hKs]; positivity
  have htail : tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ =
      σo * ρi * Ks + (3 * Real.sqrt Crho + Real.sqrt Cvv + 1) * τ := by rw [hτ, hKs]; rfl
  have hT0 : 0 ≤ tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ := by rw [htail]; positivity
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hSrσ : ∀ x, 0 < x → (x ≤ xof P c₀ (-Z₁) ∨ xof P c₀ Z₁ ≤ x) →
      |(Pr.Sr hν).f x| ≤ σo := fun x hx hout => by
    show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ σo
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hσ x hx hout
  have hSrρ : ∀ x, 0 < x → |(Pr.Sr hν).f x| ≤ ρi := fun x hx => by
    show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ ρi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hρ x hx
  refine opNorm_le_of_Cc (R₀ := Z) (by positivity) fun R hR f h hf hfs hh hhs => ?_
  have hR0 : 0 ≤ R := le_trans hZ0 hR
  have hRR : -R ≤ R := by linarith
  have hZ₁R : Z₁ ≤ R := by linarith
  -- the cutoff decomposition
  have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
  have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
    exact cutχ_le_one _ _
  have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
    linarith [cutχ_nonneg Z₁ t]
  have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
    by_contra hlt
    push_neg at hlt
    apply ht
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  set f₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * f t with hf₁d
  set f₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * f t with hf₂d
  set h₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * h t with hh₁d
  set h₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * h t with hh₂d
  have hf₁c : Continuous f₁ := (Complex.continuous_ofReal.comp hχc).mul hf
  have hf₂c : Continuous f₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hf
  have hh₁c : Continuous h₁ := (Complex.continuous_ofReal.comp hχc).mul hh
  have hh₂c : Continuous h₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hh
  have hf₁s : ∀ t, t ∉ Icc (-R) R → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [hfs t ht, mul_zero]
  have hf₂s : ∀ t, t ∉ Icc (-R) R → f₂ t = 0 := fun t ht => by
    simp only [hf₂d]; rw [hfs t ht, mul_zero]
  have hh₁s : ∀ t, t ∉ Icc (-R) R → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [hhs t ht, mul_zero]
  have hh₂s : ∀ t, t ∉ Icc (-R) R → h₂ t = 0 := fun t ht => by
    simp only [hh₂d]; rw [hhs t ht, mul_zero]
  have hf₁Z : ∀ t, t ∉ Icc (-Z) Z → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hh₁Z : ∀ t, t ∉ Icc (-Z) Z → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hf₂0 : ∀ t ∈ Icc (-Z₁) Z₁, f₂ t = 0 := fun t ht => by
    simp only [hf₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hh₂0 : ∀ t ∈ Icc (-Z₁) Z₁, h₂ t = 0 := fun t ht => by
    simp only [hh₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hF : toL2 hf hfs = toL2 hf₁c hf₁s + toL2 hf₂c hf₂s :=
    toL2_split hf hfs hf₁c hf₁s hf₂c hf₂s fun t => by
      simp only [hf₁d, hf₂d]; push_cast; ring
  have hH : toL2 hh hhs = toL2 hh₁c hh₁s + toL2 hh₂c hh₂s :=
    toL2_split hh hhs hh₁c hh₁s hh₂c hh₂s fun t => by
      simp only [hh₁d, hh₂d]; push_cast; ring
  -- the norms
  have hnF₁ : ‖toL2 hf₁c hf₁s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₁c hf₁s hf hfs fun t => by
    simp only [hf₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnF₂ : ‖toL2 hf₂c hf₂s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₂c hf₂s hf hfs fun t => by
    simp only [hf₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hnH₁ : ‖toL2 hh₁c hh₁s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₁c hh₁s hh hhs fun t => by
    simp only [hh₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnH₂ : ‖toL2 hh₂c hh₂s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₂c hh₂s hh hhs fun t => by
    simp only [hh₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  -- the block
  have hB1 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ‖ ≤
      blockErr a P c₀ Z δ M Qinf ch εE * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ := by
    rw [inner_T_expand]
    exact red_block Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hzM hVf hm hm1 hgode hgnz hgU hrec hf₁c hf₁Z
      hh₁c hh₁Z
  -- the left tail
  have hB2 : ‖⟪toL2 hf₂c hf₂s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ‖ ≤
      tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₂c hf₂s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ‖ ≤
        σo * ‖toL2 hf₂c hf₂s‖ * Ks * (ρi * ‖toL2 hh hhs‖) := by
      rw [inner_conjU_schur, hKs]
      refine (schur_pair_bound ha HΓ hzΓ B.hzre B.hM hzM hΦP hKE0 hEK _ _).trans ?_
      have h1 := gauge_tail_norm (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hσo hxZ12 hSrσ hf₂c hf₂s hf₂0
      have h2 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hh hhs)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (norm_nonneg _)
        (by positivity)
    have hS : ‖⟪toL2 hf₂c hf₂s, thresholdOp (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (τ * ‖toL2 hf₂c hf₂s‖) * (Real.sqrt Crho * ‖toL2 hh hhs‖) := by
      refine (S0_pair_le hR0 hf₂c hf₂s hh hhs).trans ?_
      have h1 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hf₂c hf₂0
      have h2 := integral_gW_norm_le' hR0 hh
      rw [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at h1
      rw [← norm_toL2 hRR hh hhs] at h2
      have h0 : 0 ≤ ∫ t in (-R)..R, gW t * ‖f₂ t‖ := intervalIntegral.integral_nonneg hRR
        fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf₂c hf₂s, uL⟫_ℂ)‖ ≤
        1 * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one
      · rw [inner_vL_toL2 hRR hh hhs]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh).trans ?_
        have := integral_vVec_norm_le hR0 hh
        rwa [← norm_toL2 hRR hh hhs] at this
      · rw [inner_toL2_uL hRR hf₂c hf₂s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_uVec (fun t => Real.sqrt_nonneg _) uVec_le_gW
          hf₂c hf₂0
        rwa [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at this
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail]
    have hn1 := norm_nonneg (toL2 hf₂c hf₂s)
    have hn2 := norm_nonneg (toL2 hh hhs)
    have hx : 0 ≤ τ * (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    nlinarith
  -- the right tail
  have hB3 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
      tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₁c hf₁s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        ρi * ‖toL2 hf₁c hf₁s‖ * Ks * (σo * ‖toL2 hh₂c hh₂s‖) := by
      rw [inner_conjU_schur, hKs]
      refine (schur_pair_bound ha HΓ hzΓ B.hzre B.hM hzM hΦP hKE0 hEK _ _).trans ?_
      have h1 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hf₁c hf₁s)
      have h2 := gauge_tail_norm (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hσo hxZ12 hSrσ hh₂c hh₂s hh₂0
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (norm_nonneg _)
        (by positivity)
    have hS : ‖⟪toL2 hf₁c hf₁s, thresholdOp (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        3 * (Real.sqrt Crho * ‖toL2 hf₁c hf₁s‖) * (τ * ‖toL2 hh₂c hh₂s‖) := by
      refine (S0_pair_le hR0 hf₁c hf₁s hh₂c hh₂s).trans ?_
      have h1 := integral_gW_norm_le' hR0 hf₁c
      have h2 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hh₂c hh₂0
      rw [← norm_toL2 hRR hf₁c hf₁s] at h1
      rw [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh₂c hh₂s⟫_ℂ * ⟪toL2 hf₁c hf₁s, uL⟫_ℂ)‖ ≤
        1 * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one
      · rw [inner_vL_toL2 hRR hh₂c hh₂s]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_vVec vVec_nonneg vVec_le_gW hh₂c hh₂0
        rwa [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at this
      · rw [inner_toL2_uL hRR hf₁c hf₁s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₁c).trans ?_
        have := integral_uVec_norm_le hR0 hf₁c
        rw [← norm_toL2 hRR hf₁c hf₁s] at this
        linarith
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail]
    have hn1 := norm_nonneg (toL2 hf₁c hf₁s)
    have hn2 := norm_nonneg (toL2 hh₂c hh₂s)
    have hx : 0 ≤ τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    have hcv : 0 ≤ Real.sqrt Cvv * τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    nlinarith
  -- assembly
  rw [hF, inner_add_left]
  have hsplit2 : ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ =
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ +
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ := by
    rw [hH, map_add, inner_add_right]
  rw [hsplit2]
  have hF0 := norm_nonneg (toL2 hf hfs)
  have hH0 := norm_nonneg (toL2 hh hhs)
  have e1 : blockErr a P c₀ Z δ M Qinf ch εE * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ ≤
      blockErr a P c₀ Z δ M Qinf ch εE * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hE0) hnH₁ (norm_nonneg _) (by positivity)
  have e2 : tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ ≤
      tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hT0) hnH₂ (norm_nonneg _) (by positivity)
  have e3 : tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ ≤
      tailErr a M σo ρi (ν * P ^ 2 * Qinf) P Z₁ * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF₂ hT0) (norm_nonneg _)
  refine (norm_add_add_le_of (hB1.trans e1) (hB3.trans e2) (hB2.trans e3)).trans (le_of_eq ?_)
  rw [← hF]
  ring

end OpNorm

end ThermoBlowup
