/-
Copyright (c) 2026. All rights reserved.

# Track W, File 12: Lemma `weakgaugev4:theorem` (Weak Gaussian Normalization and Connection)

Full unconditional formalization for the constructed family (`ColdFamily K K'`) of
**Lemma `weakgaugev4:theorem`** (`paper.txt` lines 15926–16081), including:

1. Gaussian polynomial-tail integrability & tail decay (`integrableOn_poly_gauss_w12`,
   `tendsto_poly_gauss_tail`) and second-moment form-domain bound (`moment_sq_le_formNormSq_w12`).
2. `C¹` moving-Gaussian squared-norm differentiability (`moving_gauss_norm_sq_C1`) on an open
   neighborhood `ball β₀ δ` without assuming equivalence of distinct Gaussian spaces, following
   `paper.txt` lines 15988–16035 verbatim.
3. Locally uniform polynomial pointwise envelope for the real weak section `V_re(t)` via
   `CentralSp.centralspacev4_hot_family`, `CentralSp.norm_ouRep_le_of_norm_form`, and
   `ampparamv4_embed_mode`.
4. **Lemma `weakgaugev4:theorem`** (`weakgaugev4_theorem_family`): constructs locally `C¹` real
   unit-`X_β²`-norm weak column `φ_s_dom` with continuous sign and locally `C¹` physical dual row
   `ψ_s_phys`, proving **`weakgaugev4:bounds`**:
   `‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ + ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ + ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg`,
   together with the companion central projection and amplitude row/column data from `Wave2_W11`.
-/
import ThermoBlowup.Wave2_W11

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

section WeakGaugeTheorem

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Part 1: Gaussian polynomial integrability, tail decay, and second-moment bound -/

lemma ouW_eq_gw (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; rw [neg_div]

/-- Polynomial times Gaussian is integrable on `Ioi 0`. -/
lemma integrableOn_poly_gauss_w12 {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ)) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h0 := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (0 : ℝ)) (by norm_num)
  refine ((h0.add h1).const_mul (2 ^ k)).mono'
    ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ k * Real.exp (-b * x ^ 2)
      ).aestronglyMeasurable.restrict) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  simp only [Pi.add_apply, Real.rpow_zero, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
    rcases le_total x 1 with h | h
    · calc (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + x ^ k) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg hx0 k])
    · calc (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * x ^ k := mul_pow 2 x k
        _ ≤ 2 ^ k * (1 + x ^ k) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  calc (1 + x) ^ k * Real.exp (-b * x ^ 2) ≤ 2 ^ k * (1 + x ^ k) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = 2 ^ k * (1 * Real.exp (-b * x ^ 2) + x ^ k * Real.exp (-b * x ^ 2)) := by ring

/-- The Gaussian polynomial tail `∫_{x > R} (1 + x)^k e^{-b x²} dx` vanishes as `R → ∞`. -/
lemma tendsto_poly_gauss_tail {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun R : ℝ => ∫ x in Ioi R, (1 + x) ^ k * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun x => (1 + x) ^ k * Real.exp (-b * x ^ 2)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_poly_gauss_w12 hb k
  have hconv : Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), (Ioi R).indicator g x) atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (F := fun R x => (Ioi R).indicator g x) (f := fun _ => (0 : ℝ)) g ?_ ?_ hg_int ?_
    · exact Eventually.of_forall fun R =>
        ((by fun_prop : Continuous g).aestronglyMeasurable.restrict).indicator measurableSet_Ioi
    · exact Eventually.of_forall fun R => by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with x hx
        have hx0 : 0 ≤ x := hx.le
        by_cases hR : x ∈ Ioi R
        · simp only [Set.indicator_of_mem hR, Real.norm_of_nonneg (show 0 ≤ g x by simp only [g]; positivity)]
          exact le_rfl
        · simp only [Set.indicator_of_notMem hR, norm_zero]
          simp only [g]; positivity
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop x] with R hR
      simp [Set.indicator_of_notMem (show x ∉ Ioi R by simp only [mem_Ioi, not_lt]; exact hR)]
  rw [integral_zero] at hconv
  refine hconv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hR]

/-- Gaussian second-moment bound via `HighInverse.integral_conjRepD_sq_eq` and
`HermiteIdent.ouRep_moment_L2`: `∫_{Ioi 0} x² ‖ouRep ha u x‖² gw a x ≤ (4/a²) D(u) + (2/a) ‖u‖²`. -/
lemma moment_sq_le_formNormSq_w12 {a : ℝ} (ha : 0 < a) (u : ouDomain ha) :
    IntegrableOn (fun x => x ^ 2 * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 * gw a x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 * gw a x ≤
      (4 / a ^ 2) * formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) +
        (2 / a) * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
  have hm := ouRep_moment_L2 ha u
  have hi_ou : Integrable (fun x : ℝ => ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm hm.1.aestronglyMeasurable).mp hm.1
  have hi_set : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (Ioi 0) := by
    unfold ouMeasure at hi_ou
    rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi_ou
    refine hi_ou.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]; ring
  have hpt : ∀ x : ℝ, ouW a x * ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 =
      x ^ 2 * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 * gw a x := fun x => by
    rw [ouW_eq_gw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine ⟨hi_set.congr_fun (fun x _ => hpt x) measurableSet_Ioi, ?_⟩
  have heq : ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 * gw a x =
      ‖seqB u‖ ^ 2 / a := by
    rw [← hm.2, integral_ouMeasure_real]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => (hpt x).symm
  rw [heq]
  have hconj := integral_conjRepD_sq_eq ha u
  have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖conjRepD ha u t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hB : a / 4 * ‖seqB u‖ ^ 2 ≤ formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) +
      a / 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by linarith only [hconj, h0]
  have hdiv : ‖seqB u‖ ^ 2 / a = (4 / a ^ 2) * (a / 4 * ‖seqB u‖ ^ 2) := by
    field_simp [ha.ne']
  rw [hdiv]
  calc (4 / a ^ 2) * (a / 4 * ‖seqB u‖ ^ 2)
      ≤ (4 / a ^ 2) * (formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) +
          a / 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (4 / a ^ 2) * formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) +
          (2 / a) * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by field_simp [ha.ne']; ring

/-- Elementary MVT bound on the Gaussian weight difference `|gw b₁ x - gw b₂ x|`. -/
lemma abs_gw_sub_gw_le {b₁ b₂ b_lo x : ℝ} (hb₁ : b_lo ≤ b₁) (hb₂ : b_lo ≤ b₂) :
    |gw b₁ x - gw b₂ x| ≤ (x ^ 2 / 2) * Real.exp (-(b_lo * x ^ 2) / 2) * |b₁ - b₂| := by
  let g : ℝ → ℝ := fun b => gw b x
  have hg : ∀ b, HasDerivAt g (-(x ^ 2 / 2) * gw b x) b := fun b => by
    have h1 : HasDerivAt (fun b : ℝ => -(b * x ^ 2) / 2) (-(x ^ 2 / 2)) b := by
      have := (((hasDerivAt_id b).mul_const (x ^ 2)).neg).div_const 2
      exact this.congr_deriv (by ring)
    exact h1.exp.congr_deriv (by unfold gw; ring)
  have hbd : ∀ b ∈ Set.Icc (min b₁ b₂) (max b₁ b₂), ‖-(x ^ 2 / 2) * gw b x‖ ≤
      (x ^ 2 / 2) * Real.exp (-(b_lo * x ^ 2) / 2) := fun b hb => by
    have hblo : b_lo ≤ b := (le_min hb₁ hb₂).trans hb.1
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (gw_pos b x)]
    unfold gw
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg x]
  have hconv : Convex ℝ (Set.Icc (min b₁ b₂) (max b₁ b₂)) := convex_Icc _ _
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun b _ => (hg b).hasDerivWithinAt) hbd
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa only [g, Real.norm_eq_abs] using hmvt

/-! ### Part 2: `C¹` moving-Gaussian squared norm without rebasing `L²(m_{a₀})` -/

/-- Helper: if `‖ouRep ha₀ (u t) x‖ ≤ C_env (1 + x)` uniformly on `ball β₀ δ`, `u` is continuous at
`t ∈ ball β₀ δ`, and `c > 0`, then `∫_{Ioi 0} |‖ouRep (u s) x‖² - ‖ouRep (u t) x‖²| * (1 + x)^m * exp (-c x²) → 0`
as `s → t`. Uses compact-interval Cauchy–Schwarz + uniform Gaussian tail (no pointwise `ouRep` limit). -/
private lemma tendsto_abs_sq_diff_gauss {a₀ β₀ δ C_env c : ℝ} {m : ℕ}
    (ha₀ : 0 < a₀) (_hδ : 0 < δ) (hC0 : 0 ≤ C_env) (hc : 0 < c)
    {u : ℝ → Lp ℂ 2 (ouMeasure a₀)}
    (hu_cont : ContinuousOn u (ball β₀ δ))
    (hu_mem : ∀ t ∈ ball β₀ δ, u t ∈ formDomain ha₀)
    (hu_env : ∀ t ∈ ball β₀ δ, ∀ x ≥ 0, ‖ouRep ha₀ (u t) x‖ ≤ C_env * (1 + x))
    {t : ℝ} (ht : t ∈ ball β₀ δ) :
    Tendsto (fun s => ∫ x in Ioi (0 : ℝ),
        |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ m * Real.exp (-c * x ^ 2))
      (𝓝 t) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail := tendsto_poly_gauss_tail hc (m + 2)
  have htail_ev : ∀ᶠ R in atTop,
      (2 * C_env ^ 2 + 1) * ∫ x in Ioi R, (1 + x) ^ (m + 2) * Real.exp (-c * x ^ 2) < ε / 2 := by
    have hmul : Tendsto (fun R => (2 * C_env ^ 2 + 1) *
        ∫ x in Ioi R, (1 + x) ^ (m + 2) * Real.exp (-c * x ^ 2)) atTop (𝓝 0) := by
      simpa using htail.const_mul (2 * C_env ^ 2 + 1)
    exact hmul.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R, hR1, hR_tail⟩ := (Filter.eventually_ge_atTop (1 : ℝ) |>.and htail_ev).exists
  have hR0 : 0 ≤ R := by linarith
  let K_R : ℝ := 2 * C_env * (1 + R) ^ (m + 1) * Real.exp (a₀ * R ^ 2 / 4) * Real.sqrt R + 1
  have hKR_pos : 0 < K_R := by positivity
  have hu_at : ContinuousAt u t := (hu_cont t ht).continuousAt (isOpen_ball.mem_nhds ht)
  have hs_close : ∀ᶠ s in 𝓝 t, s ∈ ball β₀ δ ∧ ‖u s - u t‖ < (ε / 2) / K_R := by
    refine Filter.Eventually.and (isOpen_ball.mem_nhds ht) ?_
    have hsub : Tendsto (fun s => ‖u s - u t‖) (𝓝 t) (𝓝 0) := by
      have h1 : ContinuousAt (fun s => ‖u s - u t‖) t := (hu_at.sub (continuousAt_const (y := u t))).norm
      simpa only [sub_self, norm_zero] using h1.tendsto
    exact hsub.eventually (gt_mem_nhds (div_pos (by linarith) hKR_pos))
  filter_upwards [hs_close] with s ⟨hs_b, hsu⟩
  rw [Real.dist_eq, sub_zero]
  let f : ℝ → ℝ := fun x =>
    |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ m * Real.exp (-c * x ^ 2)
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun x hx => by simp only [f]; positivity
  have hf_le : ∀ x ≥ 0, f x ≤ 2 * C_env ^ 2 * ((1 + x) ^ (m + 2) * Real.exp (-c * x ^ 2)) := fun x hx => by
    have h1 : ‖ouRep ha₀ (u s) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 := by
      calc ‖ouRep ha₀ (u s) x‖ ^ 2 ≤ (C_env * (1 + x)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hu_env s hs_b x hx) 2
        _ = C_env ^ 2 * (1 + x) ^ 2 := mul_pow _ _ 2
    have h2 : ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 := by
      calc ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ (C_env * (1 + x)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hu_env t ht x hx) 2
        _ = C_env ^ 2 * (1 + x) ^ 2 := mul_pow _ _ 2
    have habs : |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| ≤ 2 * C_env ^ 2 * (1 + x) ^ 2 :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; linarith)
    simp only [f]
    calc |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ m * Real.exp (-c * x ^ 2)
        ≤ (2 * C_env ^ 2 * (1 + x) ^ 2) * (1 + x) ^ m * Real.exp (-c * x ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (by positivity)) (Real.exp_pos _).le
      _ = 2 * C_env ^ 2 * ((1 + x) ^ (m + 2) * Real.exp (-c * x ^ 2)) := by rw [pow_add]; ring
  have hf_cont : ContinuousOn f (Ici 0) := by
    have hc1 := (ouRep_spec ha₀ (hu_mem s hs_b)).1
    have hc2 := (ouRep_spec ha₀ (hu_mem t ht)).1
    exact (((hc1.norm.pow 2).sub (hc2.norm.pow 2)).abs.mul
      ((continuous_const.add continuous_id).pow m).continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine ((integrableOn_poly_gauss_w12 hc (m + 2)).const_mul (2 * C_env ^ 2)).mono'
      ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    rw [Real.norm_of_nonneg (hf_nn x hx.le)]
    exact hf_le x hx.le
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx => hf_nn x hx.le)]
  have hunion : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hR0).symm
  have hsplit : ∫ x in Ioi (0 : ℝ), f x = (∫ x in Ioc 0 R, f x) + ∫ x in Ioi R, f x := by
    rw [hunion]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self) (hf_int.mono_set (Set.Ioi_subset_Ioi hR0))
  rw [hsplit]
  have hI_tail : ∫ x in Ioi R, f x < ε / 2 := by
    have h1 : ∫ x in Ioi R, f x ≤
        ∫ x in Ioi R, (2 * C_env ^ 2) * ((1 + x) ^ (m + 2) * Real.exp (-c * x ^ 2)) :=
      setIntegral_mono_on (hf_int.mono_set (Set.Ioi_subset_Ioi hR0))
        (((integrableOn_poly_gauss_w12 hc (m + 2)).mono_set (Set.Ioi_subset_Ioi hR0)).const_mul _)
        measurableSet_Ioi fun x hx => hf_le x (by linarith [mem_Ioi.mp hx])
    rw [integral_const_mul] at h1
    have hnn : 0 ≤ ∫ x in Ioi R, (1 + x) ^ (m + 2) * Real.exp (-c * x ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun x hx => by
        have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
        positivity
    exact (h1.trans (by nlinarith)).trans_lt hR_tail
  -- Compact piece `Ioc 0 R`: Cauchy–Schwarz against `1_{Ioc 0 R}` in `L²(ouMeasure a₀)`
  have hI_loc : ∫ x in Ioc 0 R, f x ≤ K_R * ‖u s - u t‖ := by
    let g_loc : ℝ → ℝ := fun x =>
      2 * C_env * (1 + R) ^ (m + 1) * Real.exp (a₀ * R ^ 2 / 4) *
        (Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖)
    have hpt_loc : ∀ x ∈ Ioc (0 : ℝ) R, f x ≤ g_loc x := fun x hx => by
      have hx0 : 0 ≤ x := hx.1.le
      have hxR : x ≤ R := hx.2
      have hdiff : |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| ≤
          2 * C_env * (1 + R) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ := by
        have hsq : ‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2 =
            (‖ouRep ha₀ (u s) x‖ + ‖ouRep ha₀ (u t) x‖) *
              (‖ouRep ha₀ (u s) x‖ - ‖ouRep ha₀ (u t) x‖) := by ring
        rw [hsq, abs_mul, abs_of_nonneg (by positivity)]
        have hsum : ‖ouRep ha₀ (u s) x‖ + ‖ouRep ha₀ (u t) x‖ ≤ 2 * C_env * (1 + R) := by
          have hs1 := hu_env s hs_b x hx0
          have ht1 := hu_env t ht x hx0
          nlinarith
        exact mul_le_mul hsum (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
      have hexp1 : Real.exp (-c * x ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hsqW : 1 ≤ Real.exp (a₀ * R ^ 2 / 4) * Real.sqrt (ouW a₀ x) := by
        unfold ouW
        rw [← Real.exp_half, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith
        nlinarith
      have h1xR : (1 + x) ^ m ≤ (1 + R) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      simp only [f, g_loc]
      calc |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ m * Real.exp (-c * x ^ 2)
          ≤ (2 * C_env * (1 + R) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖) * (1 + R) ^ m * 1 :=
            mul_le_mul (mul_le_mul hdiff h1xR (by positivity) (by positivity))
              hexp1 (Real.exp_pos _).le (by positivity)
        _ = 2 * C_env * (1 + R) ^ (m + 1) * (1 * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖) := by
            rw [pow_succ]; ring
        _ ≤ 2 * C_env * (1 + R) ^ (m + 1) *
              ((Real.exp (a₀ * R ^ 2 / 4) * Real.sqrt (ouW a₀ x)) *
                ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqW (norm_nonneg _)) (by positivity)
        _ = 2 * C_env * (1 + R) ^ (m + 1) * Real.exp (a₀ * R ^ 2 / 4) *
              (Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖) := by ring
    have hg_cont : ContinuousOn (fun x => Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖)
        (Icc 0 R) :=
      ((Real.continuous_sqrt.comp (continuous_ouW a₀)).continuousOn).mul
        ((((ouRep_spec ha₀ (hu_mem s hs_b)).1.mono Set.Icc_subset_Ici_self).sub
          ((ouRep_spec ha₀ (hu_mem t ht)).1.mono Set.Icc_subset_Ici_self)).norm)
    have hg_int_base : IntegrableOn (fun x => Real.sqrt (ouW a₀ x) *
        ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖) (Ioc 0 R) :=
      (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    -- Cauchy–Schwarz on `Ioc 0 R`: `(∫ h)^2 ≤ R * ∫ h^2 ≤ R * ‖u s - u t‖^2`
    have hcs : ∫ x in Ioc 0 R, Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ≤
        Real.sqrt R * ‖u s - u t‖ := by
      have hsq_cont : ContinuousOn (fun x => ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2)
          (Icc 0 R) :=
        ((continuous_ouW a₀).continuousOn).mul
          (((((ouRep_spec ha₀ (hu_mem s hs_b)).1.mono Set.Icc_subset_Ici_self).sub
            ((ouRep_spec ha₀ (hu_mem t ht)).1.mono Set.Icc_subset_Ici_self)).norm).pow 2)
      have hsq_int : IntegrableOn (fun x => ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2)
          (Ioc 0 R) := (hsq_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      -- AM-GM: for every `λ > 0`, `ab ≤ (λ/2) a^2 + (1/(2λ)) b^2`
      have hsq_le_norm : ∫ x in Ioc 0 R, ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 ≤
          ‖u s - u t‖ ^ 2 := by
        have hsub_mem : u s - u t ∈ formDomain ha₀ := by
          have : u s - u t = u s + (-1 : ℂ) • u t := by rw [neg_one_smul, sub_eq_add_neg]
          rw [this]; exact add_mem_formDomain ha₀ (hu_mem s hs_b) (smul_mem_formDomain ha₀ _ (hu_mem t ht))
        have hnorm := norm_sq_eq_integral_ouRep ha₀ hsub_mem
        rw [integral_ouMeasure_real] at hnorm
        have hae_sub : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
            ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 =
              ouW a₀ x * ‖ouRep ha₀ (u s - u t) x‖ ^ 2 := by
          filter_upwards [(ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (hu_mem s hs_b)).2.1,
            (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (hu_mem t ht)).2.1,
            (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ hsub_mem).2.1,
            (ouMeasure_ac a₀).ae_le (Lp.coeFn_sub (u s) (u t))] with x h1 h2 h3 h4
          rw [← h1, ← h2, ← h3, h4, Pi.sub_apply]
        have hi_full : IntegrableOn (fun x => ouW a₀ x * ‖ouRep ha₀ (u s - u t) x‖ ^ 2) (Ioi 0) := by
          have h1 : Integrable (fun x => ‖((u s - u t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x‖ ^ 2) (ouMeasure a₀) :=
            (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
          have h2 : Integrable (fun x => ‖ouRep ha₀ (u s - u t) x‖ ^ 2) (ouMeasure a₀) := by
            refine h1.congr ?_
            filter_upwards [(ouRep_spec ha₀ hsub_mem).2.1] with x hx; rw [hx]
          unfold ouMeasure at h2
          rw [integrable_withDensity_iff (measurable_ouDensity a₀) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
          refine h2.congr (ae_of_all _ fun x => ?_)
          dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a₀ x).le, mul_comm]; rfl
        have hi_full' : IntegrableOn (fun x => ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) (Ioi 0) :=
          hi_full.congr (hae_sub.mono fun _ hx => hx.symm)
        calc ∫ x in Ioc 0 R, ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2
            ≤ ∫ x in Ioi 0, ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 :=
              setIntegral_mono_set hi_full' (ae_of_all _ fun x => by have := (ouW_pos a₀ x).le; positivity)
                (Eventually.of_forall Set.Ioc_subset_Ioi_self)
          _ = ∫ x in Ioi 0, ouW a₀ x * ‖ouRep ha₀ (u s - u t) x‖ ^ 2 := integral_congr_ae hae_sub
          _ = ‖u s - u t‖ ^ 2 := hnorm.symm
      by_cases h0 : ‖u s - u t‖ = 0
      · have heq0 : u s = u t := sub_eq_zero.mp (norm_eq_zero.mp h0)
        rw [heq0]
        simp only [sub_self, norm_zero, mul_zero, integral_zero, le_rfl]
      · have hpos : 0 < ‖u s - u t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hRpos : 0 < R := by linarith
        let lam : ℝ := ‖u s - u t‖ / Real.sqrt R
        have hlam : 0 < lam := by positivity
        have hpt_amgm : ∀ x ∈ Ioc (0 : ℝ) R,
            Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ≤
              (lam / 2) * 1 + (1 / (2 * lam)) * (ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) :=
          fun x _ => by
            let α := Real.sqrt (lam / 2)
            let β := Real.sqrt (1 / (2 * lam))
            let y := Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖
            have h1 : 0 ≤ (α - β * y) ^ 2 := sq_nonneg _
            have hα2 : α ^ 2 = lam / 2 := Real.sq_sqrt (by positivity)
            have hβ2 : β ^ 2 = 1 / (2 * lam) := Real.sq_sqrt (by positivity)
            have hαβ : α * β = 1 / 2 := by
              change Real.sqrt (lam / 2) * Real.sqrt (1 / (2 * lam)) = 1 / 2
              rw [← Real.sqrt_mul (by positivity)]
              have : lam / 2 * (1 / (2 * lam)) = (1 / 2) ^ 2 := by field_simp [hlam.ne']
              rw [this, Real.sqrt_sq (by norm_num)]
            have hy2 : y ^ 2 = ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 := by
              simp only [y]; rw [mul_pow, Real.sq_sqrt (ouW_pos a₀ x).le]
            have hexp : (α - β * y) ^ 2 = α ^ 2 - 2 * (α * β) * y + β ^ 2 * y ^ 2 := by ring
            rw [hexp, hα2, hβ2, hαβ, hy2] at h1
            linarith only [h1]
        have h1 : ∫ x in Ioc 0 R, Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ≤
            ∫ x in Ioc 0 R, ((lam / 2) * 1 + (1 / (2 * lam)) *
              (ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2)) :=
          setIntegral_mono_on hg_int_base
            ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) R) ≠ ⊤)).add (hsq_int.const_mul _))
            measurableSet_Ioc hpt_amgm
        rw [integral_add (integrableOn_const (by simp : volume (Ioc (0 : ℝ) R) ≠ ⊤))
            (hsq_int.const_mul _),
          setIntegral_const, integral_const_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
        have h2 : (R - 0) * (lam / 2 * 1) + 1 / (2 * lam) * ‖u s - u t‖ ^ 2 = Real.sqrt R * ‖u s - u t‖ := by
          simp only [lam]
          have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
          have hsr2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0
          field_simp [hpos.ne', hsr]
          nlinarith [hsr2]
        nlinarith [mul_le_mul_of_nonneg_left hsq_le_norm (show 0 ≤ 1 / (2 * lam) by positivity)]
    have hmono : ∫ x in Ioc 0 R, f x ≤ ∫ x in Ioc 0 R, g_loc x :=
      setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int_base.const_mul _) measurableSet_Ioc hpt_loc
    have hg_eq : ∫ x in Ioc 0 R, g_loc x =
        (2 * C_env * (1 + R) ^ (m + 1) * Real.exp (a₀ * R ^ 2 / 4)) *
          ∫ x in Ioc 0 R, Real.sqrt (ouW a₀ x) * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ :=
      integral_const_mul _ _
    rw [hg_eq] at hmono
    calc ∫ x in Ioc 0 R, f x
        ≤ (2 * C_env * (1 + R) ^ (m + 1) * Real.exp (a₀ * R ^ 2 / 4)) * (Real.sqrt R * ‖u s - u t‖) :=
          hmono.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = (2 * C_env * (1 + R) ^ (m + 1) * Real.exp (a₀ * R ^ 2 / 4) * Real.sqrt R) * ‖u s - u t‖ := by ring
      _ ≤ K_R * ‖u s - u t‖ := mul_le_mul_of_nonneg_right (by simp only [K_R]; linarith) (norm_nonneg _)
  have hI_loc_lt : ∫ x in Ioc 0 R, f x < ε / 2 :=
    hI_loc.trans_lt ((mul_lt_mul_of_pos_left hsu hKR_pos).trans_eq (mul_div_cancel₀ _ hKR_pos.ne'))
  linarith

set_option maxHeartbeats 1200000 in
/-- **`C¹` regularity and exact derivative of a moving-Gaussian squared norm** (`paper.txt`
lines 15988–16035): if `a_fn : ℝ → ℝ` is `C¹` on `ball β₀ δ` with `a_fn β₀ = a₀` and
`(3/4) a₀ ≤ a_fn t ≤ (5/4) a₀`, and `u : ℝ → L²(m_{a₀})` is `C¹` on `ball β₀ δ` with
`u t ∈ formDomain ha₀` and uniform polynomial envelope `‖ouRep ha₀ (u t) x‖ ≤ C_env (1 + x)`,
then `N(t) = ∫_{Ioi 0} ‖ouRep ha₀ (u t) x‖² gw (a_fn t) x` is `ContDiffOn ℝ 1` on `ball β₀ δ`,
equals `‖u β₀‖²` at `β₀`, and satisfies at `t = β₀`:
`HasDerivAt N (2 * (inner ℂ (u β₀) (deriv u β₀)).re - (deriv a_fn β₀ / 2) * ∫_{Ioi 0} x² ‖ouRep ha₀ (u β₀) x‖² gw a₀ x) β₀`. -/
lemma moving_gauss_norm_sq_C1 {a₀ β₀ δ C_env : ℝ}
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hC0 : 0 ≤ C_env)
    {a_fn : ℝ → ℝ} (ha_cd : ContDiffOn ℝ 1 a_fn (ball β₀ δ)) (ha_at : a_fn β₀ = a₀)
    (ha_lo : ∀ t ∈ ball β₀ δ, (3 / 4 : ℝ) * a₀ ≤ a_fn t)
    (_ha_hi : ∀ t ∈ ball β₀ δ, a_fn t ≤ (5 / 4 : ℝ) * a₀)
    {u : ℝ → Lp ℂ 2 (ouMeasure a₀)} (hu_cd : ContDiffOn ℝ 1 u (ball β₀ δ))
    (hu_mem : ∀ t ∈ ball β₀ δ, u t ∈ formDomain ha₀)
    (hu_env : ∀ t ∈ ball β₀ δ, ∀ x ≥ 0, ‖ouRep ha₀ (u t) x‖ ≤ C_env * (1 + x)) :
    let N_fn : ℝ → ℝ := fun t => ∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn t) x
    N_fn β₀ = ‖u β₀‖ ^ 2 ∧
    ContDiffOn ℝ 1 N_fn (ball β₀ δ) ∧
    HasDerivAt N_fn (2 * (inner ℂ (u β₀) (deriv u β₀)).re -
      (deriv a_fn β₀ / 2) * ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (u β₀) x‖ ^ 2 * gw a₀ x) β₀ := by
  intro N_fn
  let M_fn : ℝ → ℝ := fun t => ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn t) x
  have hβ₀_mem : β₀ ∈ ball β₀ δ := Metric.mem_ball_self hδ
  have hu_cont : ContinuousOn u (ball β₀ δ) := hu_cd.continuousOn
  have ha_cont : ContinuousOn a_fn (ball β₀ δ) := ha_cd.continuousOn
  have h2a_gt : ∀ t ∈ ball β₀ δ, a₀ / 2 < a_fn t := fun t ht => by linarith [ha_lo t ht]
  have h3a_pos : (0 : ℝ) < 3 * a₀ / 8 := by positivity
  have ha4_pos : (0 : ℝ) < a₀ / 4 := by positivity
  -- Value of `N_fn` at `β₀`
  have hN_β₀ : N_fn β₀ = ‖u β₀‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep ha₀ (hu_mem β₀ hβ₀_mem), integral_ouMeasure_real]
    simp only [N_fn, ha_at]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring
  -- Weighted `L²(m_{a₀})` helper `w_mul s t` = `(gw (a_fn t) / gw a₀) * ouRep (u s)` for `s, t ∈ ball β₀ δ`
  have hw_mem : ∀ s ∈ ball β₀ δ, ∀ t ∈ ball β₀ δ,
      MemLp (fun x => ((gw (a_fn t) x / gw a₀ x : ℝ) : ℂ) * ouRep ha₀ (u s) x) 2 (ouMeasure a₀) :=
    fun s hs t ht => chi_memLp_of_poly_tail ha₀ (h2a_gt t ht) le_rfl (ouRep_spec ha₀ (hu_mem s hs)).1
      (C := C_env) (k := 1) (fun x hx => by simpa only [pow_one] using hu_env s hs x (by linarith))
  classical
  let w_mul : ℝ → ℝ → Lp ℂ 2 (ouMeasure a₀) := fun s t =>
    if h : s ∈ ball β₀ δ ∧ t ∈ ball β₀ δ then
      (hw_mem s h.1 t h.2).toLp (fun x => ((gw (a_fn t) x / gw a₀ x : ℝ) : ℂ) * ouRep ha₀ (u s) x)
    else 0
  have hw_ae : ∀ s ∈ ball β₀ δ, ∀ t ∈ ball β₀ δ,
      ((w_mul s t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        fun x => ((gw (a_fn t) x / gw a₀ x : ℝ) : ℂ) * ouRep ha₀ (u s) x := fun s hs t ht => by
    simp only [w_mul, hs, ht, and_self, ↓reduceDIte]; exact (hw_mem s hs t ht).coeFn_toLp
  have hw_β₀ : w_mul β₀ β₀ = u β₀ := by
    apply Lp.ext
    filter_upwards [hw_ae β₀ hβ₀_mem β₀ hβ₀_mem, (ouRep_spec ha₀ (hu_mem β₀ hβ₀_mem)).2.1] with x h1 h2
    rw [h1, ha_at, div_self (gw_pos a₀ x).ne', Complex.ofReal_one, one_mul, h2]
  -- Pointwise norm-sq bound for `(gw (a_fn t) / gw a₀) * ouRep (u s)` against `ouW a₀`
  have hgw_sq : ∀ {b x : ℝ}, (3 / 4 : ℝ) * a₀ ≤ b →
      ouW a₀ x * (gw b x / gw a₀ x) ^ 2 ≤ Real.exp (-(a₀ / 4) * x ^ 2) := fun {b x} hb => by
    rw [ouW_eq_gw, div_pow, sq (gw a₀ x), sq (gw b x)]
    have hpos := (gw_pos a₀ x).ne'
    have h1 : gw a₀ x * (gw b x * gw b x / (gw a₀ x * gw a₀ x)) = gw b x * gw b x / gw a₀ x := by
      field_simp [hpos]
    rw [h1]; unfold gw
    rw [← Real.exp_add, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg x]
  -- `w_mul s t' → w_mul t t'` in `L²(m_{a₀})` as `s → t` (uniformly in `t' ∈ ball β₀ δ`)
  have hw_unif_sub : ∀ {t : ℝ}, t ∈ ball β₀ δ → ∀ ε > 0,
      ∀ᶠ s in 𝓝 t, s ∈ ball β₀ δ ∧ ∀ t' ∈ ball β₀ δ, ‖w_mul s t' - w_mul t t'‖ < ε := by
    intro t ht ε hε
    have htail := tendsto_poly_gauss_tail ha4_pos 2
    have htail_ev : ∀ᶠ R in atTop,
        (4 * C_env ^ 2 + 1) * ∫ x in Ioi R, (1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2) < ε ^ 2 / 2 := by
      have hmul : Tendsto (fun R => (4 * C_env ^ 2 + 1) *
          ∫ x in Ioi R, (1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2)) atTop (𝓝 0) := by
        simpa using htail.const_mul (4 * C_env ^ 2 + 1)
      exact hmul.eventually (gt_mem_nhds (by positivity))
    obtain ⟨R, hR1, hR_tail⟩ := (Filter.eventually_ge_atTop (1 : ℝ) |>.and htail_ev).exists
    have hR0 : 0 ≤ R := by linarith
    have hu_at : ContinuousAt u t := (hu_cont t ht).continuousAt (isOpen_ball.mem_nhds ht)
    have hs_ev : ∀ᶠ s in 𝓝 t, s ∈ ball β₀ δ ∧
        Real.exp (a₀ * R ^ 2 / 4) * ‖u s - u t‖ ^ 2 < ε ^ 2 / 2 := by
      refine Filter.Eventually.and (isOpen_ball.mem_nhds ht) ?_
      have hc : Tendsto (fun s => Real.exp (a₀ * R ^ 2 / 4) * ‖u s - u t‖ ^ 2) (𝓝 t) (𝓝 0) := by
        have h1 : ContinuousAt (fun s => Real.exp (a₀ * R ^ 2 / 4) * ‖u s - u t‖ ^ 2) t :=
          continuousAt_const.mul (((hu_at.sub (continuousAt_const (y := u t))).norm).pow 2)
        simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using h1.tendsto
      exact hc.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hs_ev] with s ⟨hs_b, hs_loc⟩
    refine ⟨hs_b, fun t' ht' => ?_⟩
    have hsq : ‖w_mul s t' - w_mul t t'‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_eq_integral, integral_ouMeasure_real]
      have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
          ouW a₀ x * ‖((w_mul s t' - w_mul t t' : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x‖ ^ 2 =
            ouW a₀ x * (gw (a_fn t') x / gw a₀ x) ^ 2 *
              ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 := by
        filter_upwards [(ouMeasure_ac a₀).ae_le (Lp.coeFn_sub (w_mul s t') (w_mul t t')),
          (ouMeasure_ac a₀).ae_le (hw_ae s hs_b t' ht'),
          (ouMeasure_ac a₀).ae_le (hw_ae t ht t' ht')] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (gw_pos _ _) (gw_pos _ _)), mul_pow, mul_assoc]
      rw [integral_congr_ae hae]
      let φ : ℝ → ℝ := fun x =>
        ouW a₀ x * (gw (a_fn t') x / gw a₀ x) ^ 2 * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2
      have hφ_int : IntegrableOn φ (Ioi 0) := by
        have h1 : Integrable (fun x => ‖((w_mul s t' - w_mul t t' : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x‖ ^ 2)
            (ouMeasure a₀) :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
        unfold ouMeasure at h1
        rw [integrable_withDensity_iff (measurable_ouDensity a₀) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
        have h2 : IntegrableOn (fun x => ouW a₀ x * ‖((w_mul s t' - w_mul t t' : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x‖ ^ 2)
            (Ioi 0) := h1.congr (ae_of_all _ fun x => by
              dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a₀ x).le, mul_comm]; rfl)
        exact h2.congr hae
      have hsplit : ∫ x in Ioi (0 : ℝ), φ x = (∫ x in Ioc 0 R, φ x) + ∫ x in Ioi R, φ x := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hR0]
        exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hφ_int.mono_set Set.Ioc_subset_Ioi_self) (hφ_int.mono_set (Set.Ioi_subset_Ioi hR0))
      rw [hsplit]
      -- Local piece on `Ioc 0 R`
      have hloc_le : ∫ x in Ioc 0 R, φ x ≤ Real.exp (a₀ * R ^ 2 / 4) * ‖u s - u t‖ ^ 2 := by
        have hsub_mem : u s - u t ∈ formDomain ha₀ := by
          have : u s - u t = u s + (-1 : ℂ) • u t := by rw [neg_one_smul, sub_eq_add_neg]
          rw [this]; exact add_mem_formDomain ha₀ (hu_mem s hs_b) (smul_mem_formDomain ha₀ _ (hu_mem t ht))
        have hnorm := norm_sq_eq_integral_ouRep ha₀ hsub_mem
        rw [integral_ouMeasure_real] at hnorm
        have hae_d : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
            ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 =
              ouW a₀ x * ‖ouRep ha₀ (u s - u t) x‖ ^ 2 := by
          filter_upwards [(ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (hu_mem s hs_b)).2.1,
            (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (hu_mem t ht)).2.1,
            (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ hsub_mem).2.1,
            (ouMeasure_ac a₀).ae_le (Lp.coeFn_sub (u s) (u t))] with x h1 h2 h3 h4
          rw [← h1, ← h2, ← h3, h4, Pi.sub_apply]
        have hi_d : IntegrableOn (fun x => ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) (Ioi 0) := by
          have h1 : Integrable (fun x => ‖((u s - u t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x‖ ^ 2) (ouMeasure a₀) :=
            (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
          have h2 : Integrable (fun x => ‖ouRep ha₀ (u s - u t) x‖ ^ 2) (ouMeasure a₀) :=
            h1.congr (by filter_upwards [(ouRep_spec ha₀ hsub_mem).2.1] with x hx; rw [hx])
          unfold ouMeasure at h2
          rw [integrable_withDensity_iff (measurable_ouDensity a₀) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
          have h3 : IntegrableOn (fun x => ouW a₀ x * ‖ouRep ha₀ (u s - u t) x‖ ^ 2) (Ioi 0) :=
            h2.congr (ae_of_all _ fun x => by dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a₀ x).le, mul_comm]; rfl)
          exact h3.congr (hae_d.mono fun _ hx => hx.symm)
        have hpt : ∀ x ∈ Ioc (0 : ℝ) R, φ x ≤
            Real.exp (a₀ * R ^ 2 / 4) * (ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) := fun x hx => by
          have hrat : (gw (a_fn t') x / gw a₀ x) ^ 2 ≤ Real.exp (a₀ * R ^ 2 / 4) := by
            unfold gw
            rw [← Real.exp_sub, ← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
            have hlo := ha_lo t' ht'
            push_cast; nlinarith [sq_nonneg x]
          simp only [φ]
          calc ouW a₀ x * (gw (a_fn t') x / gw a₀ x) ^ 2 * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2
              = (gw (a_fn t') x / gw a₀ x) ^ 2 * (ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) := by ring
            _ ≤ Real.exp (a₀ * R ^ 2 / 4) * (ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hrat (by have := (ouW_pos a₀ x).le; positivity)
        calc ∫ x in Ioc 0 R, φ x
            ≤ ∫ x in Ioc 0 R, Real.exp (a₀ * R ^ 2 / 4) *
                (ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2) :=
              setIntegral_mono_on (hφ_int.mono_set Set.Ioc_subset_Ioi_self)
                ((hi_d.mono_set Set.Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc hpt
          _ = Real.exp (a₀ * R ^ 2 / 4) * ∫ x in Ioc 0 R, ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 :=
              integral_const_mul _ _
          _ ≤ Real.exp (a₀ * R ^ 2 / 4) * ∫ x in Ioi 0, ouW a₀ x * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hi_d (ae_of_all _ fun x => by have := (ouW_pos a₀ x).le; positivity)
                  (Eventually.of_forall Set.Ioc_subset_Ioi_self)) (Real.exp_pos _).le
          _ = Real.exp (a₀ * R ^ 2 / 4) * ‖u s - u t‖ ^ 2 := by rw [integral_congr_ae hae_d, hnorm]
      -- Tail piece on `Ioi R`
      have htail_lt : ∫ x in Ioi R, φ x < ε ^ 2 / 2 := by
        have hpt : ∀ x ∈ Ioi R, φ x ≤ 4 * C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2)) := fun x hx => by
          have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
          have hn : ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2 ≤ 4 * C_env ^ 2 * (1 + x) ^ 2 := by
            have h1 : ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ≤ 2 * C_env * (1 + x) :=
              (norm_sub_le _ _).trans (by linarith [hu_env s hs_b x hx0, hu_env t ht x hx0])
            calc ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2
                ≤ (2 * C_env * (1 + x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = 4 * C_env ^ 2 * (1 + x) ^ 2 := by ring
          simp only [φ]
          calc ouW a₀ x * (gw (a_fn t') x / gw a₀ x) ^ 2 * ‖ouRep ha₀ (u s) x - ouRep ha₀ (u t) x‖ ^ 2
              ≤ Real.exp (-(a₀ / 4) * x ^ 2) * (4 * C_env ^ 2 * (1 + x) ^ 2) :=
                mul_le_mul (hgw_sq (ha_lo t' ht')) hn (sq_nonneg _) (Real.exp_pos _).le
            _ = 4 * C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2)) := by ring
        have h1 : ∫ x in Ioi R, φ x ≤
            ∫ x in Ioi R, 4 * C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2)) :=
          setIntegral_mono_on (hφ_int.mono_set (Set.Ioi_subset_Ioi hR0))
            (((integrableOn_poly_gauss_w12 ha4_pos 2).mono_set (Set.Ioi_subset_Ioi hR0)).const_mul _)
            measurableSet_Ioi hpt
        rw [integral_const_mul] at h1
        have hnn : 0 ≤ ∫ x in Ioi R, (1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2) :=
          setIntegral_nonneg measurableSet_Ioi fun x hx => by
            have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
            positivity
        exact (h1.trans (by nlinarith)).trans_lt hR_tail
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  -- Continuity of `t ↦ w_mul t t` on `ball β₀ δ`
  have hw_diag_cont : ContinuousOn (fun t => w_mul t t) (ball β₀ δ) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    have h1 := hw_unif_sub ht (ε / 2) (by linarith)
    -- Also `s ↦ w_mul t s` tends to `w_mul t t` by DCT
    have h2 : Tendsto (fun s => ‖w_mul t s - w_mul t t‖ ^ 2) (𝓝 t) (𝓝 0) := by
      have ha_at_t : ContinuousAt a_fn t := (ha_cont t ht).continuousAt (isOpen_ball.mem_nhds ht)
      have hdct : Tendsto (fun s => ∫ x in Ioi (0 : ℝ),
          ouW a₀ x * (gw (a_fn s) x / gw a₀ x - gw (a_fn t) x / gw a₀ x) ^ 2 *
            ‖ouRep ha₀ (u t) x‖ ^ 2) (𝓝 t) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
          (bound := fun x => 4 * C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2))) ?_ ?_
          ((integrableOn_poly_gauss_w12 ha4_pos 2).const_mul _) ?_
        · exact Eventually.of_forall fun s =>
            ((((continuous_ouW a₀).mul
              ((((continuous_gw (a_fn s)).div (continuous_gw a₀) fun _ => (gw_pos _ _).ne').sub
                ((continuous_gw (a_fn t)).div (continuous_gw a₀) fun _ => (gw_pos _ _).ne')).pow 2)).continuousOn.mono
                Ioi_subset_Ici_self).mul
              (((ouRep_spec ha₀ (hu_mem t ht)).1.mono Ioi_subset_Ici_self).norm.pow 2)).aestronglyMeasurable
              measurableSet_Ioi
        · filter_upwards [isOpen_ball.mem_nhds ht] with s hs
          rw [ae_restrict_iff' measurableSet_Ioi]
          filter_upwards with x hx
          have hx0 : 0 ≤ x := hx.le
          rw [Real.norm_of_nonneg (by have := (ouW_pos a₀ x).le; positivity)]
          have hsub_sq : (gw (a_fn s) x / gw a₀ x - gw (a_fn t) x / gw a₀ x) ^ 2 ≤
              2 * (gw (a_fn s) x / gw a₀ x) ^ 2 + 2 * (gw (a_fn t) x / gw a₀ x) ^ 2 := by
            nlinarith [sq_nonneg (gw (a_fn s) x / gw a₀ x + gw (a_fn t) x / gw a₀ x)]
          have hw_le : ouW a₀ x * (gw (a_fn s) x / gw a₀ x - gw (a_fn t) x / gw a₀ x) ^ 2 ≤
              4 * Real.exp (-(a₀ / 4) * x ^ 2) := by
            have hA := hgw_sq (ha_lo s hs) (x := x)
            have hB := hgw_sq (ha_lo t ht) (x := x)
            nlinarith [ouW_pos a₀ x]
          have hu_le : ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 := by
            calc ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ (C_env * (1 + x)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hu_env t ht x hx0) 2
              _ = C_env ^ 2 * (1 + x) ^ 2 := mul_pow _ _ 2
          calc ouW a₀ x * (gw (a_fn s) x / gw a₀ x - gw (a_fn t) x / gw a₀ x) ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2
              ≤ (4 * Real.exp (-(a₀ / 4) * x ^ 2)) * (C_env ^ 2 * (1 + x) ^ 2) :=
                mul_le_mul hw_le hu_le (sq_nonneg _) (by positivity)
            _ = 4 * C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(a₀ / 4) * x ^ 2)) := by ring
        · rw [ae_restrict_iff' measurableSet_Ioi]
          filter_upwards with x _
          have hg_c : ContinuousAt (fun s => gw (a_fn s) x) t := by
            unfold gw
            exact Real.continuous_exp.continuousAt.comp
              (((ha_at_t.mul (continuousAt_const (y := x ^ 2))).neg).div_const 2)
          have hdiff : Tendsto (fun s => gw (a_fn s) x / gw a₀ x - gw (a_fn t) x / gw a₀ x) (𝓝 t) (𝓝 0) := by
            have h1 : ContinuousAt (fun s => gw (a_fn s) x / gw a₀ x - gw (a_fn t) x / gw a₀ x) t :=
              (hg_c.div_const (gw a₀ x)).sub (continuousAt_const (y := gw (a_fn t) x / gw a₀ x))
            simpa only [sub_self] using h1.tendsto
          simpa using ((hdiff.pow 2).const_mul (ouW a₀ x)).mul_const (‖ouRep ha₀ (u t) x‖ ^ 2)
      rw [integral_zero] at hdct
      refine hdct.congr' ?_
      filter_upwards [isOpen_ball.mem_nhds ht] with s hs
      rw [norm_sq_eq_integral, integral_ouMeasure_real]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(ouMeasure_ac a₀).ae_le (Lp.coeFn_sub (w_mul t s) (w_mul t t)),
        (ouMeasure_ac a₀).ae_le (hw_ae t ht s hs),
        (ouMeasure_ac a₀).ae_le (hw_ae t ht t ht)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
    have h2_ev : ∀ᶠ s in 𝓝 t, ‖w_mul t s - w_mul t t‖ < ε / 2 := by
      filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))] with s hs
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hs
    obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff.mp (h1.and h2_ev)
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨⟨hs_b, hsub1⟩, hsub2⟩ := hball_r hs
    rw [dist_eq_norm]
    have htri : w_mul s s - w_mul t t = (w_mul s s - w_mul t s) + (w_mul t s - w_mul t t) := by abel
    rw [htri]
    exact (norm_add_le _ _).trans_lt (by linarith [hsub1 s hs_b, hsub2])
  -- Continuity of `M_fn` on `ball β₀ δ`
  have hM_cont : ContinuousOn M_fn (ball β₀ δ) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hT1 := tendsto_abs_sq_diff_gauss ha₀ hδ hC0 h3a_pos hu_cont hu_mem hu_env ht (m := 2)
    have hT2 : Tendsto (fun s => ∫ x in Ioi (0 : ℝ),
        x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x) (𝓝 t) (𝓝 (M_fn t)) := by
      have ha_at_t : ContinuousAt a_fn t := (ha_cont t ht).continuousAt (isOpen_ball.mem_nhds ht)
      refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
        (bound := fun x => C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2))) ?_ ?_
        ((integrableOn_poly_gauss_w12 h3a_pos 4).const_mul _) ?_
      · exact Eventually.of_forall fun s =>
          ((((continuous_id.pow 2).continuousOn.mono Ioi_subset_Ici_self).mul
            (((ouRep_spec ha₀ (hu_mem t ht)).1.mono Ioi_subset_Ici_self).norm.pow 2)).mul
            ((continuous_gw (a_fn s)).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioi
      · filter_upwards [isOpen_ball.mem_nhds ht] with s hs
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with x hx
        have hx0 : 0 ≤ x := hx.le
        rw [Real.norm_of_nonneg (by have := (gw_pos (a_fn s) x).le; positivity)]
        have hx2 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
        have hu2 : ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 := by
          calc ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ (C_env * (1 + x)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hu_env t ht x hx0) 2
            _ = C_env ^ 2 * (1 + x) ^ 2 := mul_pow _ _ 2
        have hgw : gw (a_fn s) x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
          unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha_lo s hs, sq_nonneg x])
        calc x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x
            ≤ ((1 + x) ^ 2 * (C_env ^ 2 * (1 + x) ^ 2)) * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
              mul_le_mul (mul_le_mul hx2 hu2 (sq_nonneg _) (by positivity)) hgw (gw_pos _ _).le (by positivity)
          _ = C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with x _
        have hg_c : ContinuousAt (fun s => gw (a_fn s) x) t := by
          unfold gw
          exact Real.continuous_exp.continuousAt.comp
            (((ha_at_t.mul (continuousAt_const (y := x ^ 2))).neg).div_const 2)
        exact hg_c.const_mul (x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2)
    have hdiff0 : Tendsto (fun s => M_fn s - ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x)
        (𝓝 t) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hT1
      filter_upwards [isOpen_ball.mem_nhds ht] with s hs
      have hM_int : ∀ s' ∈ ball β₀ δ, IntegrableOn (fun x => x ^ 2 * ‖ouRep ha₀ (u s') x‖ ^ 2 * gw (a_fn s) x) (Ioi 0) :=
        fun s' hs' => ((integrableOn_poly_gauss_w12 h3a_pos 4).const_mul (C_env ^ 2)).mono'
          (((((continuous_id.pow 2).continuousOn.mono Ioi_subset_Ici_self).mul
            (((ouRep_spec ha₀ (hu_mem s' hs')).1.mono Ioi_subset_Ici_self).norm.pow 2)).mul
            ((continuous_gw (a_fn s)).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioi)
          (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
              have hx0 : 0 ≤ x := hx.le
              rw [Real.norm_of_nonneg (by have := (gw_pos (a_fn s) x).le; positivity)]
              have hx2 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
              have hu2 : ‖ouRep ha₀ (u s') x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
                (pow_le_pow_left₀ (norm_nonneg _) (hu_env s' hs' x hx0) 2).trans_eq (mul_pow _ _ 2)
              have hgw : gw (a_fn s) x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
                unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha_lo s hs, sq_nonneg x])
              calc x ^ 2 * ‖ouRep ha₀ (u s') x‖ ^ 2 * gw (a_fn s) x
                  ≤ ((1 + x) ^ 2 * (C_env ^ 2 * (1 + x) ^ 2)) * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                    mul_le_mul (mul_le_mul hx2 hu2 (sq_nonneg _) (by positivity)) hgw (gw_pos _ _).le (by positivity)
                _ = C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring)
      have hsub : M_fn s - ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x =
          ∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) * x ^ 2 * gw (a_fn s) x := by
        rw [← integral_sub (hM_int s hs) (hM_int t ht)]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
      rw [hsub]
      calc ‖∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) * x ^ 2 * gw (a_fn s) x‖
          ≤ ∫ x in Ioi (0 : ℝ), ‖(‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) * x ^ 2 * gw (a_fn s) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioi (0 : ℝ), |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ 2 *
              Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
            have hmeas_rhs : AEStronglyMeasurable (fun x =>
                |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ 2 *
                  Real.exp (-(3 * a₀ / 8) * x ^ 2)) (volume.restrict (Ioi 0)) :=
              ((((((ouRep_spec ha₀ (hu_mem s hs)).1.mono Ioi_subset_Ici_self).norm.pow 2).sub
                (((ouRep_spec ha₀ (hu_mem t ht)).1.mono Ioi_subset_Ici_self).norm.pow 2)).abs.mul
                ((continuousOn_const.add continuousOn_id).pow 2)).mul
                (Real.continuous_exp.comp_continuousOn
                  (continuousOn_const.mul (continuousOn_id.pow 2)))).aestronglyMeasurable measurableSet_Ioi
            refine setIntegral_mono_on (((hM_int s hs).sub (hM_int t ht)).congr_fun
                (fun x _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi).norm
              (((integrableOn_poly_gauss_w12 h3a_pos 4).const_mul (2 * C_env ^ 2)).mono' hmeas_rhs
                (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
                    have hx0 : 0 ≤ x := hx.le
                    rw [Real.norm_of_nonneg (by positivity)]
                    have h1 : ‖ouRep ha₀ (u s) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
                      (pow_le_pow_left₀ (norm_nonneg _) (hu_env s hs x hx0) 2).trans_eq (mul_pow _ _ 2)
                    have h2 : ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
                      (pow_le_pow_left₀ (norm_nonneg _) (hu_env t ht x hx0) 2).trans_eq (mul_pow _ _ 2)
                    have habs : |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| ≤ 2 * C_env ^ 2 * (1 + x) ^ 2 :=
                      (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; linarith)
                    calc |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ 2 *
                          Real.exp (-(3 * a₀ / 8) * x ^ 2)
                        ≤ (2 * C_env ^ 2 * (1 + x) ^ 2) * (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (by positivity))
                            (Real.exp_pos _).le
                      _ = 2 * C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring))
              measurableSet_Ioi fun x hx => ?_
            have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (gw_pos _ _)]
            have hgw : gw (a_fn s) x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
              unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha_lo s hs, sq_nonneg x])
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
              hgw (gw_pos _ _).le (by positivity)
    have hsum := hdiff0.add hT2
    simpa only [ContinuousAt, zero_add, sub_add_cancel] using hsum
  -- Exact derivative `HasDerivAt N_fn (2 Re⟨w_mul t t, u'(t)⟩ - (a'(t)/2) M_fn t) t` for all `t ∈ ball β₀ δ`
  have hN_hd : ∀ t ∈ ball β₀ δ,
      HasDerivAt N_fn (2 * (inner ℂ (w_mul t t) (deriv u t)).re - (deriv a_fn t / 2) * M_fn t) t := by
    intro t ht
    have hnhds_t : ball β₀ δ ∈ 𝓝 t := isOpen_ball.mem_nhds ht
    have hda_t : HasDerivAt a_fn (deriv a_fn t) t :=
      ((ha_cd.contDiffAt hnhds_t).differentiableAt one_ne_zero).hasDerivAt
    have hdu_t : HasDerivAt u (deriv u t) t :=
      ((hu_cd.contDiffAt hnhds_t).differentiableAt one_ne_zero).hasDerivAt
    have hca' : ContinuousAt (deriv a_fn) t :=
      continuousAt_deriv_of_contDiffOn_one isOpen_ball ha_cd ht
    -- Local uniform bound `|deriv a_fn τ| ≤ M_a` on `ball t r ⊆ ball β₀ δ`
    obtain ⟨r₁, hr₁, hsub_r₁⟩ := Metric.isOpen_iff.mp isOpen_ball t ht
    have ha'_bd_ev : ∀ᶠ τ in 𝓝 t, |deriv a_fn τ| ≤ |deriv a_fn t| + 1 :=
      (hca'.norm).eventually (ge_mem_nhds (by simp [Real.norm_eq_abs]))
    obtain ⟨r₂, hr₂, hball_r₂⟩ := Metric.eventually_nhds_iff.mp ha'_bd_ev
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let M_a : ℝ := |deriv a_fn t| + 1
    have hMa0 : 0 ≤ M_a := by positivity
    have hsub_r : ball t r ⊆ ball β₀ δ := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub_r₁
    have hda_r : ∀ τ ∈ ball t r, HasDerivAt a_fn (deriv a_fn τ) τ ∧ |deriv a_fn τ| ≤ M_a := fun τ hτ =>
      ⟨((ha_cd.contDiffAt (isOpen_ball.mem_nhds (hsub_r hτ))).differentiableAt one_ne_zero).hasDerivAt,
        hball_r₂ (Metric.ball_subset_ball (min_le_right _ _) hτ)⟩
    -- Integrability helper for `‖ouRep (u s)‖² * gw (a_fn τ)`
    have hN_int : ∀ s ∈ ball β₀ δ, ∀ τ ∈ ball β₀ δ,
        IntegrableOn (fun x => ‖ouRep ha₀ (u s) x‖ ^ 2 * gw (a_fn τ) x) (Ioi 0) := fun s hs τ hτ =>
      ((integrableOn_poly_gauss_w12 h3a_pos 2).const_mul (C_env ^ 2)).mono'
        (((((ouRep_spec ha₀ (hu_mem s hs)).1.mono Ioi_subset_Ici_self).norm.pow 2).mul
          ((continuous_gw (a_fn τ)).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioi)
        (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
            have hgw0 : 0 ≤ gw (a_fn τ) x := (gw_pos _ x).le
            rw [Real.norm_of_nonneg (by positivity)]
            have hu2 : ‖ouRep ha₀ (u s) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) (hu_env s hs x hx.le) 2).trans_eq (mul_pow _ _ 2)
            have hgw : gw (a_fn τ) x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
              unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha_lo τ hτ, sq_nonneg x])
            calc ‖ouRep ha₀ (u s) x‖ ^ 2 * gw (a_fn τ) x
                ≤ (C_env ^ 2 * (1 + x) ^ 2) * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                  mul_le_mul hu2 hgw (gw_pos _ _).le (by positivity)
              _ = C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring)
    -- Term 2: `HasDerivAt (fun s => ∫ ‖u t‖² gw (a_fn s)) (-(deriv a_fn t / 2) * M_fn t) t`
    have hT2_hd : HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x)
        (-(deriv a_fn t / 2) * M_fn t) t := by
      let F : ℝ → ℝ → ℝ := fun s x => ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x
      let F' : ℝ → ℝ → ℝ := fun s x =>
        -(deriv a_fn s / 2) * (x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x)
      let bound : ℝ → ℝ := fun x =>
        (M_a / 2) * C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2))
      have hF'm : AEStronglyMeasurable (F' t) (volume.restrict (Ioi 0)) :=
        (((((continuousOn_id.pow 2).mul
          (((ouRep_spec ha₀ (hu_mem t ht)).1.mono Ioi_subset_Ici_self).norm.pow 2)).mul
          ((continuous_gw (a_fn t)).continuousOn.mono Ioi_subset_Ici_self)).const_mul
          (-(deriv a_fn t / 2))).aestronglyMeasurable measurableSet_Ioi)
      have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
        (F := F) (F' := F') (x₀ := t) (bound := bound)
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
        (Eventually.of_forall fun s =>
          ((((ouRep_spec ha₀ (hu_mem t ht)).1.mono Ioi_subset_Ici_self).norm.pow 2).mul
            ((continuous_gw (a_fn s)).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioi)
        (hN_int t ht t ht) hF'm
        (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
            intro τ hτ
            have hx0 : 0 ≤ x := hx.le
            simp only [F', bound]
            have hgw0 : 0 ≤ gw (a_fn τ) x := (gw_pos _ x).le
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_two,
              abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg _)) hgw0)]
            have hMa_τ : |deriv a_fn τ| / 2 ≤ M_a / 2 := div_le_div_of_nonneg_right (hda_r τ hτ).2 zero_le_two
            have hu2 : ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) (hu_env t ht x hx0) 2).trans_eq (mul_pow _ _ 2)
            have hgw : gw (a_fn τ) x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
              unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha_lo τ (hsub_r hτ), sq_nonneg x])
            calc |deriv a_fn τ| / 2 * (x ^ 2 * ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn τ) x)
                ≤ (M_a / 2) * ((1 + x) ^ 2 * (C_env ^ 2 * (1 + x) ^ 2) * Real.exp (-(3 * a₀ / 8) * x ^ 2)) :=
                  mul_le_mul hMa_τ
                    (mul_le_mul (mul_le_mul (by nlinarith) hu2 (sq_nonneg _) (by positivity))
                      hgw (gw_pos _ _).le (by positivity)) (by positivity) (by positivity)
              _ = (M_a / 2) * C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring)
        ((integrableOn_poly_gauss_w12 h3a_pos 4).const_mul _)
        (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x _
            intro τ hτ
            have h1 : HasDerivAt (fun s => -(a_fn s * x ^ 2) / 2) (-(deriv a_fn τ * x ^ 2) / 2) τ :=
              (((hda_r τ hτ).1.mul_const (x ^ 2)).neg).div_const 2
            have h2 := h1.exp.const_mul (‖ouRep ha₀ (u t) x‖ ^ 2)
            exact h2.congr_deriv (by unfold F' gw; ring))
      have hderiv := hres.2
      rw [integral_const_mul] at hderiv
      exact hderiv
    -- Term 1: `T₁(s) = (inner ℂ (w_mul s t + w_mul t t) (u s - u t)).re` has slope → `2 Re⟨w_mul t t, u'(t)⟩`
    have hT1_eq : ∀ s ∈ ball β₀ δ,
        ∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) * gw (a_fn t) x =
          (inner ℂ (w_mul s t + w_mul t t) (u s - u t)).re := fun s hs => by
      rw [L2.inner_def]
      change _ = Complex.reCLM (∫ x, inner ℂ (((w_mul s t + w_mul t t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x)
        (((u s - u t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x) ∂(ouMeasure a₀))
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      change _ = ∫ x, (inner ℂ (((w_mul s t + w_mul t t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x)
        (((u s - u t : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x)).re ∂(ouMeasure a₀)
      rw [integral_ouMeasure_real]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(ouMeasure_ac a₀).ae_le (Lp.coeFn_add (w_mul s t) (w_mul t t)),
        (ouMeasure_ac a₀).ae_le (Lp.coeFn_sub (u s) (u t)),
        (ouMeasure_ac a₀).ae_le (hw_ae s hs t ht),
        (ouMeasure_ac a₀).ae_le (hw_ae t ht t ht),
        (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (hu_mem s hs)).2.1,
        (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (hu_mem t ht)).2.1] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, h5, h6, ← mul_add]
      have hre_id : ∀ z₁ z₂ : ℂ, (inner ℂ (z₁ + z₂) (z₁ - z₂)).re = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 := fun z₁ z₂ => by
        rw [RCLike.inner_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [map_add, Complex.mul_re, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
      rw [show (↑(gw (a_fn t) x / gw a₀ x) : ℂ) * (ouRep ha₀ (u s) x + ouRep ha₀ (u t) x) =
            ((gw (a_fn t) x / gw a₀ x : ℝ) : ℂ) • (ouRep ha₀ (u s) x + ouRep ha₀ (u t) x) from rfl,
        inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hre_id, ouW_eq_gw]
      field_simp [(gw_pos a₀ x).ne']
    have hT1_slope : Tendsto (fun s => (s - t)⁻¹ *
        ∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) * gw (a_fn t) x)
        (𝓝[≠] t) (𝓝 (2 * (inner ℂ (w_mul t t) (deriv u t)).re)) := by
      have hw_lim : Tendsto (fun s => w_mul s t + w_mul t t) (𝓝 t) (𝓝 ((2 : ℂ) • w_mul t t)) := by
        have h1 : Tendsto (fun s => w_mul s t) (𝓝 t) (𝓝 (w_mul t t)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [hw_unif_sub ht ε hε] with s ⟨_, hst⟩
          rw [dist_eq_norm]; exact hst t ht
        have h2 := h1.add (tendsto_const_nhds (x := w_mul t t))
        simpa only [← two_smul ℂ (w_mul t t)] using h2
      have hdu_slope : Tendsto (fun s => (s - t)⁻¹ • (u s - u t)) (𝓝[≠] t) (𝓝 (deriv u t)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdu_t).congr fun s => by simp [slope_def_module]
      have hpair : Tendsto (fun s => (inner ℂ (w_mul s t + w_mul t t) ((s - t)⁻¹ • (u s - u t))).re)
          (𝓝[≠] t) (𝓝 ((inner ℂ ((2 : ℂ) • w_mul t t) (deriv u t)).re)) :=
        (Complex.reCLM.continuous.tendsto _).comp
          (Tendsto.inner (hw_lim.mono_left nhdsWithin_le_nhds) hdu_slope)
      have hrhs : (inner ℂ ((2 : ℂ) • w_mul t t) (deriv u t)).re =
          2 * (inner ℂ (w_mul t t) (deriv u t)).re := by
        rw [inner_smul_left]; simp
      rw [hrhs] at hpair
      refine hpair.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnhds_t] with s hs
      rw [hT1_eq s hs, inner_smul_right_eq_smul]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    -- Term 3: `(s - t)⁻¹ * ∫ (‖u s‖² - ‖u t‖²) * (gw (a_fn s) - gw (a_fn t)) → 0`
    have hT3_slope : Tendsto (fun s => (s - t)⁻¹ *
        ∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
          (gw (a_fn s) x - gw (a_fn t) x)) (𝓝[≠] t) (𝓝 0) := by
      have hlim := ((tendsto_abs_sq_diff_gauss ha₀ hδ hC0 h3a_pos hu_cont hu_mem hu_env ht (m := 2)).const_mul
        (M_a / 2)).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
      rw [mul_zero] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
        self_mem_nhdsWithin] with s hs_r hs_ne
      have hs_b : s ∈ ball β₀ δ := hsub_r hs_r
      -- MVT bound `|a_fn s - a_fn t| ≤ M_a * |s - t|`
      have ha_lip : |a_fn s - a_fn t| ≤ M_a * |s - t| := by
        have hconv : Convex ℝ (ball t r) := convex_ball t r
        have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ => (hda_r τ hτ).1.hasDerivWithinAt)
          (fun τ hτ => by rw [Real.norm_eq_abs]; exact (hda_r τ hτ).2)
          (Metric.mem_ball_self hr) hs_r
        simpa only [Real.norm_eq_abs] using hm
      have hs_sub_ne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have hI_le : |∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
          (gw (a_fn s) x - gw (a_fn t) x)| ≤
          |s - t| * ((M_a / 2) * ∫ x in Ioi (0 : ℝ),
            |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ 2 *
              Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by
        have hi_lhs : IntegrableOn (fun x => (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
            (gw (a_fn s) x - gw (a_fn t) x)) (Ioi 0) :=
          (((hN_int s hs_b s hs_b).sub (hN_int s hs_b t ht)).sub
            ((hN_int t ht s hs_b).sub (hN_int t ht t ht))).congr_fun
              (fun x _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
        have hi_rhs : IntegrableOn (fun x => |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| *
            (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) (Ioi 0) :=
          ((integrableOn_poly_gauss_w12 h3a_pos 4).const_mul (2 * C_env ^ 2)).mono'
            (((((((ouRep_spec ha₀ (hu_mem s hs_b)).1.mono Ioi_subset_Ici_self).norm.pow 2).sub
              (((ouRep_spec ha₀ (hu_mem t ht)).1.mono Ioi_subset_Ici_self).norm.pow 2)).abs.mul
              ((((continuous_const (y := (1 : ℝ))).add continuous_id).pow 2).continuousOn.mono
                Ioi_subset_Ici_self)).mul
              ((Real.continuous_exp.comp ((continuous_const (y := -(3 * a₀ / 8))).mul
                (continuous_id.pow 2))).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable
                measurableSet_Ioi)
            (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
                rw [Real.norm_of_nonneg (by positivity)]
                have h1 : ‖ouRep ha₀ (u s) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
                  (pow_le_pow_left₀ (norm_nonneg _) (hu_env s hs_b x hx.le) 2).trans_eq (mul_pow _ _ 2)
                have h2 : ‖ouRep ha₀ (u t) x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
                  (pow_le_pow_left₀ (norm_nonneg _) (hu_env t ht x hx.le) 2).trans_eq (mul_pow _ _ 2)
                have habs : |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| ≤ 2 * C_env ^ 2 * (1 + x) ^ 2 :=
                  (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; linarith)
                calc _ ≤ (2 * C_env ^ 2 * (1 + x) ^ 2) * (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (by positivity))
                        (Real.exp_pos _).le
                  _ = 2 * C_env ^ 2 * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring)
        rw [← integral_const_mul, ← integral_const_mul]
        calc |∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
                (gw (a_fn s) x - gw (a_fn t) x)|
            ≤ ∫ x in Ioi (0 : ℝ), |(‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
                (gw (a_fn s) x - gw (a_fn t) x)| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (f := fun x => (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
                    (gw (a_fn s) x - gw (a_fn t) x))
          _ ≤ ∫ x in Ioi (0 : ℝ), |s - t| * ((M_a / 2) *
                (|‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ 2 *
                  Real.exp (-(3 * a₀ / 8) * x ^ 2))) := by
              have hi_lhs_abs : IntegrableOn (fun x => |(‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
                  (gw (a_fn s) x - gw (a_fn t) x)|) (Ioi 0) := by
                unfold IntegrableOn; simpa only [Real.norm_eq_abs] using hi_lhs.norm
              refine setIntegral_mono_on hi_lhs_abs ((hi_rhs.const_mul _).const_mul _) measurableSet_Ioi fun x hx => ?_
              have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
              rw [abs_mul]
              have hgw_d := abs_gw_sub_gw_le (ha_lo s hs_b) (ha_lo t ht) (x := x)
              have hexp_eq : Real.exp (-((3 / 4 : ℝ) * a₀ * x ^ 2) / 2) = Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
                congr 1; ring
              rw [hexp_eq] at hgw_d
              have hgw_le : |gw (a_fn s) x - gw (a_fn t) x| ≤
                  |s - t| * (M_a / 2) * (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
                calc |gw (a_fn s) x - gw (a_fn t) x|
                    ≤ (x ^ 2 / 2) * Real.exp (-(3 * a₀ / 8) * x ^ 2) * (M_a * |s - t|) :=
                      hgw_d.trans (mul_le_mul_of_nonneg_left ha_lip (by positivity))
                  _ = |s - t| * (M_a / 2) * x ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) := by ring
                  _ ≤ |s - t| * (M_a / 2) * (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
                        (Real.exp_pos _).le
              calc |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * |gw (a_fn s) x - gw (a_fn t) x|
                  ≤ |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| *
                      (|s - t| * (M_a / 2) * (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) :=
                    mul_le_mul_of_nonneg_left hgw_le (abs_nonneg _)
                _ = |s - t| * ((M_a / 2) * (|‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| *
                      (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2))) := by ring
      calc |s - t|⁻¹ * |∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
              (gw (a_fn s) x - gw (a_fn t) x)|
          ≤ |s - t|⁻¹ * (|s - t| * ((M_a / 2) * ∫ x in Ioi (0 : ℝ),
              |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| * (1 + x) ^ 2 *
                Real.exp (-(3 * a₀ / 8) * x ^ 2))) :=
            mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ = (M_a / 2) * ∫ x in Ioi (0 : ℝ), |‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2| *
              (1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
            inv_mul_cancel_left₀ (abs_pos.mpr hs_sub_ne).ne' _
    -- Combine `T₁ + T₂ + T₃` into `hasDerivAt_iff_tendsto_slope`
    have hT2_slope : Tendsto (fun s => (s - t)⁻¹ *
        ((∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x) - N_fn t))
        (𝓝[≠] t) (𝓝 (-(deriv a_fn t / 2) * M_fn t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hT2_hd).congr fun s => by
        simp [slope_def_field, div_eq_inv_mul, N_fn]
    have hsum := (hT1_slope.add hT2_slope).add hT3_slope
    rw [add_zero, neg_mul, ← sub_eq_add_neg] at hsum
    rw [hasDerivAt_iff_tendsto_slope]
    refine hsum.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hnhds_t] with s hs
    simp only [slope_def_field, div_eq_inv_mul]
    rw [← mul_add, ← mul_add]
    congr 1
    have h1 := integral_sub (hN_int s hs t ht) (hN_int t ht t ht)
    have h2 := integral_sub (hN_int s hs s hs) (hN_int s hs t ht)
    have h3 := integral_sub (hN_int t ht s hs) (hN_int t ht t ht)
    have h1' : ∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) * gw (a_fn t) x =
        (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (u s) x‖ ^ 2 * gw (a_fn t) x) - N_fn t := by
      rw [← h1]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have h3' : ∫ x in Ioi (0 : ℝ), (‖ouRep ha₀ (u s) x‖ ^ 2 - ‖ouRep ha₀ (u t) x‖ ^ 2) *
        (gw (a_fn s) x - gw (a_fn t) x) =
        N_fn s - (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (u s) x‖ ^ 2 * gw (a_fn t) x) -
        ((∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (u t) x‖ ^ 2 * gw (a_fn s) x) - N_fn t) := by
      have hcomb := integral_sub ((hN_int s hs s hs).sub (hN_int s hs t ht))
        ((hN_int t ht s hs).sub (hN_int t ht t ht))
      dsimp only [Pi.sub_apply] at hcomb
      rw [h2, h3] at hcomb
      rw [← hcomb]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [h1', h3']; ring
  -- `ContDiffOn ℝ 1 N_fn (ball β₀ δ)` via continuity of the derivative
  have hN_cd : ContDiffOn ℝ 1 N_fn (ball β₀ δ) := by
    refine contDiffOn_one_of_hasDerivAt isOpen_ball hN_hd ?_
    have hdu_c : ContinuousOn (deriv u) (ball β₀ δ) :=
      fun t ht => (continuousAt_deriv_of_contDiffOn_one isOpen_ball hu_cd ht).continuousWithinAt
    have hda_c : ContinuousOn (deriv a_fn) (ball β₀ δ) :=
      fun t ht => (continuousAt_deriv_of_contDiffOn_one isOpen_ball ha_cd ht).continuousWithinAt
    have h1 : ContinuousOn (fun t => 2 * (inner ℂ (w_mul t t) (deriv u t)).re) (ball β₀ δ) :=
      continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn (hw_diag_cont.inner hdu_c))
    have h2 : ContinuousOn (fun t => (deriv a_fn t / 2) * M_fn t) (ball β₀ δ) :=
      (hda_c.div_const 2).mul hM_cont
    exact h1.sub h2
  have hN_hd_β₀ := hN_hd β₀ hβ₀_mem
  rw [hw_β₀] at hN_hd_β₀
  simp only [M_fn, ha_at] at hN_hd_β₀
  exact ⟨hN_β₀, hN_cd, hN_hd_β₀⟩

/-! ### Part 3: Lemma `weakgaugev4:theorem` (`paper.txt` lines 15926–16081) -/

set_option maxHeartbeats 600000 in
/-- Standalone Gaussian `L²`-norm-squared comparison for a function with a linear envelope
`‖ouRep ha_t u_t x‖ ≤ C_env (1 + x)` agreeing pointwise with `ouRep ha₀ u₀`. -/
private lemma norm_sq_diff_le_of_env {a₀ a_t C_env : ℝ}
    (ha₀ : 0 < a₀) (ha_t : 0 < a_t) (hC0 : 0 < C_env)
    (ha_t_lo : (3 / 4 : ℝ) * a₀ ≤ a_t)
    (ha_sm : |a_t - a₀| ≤ 1 / (4 * C_env ^ 2 *
      ((∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) + 1)))
    (u₀ : Lp ℂ 2 (ouMeasure a₀)) (u_t : Lp ℂ 2 (ouMeasure a_t))
    (hu₀ : u₀ ∈ formDomain ha₀) (hu_t : u_t ∈ formDomain ha_t)
    (hrep : ∀ x ≥ 0, ouRep ha₀ u₀ x = ouRep ha_t u_t x)
    (henv : ∀ x ≥ 0, ‖ouRep ha_t u_t x‖ ≤ C_env * (1 + x)) :
    |‖u₀‖ ^ 2 - ‖u_t‖ ^ 2| ≤ 1 / 4 := by
  have h3a_pos : (0 : ℝ) < 3 * a₀ / 8 := by positivity
  obtain ⟨I_tail, hItail_def⟩ : ∃ v : ℝ,
      v = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2) := ⟨_, rfl⟩
  have hItail_nn : 0 ≤ I_tail := by
    rw [hItail_def]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) 4) (Real.exp_pos _).le
  rw [← hItail_def] at ha_sm
  rw [norm_sq_eq_integral_ouRep ha₀ hu₀, norm_sq_eq_integral_ouRep ha_t hu_t,
    integral_ouMeasure_real, integral_ouMeasure_real]
  have h1 : ∫ x in Ioi (0 : ℝ), ouW a₀ x * ‖ouRep ha₀ u₀ x‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), ‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [ouW_eq_gw, hrep x hx.le]; ring
  have h2 : ∫ x in Ioi (0 : ℝ), ouW a_t x * ‖ouRep ha_t u_t x‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring
  rw [h1, h2]
  have hint_b : ∀ b ≥ (3 / 4 : ℝ) * a₀, IntegrableOn (fun x => ‖ouRep ha_t u_t x‖ ^ 2 * gw b x) (Ioi 0) :=
    fun b hb => ((integrableOn_poly_gauss_w12 h3a_pos 2).const_mul (C_env ^ 2)).mono'
      (((((ouRep_spec ha_t hu_t).1.mono Ioi_subset_Ici_self).norm.pow 2).mul
        ((continuous_gw b).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
          have hgw0 : 0 ≤ gw b x := (gw_pos b x).le
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgw0)]
          have hu2 : ‖ouRep ha_t u_t x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _) (henv x hx.le) 2).trans_eq (mul_pow _ _ 2)
          have hgw : gw b x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
            unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [hb, sq_nonneg x])
          calc _ ≤ (C_env ^ 2 * (1 + x) ^ 2) * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                mul_le_mul hu2 hgw hgw0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring)
  have ha₀_lo : (3 / 4 : ℝ) * a₀ ≤ a₀ := by linarith only [ha₀]
  rw [← integral_sub (hint_b a₀ ha₀_lo) (hint_b a_t ha_t_lo)]
  have hle : |∫ x in Ioi (0 : ℝ), (‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x - ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x)| ≤
      (C_env ^ 2 * |a_t - a₀|) * I_tail := by
    rw [hItail_def, ← integral_const_mul]
    calc |∫ x in Ioi (0 : ℝ), (‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x - ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x)|
        ≤ ∫ x in Ioi (0 : ℝ), |‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x - ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (f := fun x => ‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x - ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x)
      _ ≤ ∫ x in Ioi (0 : ℝ), (C_env ^ 2 * |a_t - a₀|) *
            ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by
          have hint_abs : IntegrableOn
              (fun x => |‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x - ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x|) (Ioi 0) := by
            unfold IntegrableOn
            simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hint_b a₀ ha₀_lo).sub (hint_b a_t ha_t_lo)).norm
          refine setIntegral_mono_on hint_abs
            ((integrableOn_poly_gauss_w12 h3a_pos 4).const_mul (C_env ^ 2 * |a_t - a₀|))
            measurableSet_Ioi fun x hx => ?_
          have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
          rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hgw := abs_gw_sub_gw_le ha₀_lo ha_t_lo (x := x)
          have hexp_eq : Real.exp (-((3 / 4 : ℝ) * a₀ * x ^ 2) / 2) = Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
            congr 1; ring
          rw [hexp_eq, abs_sub_comm a₀ a_t] at hgw
          have hu2 : ‖ouRep ha_t u_t x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _) (henv x hx.le) 2).trans_eq (mul_pow _ _ 2)
          have hx2 : x ^ 2 / 2 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
          calc ‖ouRep ha_t u_t x‖ ^ 2 * |gw a₀ x - gw a_t x|
              ≤ (C_env ^ 2 * (1 + x) ^ 2) *
                  ((1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2) * |a_t - a₀|) :=
                mul_le_mul hu2 (hgw.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le) (abs_nonneg _)))
                  (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = (C_env ^ 2 * |a_t - a₀|) * ((1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring
  have hden_nn : 0 ≤ C_env ^ 2 * (1 / (4 * C_env ^ 2 * (I_tail + 1))) :=
    mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hItail_nn])))
  calc |∫ x in Ioi (0 : ℝ), (‖ouRep ha_t u_t x‖ ^ 2 * gw a₀ x - ‖ouRep ha_t u_t x‖ ^ 2 * gw a_t x)|
      ≤ (C_env ^ 2 * |a_t - a₀|) * I_tail := hle
    _ ≤ (C_env ^ 2 * (1 / (4 * C_env ^ 2 * (I_tail + 1)))) * (I_tail + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha_sm (sq_nonneg _)) (le_add_of_nonneg_right zero_le_one)
          hItail_nn hden_nn
    _ = 1 / 4 := by field_simp [hC0.ne', (show I_tail + 1 ≠ 0 by linarith only [hItail_nn])]

set_option maxHeartbeats 800000 in
/-- Helper: uniform polynomial envelope for `V_re(t)` on a small ball `ball β₀ δ₁`,
implementing `paper.txt` lines 15956–15987 verbatim via `CentralSp.centralspacev4_hot_family`,
`CentralSp.norm_ouRep_le_of_norm_form`, and `ampparamv4_embed_mode`. -/
private lemma weak_section_poly_envelope {ν N₀ β₀ δ_p β_hot β_pk β_asm : ℝ}
    {K_h C_h N_D_h : ℝ} {ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1} {Pr₀ : CoupledProfile}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (_hN₀ : pocketN0 ≤ N₀)
    (hδ_p : 0 < δ_p) (_ha800 : 800 ≤ (mZero K K' β₀ ν).2.2.2.1)
    (hCh0 : 0 ≤ C_h) (hNDh0 : 0 ≤ N_D_h)
    (hβ_hot : β_hot < β₀) (hβ_pk : β_pk < β₀) (hβ_asm : β_asm < β₀)
    (hPE₀ : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hPμ₀ : Pr₀.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1)
    (hPF₀ : ∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0))
    (hA_cd : ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (ball β₀ δ_p))
    {Pi_s_dom : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀}
    {V_re : ℝ → dom0Submodule ha₀}
    (hVre_cont : ContinuousOn V_re (ball β₀ δ_p))
    (hVre_β₀_n : ‖dom0Incl ha₀ (V_re β₀)‖ ≤ 1)
    (hVre_eig : ∀ t ∈ ball β₀ δ_p,
      physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t (V_re t) =
        (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (V_re t))
    (hPs_fix : ∀ t ∈ ball β₀ δ_p, ∀ w : dom0Submodule ha₀,
      physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t w =
        (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ w → Pi_s_dom t (dom0Incl ha₀ w) = w)
    (hPs_fr : ∀ t ∈ ball β₀ δ_p, Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_s_dom t)) :
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1)
    (hasm_ER : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ),
      ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ ∧
      ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hhot_at : ∀ t ≥ β_hot,
      ∃ (ha : 0 < (mZero K K' t ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)))
        (Ps lamS : ℝ) (φS : (ouDomain ha).prod (ouDomain ha)),
        Pr.E = profE K K' t ν (mZero K K' t ν) ∧
        Pr.μ = mMu K ν (mZero K K' t ν).2.2.2.1 (mZero K K' t ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' t ν (mZero K K' t ν) x * asmF K K' t ν (mZero K K' t ν) (max x 0)) ∧
        Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ (mZero K K' t ν).2.2.2.1 ∧ 0 < Ps ∧ 1 ≤ Ps ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
        |lamS| ≤ 1 ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φS = (lamS : ℂ) • (φS : _) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)) = φS ∧
        rieszP R (pocketZ0 (mZero K K' t ν).2.2.2.1 ν) ((1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' t ν).2.2.2.1 ν‖)
          (φS : _) = φS ∧
        formNormSq ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)).1 ≤ (N_D_h * ((mZero K K' t ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
        formNormSq ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)).2 ≤ (N_D_h * ((mZero K K' t ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
        1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧ xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
        ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
          ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)).2 x‖ ≤
            C_h * ((mZero K K' t ν).2.2.2.1 + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
          ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)).1 x‖ ≤
            C_h * ((mZero K K' t ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
          ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)).1 x‖ ≤
            C_h * ((mZero K K' t ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
          ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)).2 x‖ ≤
            C_h * ((mZero K K' t ν).2.2.2.1 + 1) ^ 22 * (|lamS| + Ps ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hpk_at : ∀ t ≥ β_pk,
      ∃ (ha : 0 < (mZero K K' t ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)))
        (lamS_pk lamA_pk : ℝ),
        Pr.E = profE K K' t ν (mZero K K' t ν) ∧
        Pr.μ = mMu K ν (mZero K K' t ν).2.2.2.1 (mZero K K' t ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' t ν (mZero K K' t ν) x * asmF K K' t ν (mZero K K' t ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
        (∃ w : (ouDomain ha).prod (ouDomain ha),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)) ≠ 0 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w = (lamS_pk : ℂ) • (w : _)) ∧
        sphere (pocketZ0 (mZero K K' t ν).2.2.2.1 ν) ((1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' t ν).2.2.2.1 ν‖) ⊆
          nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))) ∧
        dist (lamS_pk : ℂ) (pocketZ0 (mZero K K' t ν).2.2.2.1 ν) <
          (1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' t ν).2.2.2.1 ν‖ ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w = μ • (w : _) →
          dist μ (pocketZ0 (mZero K K' t ν).2.2.2.1 ν) < (1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' t ν).2.2.2.1 ν‖ →
          μ = (lamS_pk : ℂ)) ∧
        |lamA_pk| < 2 * (mZero K K' t ν).2.2.2.1 * N₀ / kumG ((mZero K K' t ν).2.2.2.1 / 2) ∧
        2 * (mZero K K' t ν).2.2.2.1 * N₀ / kumG ((mZero K K' t ν).2.2.2.1 / 2) <
          (3 / 4 : ℝ) * ‖pocketZ0 (mZero K K' t ν).2.2.2.1 ν‖ ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' t ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w = μ • (w : _) →
          dist μ 0 < (1 / 32 : ℝ) * (mZero K K' t ν).2.2.2.1 →
          μ = (lamS_pk : ℂ) ∨ μ = (lamA_pk : ℂ))) :
    ∃ (δ₁ C_env : ℝ), 0 < δ₁ ∧ δ₁ ≤ δ_p ∧ 0 ≤ C_env ∧
      (∀ t ∈ ball β₀ δ₁, (3 / 4 : ℝ) * (mZero K K' β₀ ν).2.2.2.1 ≤ ProfileC1.refA K K' ν t ∧
        ProfileC1.refA K K' ν t ≤ (5 / 4 : ℝ) * (mZero K K' β₀ ν).2.2.2.1) ∧
      (∀ t ∈ ball β₀ δ₁, ∀ x ≥ 0,
        ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ≤ C_env * (1 + x) ∧
        ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ≤ C_env * (1 + x)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let a_hi : ℝ := (5 / 4 : ℝ) * a₀
  have ha_hi_pos : 0 < a_hi := by positivity
  -- Uniform envelope constant for `φS_t` across all `t` with `a_t ≤ a_hi`
  let C_loc : ℝ := Real.exp (a_hi * (3 / 2 : ℝ) ^ 2 / 4) * (2 * (a_hi + 1) + 2 * (N_D_h * (a_hi + 1) ^ 17))
  let C_ht : ℝ := C_h * (a_hi + 1) ^ 22
  let C_hot_env : ℝ := max C_loc C_ht + 1
  have hChot_pos : 0 < C_hot_env := by positivity
  have h3a_pos : (0 : ℝ) < 3 * a₀ / 8 := by positivity
  let I_tail : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(3 * a₀ / 8) * x ^ 2)
  have hItail_nn : 0 ≤ I_tail := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have : 0 ≤ x := hx.le; positivity
  let eps_a : ℝ := min (a₀ / 4) (1 / (4 * C_hot_env ^ 2 * (I_tail + 1)))
  have heps_a : 0 < eps_a := lt_min (by positivity) (by positivity)
  have hA_at : ContinuousAt (ProfileC1.refA K K' ν) β₀ :=
    (hA_cd.continuousOn β₀ (Metric.mem_ball_self hδ_p)).continuousAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_p))
  have hV_at : ContinuousAt (fun t => dom0Incl ha₀ (V_re t)) β₀ :=
    (dom0Incl ha₀).continuous.continuousAt.comp
      ((hVre_cont β₀ (Metric.mem_ball_self hδ_p)).continuousAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_p)))
  have hev_a : ∀ᶠ t in 𝓝 β₀, |ProfileC1.refA K K' ν t - a₀| < eps_a := by
    have h1 : ContinuousAt (fun t => |ProfileC1.refA K K' ν t - a₀|) β₀ :=
      (hA_at.sub continuousAt_const).abs
    have h0 : |ProfileC1.refA K K' ν β₀ - a₀| < eps_a := by
      simpa [ProfileC1.refA, a₀] using heps_a
    exact h1.eventually (gt_mem_nhds h0)
  have hev_V : ∀ᶠ t in 𝓝 β₀, ‖dom0Incl ha₀ (V_re t)‖ < 2 :=
    hV_at.norm.eventually (gt_mem_nhds (by linarith only [hVre_β₀_n]))
  have hev_lo : ∀ᶠ t in 𝓝 β₀, β_hot < t ∧ β_pk < t ∧ β_asm < t :=
    Filter.Eventually.and (isOpen_Ioi.mem_nhds (show β₀ ∈ Ioi β_hot from hβ_hot))
      (Filter.Eventually.and (isOpen_Ioi.mem_nhds (show β₀ ∈ Ioi β_pk from hβ_pk))
        (isOpen_Ioi.mem_nhds (show β₀ ∈ Ioi β_asm from hβ_asm)))
  obtain ⟨δ_raw, hδ_raw, hball_raw⟩ := Metric.eventually_nhds_iff.mp (hev_a.and (hev_V.and hev_lo))
  let δ₁ : ℝ := min δ_p δ_raw
  have hδ₁ : 0 < δ₁ := lt_min hδ_p hδ_raw
  have hδ₁_le : δ₁ ≤ δ_p := min_le_left _ _
  have hsub_p : ball β₀ δ₁ ⊆ ball β₀ δ_p := Metric.ball_subset_ball hδ₁_le
  have hsub_r : ball β₀ δ₁ ⊆ ball β₀ δ_raw := Metric.ball_subset_ball (min_le_right _ _)
  have ha_rng : ∀ t ∈ ball β₀ δ₁, (3 / 4 : ℝ) * a₀ ≤ ProfileC1.refA K K' ν t ∧
      ProfileC1.refA K K' ν t ≤ (5 / 4 : ℝ) * a₀ := fun t ht => by
    have h1 : |ProfileC1.refA K K' ν t - a₀| < a₀ / 4 :=
      (hball_raw (hsub_r ht)).1.trans_le (min_le_left _ _)
    have h2 := abs_lt.mp h1
    exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
  refine ⟨δ₁, 4 * C_hot_env, hδ₁, hδ₁_le, by positivity, ha_rng, fun t ht => ?_⟩
  obtain ⟨ha_diff, hVn_lt, hthot, htpk, htasm⟩ := hball_raw (hsub_r ht)
  obtain ⟨ha_t, Pr_t, R_t, Ps_t, lamS_t, φS_t,
    hPE_t, hPμ_t, hPF_t, hEc_t, hFc_t, ha800_t, hPs0_t, hPs1_t, HR_t,
    hlamS_le1, hφS_eig, hφS_norm, hφS_star, hPis_φS, hφS_f1, hφS_f2, hxh1, hxh2, hhot_pt⟩ :=
    hhot_at t hthot.le
  obtain ⟨_, Pr_pk, R_pk, lamS_pk, lamA_pk,
    hPE_pk, hPμ_pk, hPF_pk, HR_pk, hlamS_pk_ex, hSs_pk, hdistS_pk, honlyS_pk,
    habsA_pk, hgeom_pk, honly2_pk⟩ := hpk_at t htpk.le
  let a_t : ℝ := (mZero K K' t ν).2.2.2.1
  have ha_t_hi : a_t ≤ a_hi := (ha_rng t ht).2
  have ha_t_lo : (3 / 4 : ℝ) * a₀ ≤ a_t := (ha_rng t ht).1
  -- Step 1: Identify `lamS_t = actualLamS K K' ν t`
  have hL_pk_eq : ∀ U : (ouDomain ha_t).prod (ouDomain ha_t),
      coupledOp ha_t hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) U =
      coupledOp ha_t hν1 hν2.le Pr_t.Vm Pr_t.Bm (Pr_t.Cm hν0) (Pr_t.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha_t hν1 hν2.le (hPE_pk.trans hPE_t.symm)
      (fun x => (hPF_pk x).trans (hPF_t x).symm) (hPμ_pk.trans hPμ_t.symm) U
  have hact_pk : actualLamS K K' ν t = lamS_pk :=
    actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk
  have hφS_ne : (φS_t : Lp ℂ 2 (ouMeasure a_t) × Lp ℂ 2 (ouMeasure a_t)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
  have hlamS_or : (lamS_t : ℂ) = (lamS_pk : ℂ) ∨ (lamS_t : ℂ) = (lamA_pk : ℂ) :=
    honly2_pk φS_t (lamS_t : ℂ) hφS_ne ((hL_pk_eq φS_t).trans hφS_eig) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800_t])
  have hlamS_eq : lamS_t = actualLamS K K' ν t := by
    rw [hact_pk]
    rcases hlamS_or with h1 | h2
    · exact Complex.ofReal_injective h1
    · exfalso
      have hL_eq_lin : coupledLin ha_t hν1 hν2.le Pr_t.Vm Pr_t.Bm (Pr_t.Cm hν0) (Pr_t.Rm hν0) =
          coupledLin ha_t hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) :=
        LinearMap.ext fun U => (hL_pk_eq U).symm
      obtain ⟨R_t', HR_t', hR_t'd, hU_t', hcpt_t'⟩ :=
        coupled_resolvent ha_t hν1 hν2.le Pr_t.Vm Pr_t.Bm (Pr_t.Cm hν0) (Pr_t.Rm hν0)
      have hSs_t : sphere (pocketZ0 a_t ν) ((1 / 4 : ℝ) * ‖pocketZ0 a_t ν‖) ⊆
          nonEig (coupledLin ha_t hν1 hν2.le Pr_t.Vm Pr_t.Bm (Pr_t.Cm hν0) (Pr_t.Rm hν0)) := by
        rw [hL_eq_lin]; exact hSs_pk
      have hr_s_pos : 0 < (1 / 4 : ℝ) * ‖pocketZ0 a_t ν‖ := by
        rw [norm_pocketZ0 ha_t hν2]; have := kumG_pos (show 0 < a_t / 2 by positivity); positivity
      have hcongr := rieszP_congr_res HR_t HR_t' hr_s_pos.le hSs_t
      obtain ⟨-, -, -, -, -, -, hout⟩ := riesz_package HR_t' hU_t' hR_t'd hcpt_t' hr_s_pos hSs_t
      have hout_dist : (1 / 4 : ℝ) * ‖pocketZ0 a_t ν‖ < dist (lamS_t : ℂ) (pocketZ0 a_t ν) := by
        have htri : ‖pocketZ0 a_t ν‖ ≤ ‖(lamS_t : ℂ)‖ + dist (lamS_t : ℂ) (pocketZ0 a_t ν) := by
          rw [dist_eq_norm, norm_sub_rev]; exact norm_le_insert' _ _
        have hnm : ‖(lamS_t : ℂ)‖ = |lamA_pk| := by
          rw [h2, Complex.norm_real, Real.norm_eq_abs]
        linarith only [htri, hnm, habsA_pk, hgeom_pk]
      have h0 : rieszP R_t' (pocketZ0 a_t ν) ((1 / 4 : ℝ) * ‖pocketZ0 a_t ν‖) (φS_t : _) = 0 :=
        hout φS_t (lamS_t : ℂ) hφS_eig hout_dist
      have h1 : (φS_t : Lp ℂ 2 (ouMeasure a_t) × Lp ℂ 2 (ouMeasure a_t)) = 0 := by
        rw [← hPis_φS, hcongr]; exact h0
      exact hφS_ne h1
  -- Step 2: Uniform pointwise bound `‖ouRep ha_t φS_t.i x‖ ≤ C_hot_env * (1 + x)` for all `x ≥ 0`
  let Ht := Lp ℂ 2 (ouMeasure a_t) × Lp ℂ 2 (ouMeasure a_t)
  have hφS_env : ∀ x ≥ 0,
      ‖ouRep ha_t (φS_t : Ht).1 x‖ ≤ C_hot_env * (1 + x) ∧
      ‖ouRep ha_t (φS_t : Ht).2 x‖ ≤ C_hot_env * (1 + x) := by
    intro x hx
    rcases le_or_gt x (3 / 2 : ℝ) with hle | hgt
    · have hf1 := mem_formDomain_of_ouDomain ha_t
        ⟨(φS_t : Ht).1, (Submodule.mem_prod.mp φS_t.2).1⟩
      have hf2 := mem_formDomain_of_ouDomain ha_t
        ⟨(φS_t : Ht).2, (Submodule.mem_prod.mp φS_t.2).2⟩
      have hn1 : ‖(φS_t : Ht).1‖ ≤ 1 := by
        have := le_max_left ‖(φS_t : Ht).1‖ ‖(φS_t : Ht).2‖
        rwa [← Prod.norm_def, hφS_norm] at this
      have hn2 : ‖(φS_t : Ht).2‖ ≤ 1 := by
        have := le_max_right ‖(φS_t : Ht).1‖ ‖(φS_t : Ht).2‖
        rwa [← Prod.norm_def, hφS_norm] at this
      have hbd_comp : ∀ u : Lp ℂ 2 (ouMeasure a_t), u ∈ formDomain ha_t → ‖u‖ ≤ 1 →
          formNormSq ha_t u ≤ (N_D_h * (a_t + 1) ^ 17) ^ 2 → ‖ouRep ha_t u x‖ ≤ C_hot_env * (1 + x) := by
        intro u hu hn hf
        have hraw := CentralSp.norm_ouRep_le_of_norm_form ha_t hu hx hn hf
        rw [Real.sqrt_sq (by positivity), mul_one] at hraw
        have hexp : Real.exp (a_t * x ^ 2 / 4) ≤ Real.exp (a_hi * (3 / 2 : ℝ) ^ 2 / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hx2 : x ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith only [hx, hle]
          have : a_t * x ^ 2 ≤ a_hi * (3 / 2 : ℝ) ^ 2 :=
            mul_le_mul ha_t_hi hx2 (sq_nonneg _) ha_hi_pos.le
          linarith only [this]
        have hpow : (a_t + 1) ^ 17 ≤ (a_hi + 1) ^ 17 :=
          pow_le_pow_left₀ (by linarith only [ha_t]) (by linarith only [ha_t_hi]) 17
        have hbr : 2 * (a_t + 1) + 2 * (N_D_h * (a_t + 1) ^ 17) ≤
            2 * (a_hi + 1) + 2 * (N_D_h * (a_hi + 1) ^ 17) := by
          have := mul_le_mul_of_nonneg_left hpow hNDh0; linarith only [this, ha_t_hi]
        have hloc : ‖ouRep ha_t u x‖ ≤ C_loc :=
          hraw.trans (mul_le_mul hexp hbr (by positivity) (Real.exp_pos _).le)
        have hC : C_loc ≤ C_hot_env := (le_max_left C_loc C_ht).trans (le_add_of_nonneg_right zero_le_one)
        calc ‖ouRep ha_t u x‖ ≤ C_hot_env := hloc.trans hC
          _ ≤ C_hot_env * (1 + x) := le_mul_of_one_le_right hChot_pos.le (by linarith only [hx])
      exact ⟨hbd_comp _ hf1 hn1 hφS_f1, hbd_comp _ hf2 hn2 hφS_f2⟩
    · have hxh : x ≥ xof Ps_t innerC0 (K_h * Real.log Ps_t) := by linarith only [hgt, hxh2]
      obtain ⟨hp2, hp1, _, _⟩ := hhot_pt x hxh
      have h1x : 1 ≤ 1 + x := by linarith only [hx]
      have hrp14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x :=
        (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
      have hrp12 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x :=
        (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
      have hPm1 : Ps_t ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hPs0_t.le, Real.rpow_one]; exact inv_le_one_of_one_le₀ hPs1_t
      have hpow22 : (a_t + 1) ^ 22 ≤ (a_hi + 1) ^ 22 :=
        pow_le_pow_left₀ (by linarith only [ha_t]) (by linarith only [ha_t_hi]) 22
      have hCh_le : C_h * (a_t + 1) ^ 22 ≤ C_hot_env :=
        (mul_le_mul_of_nonneg_left hpow22 hCh0).trans
          ((le_max_right C_loc C_ht).trans (le_add_of_nonneg_right zero_le_one))
      refine ⟨?_, ?_⟩
      · calc ‖ouRep ha_t (φS_t : Ht).1 x‖
            ≤ C_h * (a_t + 1) ^ 22 * Ps_t ^ (-(1 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) := hp1
          _ ≤ C_h * (a_t + 1) ^ 22 * 1 * (1 + x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPm1 (by positivity)) hrp12
                (Real.rpow_nonneg (by linarith only [hx]) _) (by positivity)
          _ = C_h * (a_t + 1) ^ 22 * (1 + x) := by rw [mul_one]
          _ ≤ C_hot_env * (1 + x) := mul_le_mul_of_nonneg_right hCh_le (by linarith only [hx])
      · calc ‖ouRep ha_t (φS_t : Ht).2 x‖
            ≤ C_h * (a_t + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) := hp2
          _ ≤ C_hot_env * (1 + x) := mul_le_mul hCh_le hrp14 (Real.rpow_nonneg (by linarith only [hx]) _) hChot_pos.le
  -- Step 3: Embed `φS_t` into `(ouDomain ha₀)²` via `ampparamv4_embed_mode`
  have hE_eq : ∀ s ≥ β_asm, ∀ (Pr : CoupledProfile), Pr.E = profE K K' s ν (mZero K K' s ν) →
      ∀ x (hx : 0 < x), Pr.E x = ProfileC1.refEBcf K K' ν s ⟨x, hx.le⟩ := fun s hs Pr hPE x hx => by
    rw [(hasm_ER s hs ⟨x, hx.le⟩).1, hPE]
    unfold profE ProfileC1.refE ProfileC1.refW
    rw [max_eq_left hx.le]
  have hF_eq : ∀ s ≥ β_asm, ∀ (Pr : CoupledProfile),
      (∀ x, Pr.F x = profE K K' s ν (mZero K K' s ν) x * asmF K K' s ν (mZero K K' s ν) (max x 0)) →
      ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x = ProfileC1.refRBcf K K' ν s ⟨x, hx.le⟩ := fun s hs Pr hPF x hx => by
    rw [(hasm_ER s hs ⟨x, hx.le⟩).2, hPF x]
    unfold profE ProfileC1.refR ProfileC1.refW ProfileC1.refF
    dsimp only; rw [max_eq_left hx.le, one_div]; ring
  obtain ⟨W_t, hWt_ne, hWt_eig, hWt_rep1, hWt_rep2⟩ := ampparamv4_embed_mode ha₀ ha_t hν1 hν2 hν0
    (hE_eq β₀ hβ_asm.le Pr₀ hPE₀) (hF_eq β₀ hβ_asm.le Pr₀ hPF₀) hPμ₀
    (hE_eq t htasm.le Pr_t hPE_t) (hF_eq t htasm.le Pr_t hPF_t) hPμ_t rfl hEc_t hFc_t
    hCh0 hPs0_t hxh1 φS_t hφS_ne hφS_star hφS_eig hhot_pt
  -- Step 4: Show `dom0Incl ha₀ (V_re t) = c • W_t` with `‖c‖ ≤ 4`
  have hWt_Ldom : physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) t
      (dom0OfDom ha₀ W_t) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (dom0OfDom ha₀ W_t) := by
    rw [physOpDom_apply_eq_driftFamily, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, ← hlamS_eq]
    exact hWt_eig
  have hWt_fix : Pi_s_dom t (W_t : H₀) = dom0OfDom ha₀ W_t := by
    have := hPs_fix t (hsub_p ht) (dom0OfDom ha₀ W_t) hWt_Ldom
    rwa [dom0Incl_dom0OfDom] at this
  have hV_fix : Pi_s_dom t (dom0Incl ha₀ (V_re t)) = V_re t :=
    hPs_fix t (hsub_p ht) (V_re t) (hVre_eig t (hsub_p ht))
  let V_rng := LinearMap.range (((dom0Incl ha₀).comp (Pi_s_dom t)) : H₀ →ₗ[ℂ] H₀)
  have hW_mem : (W_t : H₀) ∈ V_rng := ⟨(W_t : H₀), by
    change dom0Incl ha₀ (Pi_s_dom t (W_t : H₀)) = _; rw [hWt_fix, dom0Incl_dom0OfDom]⟩
  have hV_mem : dom0Incl ha₀ (V_re t) ∈ V_rng := ⟨dom0Incl ha₀ (V_re t), by
    change dom0Incl ha₀ (Pi_s_dom t (dom0Incl ha₀ (V_re t))) = _; rw [hV_fix]⟩
  have hW_neV : (⟨(W_t : H₀), hW_mem⟩ : V_rng) ≠ 0 := fun h0 => hWt_ne (congrArg Subtype.val h0)
  obtain ⟨c, hcV⟩ := (finrank_eq_one_iff_of_ne_zero' _ hW_neV).mp
    (hPs_fr t (hsub_p ht)) ⟨dom0Incl ha₀ (V_re t), hV_mem⟩
  have hc_eq : c • (W_t : H₀) = dom0Incl ha₀ (V_re t) := congrArg Subtype.val hcV
  -- Lower bound `‖(W_t : H₀)‖ ≥ 1 / 2` by comparing Hilbert `L²` norm squares
  have hWt_norm_ge : (1 / 2 : ℝ) ≤ ‖(W_t : H₀)‖ := by
    have hWf1 := mem_formDomain_of_ouDomain ha₀ ⟨(W_t : H₀).1, (Submodule.mem_prod.mp W_t.2).1⟩
    have hWf2 := mem_formDomain_of_ouDomain ha₀ ⟨(W_t : H₀).2, (Submodule.mem_prod.mp W_t.2).2⟩
    have hSf1 := mem_formDomain_of_ouDomain ha_t ⟨(φS_t : Ht).1, (Submodule.mem_prod.mp φS_t.2).1⟩
    have hSf2 := mem_formDomain_of_ouDomain ha_t ⟨(φS_t : Ht).2, (Submodule.mem_prod.mp φS_t.2).2⟩
    have ha_sm : |a_t - a₀| ≤ 1 / (4 * C_hot_env ^ 2 * (I_tail + 1)) :=
      ha_diff.le.trans (min_le_right _ _)
    have hd1 := norm_sq_diff_le_of_env ha₀ ha_t hChot_pos ha_t_lo ha_sm
      (W_t : H₀).1 (φS_t : Ht).1 hWf1 hSf1 hWt_rep1 (fun x hx => (hφS_env x hx).1)
    have hd2 := norm_sq_diff_le_of_env ha₀ ha_t hChot_pos ha_t_lo ha_sm
      (W_t : H₀).2 (φS_t : Ht).2 hWf2 hSf2 hWt_rep2 (fun x hx => (hφS_env x hx).2)
    have hS_sq : 1 ≤ ‖(φS_t : Ht).1‖ ^ 2 + ‖(φS_t : Ht).2‖ ^ 2 := by
      have hm : max ‖(φS_t : Ht).1‖ ‖(φS_t : Ht).2‖ = 1 := by rw [← Prod.norm_def]; exact hφS_norm
      rcases max_choice ‖(φS_t : Ht).1‖ ‖(φS_t : Ht).2‖ with h | h
      · rw [h] at hm; nlinarith only [hm, sq_nonneg ‖(φS_t : Ht).2‖]
      · rw [h] at hm; nlinarith only [hm, sq_nonneg ‖(φS_t : Ht).1‖]
    have hW_sq : 1 / 2 ≤ ‖(W_t : H₀).1‖ ^ 2 + ‖(W_t : H₀).2‖ ^ 2 := by
      have h1 := (abs_le.mp hd1).1
      have h2 := (abs_le.mp hd2).1
      linarith only [hS_sq, h1, h2]
    by_contra hlt; push Not at hlt
    rw [Prod.norm_def] at hlt
    have hlt1 : ‖(W_t : H₀).1‖ < 1 / 2 := (le_max_left _ _).trans_lt hlt
    have hlt2 : ‖(W_t : H₀).2‖ < 1 / 2 := (le_max_right _ _).trans_lt hlt
    nlinarith only [hW_sq, hlt1, hlt2, norm_nonneg (W_t : H₀).1, norm_nonneg (W_t : H₀).2]
  have hc_le : ‖c‖ ≤ 4 := by
    have hn : ‖c‖ * ‖(W_t : H₀)‖ = ‖dom0Incl ha₀ (V_re t)‖ := by rw [← norm_smul, hc_eq]
    nlinarith only [hn, hVn_lt, hWt_norm_ge, norm_nonneg c]
  -- Conclude the uniform envelope for `V_re t`
  intro x hx
  have h1 : (dom0Incl ha₀ (V_re t)).1 = c • (W_t : H₀).1 := (congrArg Prod.fst hc_eq).symm
  have h2 : (dom0Incl ha₀ (V_re t)).2 = c • (W_t : H₀).2 := (congrArg Prod.snd hc_eq).symm
  have hWf1 := mem_formDomain_of_ouDomain ha₀ ⟨(W_t : H₀).1, (Submodule.mem_prod.mp W_t.2).1⟩
  have hWf2 := mem_formDomain_of_ouDomain ha₀ ⟨(W_t : H₀).2, (Submodule.mem_prod.mp W_t.2).2⟩
  refine ⟨?_, ?_⟩
  · rw [h1, ouRep_smul_of_mem ha₀ c hWf1 (smul_mem_formDomain ha₀ c hWf1) hx, norm_mul, hWt_rep1 x hx]
    calc ‖c‖ * ‖ouRep ha_t (φS_t : Ht).1 x‖
        ≤ 4 * (C_hot_env * (1 + x)) := mul_le_mul hc_le (hφS_env x hx).1 (norm_nonneg _) (by norm_num)
      _ = 4 * C_hot_env * (1 + x) := by ring
  · rw [h2, ouRep_smul_of_mem ha₀ c hWf2 (smul_mem_formDomain ha₀ c hWf2) hx, norm_mul, hWt_rep2 x hx]
    calc ‖c‖ * ‖ouRep ha_t (φS_t : Ht).2 x‖
        ≤ 4 * (C_hot_env * (1 + x)) := mul_le_mul hc_le (hφS_env x hx).2 (norm_nonneg _) (by norm_num)
      _ = 4 * C_hot_env * (1 + x) := by ring

private lemma contDiffOn_real_clm_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {f : ℝ → X} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) :
    ContDiffOn ℝ 1 (fun t => A (f t)) s :=
  A.contDiff.comp_contDiffOn hf

private lemma hasDerivAt_real_clm_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {f : ℝ → X} {f' : X} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => A (f s)) (A f') t :=
  A.hasFDerivAt.comp_hasDerivAt t hf

set_option maxHeartbeats 1200000 in
/-- Pointwise normalization, real `C¹` weak column `φ_s_dom`, `C¹` physical dual row `ψ_s_phys`,
and polynomial derivative bounds (`weakgaugev4:bounds`) at a fixed base `β₀`, abstracting away all
family-level terms to keep elaboration and kernel checking fast. -/
private lemma weakgaugev4_at_base
    {a₀ β₀ δ₁ C_env C_proj Kw N_D : ℝ} {k_proj : ℕ}
    (ha₀ : 0 < a₀) (ha800 : 800 ≤ a₀) (_hβ₀_pos : 0 < β₀) (hδ₁ : 0 < δ₁)
    (hCenv0 : 0 ≤ C_env) (hCproj0 : 0 ≤ C_proj) (hKw0 : 0 ≤ Kw) (_hND0 : 0 ≤ N_D)
    {a_fn lamS_fn : ℝ → ℝ}
    {L_dom : ℝ → dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {Pi_s_dom : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀}
    {V_re : ℝ → dom0Submodule ha₀}
    {φS₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
    {ψS₀ : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ}
    (hA_cd : ContDiffOn ℝ 1 a_fn (ball β₀ δ₁))
    (ha_at : a_fn β₀ = a₀)
    (ha_rng : ∀ t ∈ ball β₀ δ₁, (3 / 4 : ℝ) * a₀ ≤ a_fn t ∧ a_fn t ≤ (5 / 4 : ℝ) * a₀)
    (hda_bd : |β₀ * deriv a_fn β₀| ≤ 10)
    (hPs_cd : ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ₁))
    (hPs_idem : ∀ t ∈ ball β₀ δ₁, ∀ g, Pi_s_dom t (dom0Incl ha₀ (Pi_s_dom t g)) = Pi_s_dom t g)
    (hPs_fix : ∀ t ∈ ball β₀ δ₁, ∀ w : dom0Submodule ha₀,
      L_dom t w = (lamS_fn t : ℂ) • dom0Incl ha₀ w → Pi_s_dom t (dom0Incl ha₀ w) = w)
    (hPs_at_β₀ : ∀ g, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψS₀ g • (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hderiv_Ps : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj)
    (hφS₀_hilb : ‖(φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).1‖ ^ 2 +
      ‖(φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).2‖ ^ 2 = 1)
    (hφS₀_nle1 : ‖(φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))‖ ≤ 1)
    (hφS₀_f1 : formNormSq ha₀ (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2)
    (hφS₀_f2 : formNormSq ha₀ (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2)
    (hψS₀_n : ‖ψS₀‖ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18)
    (hVre_def : V_re = fun t => (1 / 2 : ℝ) • (Pi_s_dom t (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) +
      dom0StarL ha₀ (Pi_s_dom t (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))))
    (hVre_cd : ContDiffOn ℝ 1 V_re (ball β₀ δ₁))
    (hVre_star : ∀ t, dom0StarL ha₀ (V_re t) = V_re t)
    (hVre_at_β₀ : V_re β₀ = dom0OfDom ha₀ φS₀)
    (hVre_eig : ∀ t ∈ ball β₀ δ₁, L_dom t (V_re t) = (lamS_fn t : ℂ) • dom0Incl ha₀ (V_re t))
    (hVre_env : ∀ t ∈ ball β₀ δ₁, ∀ x ≥ 0,
      ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ≤ C_env * (1 + x) ∧
      ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ≤ C_env * (1 + x)) :
    let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
    let C_n2 := 4 * C_proj + 5 * (8 * N_D ^ 2 + 2)
    let k_n2 := max k_proj 34
    let C_φs := C_n2 / 2 + C_proj
    let k_φs := max k_n2 k_proj
    let C_wg := C_φs + Real.sqrt 2 * Kw * C_φs + Real.sqrt 2 * Kw * C_proj + 2 * Kw ^ 2 * C_φs
    let k_wg := max (max k_φs (18 + k_φs)) (max (18 + k_proj) (36 + k_φs))
    ∃ (δ : ℝ) (φ_s_dom : ℝ → dom0Submodule ha₀) (ψ_s_phys : ℝ → H₀ →L[ℂ] ℂ),
      0 < δ ∧ δ ≤ δ₁ ∧
      ContDiffOn ℝ 1 φ_s_dom (ball β₀ δ) ∧
      ContDiffOn ℝ 1 ψ_s_phys (ball β₀ δ) ∧
      φ_s_dom β₀ = dom0OfDom ha₀ φS₀ ∧
      ψ_s_phys β₀ = ψS₀ ∧
      (∀ t ∈ ball β₀ δ,
        dom0StarL ha₀ (φ_s_dom t) = φ_s_dom t ∧
        L_dom t (φ_s_dom t) = (lamS_fn t : ℂ) • dom0Incl ha₀ (φ_s_dom t) ∧
        Pi_s_dom t (dom0Incl ha₀ (φ_s_dom t)) = φ_s_dom t ∧
        (∫ x in Ioi (0 : ℝ),
          (‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 +
            ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2) * gw (a_fn t) x) = 1 ∧
        0 < (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (φ_s_dom t)).1 +
          inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (φ_s_dom t)).2).re ∧
        (∀ g, ψ_s_phys t (dom0Incl ha₀ (Pi_s_dom t g)) = ψ_s_phys t g) ∧
        ψ_s_phys t (dom0Incl ha₀ (φ_s_dom t)) = 1) ∧
      ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ +
        ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ +
        ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
  intro H₀ C_n2 k_n2 C_φs k_φs C_wg k_wg
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hCn2_0 : 0 ≤ C_n2 := by dsimp only [C_n2]; positivity
  have hCφs_0 : 0 ≤ C_φs := by dsimp only [C_φs]; positivity
  -- Moving-Gaussian squared norm `N₂(t) = N₂₁(t) + N₂₂(t)` is `C¹` on `ball β₀ δ₁`
  have hVre_H_cd : ContDiffOn ℝ 1 (fun t => dom0Incl ha₀ (V_re t)) (ball β₀ δ₁) :=
    contDiffOn_clm_map (dom0Incl ha₀) hVre_cd
  have hV1_cd : ContDiffOn ℝ 1 (fun t => (dom0Incl ha₀ (V_re t)).1) (ball β₀ δ₁) :=
    contDiffOn_clm_map (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) hVre_H_cd
  have hV2_cd : ContDiffOn ℝ 1 (fun t => (dom0Incl ha₀ (V_re t)).2) (ball β₀ δ₁) :=
    contDiffOn_clm_map (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) hVre_H_cd
  have hV1_mem : ∀ t ∈ ball β₀ δ₁, (dom0Incl ha₀ (V_re t)).1 ∈ formDomain ha₀ := fun t _ =>
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (V_re t)).2).1⟩
  have hV2_mem : ∀ t ∈ ball β₀ δ₁, (dom0Incl ha₀ (V_re t)).2 ∈ formDomain ha₀ := fun t _ =>
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (V_re t)).2).2⟩
  obtain ⟨hN1_0, hN1_cd, hN1_hd⟩ := moving_gauss_norm_sq_C1 ha₀ hδ₁ hCenv0 hA_cd ha_at
    (fun t ht => (ha_rng t ht).1) (fun t ht => (ha_rng t ht).2)
    hV1_cd hV1_mem (fun t ht x hx => (hVre_env t ht x hx).1)
  obtain ⟨hN2_0, hN2_cd, hN2_hd⟩ := moving_gauss_norm_sq_C1 ha₀ hδ₁ hCenv0 hA_cd ha_at
    (fun t ht => (ha_rng t ht).1) (fun t ht => (ha_rng t ht).2)
    hV2_cd hV2_mem (fun t ht x hx => (hVre_env t ht x hx).2)
  obtain ⟨N₂, hN₂_def⟩ : ∃ f : ℝ → ℝ, f = fun t =>
      (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ^ 2 * gw (a_fn t) x) +
      (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ^ 2 * gw (a_fn t) x) :=
    ⟨_, rfl⟩
  have hN₂_cd : ContDiffOn ℝ 1 N₂ (ball β₀ δ₁) := by rw [hN₂_def]; exact hN1_cd.add hN2_cd
  have hN₂_at_β₀ : N₂ β₀ = 1 := by
    rw [hN₂_def]
    dsimp only at hN1_0 hN2_0 ⊢
    rw [hN1_0, hN2_0, hVre_at_β₀, dom0Incl_dom0OfDom]
    exact hφS₀_hilb
  have hN₂_hd : HasDerivAt N₂
      (2 * (inner ℂ (φS₀ : H₀).1 (deriv (fun t => (dom0Incl ha₀ (V_re t)).1) β₀)).re +
       2 * (inner ℂ (φS₀ : H₀).2 (deriv (fun t => (dom0Incl ha₀ (V_re t)).2) β₀)).re -
       (deriv a_fn β₀ / 2) *
         ((∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).1 x‖ ^ 2 * gw a₀ x) +
          (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ^ 2 * gw a₀ x))) β₀ := by
    rw [hN₂_def]
    have hsum := hN1_hd.add hN2_hd
    simp only [hVre_at_β₀, dom0Incl_dom0OfDom] at hsum
    exact hsum.congr_deriv (by ring)
  -- Fixed bounded functional `F g = ⟨φS₀.1, g.1⟩ + ⟨φS₀.2, g.2⟩` (`F φS₀ = 1`)
  obtain ⟨F, hF_def⟩ : ∃ f : H₀ →L[ℂ] ℂ, f =
      (innerSL ℂ (φS₀ : H₀).1).comp (ContinuousLinearMap.fst ℂ _ _) +
      (innerSL ℂ (φS₀ : H₀).2).comp (ContinuousLinearMap.snd ℂ _ _) := ⟨_, rfl⟩
  have hF_apply : ∀ g : H₀, F g = inner ℂ (φS₀ : H₀).1 g.1 + inner ℂ (φS₀ : H₀).2 g.2 := fun g => by
    rw [hF_def]; rfl
  have hF_at_φS₀ : F (φS₀ : H₀) = 1 := by
    rw [hF_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast hφS₀_hilb
  -- Shrink to `ball β₀ δ` where `0 < N₂ t` AND `0 < (F (dom0Incl ha₀ (V_re t))).re`
  have hN₂_pos_ev : ∀ᶠ t in 𝓝 β₀, 0 < N₂ t :=
    ((hN₂_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).continuousAt).eventually
      (lt_mem_nhds (by rw [hN₂_at_β₀]; exact zero_lt_one))
  have hF_Vre0 : (F (dom0Incl ha₀ (V_re β₀))).re = 1 := by
    rw [hVre_at_β₀, dom0Incl_dom0OfDom, hF_at_φS₀, Complex.one_re]
  have hF_re_ev : ∀ᶠ t in 𝓝 β₀, 0 < (F (dom0Incl ha₀ (V_re t))).re := by
    have hc : ContinuousAt (fun t => (F (dom0Incl ha₀ (V_re t))).re) β₀ :=
      Complex.reCLM.continuous.continuousAt.comp
        (F.continuous.continuousAt.comp
          ((hVre_H_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).continuousAt))
    exact hc.eventually (lt_mem_nhds (show 0 < (F (dom0Incl ha₀ (V_re β₀))).re by rw [hF_Vre0]; exact zero_lt_one))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hN₂_pos_ev.and hF_re_ev)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ_le : δ ≤ δ₁ := min_le_left _ _
  have hsub_1 : ball β₀ δ ⊆ ball β₀ δ₁ := Metric.ball_subset_ball hδ_le
  have hsub_2 : ball β₀ δ ⊆ ball β₀ δ₂ := Metric.ball_subset_ball (min_le_right _ _)
  -- Normalized real `C¹` weak column `φ_s_dom` and `C¹` physical dual row `ψ_s_phys`
  obtain ⟨φ_s_dom, hφs_def⟩ : ∃ f : ℝ → dom0Submodule ha₀,
      f = fun t => (Real.sqrt (N₂ t))⁻¹ • V_re t := ⟨_, rfl⟩
  obtain ⟨ψ_s_phys, hψs_def⟩ : ∃ f : ℝ → H₀ →L[ℂ] ℂ,
      f = fun t => (F (dom0Incl ha₀ (φ_s_dom t)))⁻¹ • (F.comp ((dom0Incl ha₀).comp (Pi_s_dom t))) :=
    ⟨_, rfl⟩
  have hinv_sqrt_cd : ContDiffOn ℝ 1 (fun t => (Real.sqrt (N₂ t))⁻¹) (ball β₀ δ) :=
    ((hN₂_cd.mono hsub_1).sqrt fun t ht => (hball₂ (hsub_2 ht)).1.ne').inv
      fun t ht => (Real.sqrt_pos.mpr (hball₂ (hsub_2 ht)).1).ne'
  have hφ_s_cd : ContDiffOn ℝ 1 φ_s_dom (ball β₀ δ) := by
    rw [hφs_def]; exact hinv_sqrt_cd.smul (hVre_cd.mono hsub_1)
  have hφ_s_at_β₀ : φ_s_dom β₀ = dom0OfDom ha₀ φS₀ := by
    rw [hφs_def]; simp only [hN₂_at_β₀, Real.sqrt_one, inv_one, one_smul, hVre_at_β₀]
  have hF_φs_cd : ContDiffOn ℝ 1 (fun t => F (dom0Incl ha₀ (φ_s_dom t))) (ball β₀ δ) :=
    contDiffOn_clm_map (F.comp (dom0Incl ha₀)) hφ_s_cd
  have hF_φs_re_pos : ∀ t ∈ ball β₀ δ, 0 < (F (dom0Incl ha₀ (φ_s_dom t))).re := fun t ht => by
    have hsq : 0 < (Real.sqrt (N₂ t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (hball₂ (hsub_2 ht)).1)
    have h1 : F (dom0Incl ha₀ (φ_s_dom t)) = (Real.sqrt (N₂ t))⁻¹ • F (dom0Incl ha₀ (V_re t)) := by
      rw [hφs_def]; simp only [(dom0Incl ha₀).map_smul_of_tower, F.map_smul_of_tower]
    rw [h1, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hsq (hball₂ (hsub_2 ht)).2
  have hF_φs_ne : ∀ t ∈ ball β₀ δ, F (dom0Incl ha₀ (φ_s_dom t)) ≠ 0 := fun t ht h0 => by
    have := hF_φs_re_pos t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  let compF : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
    ({ toFun := fun T => (F.comp (dom0Incl ha₀)).comp T
       map_add' := fun S T => ContinuousLinearMap.comp_add _ S T
       map_smul' := fun r T => ContinuousLinearMap.ext fun g => by
         change (F.comp (dom0Incl ha₀)) (r • T g) = r • (F.comp (dom0Incl ha₀)) (T g)
         exact (F.comp (dom0Incl ha₀)).map_smul_of_tower r (T g) } :
      (H₀ →L[ℂ] dom0Submodule ha₀) →ₗ[ℝ] (H₀ →L[ℂ] ℂ)).mkContinuous
      ‖F.comp (dom0Incl ha₀)‖ fun T => ContinuousLinearMap.opNorm_comp_le _ T
  have hψ_s_cd : ContDiffOn ℝ 1 ψ_s_phys (ball β₀ δ) := by
    rw [hψs_def]
    have hnum : ContDiffOn ℝ 1 (fun t => F.comp ((dom0Incl ha₀).comp (Pi_s_dom t))) (ball β₀ δ) := by
      have heq : (fun t => F.comp ((dom0Incl ha₀).comp (Pi_s_dom t))) = fun t => compF (Pi_s_dom t) := by
        funext t; apply ContinuousLinearMap.ext; intro g; rfl
      rw [heq]; exact contDiffOn_real_clm_map compF (hPs_cd.mono hsub_1)
    exact (hF_φs_cd.inv hF_φs_ne).smul hnum
  have hψ_s_at_β₀ : ψ_s_phys β₀ = ψS₀ := by
    rw [hψs_def]
    apply ContinuousLinearMap.ext; intro g
    change (F (dom0Incl ha₀ (φ_s_dom β₀)))⁻¹ * F (dom0Incl ha₀ (Pi_s_dom β₀ g)) = ψS₀ g
    rw [hφ_s_at_β₀, dom0Incl_dom0OfDom, hF_at_φS₀, inv_one, one_mul, hPs_at_β₀ g,
      map_smul, smul_eq_mul, hF_at_φS₀, mul_one]
  -- Pointwise properties on `ball β₀ δ`
  have hpt : ∀ t ∈ ball β₀ δ,
      dom0StarL ha₀ (φ_s_dom t) = φ_s_dom t ∧
      L_dom t (φ_s_dom t) = (lamS_fn t : ℂ) • dom0Incl ha₀ (φ_s_dom t) ∧
      Pi_s_dom t (dom0Incl ha₀ (φ_s_dom t)) = φ_s_dom t ∧
      (∫ x in Ioi (0 : ℝ),
        (‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 +
          ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2) * gw (a_fn t) x) = 1 ∧
      0 < (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (φ_s_dom t)).1 +
        inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (φ_s_dom t)).2).re ∧
      (∀ g, ψ_s_phys t (dom0Incl ha₀ (Pi_s_dom t g)) = ψ_s_phys t g) ∧
      ψ_s_phys t (dom0Incl ha₀ (φ_s_dom t)) = 1 := by
    intro t ht
    have hst : dom0StarL ha₀ (φ_s_dom t) = φ_s_dom t := by
      rw [hφs_def]; simp only [map_smul, hVre_star t]
    have heig : L_dom t (φ_s_dom t) = (lamS_fn t : ℂ) • dom0Incl ha₀ (φ_s_dom t) := by
      rw [hφs_def]; simp only [(L_dom t).map_smul_of_tower, hVre_eig t (hsub_1 ht),
        (dom0Incl ha₀).map_smul_of_tower, smul_comm (Real.sqrt (N₂ t))⁻¹]
    have hfix : Pi_s_dom t (dom0Incl ha₀ (φ_s_dom t)) = φ_s_dom t :=
      hPs_fix t (hsub_1 ht) _ heig
    have hunit : (∫ x in Ioi (0 : ℝ),
        (‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 +
          ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2) * gw (a_fn t) x) = 1 := by
      have hN_pos : 0 < N₂ t := (hball₂ (hsub_2 ht)).1
      have h1 : ∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 =
          (N₂ t)⁻¹ * ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ^ 2 := fun x hx => by
        have hsm : (dom0Incl ha₀ (φ_s_dom t)).1 = (((Real.sqrt (N₂ t))⁻¹ : ℝ) : ℂ) • (dom0Incl ha₀ (V_re t)).1 := by
          rw [hφs_def]; dsimp only
          rw [(dom0Incl ha₀).map_smul_of_tower, Prod.smul_fst, Complex.coe_smul]; rfl
        rw [hsm, ouRep_smul_of_mem ha₀ _ (hV1_mem t (hsub_1 ht))
          (smul_mem_formDomain ha₀ _ (hV1_mem t (hsub_1 ht))) hx,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)),
          mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
      have h2 : ∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2 =
          (N₂ t)⁻¹ * ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ^ 2 := fun x hx => by
        have hsm : (dom0Incl ha₀ (φ_s_dom t)).2 = (((Real.sqrt (N₂ t))⁻¹ : ℝ) : ℂ) • (dom0Incl ha₀ (V_re t)).2 := by
          rw [hφs_def]; dsimp only
          rw [(dom0Incl ha₀).map_smul_of_tower, Prod.smul_snd, Complex.coe_smul]; rfl
        rw [hsm, ouRep_smul_of_mem ha₀ _ (hV2_mem t (hsub_1 ht))
          (smul_mem_formDomain ha₀ _ (hV2_mem t (hsub_1 ht))) hx,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)),
          mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
      have h3a_pos : (0 : ℝ) < 3 * a₀ / 8 := by positivity
      have hi_comp : ∀ (u : Lp ℂ 2 (ouMeasure a₀)), u ∈ formDomain ha₀ →
          (∀ x ≥ 0, ‖ouRep ha₀ u x‖ ≤ C_env * (1 + x)) →
          IntegrableOn (fun x => ‖ouRep ha₀ u x‖ ^ 2 * gw (a_fn t) x) (Ioi 0) :=
        fun u hu henv => ((integrableOn_poly_gauss_w12 h3a_pos 2).const_mul (C_env ^ 2)).mono'
          (((((ouRep_spec ha₀ hu).1.mono Ioi_subset_Ici_self).norm.pow 2).mul
            ((continuous_gw _).continuousOn.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
          (by rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
              have hgw0 : 0 ≤ gw (a_fn t) x := (gw_pos _ x).le
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgw0)]
              have hu2 : ‖ouRep ha₀ u x‖ ^ 2 ≤ C_env ^ 2 * (1 + x) ^ 2 :=
                (pow_le_pow_left₀ (norm_nonneg _) (henv x hx.le) 2).trans_eq (mul_pow _ _ 2)
              have hgw : gw (a_fn t) x ≤ Real.exp (-(3 * a₀ / 8) * x ^ 2) := by
                unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [(ha_rng t (hsub_1 ht)).1, sq_nonneg x])
              calc _ ≤ (C_env ^ 2 * (1 + x) ^ 2) * Real.exp (-(3 * a₀ / 8) * x ^ 2) :=
                    mul_le_mul hu2 hgw hgw0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                _ = C_env ^ 2 * ((1 + x) ^ 2 * Real.exp (-(3 * a₀ / 8) * x ^ 2)) := by ring)
      have hi1 := hi_comp _ (hV1_mem t (hsub_1 ht)) (fun x hx => (hVre_env t (hsub_1 ht) x hx).1)
      have hi2 := hi_comp _ (hV2_mem t (hsub_1 ht)) (fun x hx => (hVre_env t (hsub_1 ht) x hx).2)
      have hcongr : ∫ x in Ioi (0 : ℝ),
          (‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 +
            ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2) * gw (a_fn t) x =
          ∫ x in Ioi (0 : ℝ), (N₂ t)⁻¹ *
            (‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ^ 2 * gw (a_fn t) x +
             ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ^ 2 * gw (a_fn t) x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          rw [h1 x hx.le, h2 x hx.le]; ring
      have hN₂_t : (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ^ 2 * gw (a_fn t) x) +
          (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ^ 2 * gw (a_fn t) x) = N₂ t := by
        rw [hN₂_def]
      rw [hcongr, integral_const_mul, integral_add hi1 hi2, hN₂_t]
      exact inv_mul_cancel₀ hN_pos.ne'
    have hψ_proj : ∀ g : H₀, ψ_s_phys t (dom0Incl ha₀ (Pi_s_dom t g)) = ψ_s_phys t g := fun g => by
      rw [hψs_def]
      change (F (dom0Incl ha₀ (φ_s_dom t)))⁻¹ * F (dom0Incl ha₀ (Pi_s_dom t (dom0Incl ha₀ (Pi_s_dom t g)))) =
        (F (dom0Incl ha₀ (φ_s_dom t)))⁻¹ * F (dom0Incl ha₀ (Pi_s_dom t g))
      rw [hPs_idem t (hsub_1 ht) g]
    have hψ_norm : ψ_s_phys t (dom0Incl ha₀ (φ_s_dom t)) = 1 := by
      rw [hψs_def]
      change (F (dom0Incl ha₀ (φ_s_dom t)))⁻¹ * F (dom0Incl ha₀ (Pi_s_dom t (dom0Incl ha₀ (φ_s_dom t)))) = 1
      rw [hfix, inv_mul_cancel₀ (hF_φs_ne t ht)]
    have hF_re_eq : 0 < (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (φ_s_dom t)).1 +
        inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (φ_s_dom t)).2).re := by
      rw [← hF_apply]; exact hF_φs_re_pos t ht
    exact ⟨hst, heig, hfix, hunit, hF_re_eq, hψ_proj, hψ_norm⟩
  -- Quantitative derivative bounds (`weakgaugev4:bounds`)
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_Ps : HasDerivAt Pi_s_dom (deriv Pi_s_dom β₀) β₀ :=
    (((hPs_cd.mono hsub_1).contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_PsH : HasDerivAt (fun t => (dom0Incl ha₀).comp (Pi_s_dom t))
      ((dom0Incl ha₀).comp (deriv Pi_s_dom β₀)) β₀ := hasDerivAt_comp_left_clm (dom0Incl ha₀) hd_Ps
  have hderiv_PsH : deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀ =
      (dom0Incl ha₀).comp (deriv Pi_s_dom β₀) := hd_PsH.deriv
  have hd_Vsec : HasDerivAt (fun t => Pi_s_dom t (φS₀ : H₀)) (deriv Pi_s_dom β₀ (φS₀ : H₀)) β₀ :=
    (hasDerivAt_clm_apply_clm hd_Ps (hasDerivAt_const β₀ (φS₀ : H₀))).congr_deriv (by simp)
  have hd_Vre : HasDerivAt V_re
      ((1 / 2 : ℝ) • (deriv Pi_s_dom β₀ (φS₀ : H₀) + dom0StarL ha₀ (deriv Pi_s_dom β₀ (φS₀ : H₀)))) β₀ := by
    rw [hVre_def]
    exact (hd_Vsec.add (hasDerivAt_real_clm_map (dom0StarL ha₀) hd_Vsec)).const_smul (1 / 2 : ℝ)
  have hVre_H_hd : HasDerivAt (fun t => dom0Incl ha₀ (V_re t))
      (dom0Incl ha₀ ((1 / 2 : ℝ) • (deriv Pi_s_dom β₀ (φS₀ : H₀) +
        dom0StarL ha₀ (deriv Pi_s_dom β₀ (φS₀ : H₀))))) β₀ :=
    hasDerivAt_clm_map (dom0Incl ha₀) hd_Vre
  have hVre_dot_bd : ‖dom0Incl ha₀ (β₀ • deriv V_re β₀)‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    rw [hd_Vre.deriv, (dom0Incl ha₀).map_smul_of_tower, (dom0Incl ha₀).map_smul_of_tower, map_add,
      dom0Incl_dom0StarL]
    have hsm : β₀ • (1 / 2 : ℝ) • (dom0Incl ha₀ (deriv Pi_s_dom β₀ (φS₀ : H₀)) +
        star (dom0Incl ha₀ (deriv Pi_s_dom β₀ (φS₀ : H₀)))) =
        (1 / 2 : ℝ) • ((β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀) +
          star ((β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀))) := by
      rw [hderiv_PsH, smul_comm β₀ (1 / 2 : ℝ), smul_add]
      congr 1; congr 1
      change β₀ • star (dom0Incl ha₀ (deriv Pi_s_dom β₀ (φS₀ : H₀))) =
        star (β₀ • dom0Incl ha₀ (deriv Pi_s_dom β₀ (φS₀ : H₀)))
      have hsm1 : ∀ v : H₀, β₀ • v = (β₀ : ℂ) • v := fun v => (Complex.coe_smul β₀ v).symm
      rw [hsm1, hsm1, Prod_Lp_star_smul, Complex.conj_ofReal]
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : ‖(β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀)‖ ≤
        C_proj * (a₀ + 1) ^ k_proj := by
      calc _ ≤ ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ * ‖(φS₀ : H₀)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * 1 :=
            mul_le_mul hderiv_Ps hφS₀_nle1 (norm_nonneg _) (mul_nonneg hCproj0 (pow_nonneg (by linarith only [ha800]) _))
        _ = C_proj * (a₀ + 1) ^ k_proj := mul_one _
    have h2 : ‖star ((β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀))‖ =
        ‖(β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀)‖ :=
      Prod_Lp_norm_star _
    have htri := norm_add_le ((β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀))
      (star ((β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀) (φS₀ : H₀)))
    linarith only [h1, h2, htri]
  have hN₂_dot_bd : |β₀ * deriv N₂ β₀| ≤ C_n2 * (a₀ + 1) ^ k_n2 := by
    have hV1_d : deriv (fun t => (dom0Incl ha₀ (V_re t)).1) β₀ = (dom0Incl ha₀ (deriv V_re β₀)).1 := by
      have h := (hasDerivAt_clm_map (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) hVre_H_hd).deriv
      rw [← hd_Vre.deriv] at h; exact h
    have hV2_d : deriv (fun t => (dom0Incl ha₀ (V_re t)).2) β₀ = (dom0Incl ha₀ (deriv V_re β₀)).2 := by
      have h := (hasDerivAt_clm_map (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) hVre_H_hd).deriv
      rw [← hd_Vre.deriv] at h; exact h
    have hm1 := (moment_sq_le_formNormSq_w12 ha₀ ⟨(φS₀ : H₀).1, (Submodule.mem_prod.mp φS₀.2).1⟩).2
    have hm2 := (moment_sq_le_formNormSq_w12 ha₀ ⟨(φS₀ : H₀).2, (Submodule.mem_prod.mp φS₀.2).2⟩).2
    have hM_nn : 0 ≤ (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).1 x‖ ^ 2 * gw a₀ x) +
        (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ^ 2 * gw a₀ x) :=
      add_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ _).le)
        (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ _).le)
    have hM_le : (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).1 x‖ ^ 2 * gw a₀ x) +
        (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ^ 2 * gw a₀ x) ≤
        (8 * N_D ^ 2 + 2) * (a₀ + 1) ^ 34 := by
      have h4a : 4 / a₀ ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos ha₀)]; nlinarith only [ha800]
      have h2a : 2 / a₀ ≤ 1 := by rw [div_le_one ha₀]; linarith only [ha800]
      have h1_le : (1 : ℝ) ≤ (a₀ + 1) ^ 34 := one_le_pow₀ ha1
      have hsq_eq : (N_D * (a₀ + 1) ^ 17) ^ 2 = N_D ^ 2 * (a₀ + 1) ^ 34 := by ring
      have hcomb : (4 / a₀ ^ 2) * (formNormSq ha₀ (φS₀ : H₀).1 + formNormSq ha₀ (φS₀ : H₀).2) +
          (2 / a₀) * (‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2) ≤
          2 * (N_D ^ 2 * (a₀ + 1) ^ 34) + 1 := by
        have hsum_f : formNormSq ha₀ (φS₀ : H₀).1 + formNormSq ha₀ (φS₀ : H₀).2 ≤
            2 * (N_D ^ 2 * (a₀ + 1) ^ 34) := by rw [← hsq_eq]; linarith only [hφS₀_f1, hφS₀_f2]
        rw [hφS₀_hilb, mul_one]
        have hmul : (4 / a₀ ^ 2) * (formNormSq ha₀ (φS₀ : H₀).1 + formNormSq ha₀ (φS₀ : H₀).2) ≤
            1 * (2 * (N_D ^ 2 * (a₀ + 1) ^ 34)) :=
          mul_le_mul h4a hsum_f (add_nonneg (formNormSq_nonneg' ha₀ _) (formNormSq_nonneg' ha₀ _)) zero_le_one
        linarith only [hmul, h2a]
      have hle_fin : 2 * (N_D ^ 2 * (a₀ + 1) ^ 34) + 1 ≤ (8 * N_D ^ 2 + 2) * (a₀ + 1) ^ 34 := by
        nlinarith only [h1_le, sq_nonneg N_D, pow_nonneg (show 0 ≤ a₀ + 1 by linarith only [ha800]) 34]
      linarith only [hm1, hm2, hcomb, hle_fin]
    have hβ_deriv : β₀ * deriv N₂ β₀ =
        2 * (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).1).re +
        2 * (inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).2).re -
        (β₀ * deriv a_fn β₀ / 2) *
          ((∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).1 x‖ ^ 2 * gw a₀ x) +
           (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ^ 2 * gw a₀ x)) := by
      rw [hN₂_hd.deriv, hV1_d, hV2_d]
      have hsc1 : (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).1).re =
          β₀ * (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (deriv V_re β₀)).1).re := by
        rw [(dom0Incl ha₀).map_smul_of_tower, Prod.smul_fst, inner_smul_right_eq_smul]
        simp [Complex.real_smul]
      have hsc2 : (inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).2).re =
          β₀ * (inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (deriv V_re β₀)).2).re := by
        rw [(dom0Incl ha₀).map_smul_of_tower, Prod.smul_snd, inner_smul_right_eq_smul]
        simp [Complex.real_smul]
      rw [hsc1, hsc2]; ring
    rw [hβ_deriv]
    have hI1 : |2 * (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).1).re| ≤
        2 * C_proj * (a₀ + 1) ^ k_proj := by
      rw [abs_mul, abs_of_pos two_pos]
      have h1 : |(inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).1).re| ≤
          ‖(φS₀ : H₀).1‖ * ‖(dom0Incl ha₀ (β₀ • deriv V_re β₀)).1‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hn1 : ‖(φS₀ : H₀).1‖ ≤ 1 := (le_max_left _ _).trans (by rwa [← Prod.norm_def])
      have hd1 : ‖(dom0Incl ha₀ (β₀ • deriv V_re β₀)).1‖ ≤ C_proj * (a₀ + 1) ^ k_proj :=
        ((le_max_left _ _).trans_eq (Prod.norm_def _).symm).trans hVre_dot_bd
      have hmul := mul_le_mul hn1 hd1 (norm_nonneg _) zero_le_one
      linarith only [h1, hmul]
    have hI2 : |2 * (inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).2).re| ≤
        2 * C_proj * (a₀ + 1) ^ k_proj := by
      rw [abs_mul, abs_of_pos two_pos]
      have h1 : |(inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (β₀ • deriv V_re β₀)).2).re| ≤
          ‖(φS₀ : H₀).2‖ * ‖(dom0Incl ha₀ (β₀ • deriv V_re β₀)).2‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hn2 : ‖(φS₀ : H₀).2‖ ≤ 1 := (le_max_right _ _).trans (by rwa [← Prod.norm_def])
      have hd2 : ‖(dom0Incl ha₀ (β₀ • deriv V_re β₀)).2‖ ≤ C_proj * (a₀ + 1) ^ k_proj :=
        ((le_max_right _ _).trans_eq (Prod.norm_def _).symm).trans hVre_dot_bd
      have hmul := mul_le_mul hn2 hd2 (norm_nonneg _) zero_le_one
      linarith only [h1, hmul]
    have hI3 : |(β₀ * deriv a_fn β₀ / 2) *
        ((∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).1 x‖ ^ 2 * gw a₀ x) +
         (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ^ 2 * gw a₀ x))| ≤
        5 * (8 * N_D ^ 2 + 2) * (a₀ + 1) ^ 34 := by
      rw [abs_mul, abs_div, abs_two, abs_of_nonneg hM_nn]
      have h1 := mul_le_mul (show |β₀ * deriv a_fn β₀| / 2 ≤ 5 by linarith only [hda_bd])
        hM_le hM_nn (by norm_num)
      linarith only [h1]
    have hp1 : (a₀ + 1) ^ k_proj ≤ (a₀ + 1) ^ k_n2 := pow_le_pow_right₀ ha1 (le_max_left _ _)
    have hp2 : (a₀ + 1) ^ 34 ≤ (a₀ + 1) ^ k_n2 := pow_le_pow_right₀ ha1 (le_max_right _ _)
    have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := fun x y z =>
      (abs_sub (x + y) z).trans (add_le_add (abs_add_le x y) le_rfl)
    have hA : 4 * C_proj * (a₀ + 1) ^ k_proj ≤ 4 * C_proj * (a₀ + 1) ^ k_n2 :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    have hB : 5 * (8 * N_D ^ 2 + 2) * (a₀ + 1) ^ 34 ≤ 5 * (8 * N_D ^ 2 + 2) * (a₀ + 1) ^ k_n2 :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    dsimp only [C_n2]; rw [add_mul]
    refine (htri _ _ _).trans ?_
    linarith only [hI1, hI2, hI3, hA, hB]
  -- Differentiate `φ_s_dom t = (Real.sqrt (N₂ t))⁻¹ • V_re t` at `β₀`
  have hd_inv_sqrt : HasDerivAt (fun t => (Real.sqrt (N₂ t))⁻¹) (-(deriv N₂ β₀) / 2) β₀ := by
    have hN₂_hd' : HasDerivAt N₂ (deriv N₂ β₀) β₀ :=
      (((hN₂_cd.mono hsub_1).contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hsq : HasDerivAt (fun t => Real.sqrt (N₂ t)) (deriv N₂ β₀ / (2 * Real.sqrt (N₂ β₀))) β₀ :=
      hN₂_hd'.sqrt (by rw [hN₂_at_β₀]; exact one_ne_zero)
    have hinv := hsq.inv (by rw [hN₂_at_β₀, Real.sqrt_one]; exact one_ne_zero)
    refine hinv.congr_deriv ?_
    rw [hN₂_at_β₀, Real.sqrt_one]; ring
  have hd_φs : HasDerivAt φ_s_dom ((-(deriv N₂ β₀) / 2) • V_re β₀ + (1 : ℝ) • deriv V_re β₀) β₀ := by
    rw [hφs_def]
    have h : HasDerivAt (fun t => (Real.sqrt (N₂ t))⁻¹ • V_re t)
        ((-(deriv N₂ β₀) / 2) • V_re β₀ + (Real.sqrt (N₂ β₀))⁻¹ • deriv V_re β₀) β₀ :=
      (hd_inv_sqrt.smul (hd_Vre.congr_deriv hd_Vre.deriv.symm)).congr_deriv (add_comm _ _)
    exact h.congr_deriv (by rw [hN₂_at_β₀, Real.sqrt_one, inv_one])
  have hφs_dot_bd : ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ ≤ C_φs * (a₀ + 1) ^ k_φs := by
    rw [hd_φs.deriv, one_smul, hVre_at_β₀, smul_add, map_add, (dom0Incl ha₀).map_smul_of_tower,
      (dom0Incl ha₀).map_smul_of_tower, dom0Incl_dom0OfDom]
    have h1 : ‖β₀ • (-(deriv N₂ β₀) / 2) • (φS₀ : H₀)‖ ≤ (C_n2 / 2) * (a₀ + 1) ^ k_n2 := by
      rw [smul_smul, norm_smul, Real.norm_eq_abs]
      have heq : |β₀ * (-(deriv N₂ β₀) / 2)| = |β₀ * deriv N₂ β₀| / 2 := by
        rw [show β₀ * (-(deriv N₂ β₀) / 2) = -(β₀ * deriv N₂ β₀) / 2 by ring,
          abs_div, abs_neg, abs_two]
      rw [heq]
      calc |β₀ * deriv N₂ β₀| / 2 * ‖(φS₀ : H₀)‖
          ≤ (C_n2 * (a₀ + 1) ^ k_n2 / 2) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hN₂_dot_bd zero_le_two) hφS₀_nle1 (norm_nonneg _)
              (div_nonneg (mul_nonneg hCn2_0 (pow_nonneg (by linarith only [ha800]) _)) zero_le_two)
        _ = (C_n2 / 2) * (a₀ + 1) ^ k_n2 := by ring
    have h2 : ‖dom0Incl ha₀ (β₀ • deriv V_re β₀)‖ ≤ C_proj * (a₀ + 1) ^ k_proj := hVre_dot_bd
    have hp1 : (a₀ + 1) ^ k_n2 ≤ (a₀ + 1) ^ k_φs := pow_le_pow_right₀ ha1 (le_max_left _ _)
    have hp2 : (a₀ + 1) ^ k_proj ≤ (a₀ + 1) ^ k_φs := pow_le_pow_right₀ ha1 (le_max_right _ _)
    have hA : (C_n2 / 2) * (a₀ + 1) ^ k_n2 ≤ (C_n2 / 2) * (a₀ + 1) ^ k_φs :=
      mul_le_mul_of_nonneg_left hp1 (div_nonneg hCn2_0 zero_le_two)
    have hB : C_proj * (a₀ + 1) ^ k_proj ≤ C_proj * (a₀ + 1) ^ k_φs :=
      mul_le_mul_of_nonneg_left hp2 hCproj0
    have htri := norm_add_le (β₀ • (-(deriv N₂ β₀) / 2) • (φS₀ : H₀)) (dom0Incl ha₀ (β₀ • deriv V_re β₀))
    have hle_sum : ‖β₀ • (-(deriv N₂ β₀) / 2) • (φS₀ : H₀) + dom0Incl ha₀ (β₀ • deriv V_re β₀)‖ ≤
        (C_n2 / 2) * (a₀ + 1) ^ k_φs + C_proj * (a₀ + 1) ^ k_φs := by linarith only [htri, h1, h2, hA, hB]
    exact hle_sum.trans_eq (by dsimp only [C_φs]; ring)
  have hγs_bd : ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ ≤
      Real.sqrt 2 * Kw * C_φs * (a₀ + 1) ^ (18 + k_φs) := by
    rw [hψ_s_at_β₀]
    calc ‖ψS₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖
        ≤ ‖ψS₀‖ * ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ := ψS₀.le_opNorm _
      _ ≤ (Real.sqrt 2 * Kw * (a₀ + 1) ^ 18) * (C_φs * (a₀ + 1) ^ k_φs) :=
          mul_le_mul hψS₀_n hφs_dot_bd (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKw0) (pow_nonneg (by linarith only [ha800]) _))
      _ = Real.sqrt 2 * Kw * C_φs * ((a₀ + 1) ^ 18 * (a₀ + 1) ^ k_φs) := by ring
      _ = Real.sqrt 2 * Kw * C_φs * (a₀ + 1) ^ (18 + k_φs) := by rw [← pow_add]
  have hψs_dot_bd : ‖β₀ • deriv ψ_s_phys β₀‖ ≤
      Real.sqrt 2 * Kw * C_proj * (a₀ + 1) ^ (18 + k_proj) +
      2 * Kw ^ 2 * C_φs * (a₀ + 1) ^ (36 + k_φs) := by
    have hraw := (phys_row_deriv_identity_and_bound hδ (dom0Incl ha₀)
      (hPs_cd.mono hsub_1) hφ_s_cd hψ_s_cd
      (fun t ht g => (hpt t ht).2.2.2.2.2.1 g)
      (fun t ht => (hpt t ht).2.2.2.2.2.2)
      hPs_at_β₀ (by rw [hφ_s_at_β₀, dom0Incl_dom0OfDom]) hψ_s_at_β₀).2.2
    have hT1 : ‖ψS₀‖ * ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ ≤
        Real.sqrt 2 * Kw * C_proj * (a₀ + 1) ^ (18 + k_proj) := by
      calc _ ≤ (Real.sqrt 2 * Kw * (a₀ + 1) ^ 18) * (C_proj * (a₀ + 1) ^ k_proj) :=
            mul_le_mul hψS₀_n hderiv_Ps (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKw0) (pow_nonneg (by linarith only [ha800]) _))
        _ = Real.sqrt 2 * Kw * C_proj * ((a₀ + 1) ^ 18 * (a₀ + 1) ^ k_proj) := by ring
        _ = Real.sqrt 2 * Kw * C_proj * (a₀ + 1) ^ (18 + k_proj) := by rw [← pow_add]
    have hT2 : ‖ψS₀‖ * ‖ψS₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ ≤
        2 * Kw ^ 2 * C_φs * (a₀ + 1) ^ (36 + k_φs) := by
      have hγ' : ‖ψS₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ ≤
          Real.sqrt 2 * Kw * C_φs * (a₀ + 1) ^ (18 + k_φs) := by rwa [hψ_s_at_β₀] at hγs_bd
      calc _ ≤ (Real.sqrt 2 * Kw * (a₀ + 1) ^ 18) * (Real.sqrt 2 * Kw * C_φs * (a₀ + 1) ^ (18 + k_φs)) :=
            mul_le_mul hψS₀_n hγ' (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKw0) (pow_nonneg (by linarith only [ha800]) _))
        _ = (Real.sqrt 2 ^ 2) * Kw ^ 2 * C_φs * ((a₀ + 1) ^ 18 * (a₀ + 1) ^ (18 + k_φs)) := by ring
        _ = 2 * Kw ^ 2 * C_φs * (a₀ + 1) ^ (36 + k_φs) := by
            rw [Real.sq_sqrt zero_le_two, ← pow_add, show 18 + (18 + k_φs) = 36 + k_φs by omega]
    exact hraw.trans (add_le_add hT1 hT2)
  have hwg_final : ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ +
      ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ +
      ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
    have hp1 : (a₀ + 1) ^ k_φs ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_left _ _))
    have hp2 : (a₀ + 1) ^ (18 + k_φs) ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_left _ _))
    have hp3 : (a₀ + 1) ^ (18 + k_proj) ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_right _ _))
    have hp4 : (a₀ + 1) ^ (36 + k_φs) ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ ≤ C_φs * (a₀ + 1) ^ k_wg :=
      hφs_dot_bd.trans (mul_le_mul_of_nonneg_left hp1 hCφs_0)
    have h2 : ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ ≤
        Real.sqrt 2 * Kw * C_φs * (a₀ + 1) ^ k_wg :=
      hγs_bd.trans (mul_le_mul_of_nonneg_left hp2 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKw0) hCφs_0))
    have h3 : Real.sqrt 2 * Kw * C_proj * (a₀ + 1) ^ (18 + k_proj) ≤
        Real.sqrt 2 * Kw * C_proj * (a₀ + 1) ^ k_wg :=
      mul_le_mul_of_nonneg_left hp3 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKw0) hCproj0)
    have h4 : 2 * Kw ^ 2 * C_φs * (a₀ + 1) ^ (36 + k_φs) ≤
        2 * Kw ^ 2 * C_φs * (a₀ + 1) ^ k_wg :=
      mul_le_mul_of_nonneg_left hp4 (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hCφs_0)
    have hsum : ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ +
        ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ +
        ‖β₀ • deriv ψ_s_phys β₀‖ ≤
        C_φs * (a₀ + 1) ^ k_wg + Real.sqrt 2 * Kw * C_φs * (a₀ + 1) ^ k_wg +
        Real.sqrt 2 * Kw * C_proj * (a₀ + 1) ^ k_wg + 2 * Kw ^ 2 * C_φs * (a₀ + 1) ^ k_wg := by
      have h34 := hψs_dot_bd.trans (add_le_add h3 h4)
      have htot := add_le_add (add_le_add h1 h2) h34
      linarith only [htot]
    exact hsum.trans_eq (by dsimp only [C_wg]; ring)
  exact ⟨δ, φ_s_dom, ψ_s_phys, hδ, hδ_le, hφ_s_cd, hψ_s_cd, hφ_s_at_β₀, hψ_s_at_β₀, hpt, hwg_final⟩

/-- Construct the real `C¹` section `V_re t = (1/2) • (Pi_s_dom t φS₀ + dom0StarL (Pi_s_dom t φS₀))`
in a minimal context to avoid kernel `whnf` bloat inside family theorems. -/
private lemma real_section_C1 {a₀ β₀ δ_p : ℝ} (ha₀ : 0 < a₀)
    {Pi_s_dom : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀}
    {φS₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
    {ψS₀ : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ}
    (hPs_cd : ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ_p))
    (hPs_at_β₀ : ∀ g, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψS₀ g • (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hψS₀_1 : ψS₀ (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) = 1)
    (hφS₀_star : star (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) = φS₀) :
    ∃ V_re : ℝ → dom0Submodule ha₀,
      V_re = (fun t => (1 / 2 : ℝ) • (Pi_s_dom t (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) +
        dom0StarL ha₀ (Pi_s_dom t (φS₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))))) ∧
      ContDiffOn ℝ 1 V_re (ball β₀ δ_p) ∧
      (∀ t, dom0StarL ha₀ (V_re t) = V_re t) ∧
      V_re β₀ = dom0OfDom ha₀ φS₀ := by
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  obtain ⟨V_re, hVre_def⟩ : ∃ f : ℝ → dom0Submodule ha₀,
      f = fun t => (1 / 2 : ℝ) • (Pi_s_dom t (φS₀ : H₀) + dom0StarL ha₀ (Pi_s_dom t (φS₀ : H₀))) := ⟨_, rfl⟩
  have hVsec_cd : ContDiffOn ℝ 1 (fun t => Pi_s_dom t (φS₀ : H₀)) (ball β₀ δ_p) :=
    contDiffOn_apply_clm (φS₀ : H₀) hPs_cd
  have hVre_cd : ContDiffOn ℝ 1 V_re (ball β₀ δ_p) := by
    rw [hVre_def]
    exact (hVsec_cd.add (contDiffOn_real_clm_map (dom0StarL ha₀) hVsec_cd)).const_smul (1 / 2 : ℝ)
  have hVre_star : ∀ t, dom0StarL ha₀ (V_re t) = V_re t := fun t => by
    rw [hVre_def]; simp only [map_smul, map_add, dom0StarL_dom0StarL]; rw [add_comm]
  have hVre_at_β₀ : V_re β₀ = dom0OfDom ha₀ φS₀ := by
    have hPi0 : Pi_s_dom β₀ (φS₀ : H₀) = dom0OfDom ha₀ φS₀ :=
      dom0Incl_injective ha₀ (by rw [hPs_at_β₀, hψS₀_1, one_smul, dom0Incl_dom0OfDom])
    have hst0 : dom0StarL ha₀ (dom0OfDom ha₀ φS₀) = dom0OfDom ha₀ φS₀ :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom, hφS₀_star])
    rw [hVre_def]; simp only [hPi0, hst0, ← two_smul ℝ, smul_smul]; norm_num
  exact ⟨V_re, hVre_def, hVre_cd, hVre_star, hVre_at_β₀⟩

set_option maxHeartbeats 3600000 in
/-- **Lemma `weakgaugev4:theorem`** (`paper.txt` lines 15926–16081) for the constructed family
(`ColdFamily K K'`):
At every sufficiently large base parameter `β₀`, on a local open ball `ball β₀ δ`:
1. The actual real weak column `φ_s_dom : ℝ → 𝒟₀` is `ContDiffOn ℝ 1`, real
   (`dom0StarL ha₀ (φ_s_dom t) = φ_s_dom t`), solves `L_dom t (φ_s_dom t) = (actualLamS t) • φ_s_dom t`,
   has exact moving Gaussian Hilbert unit norm
   `∫_{Ioi 0} (‖ouRep (φ_s_dom t).1 x‖² + ‖ouRep (φ_s_dom t).2 x‖²) * gw (refA t) x = 1`,
   and has continuous sign `0 < (inner ℂ V₀.1 (φ_s_dom t).1 + inner ℂ V₀.2 (φ_s_dom t).2).re`.
2. Its physical dual row `ψ_s_phys : ℝ → H₀ →L[ℂ] ℂ` is `ContDiffOn ℝ 1` on `ball β₀ δ`, satisfies
   `ψ_s_phys t (dom0Incl ha₀ (Pi_s_dom t g)) = ψ_s_phys t g` and `ψ_s_phys t (dom0Incl ha₀ (φ_s_dom t)) = 1`,
   and agrees with the base rank-1 Riesz row `dom0Incl ha₀ (Pi_s_dom β₀ g) = ψ_s_phys β₀ g • dom0Incl ha₀ (φ_s_dom β₀)`.
3. **Equation `weakgaugev4:bounds`**:
   `‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ + ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ + ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg`.
4. Also exports the companion amplitude column `φ_amp_dom`, row `ℓ_amp`, and Riesz projections
   `Pi_s_dom, Pi_amp_dom` on the same ball `ball β₀ δ` for downstream Track W theorems. -/
theorem weakgaugev4_theorem_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_wg C_proj C_row C_col Kw KN N_D : ℝ) (k_wg k_proj k_row k_col : ℕ),
      0 ≤ C_wg ∧ 0 ≤ C_proj ∧ 0 ≤ C_row ∧ 0 ≤ C_col ∧ 0 ≤ Kw ∧ 0 ≤ KN ∧ 0 ≤ N_D ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile) (δ : ℝ)
          (Pi_s_dom Pi_amp_dom : ℝ →
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀)
          (φ_s_dom φ_amp_dom : ℝ → dom0Submodule ha₀)
          (ψ_s_phys : ℝ →
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
          (lamS₀ lamA₀ : ℝ)
          (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
          0 < δ ∧ 800 ≤ a₀ ∧
          Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
          Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
          (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
          Continuous Pr₀.E ∧ Continuous Pr₀.F ∧ 0 < Pr₀.μ ∧ Pr₀.μ ≤ 1 ∧
          lamS₀ < 0 ∧ |lamS₀| ≤ 1 ∧ 0 < lamA₀ ∧ |lamA₀| ≤ 1 ∧ lamS₀ ≠ lamA₀ ∧
          actualLamS K K' ν β₀ = lamS₀ ∧ actualLamA K K' ν N₀ β₀ = lamA₀ ∧
          -- Base normalized columns (`φS₀` in Hilbert unit norm, `φA₀` core-normalized)
          coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) ∧
          ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 ∧ star (φS₀ : H₀) = φS₀ ∧
          formNormSq ha₀ (φS₀ : H₀).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 ∧
          formNormSq ha₀ (φS₀ : H₀).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 ∧
          coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) ∧
          ouRep ha₀ (φA₀ : H₀).1 0 = 1 ∧ star (φA₀ : H₀) = φA₀ ∧
          -- Biorthogonality and static bounds
          ψ_s_phys β₀ (φS₀ : H₀) = 1 ∧ ψ_s_phys β₀ (φA₀ : H₀) = 0 ∧
          ψA₀ (φS₀ : H₀) = 0 ∧ ψA₀ (φA₀ : H₀) = 1 ∧
          ‖ψ_s_phys β₀‖ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 ∧
          ‖ψA₀‖ ≤ KN * (a₀ + 1) ^ 19 ∧ ‖(φA₀ : H₀)‖ ≤ KN * (a₀ + 1) ^ 2 ∧
          -- `C¹` regularity on `ball β₀ δ`
          ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (ball β₀ δ) ∧
          ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ) ∧
          ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ) ∧
          (∀ t ∈ ball β₀ δ, HasDerivAt L_dom (physOpDomDeriv K K' ν ha₀ t) t) ∧
          ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 φ_s_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 ψ_s_phys (ball β₀ δ) ∧
          ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ) ∧
          -- Pointwise spectral, real, moving-Gaussian-norm, continuous-sign, and dual-row properties on `ball β₀ δ`
          (∀ t ∈ ball β₀ δ,
            dom0StarL ha₀ (φ_s_dom t) = φ_s_dom t ∧
            L_dom t (φ_s_dom t) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_dom t) ∧
            Pi_s_dom t (dom0Incl ha₀ (φ_s_dom t)) = φ_s_dom t ∧
            (∫ x in Ioi (0 : ℝ),
              (‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 +
                ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2) *
                gw (ProfileC1.refA K K' ν t) x) = 1 ∧
            0 < (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (φ_s_dom t)).1 +
              inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (φ_s_dom t)).2).re ∧
            (∀ g, ψ_s_phys t (dom0Incl ha₀ (Pi_s_dom t g)) = ψ_s_phys t g) ∧
            ψ_s_phys t (dom0Incl ha₀ (φ_s_dom t)) = 1 ∧
            L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
            dom0EvalU0 ha₀ (φ_amp_dom t) = 1 ∧
            (∀ g, dom0Incl ha₀ (Pi_s_dom t g) = ψ_s_phys t g • dom0Incl ha₀ (φ_s_dom t)) ∧
            (∀ g, dom0Incl ha₀ (Pi_amp_dom t g) = ℓ_amp t g • dom0Incl ha₀ (φ_amp_dom t))) ∧
          -- Base-point identifications
          φ_s_dom β₀ = dom0OfDom ha₀ φS₀ ∧
          φ_amp_dom β₀ = dom0OfDom ha₀ φA₀ ∧
          ℓ_amp β₀ = ψA₀ ∧
          (∀ g, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψ_s_phys β₀ g • (φS₀ : H₀)) ∧
          (∀ g, dom0Incl ha₀ (Pi_amp_dom β₀ g) = ψA₀ g • (φA₀ : H₀)) ∧
          -- Equation `weakgaugev4:bounds` + companion projection/amplitude derivative bounds
          ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ +
            ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ +
            ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg ∧
          ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col ∧
          ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
            ψ_s_phys β₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamS₀ : ℂ) * ψ_s_phys β₀ (U : H₀)) ∧
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
            ψA₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨C_proj, C_row, C_col, Kw, KN, N_D, k_proj, k_row, k_col,
    hCproj0, hCrow0, hCcol0, hKw0, hKN0, hND0, β_p, hp⟩ :=
    central_proj_deriv_family hF hν1 hν2 hN₀
  obtain ⟨K_h, C_h, _, N_D_h, _, _, _, _, _, hCh0, _, hNDh0, _, _, _, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨A_geom, _, hA_geom⟩ := pocket_cluster_geometry hν1 hν2 (N₀ := N₀)
    (by linarith only [hN₀, four_le_pocketN0]) hρ0
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  -- Assemble polynomial constants `C_wg, k_wg` from `C_proj, Kw, N_D`
  obtain ⟨C_n2, hCn2⟩ : ∃ x : ℝ, x = 4 * C_proj + 5 * (8 * N_D ^ 2 + 2) := ⟨_, rfl⟩
  obtain ⟨k_n2, hkn2⟩ : ∃ k : ℕ, k = max k_proj 34 := ⟨_, rfl⟩
  obtain ⟨C_φs, hCφs⟩ : ∃ x : ℝ, x = C_n2 / 2 + C_proj := ⟨_, rfl⟩
  obtain ⟨k_φs, hkφs⟩ : ∃ k : ℕ, k = max k_n2 k_proj := ⟨_, rfl⟩
  obtain ⟨C_wg, hCwg⟩ : ∃ x : ℝ, x =
      C_φs + Real.sqrt 2 * Kw * C_φs + Real.sqrt 2 * Kw * C_proj +
        2 * Kw ^ 2 * C_φs := ⟨_, rfl⟩
  obtain ⟨k_wg, hkwg⟩ : ∃ k : ℕ, k =
      max (max k_φs (18 + k_φs)) (max (18 + k_proj) (36 + k_φs)) := ⟨_, rfl⟩
  have hCn2_0 : 0 ≤ C_n2 := by rw [hCn2]; positivity
  have hCφs_0 : 0 ≤ C_φs := by rw [hCφs]; positivity
  have hCwg_0 : 0 ≤ C_wg := by rw [hCwg]; positivity
  set β_lo : ℝ := max (max β_hot β_pk) (max (max β_asm β_core) (Real.exp (max A_geom 800)))
  refine ⟨C_wg, C_proj, C_row, C_col, Kw, KN, N_D, k_wg, k_proj, k_row, k_col,
    hCwg_0, hCproj0, hCrow0, hCcol0, hKw0, hKN0, hND0, max β_p (β_lo + 1), fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨hβ_p, hβ_lo1⟩ := hβ₀
  have hβ_lo : β_lo < β₀ := by linarith only [hβ_lo1]
  have hβ_hot_lt : β_hot < β₀ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hβ_lo
  have hβ_pk_lt : β_pk < β₀ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hβ_lo
  have hβ_asm_lt : β_asm < β₀ :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hβ_lo
  have hβ_geom_lt : max β_pk (max β_core (Real.exp (max A_geom 800))) < β₀ :=
    max_lt hβ_pk_lt (max_lt
      (lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hβ_lo)
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβ_lo))
  obtain ⟨ha₀, Pr₀, δ_p, Pi_s_dom, Pi_amp_dom, φ_amp_dom, lamS₀, lamA₀, φS_p, φA₀, ψS_p, ψA₀,
    hδ_p, ha800, hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, hPμ₀_pos, hPr₀μ1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφSp_eig, hφSp_n, hφSp_star, hφSp_f1, hφSp_f2, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψSp_1, hψSp_A, hψA₀_S, hψA₀_1, hψSp_n, hψA₀_n, hφA₀_n,
    hA_cd_p, hlamS_cd_p, hlamA_cd_p, hOp_d_p, hPs_cd_p, hPa_cd_p, hφa_cd_p, hℓ_cd_p,
    hball_p, hPs_at_β₀, hPa_at_β₀, hφa_at_β₀, hℓ_at_β₀,
    hderiv_Ps, hderiv_Pa, hcol_bd, hderiv_ℓ, hψSp_eig, hψA₀_eig⟩ := hp β₀ hβ_p
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  -- Rescale `φS_p` (`Prod` norm 1) to Hilbert unit norm `φS₀` (`‖φS₀.1‖² + ‖φS₀.2‖² = 1`)
  let n₀ : ℝ := Real.sqrt (‖(φS_p : H₀).1‖ ^ 2 + ‖(φS_p : H₀).2‖ ^ 2)
  have hn₀_lo : 1 ≤ n₀ := by
    have hsq : 1 ≤ ‖(φS_p : H₀).1‖ ^ 2 + ‖(φS_p : H₀).2‖ ^ 2 := by
      have hm : max ‖(φS_p : H₀).1‖ ‖(φS_p : H₀).2‖ = 1 := by rw [← Prod.norm_def]; exact hφSp_n
      rcases max_choice ‖(φS_p : H₀).1‖ ‖(φS_p : H₀).2‖ with h | h
      · rw [h] at hm; nlinarith only [hm, sq_nonneg ‖(φS_p : H₀).2‖]
      · rw [h] at hm; nlinarith only [hm, sq_nonneg ‖(φS_p : H₀).1‖]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ n₀ := Real.sqrt_le_sqrt hsq
  have hn₀_hi : n₀ ≤ Real.sqrt 2 := by
    have h1 : ‖(φS_p : H₀).1‖ ≤ 1 := (le_max_left _ _).trans (by rw [← Prod.norm_def, hφSp_n])
    have h2 : ‖(φS_p : H₀).2‖ ≤ 1 := (le_max_right _ _).trans (by rw [← Prod.norm_def, hφSp_n])
    exact Real.sqrt_le_sqrt (by nlinarith only [h1, h2, norm_nonneg (φS_p : H₀).1, norm_nonneg (φS_p : H₀).2])
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le zero_lt_one hn₀_lo
  have hn₀c : (n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀_pos.ne'
  let φS₀ : (ouDomain ha₀).prod (ouDomain ha₀) := (n₀ : ℂ)⁻¹ • φS_p
  let ψS₀ : H₀ →L[ℂ] ℂ := (n₀ : ℂ) • ψS_p
  have hφS₀_eig : coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φS₀ =
      (lamS₀ : ℂ) • (φS₀ : H₀) := by
    show coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) ((n₀ : ℂ)⁻¹ • φS_p) = _
    rw [map_smul]; change (n₀ : ℂ)⁻¹ • coupledOp _ _ _ _ _ _ _ φS_p = _
    rw [hφSp_eig, smul_comm]; rfl
  have hφS₀_hilb : ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 := by
    have h1 : ‖(φS₀ : H₀).1‖ ^ 2 = n₀⁻¹ ^ 2 * ‖(φS_p : H₀).1‖ ^ 2 := by
      change ‖(n₀ : ℂ)⁻¹ • (φS_p : H₀).1‖ ^ 2 = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos, mul_pow]
    have h2 : ‖(φS₀ : H₀).2‖ ^ 2 = n₀⁻¹ ^ 2 * ‖(φS_p : H₀).2‖ ^ 2 := by
      change ‖(n₀ : ℂ)⁻¹ • (φS_p : H₀).2‖ ^ 2 = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos, mul_pow]
    rw [h1, h2, ← mul_add, ← Real.sq_sqrt (show 0 ≤ ‖(φS_p : H₀).1‖ ^ 2 + ‖(φS_p : H₀).2‖ ^ 2 by positivity)]
    change n₀⁻¹ ^ 2 * n₀ ^ 2 = 1; field_simp [hn₀_pos.ne']
  have hφS₀_nle1 : ‖(φS₀ : H₀)‖ ≤ 1 := by
    change ‖(n₀ : ℂ)⁻¹ • (φS_p : H₀)‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos, hφSp_n, mul_one]
    exact inv_le_one_of_one_le₀ hn₀_lo
  have hφS₀_star : star (φS₀ : H₀) = φS₀ := by
    change star ((n₀ : ℂ)⁻¹ • (φS_p : H₀)) = (n₀ : ℂ)⁻¹ • (φS_p : H₀)
    rw [Prod_Lp_star_smul, hφSp_star, map_inv₀, Complex.conj_ofReal]
  have hφS₀_f1 : formNormSq ha₀ (φS₀ : H₀).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 := by
    change formNormSq ha₀ ((n₀ : ℂ)⁻¹ • (φS_p : H₀).1) ≤ _
    rw [CentralSp.formNormSq_smul ha₀, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos]
    have hinv : n₀⁻¹ ^ 2 ≤ 1 := by nlinarith only [inv_le_one_of_one_le₀ hn₀_lo, inv_nonneg.mpr hn₀_pos.le]
    exact (mul_le_of_le_one_left (formNormSq_nonneg' ha₀ _) hinv).trans hφSp_f1
  have hφS₀_f2 : formNormSq ha₀ (φS₀ : H₀).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 := by
    change formNormSq ha₀ ((n₀ : ℂ)⁻¹ • (φS_p : H₀).2) ≤ _
    rw [CentralSp.formNormSq_smul ha₀, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos]
    have hinv : n₀⁻¹ ^ 2 ≤ 1 := by nlinarith only [inv_le_one_of_one_le₀ hn₀_lo, inv_nonneg.mpr hn₀_pos.le]
    exact (mul_le_of_le_one_left (formNormSq_nonneg' ha₀ _) hinv).trans hφSp_f2
  have hψS₀_1 : ψS₀ (φS₀ : H₀) = 1 := by
    change (n₀ : ℂ) * ψS_p ((n₀ : ℂ)⁻¹ • (φS_p : H₀)) = 1
    rw [map_smul, smul_eq_mul, hψSp_1, mul_one, mul_inv_cancel₀ hn₀c]
  have hψS₀_A : ψS₀ (φA₀ : H₀) = 0 := by
    change (n₀ : ℂ) * ψS_p (φA₀ : H₀) = 0; rw [hψSp_A, mul_zero]
  have hψA₀_S' : ψA₀ (φS₀ : H₀) = 0 := by
    change ψA₀ ((n₀ : ℂ)⁻¹ • (φS_p : H₀)) = 0; rw [map_smul, hψA₀_S, smul_zero]
  have hψS₀_eig : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
      ψS₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) U) =
        (lamS₀ : ℂ) * ψS₀ (U : H₀) := fun U => by
    change (n₀ : ℂ) * ψS_p (coupledLin _ _ _ _ _ _ _ U) = (lamS₀ : ℂ) * ((n₀ : ℂ) * ψS_p (U : H₀))
    rw [hψSp_eig U]; ring
  have hψS₀_n : ‖ψS₀‖ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 := by
    change ‖(n₀ : ℂ) • ψS_p‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos]
    calc n₀ * ‖ψS_p‖ ≤ Real.sqrt 2 * (Kw * (a₀ + 1) ^ 18) :=
          mul_le_mul hn₀_hi hψSp_n (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 := by ring
  have hPs_at_β₀' : ∀ g : H₀, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψS₀ g • (φS₀ : H₀) := fun g => by
    rw [hPs_at_β₀ g]
    change ψS_p g • (φS_p : H₀) = ((n₀ : ℂ) * ψS_p g) • ((n₀ : ℂ)⁻¹ • (φS_p : H₀))
    rw [smul_smul, mul_assoc, mul_comm (ψS_p g), ← mul_assoc, mul_inv_cancel₀ hn₀c, one_mul]
  -- Construct real `C¹` section `V_re t = (1/2) • (Pi_s_dom t φS₀ + dom0StarL ha₀ (Pi_s_dom t φS₀))`
  obtain ⟨V_re, hVre_def, hVre_cd, hVre_star, hVre_at_β₀⟩ :=
    real_section_C1 ha₀ hPs_cd_p hPs_at_β₀' hψS₀_1 hφS₀_star
  have hVre_eig : ∀ t ∈ ball β₀ δ_p, L_dom t (V_re t) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (V_re t) := by
    intro t ht
    have h1 : L_dom t (Pi_s_dom t (φS₀ : H₀)) =
        (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (Pi_s_dom t (φS₀ : H₀)) := (hball_p t ht).2.1 (φS₀ : H₀)
    have h2 : L_dom t (dom0StarL ha₀ (Pi_s_dom t (φS₀ : H₀))) =
        (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (dom0StarL ha₀ (Pi_s_dom t (φS₀ : H₀))) := by
      rw [physOpDom_dom0StarL, h1, Prod_Lp_star_smul, Complex.conj_ofReal, dom0Incl_dom0StarL]
    rw [hVre_def]
    simp only [(L_dom t).map_smul_of_tower, map_add, h1, h2, (dom0Incl ha₀).map_smul_of_tower,
      smul_add, smul_comm (1 / 2 : ℝ)]
  -- Uniform polynomial envelope for `V_re` on `ball β₀ δ₁`
  obtain ⟨δ₁, C_env, hδ₁, hδ₁_le, hCenv0, ha_rng, hVre_env⟩ :=
    weak_section_poly_envelope hν1 hν2 hN₀ hδ_p ha800 hCh0 hNDh0
      hβ_hot_lt hβ_geom_lt hβ_asm_lt hPE₀ hPμ₀ hPF₀ hA_cd_p
      hVre_cd.continuousOn (by rw [hVre_at_β₀, dom0Incl_dom0OfDom]; exact hφS₀_nle1)
      hVre_eig (fun t ht => (hball_p t ht).2.2.1) (fun t ht => (hball_p t ht).2.2.2.1)
      (fun t ht => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hER⟩ := hasm t ht
        exact hER)
      (fun t ht => by
        obtain ⟨ha, Pr, R, Ps, lamS, _, φS, _, _, hPE, hPμ, hPF, hEc, hFc, ha800', hPs0, hDir, HR,
          _, hlamS_le1, _, hφS_eig, hφS_n, hφS_st, hPis, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hφS_f1, hφS_f2, _, _, hxh1, hxh2, hS_pt, _, _, _, _, _, _, _, _, _⟩ := hhot t ht
        exact ⟨ha, Pr, R, Ps, lamS, φS, hPE, hPμ, hPF, hEc, hFc, ha800', hPs0,
          by linarith only [P_large hDir.ha hDir.hPa.1], HR, hlamS_le1, hφS_eig, hφS_n, hφS_st,
          hPis, hφS_f1, hφS_f2, hxh1, hxh2,
          fun x hx => let p := hS_pt x hx; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.2⟩⟩)
      (fun t ht => by
        have ht_pk : β_pk ≤ t := (le_max_left _ _).trans ht
        have ht_core : β_core ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
        have ht_exp : Real.exp (max A_geom 800) ≤ t :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans ht
        obtain ⟨ha, Pr, R, _, lamS_pk, lamA_pk, hPE, hPμ, hPF, _, _, HR, hlamS_ex, _, _, hSs, _,
          hdistS, honlyS, _, habsA, _, _, _, _, _, _, _, honly2⟩ := hpk t ht_pk
        have ha_ge : max A_geom 800 ≤ (mZero K K' t ν).2.2.2.1 :=
          ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) ht_exp)).mpr ht_exp).trans
            (hcore t ht_core ν hνI).2.1
        have hgeom := (hA_geom _ ((le_max_left _ _).trans ha_ge)).2.2
        exact ⟨ha, Pr, R, lamS_pk, lamA_pk, hPE, hPμ, hPF, HR, hlamS_ex, hSs, hdistS, honlyS,
          habsA, hgeom, fun w μ hw heq hd => honly2 w μ hw heq (by rwa [dist_zero_right] at hd)⟩)
  have hsub₁ : ball β₀ δ₁ ⊆ ball β₀ δ_p := Metric.ball_subset_ball hδ₁_le
  have hβ_pos : 0 < β₀ := by
    have h1 : 0 < Real.exp (max A_geom 800) := Real.exp_pos _
    have h2 : Real.exp (max A_geom 800) < β₀ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβ_lo
    linarith only [h1, h2]
  have hda_bd : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 10 := by
    obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
    exact abs_le.mpr ⟨by linarith only [hvel.1], by linarith only [hvel.2.1]⟩
  obtain ⟨δ, φ_s_dom, ψ_s_phys, hδ, hδ_le, hφ_s_cd, hψ_s_cd, hφ_s_at_β₀, hψ_s_at_β₀, hpt_s, hwg_raw⟩ :=
    weakgaugev4_at_base ha₀ ha800 hβ_pos hδ₁ hCenv0 hCproj0 hKw0 hND0
      (hA_cd_p.mono hsub₁) rfl ha_rng hda_bd
      (hPs_cd_p.mono hsub₁) (fun t ht g => (hball_p t (hsub₁ ht)).1 g)
      (fun t ht w hw => (hball_p t (hsub₁ ht)).2.2.1 w hw) hPs_at_β₀' hderiv_Ps
      hφS₀_hilb hφS₀_nle1 hφS₀_f1 hφS₀_f2 hψS₀_n
      hVre_def (hVre_cd.mono hsub₁) hVre_star hVre_at_β₀ (fun t ht => hVre_eig t (hsub₁ ht)) hVre_env
  have hsub_p' : ball β₀ δ ⊆ ball β₀ δ_p := (Metric.ball_subset_ball hδ_le).trans hsub₁
  have hpt_ball : ∀ t ∈ ball β₀ δ,
      dom0StarL ha₀ (φ_s_dom t) = φ_s_dom t ∧
      L_dom t (φ_s_dom t) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_dom t) ∧
      Pi_s_dom t (dom0Incl ha₀ (φ_s_dom t)) = φ_s_dom t ∧
      (∫ x in Ioi (0 : ℝ),
        (‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).1 x‖ ^ 2 +
          ‖ouRep ha₀ (dom0Incl ha₀ (φ_s_dom t)).2 x‖ ^ 2) *
          gw (ProfileC1.refA K K' ν t) x) = 1 ∧
      0 < (inner ℂ (φS₀ : H₀).1 (dom0Incl ha₀ (φ_s_dom t)).1 +
        inner ℂ (φS₀ : H₀).2 (dom0Incl ha₀ (φ_s_dom t)).2).re ∧
      (∀ g, ψ_s_phys t (dom0Incl ha₀ (Pi_s_dom t g)) = ψ_s_phys t g) ∧
      ψ_s_phys t (dom0Incl ha₀ (φ_s_dom t)) = 1 ∧
      L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
      dom0EvalU0 ha₀ (φ_amp_dom t) = 1 ∧
      (∀ g, dom0Incl ha₀ (Pi_s_dom t g) = ψ_s_phys t g • dom0Incl ha₀ (φ_s_dom t)) ∧
      (∀ g, dom0Incl ha₀ (Pi_amp_dom t g) = ((dom0EvalU0 ha₀).comp (Pi_amp_dom t)) g • dom0Incl ha₀ (φ_amp_dom t)) := fun t ht => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpt_s t ht
    obtain ⟨_, _, _, hfrS, hPa_id, _, hPa_fix, hfrA, hφa_eig, hφa_u0⟩ := hball_p t (hsub_p' ht)
    have hPs_rk1 : ∀ g, dom0Incl ha₀ (Pi_s_dom t g) = ψ_s_phys t g • dom0Incl ha₀ (φ_s_dom t) :=
      rieszP_eq_rank_one hfrS (congrArg (dom0Incl ha₀) h3) h7 h6
    have hPa_φa : Pi_amp_dom t (dom0Incl ha₀ (φ_amp_dom t)) = φ_amp_dom t := hPa_fix _ hφa_eig
    have hℓ_Pa : ∀ g, ((dom0EvalU0 ha₀).comp (Pi_amp_dom t)) (dom0Incl ha₀ (Pi_amp_dom t g)) =
        ((dom0EvalU0 ha₀).comp (Pi_amp_dom t)) g := fun g => by
      change dom0EvalU0 ha₀ (Pi_amp_dom t (dom0Incl ha₀ (Pi_amp_dom t g))) = dom0EvalU0 ha₀ (Pi_amp_dom t g)
      rw [hPa_id g]
    have hℓ_φa : ((dom0EvalU0 ha₀).comp (Pi_amp_dom t)) (dom0Incl ha₀ (φ_amp_dom t)) = 1 := by
      change dom0EvalU0 ha₀ (Pi_amp_dom t (dom0Incl ha₀ (φ_amp_dom t))) = 1
      rw [hPa_φa, hφa_u0]
    have hPa_rk1 : ∀ g, dom0Incl ha₀ (Pi_amp_dom t g) =
        ((dom0EvalU0 ha₀).comp (Pi_amp_dom t)) g • dom0Incl ha₀ (φ_amp_dom t) :=
      rieszP_eq_rank_one hfrA (congrArg (dom0Incl ha₀) hPa_φa) hℓ_φa hℓ_Pa
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hφa_eig, hφa_u0, hPs_rk1, hPa_rk1⟩
  have hwg_final : ‖dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)‖ +
      ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ +
      ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
    simpa only [← hCn2, ← hkn2, ← hCφs, ← hkφs, ← hCwg, ← hkwg] using hwg_raw
  have hψs_at_1 : ψ_s_phys β₀ (φS₀ : H₀) = 1 := by rw [hψ_s_at_β₀]; exact hψS₀_1
  have hψs_at_A : ψ_s_phys β₀ (φA₀ : H₀) = 0 := by rw [hψ_s_at_β₀]; exact hψS₀_A
  have hψs_at_n : ‖ψ_s_phys β₀‖ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 := by rw [hψ_s_at_β₀]; exact hψS₀_n
  have hPs_at_β₀'' : ∀ g, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψ_s_phys β₀ g • (φS₀ : H₀) := fun g => by
    rw [hψ_s_at_β₀]; exact hPs_at_β₀' g
  have hψs_at_eig : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
      ψ_s_phys β₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamS₀ : ℂ) * ψ_s_phys β₀ (U : H₀) := fun U => by
    rw [hψ_s_at_β₀]; exact hψS₀_eig U
  exact ⟨ha₀, Pr₀, δ, Pi_s_dom, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, lamS₀, lamA₀, φS₀, φA₀, ψA₀,
    hδ, ha800, hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, hPμ₀_pos, hPr₀μ1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, hφS₀_f1, hφS₀_f2, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψs_at_1, hψs_at_A, hψA₀_S', hψA₀_1,
    hψs_at_n, hψA₀_n, hφA₀_n,
    hA_cd_p.mono hsub_p', hlamS_cd_p.mono hsub_p', hlamA_cd_p.mono hsub_p',
    fun t ht => hOp_d_p t (hsub_p' ht),
    hPs_cd_p.mono hsub_p', hPa_cd_p.mono hsub_p', hφ_s_cd, hψ_s_cd,
    hφa_cd_p.mono hsub_p', hℓ_cd_p.mono hsub_p',
    hpt_ball, hφ_s_at_β₀, hφa_at_β₀, hℓ_at_β₀,
    hPs_at_β₀'', hPa_at_β₀,
    hwg_final, hderiv_Ps, hderiv_Pa, hcol_bd, hderiv_ℓ,
    hψs_at_eig, hψA₀_eig⟩

end WeakGaugeTheorem

end ThermoBlowup.Wave2
