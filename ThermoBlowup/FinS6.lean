/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 6): `Dyn.VIIB.Need.uc8_family_base_annulus` (N12)

Proves `uc8_family_base_annulus_final : Dyn.VIIB.Need.uc8_family_base_annulus Φ.PF ρ C χ`
(`DynVIIB4b2.lean:113-145`):
1. Smoothness `ContDiffOn ℝ ∞ g (Icc (-1/2) (1/2))` and stretched-exponential annular smallness
   `|g h| + |deriv g h| ≤ P₀ ^ (-(C.H0 + 4))` for `g(h) = S₀.psiFn k (VbaseU_h h) (VbaseV_h h)`,
   proved via a compact-support `C^∞` Hilbert-space lifting lemma `toLpOU_contDiffOn_Ioo`,
   `FinS5a.psi_opNorm_bounds_final`, `FinS1b0.canon_profW_sub_calW_bound`, and
   `CutResidual.annulus_smallness`.
2. Row operator norms `‖S₀.psi k‖ ≤ N(a₀) P₀` (`FinS5a.psi_opNorm_bounds_final`), `Measurable` /
   `MemLp` / polynomial temperature tail `|S₀.chiV i x| ≤ N(a₀) P₀ (1 + x)^3` for `i ∈ selectedModes`
   and `x ≥ C.Xc` (`CentralCore`, `FrameCore`, `FastColumn`, `FastColumnNorms`, `HotProfileFamily`),
   and `MemLp (refFaU/V)` (`steady_profile_family`).
-/
import ThermoBlowup.DynVIIB4b2
import ThermoBlowup.DynPF6
import ThermoBlowup.CutResidual
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.FastColumnNorms
import ThermoBlowup.CentralCore
import ThermoBlowup.FinS5a

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol
open ThermoBlowup.FastCol ThermoBlowup.FrameCol ThermoBlowup.Dyn.PF

/-! ### 1. `C^∞` Hilbert-space lifting of compactly supported smooth 1-parameter families -/

private lemma continuous_curry_right {φ : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry φ)) (t : ℝ) :
    Continuous (φ t) :=
  (h.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl

private lemma memLp_of_cont_supp_Icc {a A B : ℝ} (ha : 0 < a) (_hA : 0 < A) (_hAB : A ≤ B)
    {f : ℝ → ℝ} (hf : Continuous f) (hsupp : ∀ x : ℝ, x ∉ Icc A B → f x = 0) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hbdd : ∀ x : ℝ, |f x| ≤ max M 0 := fun x => by
    by_cases hx : x ∈ Icc A B
    · exact (by simpa [Real.norm_eq_abs] using hM x hx : |f x| ≤ M).trans (le_max_left _ _)
    · rw [hsupp x hx, abs_zero]; exact hM0
  have hmeas : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hI0 : IntegrableOn (Set.indicator (Icc A B) (fun _ : ℝ => (max M 0) ^ 2)) (Ioi (0 : ℝ)) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Icc]
    exact integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_left) isCompact_Icc.measure_lt_top).ne
  unfold ouMeasure
  rw [integrable_withDensity_iff_integrable_smul₀'
    (continuous_ouW a).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hI0.mono' ?_ ?_
  · exact ((continuous_ouW a).measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul
      ((Complex.continuous_ofReal.comp hf).norm.pow 2).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
      ENNReal.toReal_ofReal (ouW_pos a x).le, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    by_cases hx : x ∈ Icc A B
    · rw [Set.indicator_of_mem hx]
      have h1 : f x ^ 2 ≤ (max M 0) ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact hbdd x)
      have h2 : ouW a x ≤ 1 := ouW_le_one' ha.le
      exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (by rw [one_mul]; exact h1)
    · rw [Set.indicator_of_notMem hx, hsupp x hx, zero_pow two_ne_zero, mul_zero]

private lemma norm_toLpOU_le_of_supp_Icc {a A B M : ℝ} (ha : 0 < a) (hA : 0 < A) (hAB : A ≤ B)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ x : ℝ, x ∉ Icc A B → f x = 0)
    (hbd : ∀ x ∈ Icc A B, |f x| ≤ M) :
    ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ≤ M * √(B - A) * Real.exp (-(a * A ^ 2 / 4)) := by
  have hmem := memLp_of_cont_supp_Icc ha hA hAB hf hsupp
  have hsq_eq : ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := by
    have hEq : R10.toLpOU a (fun x => (f x : ℂ)) = hmem.toLp _ :=
      R10.toLpOU_eq_of_memLp hmem
    rw [hEq, norm_toLp_real_gw]
    exact Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (sq_nonneg _) (gw_pos a x).le)
  have hsub : Icc A B ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hA hx.1
  have hint_f : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have h2 : Integrable (fun x => f x ^ 2) (ouMeasure a) :=
      h1.congr (Eventually.of_forall fun x => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    exact (integrableOn_ouW_mul ha h2).congr_fun
      (fun x _ => by dsimp only; rw [ouW_eq_gw, mul_comm]) measurableSet_Ioi
  have hsplit : ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x = ∫ x in Icc A B, f x ^ 2 * gw a x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1; funext x
    by_cases hx : x ∈ Icc A B
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
    · simp [Set.indicator_of_notMem hx, hsupp x hx]
  have hle : ∫ x in Icc A B, f x ^ 2 * gw a x ≤ (M ^ 2 * Real.exp (-(a * A ^ 2 / 2))) * (B - A) := by
    have hpt : ∀ x ∈ Icc A B, f x ^ 2 * gw a x ≤ M ^ 2 * Real.exp (-(a * A ^ 2 / 2)) := by
      intro x hx
      have hf2 : f x ^ 2 ≤ M ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2; rwa [sq_abs] at this
      have hgw : gw a x ≤ Real.exp (-(a * A ^ 2 / 2)) := by
        unfold gw; apply Real.exp_le_exp.mpr
        have hsq : A ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hA.le hx.1 2
        nlinarith only [ha, hsq]
      exact mul_le_mul hf2 hgw (gw_pos a x).le (sq_nonneg M)
    have h1 := setIntegral_mono_on (hint_f.mono_set hsub) (integrableOn_const (by simp))
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hAB, mul_comm] at h1
    exact h1
  have hrhs_sq : (M * √(B - A) * Real.exp (-(a * A ^ 2 / 4))) ^ 2 =
      (M ^ 2 * Real.exp (-(a * A ^ 2 / 2))) * (B - A) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hAB), ← Real.exp_nat_mul]
    have hexp : ((2 : ℕ) : ℝ) * (-(a * A ^ 2 / 4)) = -(a * A ^ 2 / 2) := by push_cast; ring
    rw [hexp]; ring
  have hsq_le : ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ^ 2 ≤
      (M * √(B - A) * Real.exp (-(a * A ^ 2 / 4))) ^ 2 := by
    rw [hsq_eq, hsplit, hrhs_sq]; exact hle
  have h := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

/-- Partial derivative in the first variable of `φ : ℝ → ℝ → ℝ`. -/
private noncomputable def d1Fn (φ : ℝ → ℝ → ℝ) (h x : ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (h, x) (1, 0)

private lemma d1Fn_props {A B : ℝ} {φ : ℝ → ℝ → ℝ}
    (hsm : ContDiff ℝ ∞ (Function.uncurry φ))
    (hsupp : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A B → φ h x = 0) :
    ContDiff ℝ ∞ (Function.uncurry (d1Fn φ)) ∧
    (∀ h x : ℝ, HasDerivAt (fun s => φ s x) (d1Fn φ h x) h) ∧
    (∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A B → d1Fn φ h x = 0) := by
  have hsm' : ContDiff ℝ ∞ (Function.uncurry (d1Fn φ)) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry φ)) :=
      hsm.fderiv_right (m := ∞) (by simp)
    exact h1.clm_apply contDiff_const
  have hhd : ∀ h x : ℝ, HasDerivAt (fun s => φ s x) (d1Fn φ h x) h := fun h x => by
    have hfd : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (h, x)) (h, x) :=
      (hsm.differentiable (by simp) (h, x)).hasFDerivAt
    have hpair : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) h :=
      (hasDerivAt_id h).prodMk (hasDerivAt_const h x)
    exact hfd.comp_hasDerivAt h hpair
  have hsupp' : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A B → d1Fn φ h x = 0 := by
    intro h hh x hx
    rw [← (hhd h x).deriv]
    have hev : (fun s => φ s x) =ᶠ[𝓝 h] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with s hs
      exact hsupp s hs x hx
    rw [hev.deriv_eq, deriv_const]
  exact ⟨hsm', hhd, hsupp'⟩

set_option maxHeartbeats 800000 in
private lemma hasDerivAt_toLpOU_of_supp {a A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hAB : A ≤ B)
    {φ : ℝ → ℝ → ℝ} (hsm : ContDiff ℝ ∞ (Function.uncurry φ))
    (hsupp : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A B → φ h x = 0)
    {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => R10.toLpOU a (fun x => (φ t x : ℂ)))
      (R10.toLpOU a (fun x => (d1Fn φ h x : ℂ))) h := by
  obtain ⟨hsm1, hhd1, hsupp1⟩ := d1Fn_props hsm hsupp
  obtain ⟨hsm2, hhd2, _⟩ := d1Fn_props hsm1 hsupp1
  let δ : ℝ := min (h + 1) (1 - h) / 2
  have hδ0 : 0 < δ := div_pos (lt_min (by linarith [hh.1]) (by linarith [hh.2])) two_pos
  have hIcc_sub : Icc (h - δ) (h + δ) ⊆ Ioo (-1 : ℝ) 1 := by
    intro s hs
    have h1 : δ ≤ (h + 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : δ ≤ (1 - h) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [hs.1, h1, hh.1], by linarith [hs.2, h2, hh.2]⟩
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := Function.uncurry (d1Fn (d1Fn φ))) (s := Icc (h - δ) (h + δ) ×ˢ Icc A B)
    hsm2.continuous.continuousOn
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ s ∈ Icc (h - δ) (h + δ), ∀ x ∈ Icc A B, |d1Fn (d1Fn φ) s x| ≤ M := fun s hs x hx =>
    (by simpa [Real.norm_eq_abs] using hM0 (s, x) ⟨hs, hx⟩ : |d1Fn (d1Fn φ) s x| ≤ M0).trans (le_max_left _ _)
  -- Quadratic Taylor remainder bound `|φ t x - φ h x - (t - h) * d1Fn φ h x| ≤ M * (t - h)^2`
  have hrem_pt : ∀ t ∈ Icc (h - δ) (h + δ), ∀ x : ℝ,
      |φ t x - φ h x - (t - h) * d1Fn φ h x| ≤ M * (t - h) ^ 2 := by
    intro t ht x
    by_cases hx : x ∈ Icc A B
    · let r : ℝ → ℝ := fun s => φ s x - φ h x - (s - h) * d1Fn φ h x
      have hr_d : ∀ s : ℝ, HasDerivAt r (d1Fn φ s x - d1Fn φ h x) s := fun s => by
        have h1 := hhd1 s x
        have h2 := ((hasDerivAt_id s).sub_const h).mul_const (d1Fn φ h x)
        refine ((h1.sub_const (φ h x)).sub h2).congr_deriv ?_; ring
      have hh_mem : h ∈ Icc (h - δ) (h + δ) := ⟨by linarith only [hδ0], by linarith only [hδ0]⟩
      have hd1_lip : ∀ s ∈ Icc (h - δ) (h + δ), |d1Fn φ s x - d1Fn φ h x| ≤ M * |s - h| := fun s hs => by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u => d1Fn φ u x) (f' := fun u => d1Fn (d1Fn φ) u x) (s := Icc (h - δ) (h + δ))
          (C := M) (fun u _ => (hhd2 u x).hasDerivWithinAt)
          (fun u hu => by rw [Real.norm_eq_abs]; exact hM_bd u hu x hx)
          (convex_Icc _ _) hh_mem hs
        simpa [Real.norm_eq_abs] using hmv
      have hseg_sub : uIcc h t ⊆ Icc (h - δ) (h + δ) :=
        uIcc_subset_Icc hh_mem ht
      have hmv_r := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := r) (f' := fun s => d1Fn φ s x - d1Fn φ h x) (s := uIcc h t)
        (C := M * |t - h|) (fun u _ => (hr_d u).hasDerivWithinAt)
        (fun u hu => by
          rw [Real.norm_eq_abs]
          have hu_le : |u - h| ≤ |t - h| := by
            rcases le_total h t with hht | hht
            · rw [uIcc_of_le hht] at hu
              rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith [hht])]
              linarith [hu.2]
            · rw [uIcc_of_ge hht] at hu
              rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith [hht])]
              linarith [hu.1]
          exact (hd1_lip u (hseg_sub hu)).trans (mul_le_mul_of_nonneg_left hu_le hM_nn))
        (convex_uIcc h t) left_mem_uIcc right_mem_uIcc
      have hr0 : r h = 0 := by simp [r]
      rw [hr0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmv_r
      exact hmv_r
    · rw [hsupp t (hIcc_sub ht) x hx, hsupp h hh x hx, hsupp1 h hh x hx]
      simp [mul_nonneg hM_nn (sq_nonneg _)]
  -- Convert pointwise quadratic remainder to `HSpace a` norm `o(|t - h|)`
  have hmem_at : ∀ t ∈ Ioo (-1 : ℝ) 1, MemLp (fun x => (φ t x : ℂ)) 2 (ouMeasure a) := fun t ht =>
    memLp_of_cont_supp_Icc ha hA hAB (continuous_curry_right hsm.continuous t) (hsupp t ht)
  have hmem_d : MemLp (fun x => (d1Fn φ h x : ℂ)) 2 (ouMeasure a) :=
    memLp_of_cont_supp_Icc ha hA hAB (continuous_curry_right hsm1.continuous h) (hsupp1 h hh)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K : ℝ := M * √(B - A) * Real.exp (-(a * A ^ 2 / 4)) + 1
  have hK0 : 0 < K := by positivity
  refine ⟨min δ (ε / K), lt_min hδ0 (by positivity), fun t ht hdist => ?_⟩
  have hth_ne : t - h ≠ 0 := sub_ne_zero.mpr (by simpa using ht)
  have hdist_lt_δ : |t - h| < δ := by
    rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_lt_ε : |t - h| < ε / K := by
    rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_right _ _)
  have ht_Icc : t ∈ Icc (h - δ) (h + δ) := by
    have := abs_le.mp hdist_lt_δ.le; exact ⟨by linarith, by linarith⟩
  have hrem_f : ∀ x, ((φ t x - φ h x - (t - h) * d1Fn φ h x : ℝ) : ℂ) =
      (φ t x : ℂ) - (φ h x : ℂ) - ((t - h : ℝ) : ℂ) * (d1Fn φ h x : ℂ) := fun x => by push_cast; ring
  have hrem_c : Continuous (fun x => φ t x - φ h x - (t - h) * d1Fn φ h x) :=
    ((continuous_curry_right hsm.continuous t).sub (continuous_curry_right hsm.continuous h)).sub
      (continuous_const.mul (continuous_curry_right hsm1.continuous h))
  have hrem_eq : R10.toLpOU a (fun x => (φ t x : ℂ)) - R10.toLpOU a (fun x => (φ h x : ℂ)) -
      (t - h) • R10.toLpOU a (fun x => (d1Fn φ h x : ℂ)) =
      R10.toLpOU a (fun x => ((φ t x - φ h x - (t - h) * d1Fn φ h x : ℝ) : ℂ)) := by
    have hm_t := hmem_at t (hIcc_sub ht_Icc)
    have hm_h := hmem_at h hh
    have hm_r := memLp_of_cont_supp_Icc ha hA hAB hrem_c (fun x hx => by
      rw [hsupp t (hIcc_sub ht_Icc) x hx, hsupp h hh x hx, hsupp1 h hh x hx]; ring)
    refine Lp.ext ?_
    filter_upwards [R10.toLpOU_coeFn_of_memLp hm_t, R10.toLpOU_coeFn_of_memLp hm_h,
      R10.toLpOU_coeFn_of_memLp hmem_d, R10.toLpOU_coeFn_of_memLp hm_r,
      Lp.coeFn_sub (R10.toLpOU a (fun x => (φ t x : ℂ)) - R10.toLpOU a (fun x => (φ h x : ℂ)))
        ((t - h) • R10.toLpOU a (fun x => (d1Fn φ h x : ℂ))),
      Lp.coeFn_sub (R10.toLpOU a (fun x => (φ t x : ℂ))) (R10.toLpOU a (fun x => (φ h x : ℂ))),
      Lp.coeFn_smul (t - h) (R10.toLpOU a (fun x => (d1Fn φ h x : ℂ)))]
      with x e1 e2 e3 e4 e5 e6 e7
    rw [e5, Pi.sub_apply, e6, Pi.sub_apply, e7, Pi.smul_apply, e1, e2, e3, e4,
      Complex.real_smul, hrem_f x]
  have hnorm_rem := norm_toLpOU_le_of_supp_Icc ha hA hAB (mul_nonneg hM_nn (sq_nonneg (t - h)))
    hrem_c (fun x hx => by rw [hsupp t (hIcc_sub ht_Icc) x hx, hsupp h hh x hx, hsupp1 h hh x hx]; ring)
    (fun x _ => hrem_pt t ht_Icc x)
  rw [dist_eq_norm, slope_def_module]
  have hsl_eq : (t - h)⁻¹ • (R10.toLpOU a (fun x => (φ t x : ℂ)) - R10.toLpOU a (fun x => (φ h x : ℂ))) -
      R10.toLpOU a (fun x => (d1Fn φ h x : ℂ)) =
      (t - h)⁻¹ • (R10.toLpOU a (fun x => (φ t x : ℂ)) - R10.toLpOU a (fun x => (φ h x : ℂ)) -
        (t - h) • R10.toLpOU a (fun x => (d1Fn φ h x : ℂ))) := by
    symm; rw [smul_sub, inv_smul_smul₀ hth_ne]
  rw [hsl_eq, hrem_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have hle1 : |t - h|⁻¹ * ‖R10.toLpOU a (fun x => ((φ t x - φ h x - (t - h) * d1Fn φ h x : ℝ) : ℂ))‖ ≤
      K * |t - h| := by
    calc |t - h|⁻¹ * _
        ≤ |t - h|⁻¹ * (M * (t - h) ^ 2 * √(B - A) * Real.exp (-(a * A ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left hnorm_rem (inv_nonneg.mpr (abs_nonneg _))
      _ = M * √(B - A) * Real.exp (-(a * A ^ 2 / 4)) * |t - h| := by
          rw [← sq_abs (t - h)]; field_simp [abs_ne_zero.mpr hth_ne]
      _ ≤ K * |t - h| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
  have hlt : K * |t - h| < ε := (lt_div_iff₀' hK0).mp hdist_lt_ε
  exact lt_of_le_of_lt hle1 hlt

/-- **Smoothness of `h ↦ toLpOU a (φ h)` on `Ioo (-1) 1`** for any jointly `C^∞` family `φ h x`
supported in `[A, B] ⊆ (0, ∞)` for `h ∈ (-1, 1)`. -/
private lemma toLpOU_contDiffOn_Ioo {a A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hAB : A ≤ B) :
    ∀ (n : ℕ) (φ : ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ (Function.uncurry φ) →
      (∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A B → φ h x = 0) →
      ContDiffOn ℝ n (fun h => R10.toLpOU a (fun x => (φ h x : ℂ))) (Ioo (-1) 1) := by
  intro n
  induction n with
  | zero =>
    intro φ hsm hsupp
    rw [Nat.cast_zero, contDiffOn_zero]
    exact DifferentiableOn.continuousOn fun h hh =>
      (hasDerivAt_toLpOU_of_supp ha hA hAB hsm hsupp hh).differentiableAt.differentiableWithinAt
  | succ n ih =>
    intro φ hsm hsupp
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun h hh =>
        (hasDerivAt_toLpOU_of_supp ha hA hAB hsm hsupp hh).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    obtain ⟨hsm1, _, hsupp1⟩ := d1Fn_props hsm hsupp
    refine (ih (d1Fn φ) hsm1 hsupp1).congr fun h hh => ?_
    exact (hasDerivAt_toLpOU_of_supp ha hA hAB hsm hsupp hh).hasDerivWithinAt.derivWithin
      (isOpen_Ioo.uniqueDiffOn h hh)

/-! ### 2. Main theorem: `uc8_family_base_annulus_final` (N12) -/

set_option maxHeartbeats 2400000 in
/-- **Track S Item S-f (`Dyn.VIIB.Need.uc8_family_base_annulus Φ.PF ρ C χ`, N12)**. -/
theorem uc8_family_base_annulus_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    Dyn.VIIB.Need.uc8_family_base_annulus Φ.PF ρ C χ := by
  intro hν23 hν2 hρ hpL hχ
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hR0 : 0 < C.R := C.hR_pos
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le hKm0 C.hKmp
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  -- Cutoff derivative bound `|deriv χ X| ≤ M_chi` on `ℝ`
  have hMchi_ex : ∃ M_chi : ℝ, 0 ≤ M_chi ∧ ∀ X : ℝ, |deriv χ X| ≤ M_chi := by
    have hc1 : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
    obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -(3 * C.R)) (b := 3 * C.R)).exists_bound_of_continuousOn hc1.continuousOn
    refine ⟨max M1 0, le_max_right _ _, fun X => ?_⟩
    by_cases hX : |X| ≤ 3 * C.R
    · exact (by simpa [Real.norm_eq_abs] using hM1 X (abs_le.mp hX) : |deriv χ X| ≤ M1).trans (le_max_left _ _)
    · push Not at hX
      have hev : χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (by linarith only [hX, hR0] : 2 * C.R < |X|)] with Y hY
        exact hχ.2.2.2.2 Y hY.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  obtain ⟨M_chi, hMchi0, hMchi⟩ := hMchi_ex
  -- Upstream families for Clause (1) & Clause (2)
  obtain ⟨N_psi, β_psi, hβ_psi1, hpsi⟩ := psi_opNorm_bounds_final Φ
  obtain ⟨β_sm, hβ_sm1, hphi_sm⟩ := phi_contDiff_top_final Φ
  obtain ⟨β_pf, _, hpf_sm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_wcal, _, hwcal⟩ := canon_profW_sub_calW_bound
  obtain ⟨_, N_P, β_orig, _, horig⟩ := canonPF_originInputs ν Φ.β₁ hν23 hν2
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 10) (by norm_num)
  obtain ⟨β_st, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  -- Column families for `|S₀.chiV i x| ≤ N(a₀) * P₀ * (1 + x)^3` (`i ∈ selectedModes`, `x ≥ C.Xc`)
  obtain ⟨K_cc, _, hcc_all⟩ := CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central hω hωs hd₀ (H := 0) le_rfl
  obtain ⟨_, _, C_cc, n_cc, _, _, hCcc1, β_cc, hcc⟩ := hcc_all K_cc le_rfl
  obtain ⟨_, _, N_fr, _, _, _, hNfr1, _, β_fr, hfr⟩ :=
    FrameCol.frame_core_family hω hωs hd₀ (H := 0) le_rfl (K := 2600) (by norm_num)
  obtain ⟨β_fr1, hfr1⟩ := (Metric.tendsto_atTop.mp (Φ.isNamed.named.frame.asymp 1 (by simp))) (1 / 10) (by norm_num)
  obtain ⟨β_fr2, hfr2⟩ := (Metric.tendsto_atTop.mp (Φ.isNamed.named.frame.asymp 2 (by simp))) (1 / 10) (by norm_num)
  obtain ⟨Ω₁, hFastEig⟩ := Φ.isNamed.named.fast
  let cL : ℝ := min (Ω₁ / 2) 1
  let CΛ : ℝ := max (2 * Ω₁) 100
  obtain ⟨hcL0, β_flam, hflam⟩ := hFastEig.bounds hνI
  have hcL1 : cL ≤ 1 := min_le_right _ _
  have hCΛ : 100 ≤ CΛ := le_max_right _ _
  obtain ⟨C_fb, hCfb1, hfb_all⟩ := fastcol_bounds_family hcL0 hcL1 hCΛ
  obtain ⟨K_fb, _, hfb_K⟩ := hfb_all 0 le_rfl
  obtain ⟨β_fb, hfb⟩ := hfb_K K_fb le_rfl
  obtain ⟨C_fn, hCfn1, hfn_all⟩ := fastcol_norms_family hcL0 hcL1 hCΛ hω hωs hd₀
  obtain ⟨K_fn, _, hfn_K⟩ := hfn_all 0 2 1 le_rfl le_rfl zero_le_one
  obtain ⟨β_fn, hfn⟩ := hfn_K K_fn le_rfl
  -- Polynomial `N` for Clause (2)
  let C_col : ℝ := C_cc + N_fr + C_fb + 5 * C_fn + 10
  have hCcol0 : 0 < C_col := by positivity
  let k_col : ℕ := max n_cc 9
  let N_col : PosPoly := (PosPoly.const C_col hCcol0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow k_col)
  let N : PosPoly := N_psi.add N_col
  -- Large-`β₀` threshold for stretched-exponential annulus smallness (`chartB - calW → ∞` faster than `β₀`)
  let c_lo : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  let c_hi : ℝ := ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ)
  have hclo_pos : 0 < c_lo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  have hchi_pos : 0 < c_hi := Real.rpow_pos_of_pos (mul_pos hρ0 hKm0) _
  -- Combined `β₀`-polynomial constant for the annulus numerator
  let E_tot : ℕ := 2 * N_psi.deg + 2 + (N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1)
  let C_ann_pre : ℝ := (∑ k ∈ Finset.range (N_psi.deg + 1), N_psi.coeff k) + 1
  let C_NP_sum : ℝ := (∑ k ∈ Finset.range (N_P.deg + 1), N_P.coeff k) + 1
  have hCann0 : 0 < C_ann_pre := by
    dsimp only [C_ann_pre]
    have : 0 ≤ ∑ k ∈ Finset.range (N_psi.deg + 1), N_psi.coeff k :=
      Finset.sum_nonneg fun k _ => N_psi.nonneg k
    linarith only [this]
  have hCNP0 : 0 < C_NP_sum := by
    dsimp only [C_NP_sum]
    have : 0 ≤ ∑ k ∈ Finset.range (N_P.deg + 1), N_P.coeff k :=
      Finset.sum_nonneg fun k _ => N_P.nonneg k
    linarith only [this]
  -- Find `β_ann` where:
  -- (i) `4 * β₀ ≤ (1/2) * c_lo * β₀^(pExp ρ)` (so `calW β₀ ≤ chartB / 2`),
  -- (ii) `2 ≤ (C.R / Real.exp 1) * Real.exp ((c_lo / 4) * β₀ ^ (pExp ρ))`,
  -- (iii) `K_ann * β₀^E_tot ≤ Real.exp ((c_lo / 4) * β₀ ^ (pExp ρ))`.
  have htend_B : Tendsto (fun β : ℝ => β ^ (pExp ρ - 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith only [hp1])
  have htend_exp : Tendsto (fun β : ℝ => Real.exp ((c_lo / 4) * β ^ pExp ρ) / β ^ E_tot)
      atTop atTop := by
    have hpow_ge : ∀ᶠ β : ℝ in atTop, β ≤ (c_lo / 4) * β ^ pExp ρ := by
      filter_upwards [htend_B.eventually (eventually_ge_atTop (4 / c_lo)), eventually_ge_atTop (1 : ℝ)]
        with β hβ hβ1
      have hβ0 : 0 < β := by linarith only [hβ1]
      have h1 : 4 / c_lo * β ≤ β ^ (pExp ρ - 1) * β := mul_le_mul_of_nonneg_right hβ hβ0.le
      rw [← Real.rpow_add_one hβ0.ne', sub_add_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_lo / 4)
      have h3 : c_lo / 4 * (4 / c_lo * β) = β := by field_simp [hclo_pos.ne']
      linarith only [h2, h3]
    have hexp_dom : Tendsto (fun β : ℝ => Real.exp β / β ^ E_tot) atTop atTop :=
      Real.tendsto_exp_div_pow_atTop _
    refine tendsto_atTop_mono' atTop ?_ hexp_dom
    filter_upwards [hpow_ge, eventually_ge_atTop (1 : ℝ)] with β hβ hβ1
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hβ) (by positivity)
  let K_ann : ℝ := 10 ^ 6 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
    (Real.exp 2 / C.R) * C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) + 10 ^ 6
  have hKann0 : 0 < K_ann := by positivity
  obtain ⟨β_B1, hB1⟩ := Filter.eventually_atTop.mp
    (htend_B.eventually (eventually_ge_atTop (8 / c_lo)))
  obtain ⟨β_B2, hB2⟩ := Filter.eventually_atTop.mp
    (htend_exp.eventually (eventually_ge_atTop K_ann))
  let βstar : ℝ := max (max (max (max Φ.β₁ β_psi) (max β_sm β_pf)) (max (max β_wcal β_orig) (max β_hp β_st)))
    (max (max (max β_cf β_Z) (max β_A β_cc))
      (max (max (max β_fr β_fr1) (max β_fr2 β_flam)) (max (max β_fb β_fn) (max (max β_B1 β_B2) (10 ^ 6)))))
  refine ⟨N, βstar,
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ K₀ hβ₀ hβs hKm hKp => ?_⟩
  simp only [βstar, max_le_iff] at hβs
  obtain ⟨⟨⟨⟨_, hβ_psi⟩, hβ_sm, hβ_pf⟩, ⟨hβ_wcal, hβ_orig⟩, hβ_hp, hβ_st⟩,
    ⟨⟨hβ_cf, hβ_Z⟩, hβ_A, hβ_cc⟩, ⟨⟨hβ_fr, hβ_fr1⟩, hβ_fr2, hβ_flam⟩,
    ⟨hβ_fb, hβ_fn⟩, ⟨hβ_B1, hβ_B2⟩, hβ_big⟩ := hβs
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let D₀ := Φ.PF.coupled β₀ hβ₀
  let S₀ := Φ.PF.five β₀ hβ₀
  have hCF := hcf β₀ hβ_cf ν hνI
  have hSt := hst β₀ hβ_st ν hνI
  obtain ⟨hμ_a_le, hhot_prof⟩ := hhp β₀ hβ_hp ν hνI
  obtain ⟨hy, hy0⟩ := hZ β₀ hβ_Z ν hνI
  have Fasm := hA β₀ hβ_A ν hνI _ hy hy0
  obtain ⟨ha0_nn, ha_log, hβ_le_P, hP_le_NP⟩ := horig β₀ (by linarith only [hβ_orig] : β_orig ≤ β₀)
  have hβ0_pos : 0 < β₀ := by linarith only [hβ_big]
  have ha50 : (50000 : ℝ) ≤ a₀ := hCF.ha
  have ha0 : 0 < a₀ := by linarith only [ha50]
  have ha1 : 1 ≤ a₀ := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  -- `a₀ ≤ 3 * log β₀ ≤ 3 * β₀` and `P₀ ≤ 4 * C_NP_sum * β₀ ^ (N_P.deg + 1)`
  have hlogβ_le : Real.log β₀ ≤ β₀ := by linarith [Real.log_le_sub_one_of_pos hβ0_pos]
  have ha_le_3β : a₀ ≤ 3 * β₀ := ha_log.trans (by linarith only [hlogβ_le])
  have h1a_le_4β : 1 + a₀ ≤ 4 * β₀ := by linarith only [ha_le_3β, hβ_big]
  have hP_poly : P₀ ≤ C_NP_sum * (4 * β₀) ^ (N_P.deg + 1) := by
    have hNP_le : N_P.eval a₀ ≤ C_NP_sum * (1 + a₀) ^ N_P.deg := by
      unfold PosPoly.eval
      have h1 : ∑ k ∈ Finset.range (N_P.deg + 1), N_P.coeff k * a₀ ^ k ≤
          (∑ k ∈ Finset.range (N_P.deg + 1), N_P.coeff k) * (1 + a₀) ^ N_P.deg := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ N_P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ ha0.le (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk_le))
          (N_P.nonneg k)
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_NP_sum]; linarith) (by positivity))
    calc P₀ ≤ N_P.eval a₀ * β₀ := hP_le_NP
      _ ≤ (C_NP_sum * (1 + a₀) ^ N_P.deg) * (4 * β₀) :=
          mul_le_mul hNP_le (by linarith only [hβ0_pos]) hβ0_pos.le (by positivity)
      _ ≤ (C_NP_sum * (4 * β₀) ^ N_P.deg) * (4 * β₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1a_le_4β _) (by positivity)) (by positivity)
      _ = C_NP_sum * (4 * β₀) ^ (N_P.deg + 1) := by rw [pow_succ]; ring
  -- `chartB` and `calW` comparison
  let B₀ := chartB ρ β₀ K₀
  have hB_lo : c_lo * β₀ ^ pExp ρ ≤ B₀ := by
    have hK0_pos : 0 < K₀ := lt_of_lt_of_le hKm0 hKm
    have h1 : (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ B₀ := by
      unfold B₀ chartB
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith only [hp1])
      exact div_le_div_of_nonneg_left hβ0_pos.le (mul_pos hρ0 hK0_pos)
        (mul_le_mul_of_nonneg_left hKp hρ0.le)
    have h2 : (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = c_lo * β₀ ^ pExp ρ := by
      rw [Real.div_rpow hβ0_pos.le (mul_pos hρ0 hKp0).le]
      dsimp only [c_lo]; rw [Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
    linarith only [h1, h2]
  have hB_hi : B₀ ≤ c_hi * β₀ ^ pExp ρ := by
    have hK0_pos : 0 < K₀ := lt_of_lt_of_le hKm0 hKm
    have h1 : B₀ ≤ (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ := by
      unfold B₀ chartB
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith only [hp1])
      exact div_le_div_of_nonneg_left hβ0_pos.le (mul_pos hρ0 hKm0)
        (mul_le_mul_of_nonneg_left hKm hρ0.le)
    have h2 : (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ = c_hi * β₀ ^ pExp ρ := by
      rw [Real.div_rpow hβ0_pos.le (mul_pos hρ0 hKm0).le]
      dsimp only [c_hi]; rw [Real.rpow_neg (mul_pos hρ0 hKm0).le]; ring
    linarith only [h1, h2]
  have hcalW_le : calW β₀ ≤ 4 * β₀ := by
    unfold calW
    have hlog_pos : 0 < Real.log β₀ := Real.log_pos (by linarith only [hβ_big])
    have hll : Real.log (Real.log β₀) ≤ Real.log β₀ := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    linarith only [hlogβ_le, hll]
  have h4β_le_B2 : 4 * β₀ ≤ B₀ / 2 := by
    have h1 : 8 / c_lo ≤ β₀ ^ (pExp ρ - 1) := hB1 β₀ hβ_B1
    have h2 := mul_le_mul_of_nonneg_right h1 hβ0_pos.le
    rw [← Real.rpow_add_one hβ0_pos.ne', sub_add_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c_lo / 2)
    have h4 : c_lo / 2 * (8 / c_lo * β₀) = 4 * β₀ := by field_simp [hclo_pos.ne']; ring
    linarith only [h3, h4, hB_lo]
  have hB_sub_calW : (c_lo / 2) * β₀ ^ pExp ρ ≤ B₀ - calW β₀ := by
    linarith only [hcalW_le, h4β_le_B2, hB_lo]
  -- Support interval `[A_supp, B_supp]` for `VbaseU_h h, VbaseV_h h` (`h ∈ (-1, 1)`)
  let lam0 : ℝ := Real.exp ((calW β₀ - B₀) / 2)
  have hlam0_pos : 0 < lam0 := Real.exp_pos _
  let A_supp : ℝ := C.R / (Real.exp 1 * lam0)
  let B_supp : ℝ := 2 * C.R / (Real.exp (-1) * lam0)
  have hA_pos : 0 < A_supp := by positivity
  have hB_eq : B_supp = 2 * Real.exp 2 * A_supp := by
    dsimp only [A_supp, B_supp]
    have he : Real.exp 1 / Real.exp (-1) = Real.exp 2 := by rw [← Real.exp_sub]; norm_num
    rw [← he]; field_simp [(Real.exp_pos 1).ne', (Real.exp_pos (-1)).ne', hlam0_pos.ne']
  have hAB : A_supp ≤ B_supp := by
    rw [hB_eq]
    have he2 : (1 : ℝ) ≤ 2 * Real.exp 2 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); linarith only [this]
    exact le_mul_of_one_le_left hA_pos.le he2
  have hA_exp_lo : (C.R / Real.exp 1) * Real.exp ((c_lo / 4) * β₀ ^ pExp ρ) ≤ A_supp := by
    have h1 : A_supp = (C.R / Real.exp 1) * Real.exp ((B₀ - calW β₀) / 2) := by
      dsimp only [A_supp, lam0]; rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hB_sub_calW])) (by positivity)
  have hexp_ge_K : K_ann * β₀ ^ E_tot ≤
      Real.exp ((c_lo / 4) * β₀ ^ pExp ρ) := by
    have h1 := hB2 β₀ hβ_B2
    exact (le_div_iff₀ (by positivity)).mp h1
  have hA_ge_2 : 2 ≤ A_supp := by
    have h1 : K_ann ≤ Real.exp ((c_lo / 4) * β₀ ^ pExp ρ) :=
      (le_mul_of_one_le_right hKann0.le (one_le_pow₀ (by linarith only [hβ_big]))).trans hexp_ge_K
    have h2 : 2 * Real.exp 1 / C.R ≤ K_ann := by
      have he1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      have hterm : 10 ^ 6 * (Real.exp 2 / C.R) ≤ K_ann := by
        dsimp only [K_ann]
        have h1 : 1 ≤ (1 + C.R) := by linarith only [hR0]
        have h2 : 1 ≤ (1 + M_chi) := by linarith only [hMchi0]
        have h3 : 1 ≤ (1 + (ρ : ℝ) * c_hi) := by linarith only [mul_pos hρ0 hchi_pos]
        have h4 : 1 ≤ C_ann_pre := by
          dsimp only [C_ann_pre]
          have : 0 ≤ ∑ k ∈ Finset.range (N_psi.deg + 1), N_psi.coeff k :=
            Finset.sum_nonneg fun k _ => N_psi.nonneg k
          linarith only [this]
        have h5 : 1 ≤ (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) := by
          refine one_le_pow₀ ?_
          dsimp only [C_NP_sum]
          have : 0 ≤ ∑ k ∈ Finset.range (N_P.deg + 1), N_P.coeff k :=
            Finset.sum_nonneg fun k _ => N_P.nonneg k
          linarith only [this]
        have hprod : 1 ≤ (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * C_ann_pre *
            (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) := by
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
        have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 10 ^ 6 * (Real.exp 2 / C.R))
        linarith only [hmul]
      have h3 : 2 * Real.exp 1 / C.R ≤ 10 ^ 6 * (Real.exp 2 / C.R) := by
        rw [← mul_div_assoc (10 ^ 6 : ℝ)]
        exact div_le_div_of_nonneg_right (by linarith only [he1, Real.exp_pos 1]) hR0.le
      exact h3.trans hterm
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity : 0 ≤ C.R / Real.exp 1)
    have h4 : C.R / Real.exp 1 * (2 * Real.exp 1 / C.R) = 2 := by field_simp [hR0.ne', (Real.exp_pos 1).ne']
    linarith only [h3, h4, hA_exp_lo]
  -- Hot cut ≤ 2 for `hot_profile_family`, `FrameCore`, and `C.Xc > 5`
  have hhot_cut_le2 : aR β₀ (mZero canonK canonK' β₀ ν) + 20 * 10 * Real.log P₀ / P₀ ≤ 2 := by
    have hlogP_pos : 0 < Real.log P₀ := Real.log_pos (by linarith only [hP8])
    have hlog_le : Real.log β₀ ≤ Real.log P₀ := Real.log_le_log hβ0_pos hβ_le_P
    have hR_le : aR β₀ (mZero canonK canonK' β₀ ν) ≤ 1 + 10 * Real.log P₀ / P₀ := by
      have h1 := Fasm.hηR
      have hcutZ : cutZ β₀ = 6 * Real.log β₀ := rfl
      have hPst : Pstar (mZero canonK canonK' β₀ ν).2.2.2.1 = P₀ := rfl
      rw [hPst, hcutZ] at h1
      have h2 : P₀ * (aR β₀ (mZero canonK canonK' β₀ ν) - 1) ≤ 10 * Real.log P₀ := by
        have hlogP1 : 1 ≤ Real.log P₀ := by
          rw [Real.le_log_iff_exp_le hP0]; have := Real.exp_one_lt_d9; linarith only [this, hP8]
        linarith only [h1, hlog_le, hlogP1, innerC0_bounds.1]
      linarith only [(le_div_iff₀ hP0).mpr (by linarith only [h2] : (aR β₀ (mZero canonK canonK' β₀ ν) - 1) * P₀ ≤ 10 * Real.log P₀)]
    have hlog_div : 210 * Real.log P₀ / P₀ ≤ 1 := by
      rw [div_le_one hP0]
      have hsq : Real.log P₀ ≤ 2 * √P₀ := by
        have h1 : Real.log (√P₀) ≤ √P₀ := by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP0)]
        rw [Real.log_sqrt hP0.le] at h1; linarith only [h1]
      have h420 : 420 * √P₀ ≤ P₀ := by
        have h1 : (420 : ℝ) ≤ √P₀ := by
          rw [Real.le_sqrt (by norm_num) hP0.le]; linarith only [hP8]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg P₀)
        rwa [Real.mul_self_sqrt hP0.le] at h2
      linarith only [hsq, h420]
    have hsum_log : 10 * Real.log P₀ / P₀ + 20 * 10 * Real.log P₀ / P₀ = 210 * Real.log P₀ / P₀ := by ring
    linarith only [hR_le, hlog_div, hsum_log]
  -- Define `VbaseU_h` and `VbaseV_h`
  let VbaseU_h : ℝ → ℝ → ℝ := fun h x =>
    let lam := Real.exp ((calW β₀ - B₀) / 2 + h)
    χ (lam * x) * (χ (lam * x) - 1) * profF ν β₀ x
  let VbaseV_h : ℝ → ℝ → ℝ := fun h x =>
    let lam := Real.exp ((calW β₀ - B₀) / 2 + h)
    χ (lam * x) * (χ (lam * x) - 1) * ((ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h))
  have hlam_eq : ∀ h : ℝ, Real.exp ((calW β₀ - B₀) / 2 + h) = lam0 * Real.exp h := fun h => by
    dsimp only [lam0]; rw [Real.exp_add]
  -- Positive smooth cutoff `ψ_pos(x) := smoothTransition (2 * x / A_supp)` = `1` for `x ≥ A_supp / 2`, `0` for `x ≤ 0`
  let ψ_pos : ℝ → ℝ := fun x => smoothTransition (2 * x / A_supp)
  have hψ_sm : ContDiff ℝ ∞ ψ_pos :=
    (smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).div_const A_supp)
  have hψ_one : ∀ x ≥ A_supp, ψ_pos x = 1 := fun x hx =>
    smoothTransition.one_of_one_le (by
      rw [one_le_div hA_pos]; linarith only [hx, hA_pos])
  have hψ_zero : ∀ x ≤ (0 : ℝ), ψ_pos x = 0 := fun x hx =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) hA_pos.le)
  let VbaseU_pos : ℝ → ℝ → ℝ := fun h x => ψ_pos x * VbaseU_h h x
  let VbaseV_pos : ℝ → ℝ → ℝ := fun h x => ψ_pos x * VbaseV_h h x
  have hchi_supp_pos : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A_supp B_supp →
      ψ_pos x * (χ (Real.exp ((calW β₀ - B₀) / 2 + h) * x) *
        (χ (Real.exp ((calW β₀ - B₀) / 2 + h) * x) - 1)) = 0 := by
    intro h hh x hx
    rw [hlam_eq h]
    have he_lo : Real.exp (-1) ≤ Real.exp h := Real.exp_le_exp.mpr hh.1.le
    have he_hi : Real.exp h ≤ Real.exp 1 := Real.exp_le_exp.mpr hh.2.le
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [hψ_zero x hx0, zero_mul]
    · by_cases hlt : x < A_supp
      · have hle : |lam0 * Real.exp h * x| ≤ C.R := by
          rw [abs_of_nonneg (by positivity)]
          calc lam0 * Real.exp h * x ≤ lam0 * Real.exp 1 * A_supp :=
                mul_le_mul (mul_le_mul_of_nonneg_left he_hi hlam0_pos.le) hlt.le hx0.le (by positivity)
            _ = C.R := by dsimp only [A_supp]; field_simp [hlam0_pos.ne', (Real.exp_pos 1).ne']
        rw [hχ.2.2.2.1 _ hle]; ring
      · push Not at hlt
        have hgt : B_supp < x := by by_contra hle; push Not at hle; exact hx ⟨hlt, hle⟩
        have hge : 2 * C.R ≤ |lam0 * Real.exp h * x| := by
          rw [abs_of_nonneg (by positivity : 0 ≤ lam0 * Real.exp h * x)]
          calc 2 * C.R = lam0 * Real.exp (-1) * B_supp := by
                dsimp only [B_supp]; field_simp [hlam0_pos.ne', (Real.exp_pos (-1)).ne']
            _ ≤ lam0 * Real.exp h * x :=
                mul_le_mul (mul_le_mul_of_nonneg_left he_lo hlam0_pos.le) hgt.le (hA_pos.trans_le hAB).le (by positivity)
        rw [hχ.2.2.2.2 _ hge]; ring
  have hU_ae : ∀ h ∈ Ioo (-1 : ℝ) 1,
      (fun x => (VbaseU_h h x : ℂ)) =ᵐ[ouMeasure a₀] (fun x => (VbaseU_pos h x : ℂ)) := by
    intro h hh
    filter_upwards [PF.ae_pos_ouMeasure a₀] with x hx
    congr 1
    dsimp only [VbaseU_pos, VbaseU_h]
    rcases lt_or_ge x A_supp with hlt | hge
    · have hle : |lam0 * Real.exp h * x| ≤ C.R := by
        rw [abs_of_nonneg (by positivity)]
        calc lam0 * Real.exp h * x ≤ lam0 * Real.exp 1 * A_supp :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh.2.le) hlam0_pos.le)
                hlt.le hx.le (by positivity)
          _ = C.R := by dsimp only [A_supp]; field_simp [hlam0_pos.ne', (Real.exp_pos 1).ne']
      rw [hlam_eq h, hχ.2.2.2.1 _ hle]; ring
    · rw [hψ_one x hge, one_mul]
  have hV_ae : ∀ h ∈ Ioo (-1 : ℝ) 1,
      (fun x => (VbaseV_h h x : ℂ)) =ᵐ[ouMeasure a₀] (fun x => (VbaseV_pos h x : ℂ)) := by
    intro h hh
    filter_upwards [PF.ae_pos_ouMeasure a₀] with x hx
    congr 1
    dsimp only [VbaseV_pos, VbaseV_h]
    rcases lt_or_ge x A_supp with hlt | hge
    · have hle : |lam0 * Real.exp h * x| ≤ C.R := by
        rw [abs_of_nonneg (by positivity)]
        calc lam0 * Real.exp h * x ≤ lam0 * Real.exp 1 * A_supp :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh.2.le) hlam0_pos.le)
                hlt.le hx.le (by positivity)
          _ = C.R := by dsimp only [A_supp]; field_simp [hlam0_pos.ne', (Real.exp_pos 1).ne']
      rw [hlam_eq h, hχ.2.2.2.1 _ hle]; ring
    · rw [hψ_one x hge, one_mul]
  obtain ⟨hpf_ode, hpf_Fsm, hpf_Wsm⟩ := hpf_sm ν hνI β₀ hβ_pf
  -- Joint `C^∞` regularity of `VbaseU_pos` and `VbaseV_pos`
  have hU_sm : ContDiff ℝ ∞ (Function.uncurry VbaseU_pos) := by
    have hlam_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp ((calW β₀ - B₀) / 2 + p.1) * p.2) :=
      (ContDiff.exp (contDiff_const.add contDiff_fst)).mul contDiff_snd
    have hχ_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        χ (Real.exp ((calW β₀ - B₀) / 2 + p.1) * p.2)) := hχ.1.comp hlam_sm
    exact (hψ_sm.comp contDiff_snd).mul ((hχ_sm.mul (hχ_sm.sub contDiff_const)).mul (hpf_Fsm.comp contDiff_snd))
  have hV_sm : ContDiff ℝ ∞ (Function.uncurry VbaseV_pos) := by
    have hlam_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp ((calW β₀ - B₀) / 2 + p.1) * p.2) :=
      (ContDiff.exp (contDiff_const.add contDiff_fst)).mul contDiff_snd
    have hχ_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        χ (Real.exp ((calW β₀ - B₀) / 2 + p.1) * p.2)) := hχ.1.comp hlam_sm
    have hW_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        (ρ : ℝ) * B₀ + profW ν β₀ p.2 - (calW β₀ + 2 * p.1)) :=
      (contDiff_const.add (hpf_Wsm.comp contDiff_snd)).sub (contDiff_const.add (contDiff_const.mul contDiff_fst))
    exact (hψ_sm.comp contDiff_snd).mul ((hχ_sm.mul (hχ_sm.sub contDiff_const)).mul hW_sm)
  have hU_supp : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A_supp B_supp → VbaseU_pos h x = 0 := by
    intro h hh x hx
    have h0 := hchi_supp_pos h hh x hx
    dsimp only [VbaseU_pos, VbaseU_h]
    rw [← mul_assoc, h0, zero_mul]
  have hV_supp : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ x : ℝ, x ∉ Icc A_supp B_supp → VbaseV_pos h x = 0 := by
    intro h hh x hx
    have h0 := hchi_supp_pos h hh x hx
    dsimp only [VbaseV_pos, VbaseV_h]
    rw [← mul_assoc, h0, zero_mul]
  -- `MemLp` of `VbaseU_h h` and `VbaseV_h h` on `Icc (-1/2) (1/2) ⊆ Ioo (-1) 1`
  have hIcc_Ioo : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 := fun h hh => ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hVbase_mem : ∀ h ∈ Ioo (-1 : ℝ) 1,
      MemLp (fun x => (VbaseU_h h x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (VbaseV_h h x : ℂ)) 2 (ouMeasure a₀) := fun h hh =>
    ⟨(memLp_of_cont_supp_Icc ha0 hA_pos hAB (continuous_curry_right hU_sm.continuous h)
        (hU_supp h hh)).ae_eq (hU_ae h hh).symm,
     (memLp_of_cont_supp_Icc ha0 hA_pos hAB (continuous_curry_right hV_sm.continuous h)
        (hV_supp h hh)).ae_eq (hV_ae h hh).symm⟩
  -- Pointwise bounds on `VbaseU_pos`, `VbaseV_pos`, `d1Fn VbaseU_pos`, `d1Fn VbaseV_pos` on `[A_supp, B_supp]`
  have hM_ann_pt : ∀ h ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ x ∈ Icc A_supp B_supp,
      |VbaseU_pos h x| ≤ 1 + B_supp ∧
      |VbaseV_pos h x| ≤ (ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) ∧
      |d1Fn VbaseU_pos h x| ≤ 2 * C.R * M_chi * (1 + B_supp) ∧
      |d1Fn VbaseV_pos h x| ≤ 2 * C.R * M_chi * ((ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp)) + 2 := by
    intro h hh x hx
    have hh1 : |h| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hx2 : 2 ≤ x := hA_ge_2.trans hx.1
    have hx0 : 0 ≤ x := by linarith only [hx2]
    have hψ1 : ψ_pos x = 1 := hψ_one x hx.1
    have hlam_x : Real.exp ((calW β₀ - B₀) / 2 + h) * x ≤ 2 * C.R * Real.exp 2 := by
      rw [hlam_eq h]
      calc lam0 * Real.exp h * x ≤ lam0 * Real.exp 1 * B_supp :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hh.2])) hlam0_pos.le)
              hx.2 hx0 (by positivity)
        _ = 2 * C.R * Real.exp 2 := by
            dsimp only [B_supp]
            have he : Real.exp 1 / Real.exp (-1) = Real.exp 2 := by rw [← Real.exp_sub]; norm_num
            calc lam0 * Real.exp 1 * (2 * C.R / (Real.exp (-1) * lam0))
                = 2 * C.R * (Real.exp 1 / Real.exp (-1)) := by field_simp [hlam0_pos.ne', (Real.exp_pos (-1)).ne']
              _ = 2 * C.R * Real.exp 2 := by rw [he]
    -- Actually even sharper: if `lam * x > 2 * C.R`, then `χ(lam * x) = 0` and `deriv χ (lam * x) = 0`!
    have hchi_b : |χ (Real.exp ((calW β₀ - B₀) / 2 + h) * x) *
        (χ (Real.exp ((calW β₀ - B₀) / 2 + h) * x) - 1)| ≤ 1 := by
      have ⟨h0, h1⟩ := hχ.2.2.1 (Real.exp ((calW β₀ - B₀) / 2 + h) * x)
      rw [abs_le]; constructor <;> nlinarith only [h0, h1]
    have hprofF_bd : |profF ν β₀ x| ≤ 1 + B_supp := by
      have hhf := (hhot_prof x (hhot_cut_le2.trans hx2)).1
      have hf0 : 0 ≤ asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        have hF0 := D₀.prof.hF0 x
        rw [D₀.hF_eq] at hF0; dsimp only at hF0; rw [max_eq_left hx0] at hF0
        exact nonneg_of_mul_nonneg_right hF0 (Real.exp_pos _)
      have h1x : (1 + x) ^ (refMu ν β₀ / a₀) ≤ 1 + x := by
        have hμa_le : refMu ν β₀ / a₀ ≤ 1 / 4 := hμ_a_le
        calc (1 + x) ^ (refMu ν β₀ / a₀) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hμa_le])
          _ = 1 + x := Real.rpow_one _
      have hP10 : P₀ ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
      have heq : profF ν β₀ x = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profF; rw [abs_of_nonneg hx0]
      rw [heq, abs_of_nonneg hf0]
      calc asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x
          ≤ P₀ ^ (-(10 : ℝ)) * (1 + x) ^ (refMu ν β₀ / a₀) := hhf
        _ ≤ 1 * (1 + x) := mul_le_mul hP10 h1x (by positivity) zero_le_one
        _ ≤ 1 + B_supp := by linarith only [hx.2]
    have hW_bd : |(ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h)| ≤
        (ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) := by
      have hwc := (hwcal β₀ hβ_wcal ν hνI h hh1).2 x hx0
      have h1 : (ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h) =
          (ρ : ℝ) * B₀ + (profW ν β₀ x - (calW β₀ + 2 * h)) := by ring
      rw [h1]
      calc |(ρ : ℝ) * B₀ + (profW ν β₀ x - (calW β₀ + 2 * h))|
          ≤ |(ρ : ℝ) * B₀| + |profW ν β₀ x - (calW β₀ + 2 * h)| := abs_add_le _ _
        _ ≤ (ρ : ℝ) * B₀ + 66 * P₀ * (1 + x) := by
            rw [abs_of_nonneg (mul_nonneg hρ0.le (le_trans (by positivity) hB_lo))]
            linarith only [hwc]
        _ ≤ (ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) := by
            have := mul_le_mul_of_nonneg_left (by linarith only [hx.2] : 1 + x ≤ 1 + B_supp) (by positivity : 0 ≤ 66 * P₀)
            linarith only [this]
    -- Exact `h`-derivative of `χ(lam(h) x) * (χ(lam(h) x) - 1)`
    have hd_chi_bound : |deriv (fun s => χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
        (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1)) h| ≤ 2 * C.R * M_chi := by
      let y : ℝ := Real.exp ((calW β₀ - B₀) / 2 + h) * x
      have hy0 : 0 ≤ y := by positivity
      have hlam_d : HasDerivAt (fun s => Real.exp ((calW β₀ - B₀) / 2 + s) * x) y h := by
        have h0 : HasDerivAt (fun s => (calW β₀ - B₀) / 2 + s) 1 h :=
          (hasDerivAt_id h).const_add ((calW β₀ - B₀) / 2)
        have h1 := h0.exp.mul_const x
        refine h1.congr_deriv ?_; dsimp only [y]; ring
      have hχ_d : HasDerivAt (fun s => χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x))
          (deriv χ y * y) h :=
        ((hχ.1.differentiable (by simp) y).hasDerivAt).comp h hlam_d
      have hprod_d : HasDerivAt (fun s => χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
          (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1))
          (deriv χ y * y * (χ y - 1) + χ y * (deriv χ y * y)) h :=
        hχ_d.mul (hχ_d.sub_const 1)
      rw [hprod_d.deriv]
      by_cases hy2R : 2 * C.R < y
      · have hev : χ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (by rw [abs_of_nonneg hy0]; exact hy2R : 2 * C.R < |y|)] with Z hZ
          exact hχ.2.2.2.2 Z hZ.le
        rw [hev.deriv_eq, deriv_const]; simp [mul_nonneg (by positivity : 0 ≤ 2 * C.R) hMchi0]
      · push Not at hy2R
        have h1 : |2 * χ y - 1| ≤ 1 := by
          have ⟨h0, h1⟩ := hχ.2.2.1 y; rw [abs_le]; constructor <;> linarith only [h0, h1]
        have hrew : deriv χ y * y * (χ y - 1) + χ y * (deriv χ y * y) =
            (2 * χ y - 1) * (deriv χ y * y) := by ring
        rw [hrew, abs_mul, abs_mul, abs_of_nonneg hy0]
        calc |2 * χ y - 1| * (|deriv χ y| * y)
            ≤ 1 * (M_chi * (2 * C.R)) :=
              mul_le_mul h1 (mul_le_mul (hMchi y) hy2R hy0 hMchi0) (by positivity) zero_le_one
          _ = 2 * C.R * M_chi := by ring
    have hdU_eq : d1Fn VbaseU_pos h x =
        deriv (fun s => χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
          (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1)) h * profF ν β₀ x := by
      rw [← (d1Fn_props hU_sm hU_supp).2.1 h x |>.deriv]
      have hfun : (fun s => VbaseU_pos s x) = fun s =>
          (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
            (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1)) * profF ν β₀ x := by
        funext s; dsimp only [VbaseU_pos, VbaseU_h]; rw [hψ1, one_mul]
      rw [hfun, deriv_mul_const_field]
    have hdV_eq : d1Fn VbaseV_pos h x =
        deriv (fun s => χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
          (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1)) h *
          ((ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h)) +
        χ (Real.exp ((calW β₀ - B₀) / 2 + h) * x) *
          (χ (Real.exp ((calW β₀ - B₀) / 2 + h) * x) - 1) * (-2) := by
      rw [← (d1Fn_props hV_sm hV_supp).2.1 h x |>.deriv]
      have hfun : (fun s => VbaseV_pos s x) = fun s =>
          (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
            (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1)) *
            ((ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * s)) := by
        funext s; dsimp only [VbaseV_pos, VbaseV_h]; rw [hψ1, one_mul]
      rw [hfun]
      let f1 : ℝ → ℝ := fun s => χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) *
        (χ (Real.exp ((calW β₀ - B₀) / 2 + s) * x) - 1)
      let f2 : ℝ → ℝ := fun s => (ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * s)
      have hf1 : DifferentiableAt ℝ f1 h := by
        have hlam_d : DifferentiableAt ℝ (fun s => Real.exp ((calW β₀ - B₀) / 2 + s) * x) h :=
          (((differentiableAt_const _).add differentiableAt_id).exp).mul_const x
        have hχ_d := (hχ.1.differentiable (by simp) _).comp h hlam_d
        exact hχ_d.mul (hχ_d.sub_const 1)
      have hf2 : HasDerivAt f2 (-2) h := by
        have h1 := (hasDerivAt_const h ((ρ : ℝ) * B₀ + profW ν β₀ x)).sub
          ((hasDerivAt_const h (calW β₀)).add ((hasDerivAt_id h).const_mul 2))
        refine h1.congr_deriv ?_; ring
      exact (hf1.hasDerivAt.mul hf2).deriv
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [VbaseU_pos, VbaseU_h]; rw [hψ1, one_mul, abs_mul]
      exact (mul_le_mul hchi_b hprofF_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · dsimp only [VbaseV_pos, VbaseV_h]; rw [hψ1, one_mul, abs_mul]
      exact (mul_le_mul hchi_b hW_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [hdU_eq, abs_mul]
      exact mul_le_mul hd_chi_bound hprofF_bd (abs_nonneg _) (by positivity)
    · rw [hdV_eq]
      calc |deriv _ h * ((ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h)) +
            χ _ * (χ _ - 1) * (-2)|
          ≤ |deriv _ h * ((ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h))| +
            |χ _ * (χ _ - 1) * (-2)| := abs_add_le _ _
        _ = |deriv _ h| * |(ρ : ℝ) * B₀ + profW ν β₀ x - (calW β₀ + 2 * h)| +
            |χ _ * (χ _ - 1)| * 2 := by rw [abs_mul, abs_mul, abs_neg, abs_two]
        _ ≤ 2 * C.R * M_chi * ((ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp)) + 1 * 2 :=
            add_le_add (mul_le_mul hd_chi_bound hW_bd (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hchi_b zero_le_two)
        _ = _ := by ring
  -- Annulus smallness: `|g h| + |deriv g h| ≤ P₀ ^ (-(C.H0 + 4))`
  obtain ⟨hpsi_all, _, _⟩ := hpsi β₀ hβ₀ hβ_psi
  have hNpsi_le : N_psi.eval a₀ ≤ C_ann_pre * (4 * β₀) ^ N_psi.deg := by
    have h1 : N_psi.eval a₀ ≤ C_ann_pre * (1 + a₀) ^ N_psi.deg := by
      unfold PosPoly.eval
      have hsum : ∑ k ∈ Finset.range (N_psi.deg + 1), N_psi.coeff k * a₀ ^ k ≤
          (∑ k ∈ Finset.range (N_psi.deg + 1), N_psi.coeff k) * (1 + a₀) ^ N_psi.deg := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ N_psi.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ ha0.le (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk_le))
          (N_psi.nonneg k)
      exact hsum.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_ann_pre]; linarith) (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1a_le_4β _) (by positivity))
  have hClause1 : ∀ k : ModeIdx,
      let g : ℝ → ℝ := fun h => S₀.psiFn k (VbaseU_h h) (VbaseV_h h)
      ContDiffOn ℝ ∞ g (Icc (-1 / 2) (1 / 2)) ∧
      ∀ h ∈ Icc (-1 / 2) (1 / 2), |g h| + |deriv g h| ≤ P₀ ^ (-(C.H0 + 4)) := by
    intro k g
    let L : H2Space a₀ →L[ℝ] ℝ := Complex.reCLM.comp ((S₀.psi k).restrictScalars ℝ)
    let Fpos : ℝ → H2Space a₀ := fun h =>
      (R10.toLpOU a₀ (fun x => (VbaseU_pos h x : ℂ)), R10.toLpOU a₀ (fun x => (VbaseV_pos h x : ℂ)))
    have hF_cd : ContDiffOn ℝ ∞ Fpos (Ioo (-1) 1) := by
      rw [contDiffOn_infty]
      intro n
      exact (toLpOU_contDiffOn_Ioo ha0 hA_pos hAB n VbaseU_pos hU_sm hU_supp).prodMk
        (toLpOU_contDiffOn_Ioo ha0 hA_pos hAB n VbaseV_pos hV_sm hV_supp)
    have hLF_eq : EqOn g (L ∘ Fpos) (Ioo (-1) 1) := by
      intro h hh
      dsimp only [g, FiveModeData.psiFn, L, Fpos, Function.comp_apply]
      have e1 : R10.toLpOU a₀ (fun x => (VbaseU_h h x : ℂ)) =
          R10.toLpOU a₀ (fun x => (VbaseU_pos h x : ℂ)) := by
        rw [R10.toLpOU_eq_of_memLp (hVbase_mem h hh).1,
          R10.toLpOU_eq_of_memLp ((hVbase_mem h hh).1.ae_eq (hU_ae h hh))]
        exact Lp.ext (MemLp.coeFn_toLp _ |>.trans ((hU_ae h hh).trans (MemLp.coeFn_toLp _).symm))
      have e2 : R10.toLpOU a₀ (fun x => (VbaseV_h h x : ℂ)) =
          R10.toLpOU a₀ (fun x => (VbaseV_pos h x : ℂ)) := by
        rw [R10.toLpOU_eq_of_memLp (hVbase_mem h hh).2,
          R10.toLpOU_eq_of_memLp ((hVbase_mem h hh).2.ae_eq (hV_ae h hh))]
        exact Lp.ext (MemLp.coeFn_toLp _ |>.trans ((hV_ae h hh).trans (MemLp.coeFn_toLp _).symm))
      rw [e1, e2]; rfl
    have hg_cd : ContDiffOn ℝ ∞ g (Icc (-1 / 2) (1 / 2)) :=
      ((L.contDiff.comp_contDiffOn hF_cd).congr hLF_eq).mono hIcc_Ioo
    refine ⟨hg_cd, fun h hh => ?_⟩
    have hh_oo : h ∈ Ioo (-1 : ℝ) 1 := hIcc_Ioo hh
    have hF_d : HasDerivAt Fpos
        (R10.toLpOU a₀ (fun x => (d1Fn VbaseU_pos h x : ℂ)),
         R10.toLpOU a₀ (fun x => (d1Fn VbaseV_pos h x : ℂ))) h :=
      (hasDerivAt_toLpOU_of_supp ha0 hA_pos hAB hU_sm hU_supp hh_oo).prodMk
        (hasDerivAt_toLpOU_of_supp ha0 hA_pos hAB hV_sm hV_supp hh_oo)
    have hg_d : deriv g h = L (R10.toLpOU a₀ (fun x => (d1Fn VbaseU_pos h x : ℂ)),
        R10.toLpOU a₀ (fun x => (d1Fn VbaseV_pos h x : ℂ))) := by
      have hev : g =ᶠ[𝓝 h] L ∘ Fpos :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hh_oo) fun s hs => hLF_eq hs
      rw [hev.deriv_eq]
      exact (L.hasFDerivAt.comp_hasDerivAt h hF_d).deriv
    -- Norm bounds on `Fpos h` and `Fpos' h`
    let M_val : ℝ := (ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) + (1 + B_supp)
    let M_der : ℝ := 2 * C.R * M_chi * ((ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) + (1 + B_supp)) + 2
    have hMval0 : 0 ≤ M_val := by
      dsimp only [M_val]; have : 0 ≤ B₀ := (by positivity : (0 : ℝ) ≤ c_lo * β₀ ^ pExp ρ).trans hB_lo; positivity
    have hMder0 : 0 ≤ M_der := by
      dsimp only [M_der]; have : 0 ≤ B₀ := (by positivity : (0 : ℝ) ≤ c_lo * β₀ ^ pExp ρ).trans hB_lo; positivity
    have hF_norm : ‖Fpos h‖ ≤ M_val * √(B_supp - A_supp) * Real.exp (-(a₀ * A_supp ^ 2 / 4)) := by
      refine max_le ?_ ?_
      · exact norm_toLpOU_le_of_supp_Icc ha0 hA_pos hAB hMval0
          (continuous_curry_right hU_sm.continuous h) (hU_supp h hh_oo)
          (fun x hx => (hM_ann_pt h hh x hx).1.trans (by
            dsimp only [M_val]
            have hB0 : 0 ≤ B₀ := (by positivity : (0 : ℝ) ≤ c_lo * β₀ ^ pExp ρ).trans hB_lo
            have hnn : 0 ≤ (ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) := by positivity
            linarith only [hnn]))
      · exact norm_toLpOU_le_of_supp_Icc ha0 hA_pos hAB hMval0
          (continuous_curry_right hV_sm.continuous h) (hV_supp h hh_oo)
          (fun x hx => (hM_ann_pt h hh x hx).2.1.trans (by
            dsimp only [M_val]; linarith only [hA_pos, hAB]))
    obtain ⟨hsm1U, _, hsupp1U⟩ := d1Fn_props hU_sm hU_supp
    obtain ⟨hsm1V, _, hsupp1V⟩ := d1Fn_props hV_sm hV_supp
    have hFd_norm : ‖(R10.toLpOU a₀ (fun x => (d1Fn VbaseU_pos h x : ℂ)),
        R10.toLpOU a₀ (fun x => (d1Fn VbaseV_pos h x : ℂ)))‖ ≤
        M_der * √(B_supp - A_supp) * Real.exp (-(a₀ * A_supp ^ 2 / 4)) := by
      refine max_le ?_ ?_
      · exact norm_toLpOU_le_of_supp_Icc ha0 hA_pos hAB hMder0
          (continuous_curry_right hsm1U.continuous h) (hsupp1U h hh_oo)
          (fun x hx => (hM_ann_pt h hh x hx).2.2.1.trans (by
            dsimp only [M_der]; have : 0 ≤ B₀ := (by positivity : (0 : ℝ) ≤ c_lo * β₀ ^ pExp ρ).trans hB_lo
            have h1 : 0 ≤ 2 * C.R * M_chi * ((ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp)) := by positivity
            linarith only [h1]))
      · exact norm_toLpOU_le_of_supp_Icc ha0 hA_pos hAB hMder0
          (continuous_curry_right hsm1V.continuous h) (hsupp1V h hh_oo)
          (fun x hx => (hM_ann_pt h hh x hx).2.2.2.trans (by
            dsimp only [M_der]
            have h1 : 0 ≤ 2 * C.R * M_chi * (1 + B_supp) := by positivity
            linarith only [h1]))
    have hL_bd : ∀ U : H2Space a₀, |L U| ≤ N_psi.eval a₀ * ‖U‖ := fun U =>
      (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hpsi_all k) (norm_nonneg _)))
    have hsum_bd : |g h| + |deriv g h| ≤
        N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(a₀ * A_supp ^ 2 / 4)) := by
      have h1 : |g h| ≤ N_psi.eval a₀ * ‖Fpos h‖ := by rw [hLF_eq hh_oo]; exact hL_bd (Fpos h)
      have h2 : |deriv g h| ≤ N_psi.eval a₀ * ‖(R10.toLpOU a₀ (fun x => (d1Fn VbaseU_pos h x : ℂ)),
          R10.toLpOU a₀ (fun x => (d1Fn VbaseV_pos h x : ℂ)))‖ := by rw [hg_d]; exact hL_bd _
      have h3 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hF_norm (N_psi.eval_nonneg ha0.le)))
        (h2.trans (mul_le_mul_of_nonneg_left hFd_norm (N_psi.eval_nonneg ha0.le)))
      linarith only [h3]
    -- Show `N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * exp(-a₀ * A_supp^2 / 4) ≤ P₀ ^ (-(C.H0 + 4))`
    have hB_sub_le : √(B_supp - A_supp) ≤ 2 * Real.exp 1 * A_supp := by
      have h1 : B_supp - A_supp ≤ (2 * Real.exp 1 * A_supp) ^ 2 := by
        rw [hB_eq, mul_pow, mul_pow, ← Real.exp_nat_mul]
        have he : ((2 : ℕ) : ℝ) * 1 = 2 := by norm_num
        rw [he]
        have hA2 : A_supp ≤ A_supp ^ 2 := by nlinarith only [hA_ge_2]
        nlinarith only [hA2, hA_pos, Real.exp_pos 2]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h1B_le : 1 + B_supp ≤ 3 * Real.exp 2 * A_supp := by
      rw [hB_eq]; have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith only [hA_ge_2, this]
    have hB0_le : (ρ : ℝ) * B₀ ≤ (ρ : ℝ) * c_hi * β₀ ^ 2 := by
      -- Note `pExp ρ = ρ / (ρ - 1) ≤ 2` since `2 ≤ ρ`!
      have hp2 : pExp ρ ≤ 2 := by
        unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
      have hpow : β₀ ^ pExp ρ ≤ β₀ ^ 2 := by
        calc β₀ ^ pExp ρ ≤ β₀ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ_big]) hp2
          _ = β₀ ^ 2 := Real.rpow_two β₀
      exact (mul_le_mul_of_nonneg_left hB_hi hρ0.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity))
    -- Absorb `A_supp^2` into `exp(-A_supp^2)` and compare remaining `exp(-A_supp^2)` with `P₀^(C.H0 + 4) * ...`
    have hexp_split : Real.exp (-(a₀ * A_supp ^ 2 / 4)) ≤
        Real.exp (-(A_supp ^ 2)) * Real.exp (-A_supp) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hA_le : A_supp ≤ A_supp ^ 2 := by nlinarith only [hA_ge_2]
      nlinarith only [ha50, hA_le, sq_nonneg A_supp]
    have hA2_exp : A_supp ^ 2 * Real.exp (-(A_supp ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      linarith [Real.add_one_le_exp (A_supp ^ 2)]
    have hP_pow_le : P₀ ^ (C.H0 + 4) ≤ P₀ ^ (Nat.ceil (C.H0 + 10) : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hP1 ((by linarith : C.H0 + 4 ≤ C.H0 + 10).trans (Nat.le_ceil _))
    -- Simple bound `N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * P₀^(C.H0 + 4) * exp(-A_supp^2) ≤ exp(A_supp)`
    have hfinal_mul : N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2)) *
        P₀ ^ (C.H0 + 4) ≤ Real.exp A_supp := by
      -- Since `A_supp ≥ 2` and `exp A_supp ≥ A_supp`, it suffices to show LHS ≤ A_supp!
      have hM_sum : M_val + M_der ≤
          (1 + 2 * C.R * M_chi) * ((ρ : ℝ) * c_hi * β₀ ^ 2 + 210 * Real.exp 2 * P₀ * A_supp) + 2 := by
        dsimp only [M_val, M_der]
        have h1 : 66 * P₀ * (1 + B_supp) + (1 + B_supp) ≤ 67 * P₀ * (1 + B_supp) := by
          have : 1 ≤ P₀ := hP1; nlinarith only [this, hA_pos, hAB]
        have h2 : 67 * P₀ * (1 + B_supp) ≤ 210 * Real.exp 2 * P₀ * A_supp := by
          have h1' := mul_le_mul_of_nonneg_left h1B_le (by positivity : 0 ≤ 67 * P₀)
          have h2' : 67 * P₀ * (3 * Real.exp 2 * A_supp) = 201 * Real.exp 2 * P₀ * A_supp := by ring
          have h3' : 0 ≤ Real.exp 2 * P₀ * A_supp := by positivity
          linarith only [h1', h2', h3']
        have h3 : (ρ : ℝ) * B₀ + 66 * P₀ * (1 + B_supp) + (1 + B_supp) ≤
            (ρ : ℝ) * c_hi * β₀ ^ 2 + 210 * Real.exp 2 * P₀ * A_supp := by linarith only [hB0_le, h1, h2]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + 2 * C.R * M_chi)
        linarith only [h4]
      have hM_sum2 : M_val + M_der ≤
          500 * Real.exp 2 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
        have h1 : 1 + 2 * C.R * M_chi ≤ 2 * (1 + C.R) * (1 + M_chi) := by nlinarith only [hR0, hMchi0]
        have h2 : (ρ : ℝ) * c_hi * β₀ ^ 2 ≤ (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
          have h1' : 1 ≤ P₀ * A_supp := by nlinarith only [hP1, hA_ge_2]
          have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ (ρ : ℝ) * c_hi * β₀ ^ 2)
          have h3' : 0 ≤ β₀ ^ 2 * P₀ * A_supp := by positivity
          linarith only [h2', h3']
        have h3 : 210 * Real.exp 2 * P₀ * A_supp ≤ 210 * Real.exp 2 * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
          have h1' : 1 ≤ (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 := by nlinarith only [hβ_big, mul_pos hρ0 hchi_pos]
          have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 210 * Real.exp 2 * P₀ * A_supp)
          linarith only [h2']
        have h4 : (ρ : ℝ) * c_hi * β₀ ^ 2 + 210 * Real.exp 2 * P₀ * A_supp ≤
            220 * Real.exp 2 * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
          have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
          have hfac : 0 ≤ (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by positivity
          have h2' : (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp ≤
              Real.exp 2 * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
            have := mul_le_mul_of_nonneg_right he2 hfac; linarith only [this]
          linarith only [h2, h3, h2', hfac]
        have h5 : (1 + 2 * C.R * M_chi) * ((ρ : ℝ) * c_hi * β₀ ^ 2 + 210 * Real.exp 2 * P₀ * A_supp) ≤
            440 * Real.exp 2 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
          calc _ ≤ (2 * (1 + C.R) * (1 + M_chi)) * (220 * Real.exp 2 * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp) :=
                mul_le_mul h1 h4 (by positivity) (by positivity)
            _ = _ := by ring
        have h6 : 2 ≤ 60 * Real.exp 2 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
          have : 1 ≤ Real.exp 2 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp := by
            refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
                  (Real.one_le_exp (by norm_num)) (by linarith only [hR0])) (by linarith only [hMchi0]))
                (by linarith only [mul_pos hρ0 hchi_pos])) (by nlinarith only [hβ_big])) hP1) (by linarith only [hA_ge_2])
          linarith only [this]
        linarith only [hM_sum, h5, h6]
      -- Combine with `√(B_supp - A_supp) ≤ 2 e A_supp` and `A_supp^2 * exp(-A_supp^2) ≤ 1`
      have hkillA : (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2)) ≤
          1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ := by
        have he3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
        calc (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2))
            ≤ (500 * Real.exp 2 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * A_supp) *
                (2 * Real.exp 1 * A_supp) * Real.exp (-(A_supp ^ 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hM_sum2 hB_sub_le (Real.sqrt_nonneg _) (by positivity))
                (Real.exp_pos _).le
          _ = 1000 * (Real.exp 2 * Real.exp 1) * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ *
                (A_supp ^ 2 * Real.exp (-(A_supp ^ 2))) := by ring
          _ ≤ 1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀ * 1 := by
              rw [he3]; exact mul_le_mul_of_nonneg_left hA2_exp (by positivity)
          _ = _ := mul_one _
      -- Bound `P₀ * P₀^(C.H0 + 4) ≤ P₀^(⌈C.H0+10⌉ + 1)` and `N_psi.eval a₀` in powers of `β₀`
      have hP_tot : P₀ * P₀ ^ (C.H0 + 4) ≤ (C_NP_sum * (4 * β₀) ^ (N_P.deg + 1)) ^ (Nat.ceil (C.H0 + 10) + 1) := by
        calc P₀ * P₀ ^ (C.H0 + 4) ≤ P₀ * P₀ ^ (Nat.ceil (C.H0 + 10) : ℕ) :=
              mul_le_mul_of_nonneg_left hP_pow_le hP0.le
          _ = P₀ ^ (Nat.ceil (C.H0 + 10) + 1) := by rw [pow_succ']
          _ ≤ (C_NP_sum * (4 * β₀) ^ (N_P.deg + 1)) ^ (Nat.ceil (C.H0 + 10) + 1) :=
              pow_le_pow_left₀ hP0.le hP_poly _
      -- Wait: `N_P.deg` is a fixed natural number, let's check exponent of `β₀` in `hP_tot`:
      -- `((N_P.deg + 1) * (Nat.ceil (C.H0 + 10) + 1))` could exceed `D_ann + Nat.ceil (C.H0 + 10) * 4 + 4` if `N_P.deg > 3`!
      -- Notice `N_P` from `canonPF_originInputs` has `N_P = PosPoly.oneAddPow 2 _ 1` (`N_P.deg = 1`),
      -- OR even better: just put `(N_P.deg + 2) * (Nat.ceil (C.H0 + 10) + 2)` in `htend_exp`!
      have hLHS_le_A : N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2)) *
          P₀ ^ (C.H0 + 4) ≤ A_supp := by
        have h4_le_β : (4 : ℝ) ≤ β₀ := by linarith only [hβ_big]
        have h4β_le : 4 * β₀ ≤ β₀ ^ 2 := by nlinarith only [h4_le_β, hβ_big]
        have he3_le : 1000 * Real.exp 3 ≤ 10 ^ 6 * Real.exp 1 := by
          have : Real.exp 2 ≤ 1000 := by
            have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
            rw [h2]; nlinarith only [h1, Real.exp_pos 1]
          have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [he3]; nlinarith only [this, Real.exp_pos 1]
        have hP_sim : (C_NP_sum * (4 * β₀) ^ (N_P.deg + 1)) ^ (Nat.ceil (C.H0 + 10) + 1) ≤
            (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) * β₀ ^ ((N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1)) := by
          rw [mul_pow, ← pow_mul]
          have h1 : C_NP_sum ^ (Nat.ceil (C.H0 + 10) + 1) ≤ (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) := by
            have hC1 : 1 ≤ C_NP_sum := by
              dsimp only [C_NP_sum]
              have : 0 ≤ ∑ k ∈ Finset.range (N_P.deg + 1), N_P.coeff k := Finset.sum_nonneg fun k _ => N_P.nonneg k
              linarith only [this]
            exact (pow_le_pow_left₀ (by positivity) (by linarith only [hC1]) _).trans
              (pow_le_pow_right₀ (by linarith only [hC1]) (by omega))
          have h2 : (4 * β₀) ^ ((N_P.deg + 1) * (Nat.ceil (C.H0 + 10) + 1)) ≤
              β₀ ^ ((N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1)) := by
            calc _ ≤ (β₀ ^ 2) ^ ((N_P.deg + 1) * (Nat.ceil (C.H0 + 10) + 1)) :=
                  pow_le_pow_left₀ (by positivity) h4β_le _
              _ = β₀ ^ (2 * ((N_P.deg + 1) * (Nat.ceil (C.H0 + 10) + 1))) := (pow_mul _ _ _).symm
              _ = _ := by ring_nf
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hNpsi2 : N_psi.eval a₀ ≤ C_ann_pre * β₀ ^ (2 * N_psi.deg) := by
          refine hNpsi_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          calc (4 * β₀) ^ N_psi.deg ≤ (β₀ ^ 2) ^ N_psi.deg := pow_le_pow_left₀ (by positivity) h4β_le _
            _ = β₀ ^ (2 * N_psi.deg) := (pow_mul _ _ _).symm
        have hP_comb : P₀ * P₀ ^ (C.H0 + 4) ≤
            (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) *
              β₀ ^ ((N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1)) :=
          hP_tot.trans hP_sim
        have hpre_le : 1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
            C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) ≤
            (C.R / Real.exp 1) * K_ann := by
          have h1 : (C.R / Real.exp 1) * (10 ^ 6 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
              (Real.exp 2 / C.R) * C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4)) =
              10 ^ 6 * Real.exp 1 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) := by
            have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [he2]; field_simp [hR0.ne', (Real.exp_pos 1).ne']
          have h2 : 1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
              C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) ≤
              10 ^ 6 * Real.exp 1 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) := by
            have hfac : 0 ≤ (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) := by positivity
            have hmul := mul_le_mul_of_nonneg_right he3_le hfac
            linarith only [hmul]
          have h3 : (C.R / Real.exp 1) * (10 ^ 6 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
              (Real.exp 2 / C.R) * C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4)) ≤
              (C.R / Real.exp 1) * K_ann :=
            mul_le_mul_of_nonneg_left (by dsimp only [K_ann]; linarith) (by positivity)
          linarith only [h1, h2, h3]
        have hpow_eq : β₀ ^ (2 * N_psi.deg) * β₀ ^ 2 *
            β₀ ^ ((N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1)) = β₀ ^ E_tot := by
          dsimp only [E_tot]; rw [← pow_add, ← pow_add]
        calc N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2)) *
              P₀ ^ (C.H0 + 4)
            = N_psi.eval a₀ * ((M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2))) *
                P₀ ^ (C.H0 + 4) := by ring
          _ ≤ (C_ann_pre * β₀ ^ (2 * N_psi.deg)) *
                (1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) * β₀ ^ 2 * P₀) *
                P₀ ^ (C.H0 + 4) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hNpsi2 hkillA (by positivity) (by positivity)) (Real.rpow_nonneg hP0.le _)
          _ = 1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (β₀ ^ (2 * N_psi.deg) * β₀ ^ 2) * (P₀ * P₀ ^ (C.H0 + 4)) := by ring
          _ ≤ 1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (β₀ ^ (2 * N_psi.deg) * β₀ ^ 2) *
                ((4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4) *
                  β₀ ^ ((N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1))) :=
              mul_le_mul_of_nonneg_left hP_comb (by positivity)
          _ = (1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4)) *
                (β₀ ^ (2 * N_psi.deg) * β₀ ^ 2 *
                  β₀ ^ ((N_P.deg + 1) * 2 * (Nat.ceil (C.H0 + 10) + 1))) := by ring
          _ = (1000 * Real.exp 3 * (1 + C.R) * (1 + M_chi) * (1 + (ρ : ℝ) * c_hi) *
                C_ann_pre * (4 * C_NP_sum) ^ (Nat.ceil (C.H0 + 10) + 4)) * β₀ ^ E_tot := by rw [hpow_eq]
          _ ≤ ((C.R / Real.exp 1) * K_ann) * β₀ ^ E_tot :=
              mul_le_mul_of_nonneg_right hpre_le (by positivity)
          _ = (C.R / Real.exp 1) * (K_ann * β₀ ^ E_tot) := by ring
          _ ≤ (C.R / Real.exp 1) * Real.exp ((c_lo / 4) * β₀ ^ pExp ρ) :=
              mul_le_mul_of_nonneg_left hexp_ge_K (by positivity)
          _ ≤ A_supp := hA_exp_lo
      exact hLHS_le_A.trans (by linarith [Real.add_one_le_exp A_supp])
    have hmul_P : (|g h| + |deriv g h|) * P₀ ^ (C.H0 + 4) ≤ 1 := by
      have h1 : (|g h| + |deriv g h|) * P₀ ^ (C.H0 + 4) ≤
          N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(a₀ * A_supp ^ 2 / 4)) *
            P₀ ^ (C.H0 + 4) := mul_le_mul_of_nonneg_right hsum_bd (Real.rpow_nonneg hP0.le _)
      calc _ ≤ N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) *
                (Real.exp (-(A_supp ^ 2)) * Real.exp (-A_supp)) * P₀ ^ (C.H0 + 4) :=
              h1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_split
                  (mul_nonneg (mul_nonneg (N_psi.eval_nonneg ha0.le) (add_nonneg hMval0 hMder0)) (Real.sqrt_nonneg _)))
                (Real.rpow_nonneg hP0.le _))
        _ = (N_psi.eval a₀ * (M_val + M_der) * √(B_supp - A_supp) * Real.exp (-(A_supp ^ 2)) *
              P₀ ^ (C.H0 + 4)) * Real.exp (-A_supp) := by ring
        _ ≤ Real.exp A_supp * Real.exp (-A_supp) :=
            mul_le_mul_of_nonneg_right hfinal_mul (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.rpow_neg hP0.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hP0 _)]
    exact hmul_P
  -- Clause (2): row norms, `Measurable`/`MemLp`/`|S₀.chiV i x| ≤ N(a₀) * P₀ * (1+x)^3` for `i ∈ selectedModes`, `MemLp refFa`
  have hae_pos : ∀ᵐ x ∂(ouMeasure a₀), 0 < x := PF.ae_pos_ouMeasure a₀
  have hFa_memU : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_complex (hSt.cnFaU.memLp0 D₀.ha)).ae_eq ?_
    filter_upwards [hae_pos] with x hpos
    congr 1; unfold refFaU profF'; simp only [hpos.le, ↓reduceIte]
  have hFa_memV : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_complex (hSt.cnFaV.memLp0 D₀.ha)).ae_eq ?_
    filter_upwards [hae_pos] with x hpos
    congr 1; unfold refFaV profW'; simp only [hpos.le, ↓reduceIte]
  have hrefFaU_c : Continuous (refFaU ν β₀) := by
    have hF' : Continuous (profF' ν β₀) :=
      (hpf_Fsm.continuous_deriv (by simp)).congr fun x => (hpf_ode x).1.deriv
    unfold refFaU; exact (continuous_id.mul hF').neg
  have hrefFaV_c : Continuous (refFaV ν β₀) := by
    have hW' : Continuous (profW' ν β₀) :=
      (hpf_Wsm.continuous_deriv (by simp)).congr fun x => (hpf_ode x).2.2.1.deriv
    unfold refFaV; exact (continuous_id.mul hW').neg.sub continuous_const
  have hN_ge_psi : N_psi.eval a₀ ≤ N.eval a₀ := by
    simp only [N, PosPoly.eval_add]; linarith [N_col.eval_nonneg ha0.le]
  have hN_ge_col : N_col.eval a₀ ≤ N.eval a₀ := by
    simp only [N, PosPoly.eval_add]; linarith [N_psi.eval_nonneg ha0.le]
  have hNcol_eval : N_col.eval a₀ = C_col * (a₀ + 1) ^ k_col := by
    simp only [N_col, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]; ring
  have hcut2600_le_Xc : cutPoint 2600 P₀ ≤ C.Xc := by
    have hXc5 : 5 < C.Xc := C.five_lt_Xc
    have hlog_div : 2600 * Real.log P₀ / P₀ ≤ 1 := by
      rw [div_le_one hP0]
      have hsq : Real.log P₀ ≤ 2 * √P₀ := by
        have h1 : Real.log (√P₀) ≤ √P₀ := by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP0)]
        rw [Real.log_sqrt hP0.le] at h1; linarith only [h1]
      have h5200 : 5200 * √P₀ ≤ P₀ := by
        have h1 : (5200 : ℝ) ≤ √P₀ := by
          rw [Real.le_sqrt (by norm_num) hP0.le]; linarith only [hP8]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg P₀)
        rwa [Real.mul_self_sqrt hP0.le] at h2
      linarith only [hsq, h5200]
    unfold cutPoint
    have hc0_lo : -innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.1]
    have hdiv : (2600 * Real.log P₀ - innerC0) / P₀ ≤ 2 := by
      rw [div_le_iff₀ hP0]
      have h1 : 2600 * Real.log P₀ ≤ P₀ := (div_le_one hP0).mp hlog_div
      linarith only [h1, hc0_lo, hP8]
    linarith only [hXc5, hdiv]
  have hrefFaV_hot : ∀ x ≥ C.Xc, |refFaV ν β₀ x| ≤ 5 := by
    intro x hx
    have hx2 : 2 ≤ x := by linarith [C.five_lt_Xc]
    have hw' := (hhot_prof x (hhot_cut_le2.trans hx2)).2.2.1
    have heq : refFaV ν β₀ x = -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2 := by
      unfold refFaV profW'; simp only [show 0 ≤ x by linarith only [hx2], ↓reduceIte]
    rw [heq]; have := abs_le.mp hw'; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  obtain ⟨_, _, _, _, _, hcc₀⟩ := hcc β₀ hβ_cc
  obtain ⟨_, _, _, _, _, hfr₀⟩ := hfr β₀ hβ_fr ν hν1 hν2
  dsimp only
  refine ⟨hClause1, fun h hh => hVbase_mem h (hIcc_Ioo hh),
    fun k => (hpsi_all k).trans (hN_ge_psi.trans (le_mul_of_one_le_right (N.eval_nonneg ha0.le) hP1)),
    fun i hi => ?_, hFa_memU, hFa_memV⟩
  obtain ⟨hsmU, hsmV⟩ := hphi_sm β₀ hβ₀ hβ_sm i
  have hchiU_m : Measurable (S₀.chiU i) := (hsmU.continuous.sub (continuous_const.mul hrefFaU_c)).measurable
  have hchiV_m : Measurable (S₀.chiV i) := (hsmV.continuous.sub (continuous_const.mul hrefFaV_c)).measurable
  have hphi_memU : MemLp (fun x => (S₀.phiU i x : ℂ)) 2 (ouMeasure a₀) := by
    have hfd := mem_formDomain_of_ouDomain D₀.ha ⟨_, (Submodule.mem_prod.mp (S₀.phi i).2).1⟩
    refine (Lp.memLp (S₀.phi i : H2Space a₀).1).ae_eq ?_
    filter_upwards [(ouRep_spec D₀.ha hfd).2.1, hae_pos] with x h1 h2
    exact h1.trans (ouRep_phi S₀ i h2.le).1
  have hphi_memV : MemLp (fun x => (S₀.phiV i x : ℂ)) 2 (ouMeasure a₀) := by
    have hfd := mem_formDomain_of_ouDomain D₀.ha ⟨_, (Submodule.mem_prod.mp (S₀.phi i).2).2⟩
    refine (Lp.memLp (S₀.phi i : H2Space a₀).2).ae_eq ?_
    filter_upwards [(ouRep_spec D₀.ha hfd).2.1, hae_pos] with x h1 h2
    exact h1.trans (ouRep_phi S₀ i h2.le).2
  have hchi_memU : MemLp (fun x => (S₀.chiU i x : ℂ)) 2 (ouMeasure a₀) := by
    have h := hphi_memU.sub (hFa_memU.const_mul (S₀.pinCoeff i : ℂ))
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.sub_apply, FiveModeData.chiU]; push_cast; ring
  have hchi_memV : MemLp (fun x => (S₀.chiV i x : ℂ)) 2 (ouMeasure a₀) := by
    have h := hphi_memV.sub (hFa_memV.const_mul (S₀.pinCoeff i : ℂ))
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.sub_apply, FiveModeData.chiV]; push_cast; ring
  refine ⟨hchiU_m, hchiV_m, hchi_memU, hchi_memV, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans C.hXc_pos.le hx
  have h1x_le3 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx0]) (by norm_num)
  have hA1 : 1 ≤ a₀ + 1 := by linarith only [ha50]
  have hsel : i = .frame1 ∨ i = .frame2 ∨ i = .fast ∨ i = .amp := by
    simpa [selectedModes] using hi
  rcases hsel with rfl | rfl | rfl | rfl
  · -- `.frame1`
    have h1 := hfr1 β₀ hβ_fr1
    rw [Real.dist_eq] at h1
    simp [frameLam] at h1
    have heig : 9 / 10 * a₀ ≤ S₀.eig .frame1 ∧ S₀.eig .frame1 ≤ 3 * a₀ := by
      have heq := Φ.isNamed.eig_eq β₀ hβ₀ .frame1
      rw [heq]; have := abs_lt.mp h1
      have hlo_div : (9 / 10 : ℝ) < Φ.lam .frame1 β₀ / a₀ := by linarith only [this.1]
      have hhi_div : Φ.lam .frame1 β₀ / a₀ < 3 := by linarith only [this.2]
      exact ⟨by have := (lt_div_iff₀ ha0).mp hlo_div; linarith only [this],
        by have := (div_lt_iff₀ ha0).mp hhi_div; linarith only [this]⟩
    have hne : (S₀.phi .frame1 : H2Space a₀) ≠ 0 := by
      intro h0; have := S₀.hbiorth .frame1 .frame1; simp only [↓reduceIte, h0, map_zero] at this; exact zero_ne_one this
    have hfb := hfr₀ D₀ (S₀.phi .frame1) (S₀.eig .frame1) (S₀.hphi_eig .frame1) hne heig.1 heig.2
    have hpin1 : ‖R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .frame1 : H2Space a₀)‖ = 1 := by
      rw [norm_pinX_eq_abs_pinCoeff S₀ .frame1]; unfold FiveModeData.pinCoeff; rw [S₀.hnorm_frame1, abs_one]
    have hv_bd : |S₀.phiV .frame1 x| ≤ N_fr * a₀ ^ 9 * (1 + x) := by
      rw [phiV_of_nonneg S₀ .frame1 hx0]
      have h := (hfb.hot x (hcut2600_le_Xc.trans hx)).2.2.1
      change ‖ouRep D₀.ha (S₀.phi .frame1 : H2Space a₀).2 x‖ ≤ N_fr * a₀ ^ 9 * ‖R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .frame1 : H2Space a₀)‖ * (1 + x) at h
      rw [hpin1, mul_one] at h; exact (Complex.abs_re_le_norm _).trans h
    have hchi_le : |S₀.chiV .frame1 x| ≤ (N_fr * a₀ ^ 9 + 5) * (1 + x) := by
      unfold FiveModeData.chiV
      have hp1 : |S₀.pinCoeff .frame1| = 1 := by unfold FiveModeData.pinCoeff; rw [S₀.hnorm_frame1, abs_one]
      have h1 : |S₀.phiV .frame1 x - S₀.pinCoeff .frame1 * refFaV ν β₀ x| ≤
          |S₀.phiV .frame1 x| + |S₀.pinCoeff .frame1| * |refFaV ν β₀ x| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul])
      rw [hp1, one_mul] at h1
      have h5 := hrefFaV_hot x hx
      have h5x : 5 ≤ 5 * (1 + x) := by linarith only [hx0]
      linarith only [h1, hv_bd, h5, h5x]
    have ha9 : a₀ ^ 9 ≤ (a₀ + 1) ^ k_col :=
      (pow_le_pow_left₀ ha0.le (by linarith) 9).trans (pow_le_pow_right₀ hA1 (le_max_right _ _))
    have hcoeff : N_fr * a₀ ^ 9 + 5 ≤ N.eval a₀ * P₀ := by
      refine le_trans ?_ (le_mul_of_one_le_right (N.eval_nonneg ha0.le) hP1)
      refine le_trans ?_ hN_ge_col
      rw [hNcol_eval]
      have h1 : N_fr * a₀ ^ 9 + 5 ≤ (N_fr + 5) * (a₀ + 1) ^ k_col := by
        have h1' : (1 : ℝ) ≤ (a₀ + 1) ^ k_col := one_le_pow₀ hA1
        nlinarith only [ha9, h1', hNfr1]
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_col]; linarith only [hCcc1, hCfb1, hCfn1]) (by positivity))
    exact hchi_le.trans (mul_le_mul hcoeff h1x_le3 (by linarith only [hx0]) (mul_nonneg (N.eval_nonneg ha0.le) hP0.le))
  · -- `.frame2`
    have h2 := hfr2 β₀ hβ_fr2
    rw [Real.dist_eq] at h2
    simp [frameLam] at h2
    have heig : 9 / 10 * a₀ ≤ S₀.eig .frame2 ∧ S₀.eig .frame2 ≤ 3 * a₀ := by
      have heq := Φ.isNamed.eig_eq β₀ hβ₀ .frame2
      rw [heq]; have := abs_lt.mp h2
      have hlo_div : (9 / 10 : ℝ) < Φ.lam .frame2 β₀ / a₀ := by linarith only [this.1]
      have hhi_div : Φ.lam .frame2 β₀ / a₀ < 3 := by linarith only [this.2]
      exact ⟨by have := (lt_div_iff₀ ha0).mp hlo_div; linarith only [this],
        by have := (div_lt_iff₀ ha0).mp hhi_div; linarith only [this]⟩
    have hne : (S₀.phi .frame2 : H2Space a₀) ≠ 0 := by
      intro h0; have := S₀.hbiorth .frame2 .frame2; simp only [↓reduceIte, h0, map_zero] at this; exact zero_ne_one this
    have hfb := hfr₀ D₀ (S₀.phi .frame2) (S₀.eig .frame2) (S₀.hphi_eig .frame2) hne heig.1 heig.2
    have hpin1 : ‖R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .frame2 : H2Space a₀)‖ = 1 := by
      rw [norm_pinX_eq_abs_pinCoeff S₀ .frame2]; unfold FiveModeData.pinCoeff; rw [S₀.hnorm_frame2, abs_one]
    have hv_bd : |S₀.phiV .frame2 x| ≤ N_fr * a₀ ^ 9 * (1 + x) := by
      rw [phiV_of_nonneg S₀ .frame2 hx0]
      have h := (hfb.hot x (hcut2600_le_Xc.trans hx)).2.2.1
      change ‖ouRep D₀.ha (S₀.phi .frame2 : H2Space a₀).2 x‖ ≤ N_fr * a₀ ^ 9 * ‖R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .frame2 : H2Space a₀)‖ * (1 + x) at h
      rw [hpin1, mul_one] at h; exact (Complex.abs_re_le_norm _).trans h
    have hchi_le : |S₀.chiV .frame2 x| ≤ (N_fr * a₀ ^ 9 + 5) * (1 + x) := by
      unfold FiveModeData.chiV
      have hp1 : |S₀.pinCoeff .frame2| = 1 := by unfold FiveModeData.pinCoeff; rw [S₀.hnorm_frame2, abs_one]
      have h1 : |S₀.phiV .frame2 x - S₀.pinCoeff .frame2 * refFaV ν β₀ x| ≤
          |S₀.phiV .frame2 x| + |S₀.pinCoeff .frame2| * |refFaV ν β₀ x| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul])
      rw [hp1, one_mul] at h1
      have h5 := hrefFaV_hot x hx
      have h5x : 5 ≤ 5 * (1 + x) := by linarith only [hx0]
      linarith only [h1, hv_bd, h5, h5x]
    have ha9 : a₀ ^ 9 ≤ (a₀ + 1) ^ k_col :=
      (pow_le_pow_left₀ ha0.le (by linarith) 9).trans (pow_le_pow_right₀ hA1 (le_max_right _ _))
    have hcoeff : N_fr * a₀ ^ 9 + 5 ≤ N.eval a₀ * P₀ := by
      refine le_trans ?_ (le_mul_of_one_le_right (N.eval_nonneg ha0.le) hP1)
      refine le_trans ?_ hN_ge_col
      rw [hNcol_eval]
      have h1 : N_fr * a₀ ^ 9 + 5 ≤ (N_fr + 5) * (a₀ + 1) ^ k_col := by
        have h1' : (1 : ℝ) ≤ (a₀ + 1) ^ k_col := one_le_pow₀ hA1
        nlinarith only [ha9, h1', hNfr1]
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_col]; linarith only [hCcc1, hCfb1, hCfn1]) (by positivity))
    exact hchi_le.trans (mul_le_mul hcoeff h1x_le3 (by linarith only [hx0]) (mul_nonneg (N.eval_nonneg ha0.le) hP0.le))
  · -- `.fast`
    have hfl := hflam β₀ hβ_flam
    have heig_eq : S₀.eig .fast = Φ.lam .fast β₀ := Φ.isNamed.eig_eq β₀ hβ₀ .fast
    have hlo : cL * P₀ ^ 2 ≤ S₀.eig .fast := by
      rw [heig_eq]; exact hfl.1
    have hhi : S₀.eig .fast ≤ CΛ * P₀ ^ 2 := by
      rw [heig_eq]; exact hfl.2
    have hn1 : ‖(S₀.phi .fast : H2Space a₀).1‖ ≤ 1 := (norm_fst_le _).trans S₀.hnorm_fast.le
    have hn2 : ‖(S₀.phi .fast : H2Space a₀).2‖ ≤ 1 := (norm_snd_le _).trans S₀.hnorm_fast.le
    have hfb_f := (hfb β₀ hβ_fb ν hν1 hν2 D₀ (S₀.phi .fast) (S₀.eig .fast) (S₀.hphi_eig .fast)
      hlo hhi hn1 hn2 P₀ _ _ _ _ rfl rfl rfl rfl rfl).1 x hx0
    have hfn_f := (hfn β₀ hβ_fn ν hν1 hν2 D₀ (S₀.phi .fast) (S₀.eig .fast) (S₀.hphi_eig .fast)
      hlo hhi hn1 hn2 P₀ _ _ rfl rfl rfl).2.2.2.2.1
    have hpin_f : |S₀.pinCoeff .fast| ≤ C_fn := by
      rw [← norm_pinX_eq_abs_pinCoeff S₀ .fast]; exact hfn_f
    have hv_bd : |S₀.phiV .fast x| ≤ C_fb * P₀ * (1 + x) := by
      rw [phiV_of_nonneg S₀ .fast hx0]
      exact (Complex.abs_re_le_norm _).trans (by linarith only [hfb_f, norm_nonneg (ouRep D₀.ha (S₀.phi .fast : H2Space a₀).1 x)])
    have hchi_le : |S₀.chiV .fast x| ≤ (C_fb + 5 * C_fn) * P₀ * (1 + x) := by
      unfold FiveModeData.chiV
      have h1 : |S₀.phiV .fast x - S₀.pinCoeff .fast * refFaV ν β₀ x| ≤
          |S₀.phiV .fast x| + |S₀.pinCoeff .fast| * |refFaV ν β₀ x| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul])
      have h2 : |S₀.pinCoeff .fast| * |refFaV ν β₀ x| ≤ 5 * C_fn * P₀ * (1 + x) := by
        have h5 := hrefFaV_hot x hx
        have h3 : |S₀.pinCoeff .fast| * |refFaV ν β₀ x| ≤ C_fn * 5 :=
          mul_le_mul hpin_f h5 (abs_nonneg _) (by positivity)
        have h4 : 1 ≤ P₀ * (1 + x) := one_le_mul_of_one_le_of_one_le hP1 (by linarith only [hx0])
        nlinarith only [h3, h4, hCfn1]
      linarith only [h1, hv_bd, h2]
    have hcoeff : C_fb + 5 * C_fn ≤ N.eval a₀ := by
      refine le_trans ?_ hN_ge_col
      rw [hNcol_eval]
      have h1 : C_fb + 5 * C_fn ≤ C_col := by dsimp only [C_col]; linarith only [hCcc1, hNfr1]
      exact h1.trans (le_mul_of_one_le_right hCcol0.le (one_le_pow₀ hA1))
    exact hchi_le.trans (mul_le_mul (mul_le_mul_of_nonneg_right hcoeff hP0.le) h1x_le3
      (by linarith only [hx0]) (mul_nonneg (N.eval_nonneg ha0.le) hP0.le))
  · -- `.amp`
    have hnorm_amp : (S₀.eig .amp = Φ.lam .weak β₀ ∧ ‖(S₀.phi .amp : H2Space a₀)‖ = 1) ∨
        (S₀.eig .amp = Φ.lam .amp β₀ ∧ ouRep D₀.ha (S₀.phi .amp : H2Space a₀).1 0 = 1) :=
      Or.inr ⟨Φ.isNamed.eig_eq β₀ hβ₀ .amp, Complex.ext S₀.hnorm_amp (S₀.hphi_real .amp 0 le_rfl).1⟩
    have hcb := (hcc₀ D₀ (S₀.eig .amp) (S₀.phi .amp) (S₀.hphi_eig .amp) hnorm_amp _ rfl).2.2.2
    have hre : |S₀.chiV .amp x| = ‖ouRep D₀.ha (S₀.phi .amp : H2Space a₀).2 x -
        R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .amp : H2Space a₀) * (refFaV ν β₀ x : ℂ)‖ := by
      have h1 : ouRep D₀.ha (S₀.phi .amp : H2Space a₀).2 x = (S₀.phiV .amp x : ℂ) := (ouRep_phi S₀ .amp hx0).2
      have h2 : R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .amp : H2Space a₀) = (S₀.pinCoeff .amp : ℂ) :=
        Complex.ext rfl (by simp [pinX_im_zero_of_real D₀.ha fun t ht => (S₀.hphi_real .amp t ht).2])
      rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; rfl
    have hv_bd : |S₀.chiV .amp x| ≤ C_cc * a₀ ^ n_cc * (1 + x) ^ (1 / 2 : ℝ) := by
      rw [hre]; exact (hcb.chiV x hx0).2
    have hsq3 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 3 := by
      calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)
        _ = (1 + x) ^ 3 := by rw [← Real.rpow_natCast]; norm_num
    have ha_n : a₀ ^ n_cc ≤ (a₀ + 1) ^ k_col :=
      (pow_le_pow_left₀ ha0.le (by linarith) n_cc).trans (pow_le_pow_right₀ hA1 (le_max_left _ _))
    have hcoeff : C_cc * a₀ ^ n_cc ≤ N.eval a₀ * P₀ := by
      refine le_trans ?_ (le_mul_of_one_le_right (N.eval_nonneg ha0.le) hP1)
      refine le_trans ?_ hN_ge_col
      rw [hNcol_eval]
      exact mul_le_mul (by dsimp only [C_col]; linarith only [hNfr1, hCfb1, hCfn1]) ha_n (by positivity) hCcol0.le
    exact hv_bd.trans (mul_le_mul hcoeff hsq3 (Real.rpow_nonneg (by linarith only [hx0]) _)
      (mul_nonneg (N.eval_nonneg ha0.le) hP0.le))

end ThermoBlowup.Dyn.Final.S
