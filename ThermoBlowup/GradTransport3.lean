/-
Copyright (c) 2026. All rights reserved.

# Track G, File 3: Two-variable chain rule, moving-endpoint Leibniz rule, piecewise-`C²` odd Duhamel formula, and short-time weighted gradient smoothing

This file establishes the analytic core for Milestone G2 (Part 2):

1. **`hasDerivAt_comp_two`**: Elementary MVT-based chain rule for `t ↦ u (g t) (h t)` when `u`
   is differentiable in its first argument at `(g t₀, h t₀)` and continuously differentiable in
   its second argument near `(g t₀, h t₀)`.
2. **`moving_integral_change_var`**: Local moving-endpoint Leibniz rule
   `d/dt ∫_0^{ζ(t)} g(t, x) dx = ∫_0^{ζ(t)} g_t(t, x) dx + ζ'(t) g(t, ζ(t))`
   proved via straightening `x = ζ(t) y`, requiring regularity ONLY on the moving region
   `{(t, x) : t ∈ (a, b), x ∈ [0, ζ(t)]}`.
3. **`integral_mul_deriv2_oddExt`**: Two integrations by parts `∫ φ * oddExt f'' = ∫ φ'' * oddExt f`
   for compactly supported `C²` test functions `φ` and `C²` functions `f` on `[0, 1]` with
   `f(0) = f(1) = 0` (the interior boundary terms at integers cancel by continuity of `evenExt f'`).
4. **`odd_duhamel_representation` & `odd_duhamel_deriv`**: Exact Duhamel representation and
   first spatial derivative on ANY subinterval `[θ₀, θ₁] ⊆ [0, T]` for solutions of
   `u_θ = u_yy + β(θ) y u_y` on `[0, T] × [0, 1]` with zero Dirichlet boundary conditions.
   Crucially, no derivatives of `β` appear anywhere in the representation or estimates.
5. **`short_time_u_grad_sup` & `short_time_u_grad_L1`**: Short-time weighted `L^∞` and `L¹`
   gradient smoothing with weight `exp(B y²)` via `weighted_heatSGx_sup`, `weighted_heatSGx_L1`,
   and Volterra absorption (`∫_a^b (√(b - r) * √(r - a))⁻¹ dr ≤ 4`).
-/
import ThermoBlowup.GradTransport1
import ThermoBlowup.GradTransport2
import ThermoBlowup.Duhamel

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.GradTransport

/-! ### 1. Elementary two-variable chain rule and moving-endpoint Leibniz rule -/

/-- Elementary MVT-based chain rule for `t ↦ u (g t) (h t)`. -/
lemma hasDerivAt_comp_two {u ut ux : ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {t₀ g' h' : ℝ}
    (hg : HasDerivAt g g' t₀) (hh : HasDerivAt h h' t₀)
    (hut : HasDerivAt (fun s => u s (h t₀)) (ut (g t₀) (h t₀)) (g t₀))
    (hux : ∀ᶠ s in 𝓝 (g t₀), ∀ y, HasDerivAt (u s) (ux s y) y)
    (huxc : ContinuousAt (Function.uncurry ux) (g t₀, h t₀)) :
    HasDerivAt (fun t => u (g t) (h t)) (ut (g t₀) (h t₀) * g' + ux (g t₀) (h t₀) * h') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hterm2 : Tendsto (slope (fun t => u (g t) (h t₀)) t₀) (𝓝[≠] t₀)
      (𝓝 (ut (g t₀) (h t₀) * g')) :=
    hasDerivAt_iff_tendsto_slope.mp (hut.comp t₀ hg)
  have hsh : Tendsto (slope h t₀) (𝓝[≠] t₀) (𝓝 h') :=
    hasDerivAt_iff_tendsto_slope.mp hh
  have hnear : ∀ᶠ t in 𝓝[≠] t₀, ∀ y, HasDerivAt (u (g t)) (ux (g t) y) y :=
    (hg.continuousAt.tendsto.eventually hux).filter_mono nhdsWithin_le_nhds
  -- For each `t` where `u (g t)` is differentiable everywhere, MVT gives `ξ t` between `h t₀` and `h t`
  have hξ_ex : ∀ t, (∀ y, HasDerivAt (u (g t)) (ux (g t) y) y) →
      ∃ ξ, |ξ - h t₀| ≤ |h t - h t₀| ∧ u (g t) (h t) - u (g t) (h t₀) = ux (g t) ξ * (h t - h t₀) := by
    intro t ht
    rcases lt_trichotomy (h t₀) (h t) with hlt | heq | hgt
    · have hcont : ContinuousOn (u (g t)) (Icc (h t₀) (h t)) :=
        fun y _ => (ht y).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hval⟩ := exists_hasDerivAt_eq_slope (u (g t)) (ux (g t)) hlt hcont
        (fun y _ => ht y)
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]
        linarith [hξ.2]
      · have hne : h t - h t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [hval, div_mul_cancel₀ _ hne]
    · refine ⟨h t₀, by simp, ?_⟩
      rw [heq, sub_self, sub_self, mul_zero]
    · have hcont : ContinuousOn (u (g t)) (Icc (h t) (h t₀)) :=
        fun y _ => (ht y).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hval⟩ := exists_hasDerivAt_eq_slope (u (g t)) (ux (g t)) hgt hcont
        (fun y _ => ht y)
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hgt)]
        linarith [hξ.1]
      · have hne : h t₀ - h t ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have h1 : u (g t) (h t₀) - u (g t) (h t) = ux (g t) ξ * (h t₀ - h t) := by
          rw [hval, div_mul_cancel₀ _ hne]
        linarith
  classical
  let ξ : ℝ → ℝ := fun t =>
    if ht : ∀ y, HasDerivAt (u (g t)) (ux (g t) y) y then (hξ_ex t ht).choose else h t₀
  have hξ_dist : ∀ t, |ξ t - h t₀| ≤ |h t - h t₀| := by
    intro t; simp only [ξ]; split_ifs with ht
    · exact (hξ_ex t ht).choose_spec.1
    · simp
  have hξ_tend : Tendsto ξ (𝓝[≠] t₀) (𝓝 (h t₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun t => ‖h t - h t₀‖) (𝓝[≠] t₀) (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hh.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t => ?_) h0
    simpa [Real.norm_eq_abs] using hξ_dist t
  have hpair : Tendsto (fun t => (g t, ξ t)) (𝓝[≠] t₀) (𝓝 (g t₀, h t₀)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hξ_tend
  have hux_tend : Tendsto (fun t => ux (g t) (ξ t)) (𝓝[≠] t₀) (𝓝 (ux (g t₀) (h t₀))) :=
    huxc.tendsto.comp hpair
  have hterm1 : Tendsto (fun t => ux (g t) (ξ t) * slope h t₀ t) (𝓝[≠] t₀)
      (𝓝 (ux (g t₀) (h t₀) * h')) := hux_tend.mul hsh
  refine (hterm2.add hterm1).congr' ?_
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht hne
  have hspec : u (g t) (h t) - u (g t) (h t₀) = ux (g t) (ξ t) * (h t - h t₀) := by
    simp only [ξ]
    split_ifs
    exact (hξ_ex t ht).choose_spec.2
  simp only [slope_def_field]
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  linarith [hspec]

/-- Local moving-endpoint Leibniz rule proved by straightening `x = ζ(t) y`, requiring regularity
only on the moving region `{(t, x) : t ∈ (a, b), x ∈ [0, ζ(t)]}`. -/
theorem moving_integral_change_var {g gt gx : ℝ → ℝ → ℝ} {ζ ζs : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hζpos : ∀ t ∈ Ioo a b, 0 < ζ t)
    (hζd : ∀ t ∈ Ioo a b, HasDerivAt ζ (ζs t) t) (hζsc : ContinuousOn ζs (Ioo a b))
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 (ζ p.1 * p.2)) (Ioo a b ×ˢ Icc 0 1))
    (hgtc : ContinuousOn (fun p : ℝ × ℝ => gt p.1 (ζ p.1 * p.2)) (Ioo a b ×ˢ Icc 0 1))
    (hgxc : ContinuousOn (fun p : ℝ × ℝ => gx p.1 (ζ p.1 * p.2)) (Ioo a b ×ˢ Icc 0 1))
    (hgd_x : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (g t₀) (gx t₀ (ζ t₀ * y)) (ζ t₀ * y))
    (hgd_t : ∀ t ∈ Ioo a b, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => g r (ζ r * y)) (gt t (ζ t * y) + ζs t * y * gx t (ζ t * y)) t) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..ζ t, g t x)
      ((∫ x in (0 : ℝ)..ζ t₀, gt t₀ x) + ζs t₀ * g t₀ (ζ t₀)) t₀ := by
  -- Choose `η > 0` so `[t₀ - η, t₀ + η] ⊆ (a, b)`
  set η : ℝ := min (t₀ - a) (b - t₀) / 2 with hηdef
  have hη : 0 < η := by
    have h1 : 0 < t₀ - a := sub_pos.mpr ht₀.1
    have h2 : 0 < b - t₀ := sub_pos.mpr ht₀.2
    positivity
  have hsub : Icc (t₀ - η) (t₀ + η) ⊆ Ioo a b := fun t ht => by
    have h1 : η ≤ (t₀ - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have h2 : η ≤ (b - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set H : ℝ → ℝ → ℝ := fun t y => g t (ζ t * y) with hHdef
  set Ht : ℝ → ℝ → ℝ := fun t y => gt t (ζ t * y) + ζs t * y * gx t (ζ t * y) with hHtdef
  have hHtc : ContinuousOn (fun p : ℝ × ℝ => Ht p.1 p.2) (Ioo a b ×ˢ Icc 0 1) := by
    refine hgtc.add ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ζs p.1) (Ioo a b ×ˢ Icc 0 1) :=
      hζsc.comp continuousOn_fst (fun p hp => hp.1)
    exact (h1.mul continuousOn_snd).mul hgxc
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hHtc.mono (prod_mono hsub Subset.rfl))
  -- Differentiate the fixed integral `t ↦ ∫ y in 0..1, H t y` at `t₀`
  have hI_deriv : HasDerivAt (fun t => ∫ y in (0 : ℝ)..1, H t y)
      (∫ y in (0 : ℝ)..1, Ht t₀ y) t₀ := by
    have hmem : Ioo (t₀ - η) (t₀ + η) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
      hmem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [hmem] with t ht
      have ht' : t ∈ Ioo a b := hsub (Ioo_subset_Icc_self ht)
      have hct : ContinuousOn (H t) (Icc 0 1) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => g p.1 (ζ p.1 * p.2)) (f := fun y => (t, y))
          hgc (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht', hy⟩)
      rw [uIoc_of_le zero_le_one]
      exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hct : ContinuousOn (H t₀) (Icc 0 1) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => g p.1 (ζ p.1 * p.2)) (f := fun y => (t₀, y))
          hgc (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht₀, hy⟩)
      exact hct.intervalIntegrable_of_Icc zero_le_one
    · have hct : ContinuousOn (Ht t₀) (Icc 0 1) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => Ht p.1 p.2) (f := fun y => (t₀, y))
          hHtc (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht₀, hy⟩)
      rw [uIoc_of_le zero_le_one]
      exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun y hy t ht => ?_
      rw [uIoc_of_le zero_le_one] at hy
      exact hM (t, y) ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self hy⟩
    · refine Eventually.of_forall fun y hy t ht => ?_
      rw [uIoc_of_le zero_le_one] at hy
      exact hgd_t t (hsub (Ioo_subset_Icc_self ht)) y (Ioc_subset_Icc_self hy)
  -- Product rule for `t ↦ ζ t * ∫ y in 0..1, H t y`
  have hprod := (hζd t₀ ht₀).mul hI_deriv
  -- Near `t₀`, `∫ x in 0..ζ t, g t x = ζ t * ∫ y in 0..1, H t y`
  have hev : (fun t => ∫ x in (0 : ℝ)..ζ t, g t x) =ᶠ[𝓝 t₀]
      fun t => ζ t * ∫ y in (0 : ℝ)..1, H t y := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t _
    have hcv := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := g t) (c := ζ t)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcv
    rw [hHdef, hcv]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  -- Evaluate the derivative via FTC for `y ↦ y * g t₀ (ζ t₀ * y)` on `[0, 1]`
  have hInt1 : IntervalIntegrable (fun y => gt t₀ (ζ t₀ * y)) volume 0 1 :=
    (hgtc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨ht₀, hy⟩)).intervalIntegrable_of_Icc zero_le_one
  have hInt2 : IntervalIntegrable (fun y => ζs t₀ * y * gx t₀ (ζ t₀ * y)) volume 0 1 := by
    have hc : ContinuousOn (fun y => ζs t₀ * y * gx t₀ (ζ t₀ * y)) (Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).mul
        (hgxc.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht₀, hy⟩))
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hIntg : IntervalIntegrable (fun y => g t₀ (ζ t₀ * y)) volume 0 1 :=
    (hgc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨ht₀, hy⟩)).intervalIntegrable_of_Icc zero_le_one
  have hIntygx : IntervalIntegrable (fun y => y * (ζ t₀ * gx t₀ (ζ t₀ * y))) volume 0 1 := by
    have hc : ContinuousOn (fun y => y * (ζ t₀ * gx t₀ (ζ t₀ * y))) (Icc 0 1) :=
      continuousOn_id.mul (continuousOn_const.mul
        (hgxc.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht₀, hy⟩)))
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hFTC : (∫ y in (0 : ℝ)..1, (g t₀ (ζ t₀ * y) + y * (ζ t₀ * gx t₀ (ζ t₀ * y)))) =
      g t₀ (ζ t₀) := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun z => z * g t₀ (ζ t₀ * z))
          (g t₀ (ζ t₀ * y) + y * (ζ t₀ * gx t₀ (ζ t₀ * y))) y := by
      intro y hy
      rw [uIcc_of_le zero_le_one] at hy
      have h1 := (hgd_x y hy).comp y ((hasDerivAt_id' y).const_mul (ζ t₀))
      refine ((hasDerivAt_id' y).mul h1).congr_deriv ?_
      simp only [Function.comp_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIntg.add hIntygx)]
    simp only [one_mul, mul_one, zero_mul, sub_zero]
  have hgt_cv : ζ t₀ * (∫ y in (0 : ℝ)..1, gt t₀ (ζ t₀ * y)) = ∫ x in (0 : ℝ)..ζ t₀, gt t₀ x := by
    have hcv := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := gt t₀) (c := ζ t₀)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcv
    exact hcv
  have hsplit : (∫ y in (0 : ℝ)..1, Ht t₀ y) =
      (∫ y in (0 : ℝ)..1, gt t₀ (ζ t₀ * y)) +
        (ζs t₀ / ζ t₀) * (∫ y in (0 : ℝ)..1, y * (ζ t₀ * gx t₀ (ζ t₀ * y))) := by
    simp only [hHtdef]
    rw [intervalIntegral.integral_add hInt1 hInt2, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hζne : ζ t₀ ≠ 0 := (hζpos t₀ ht₀).ne'
    field_simp
  have hsum_int : (∫ y in (0 : ℝ)..1, g t₀ (ζ t₀ * y)) +
      (∫ y in (0 : ℝ)..1, y * (ζ t₀ * gx t₀ (ζ t₀ * y))) = g t₀ (ζ t₀) := by
    rw [← intervalIntegral.integral_add hIntg hIntygx, hFTC]
  have hζne : ζ t₀ ≠ 0 := (hζpos t₀ ht₀).ne'
  rw [hsplit]
  calc ζs t₀ * (∫ y in (0 : ℝ)..1, H t₀ y) +
        ζ t₀ * ((∫ y in (0 : ℝ)..1, gt t₀ (ζ t₀ * y)) +
          ζs t₀ / ζ t₀ * ∫ y in (0 : ℝ)..1, y * (ζ t₀ * gx t₀ (ζ t₀ * y)))
      = ζ t₀ * (∫ y in (0 : ℝ)..1, gt t₀ (ζ t₀ * y)) +
        ζs t₀ * ((∫ y in (0 : ℝ)..1, g t₀ (ζ t₀ * y)) +
          ∫ y in (0 : ℝ)..1, y * (ζ t₀ * gx t₀ (ζ t₀ * y))) := by
        simp only [hHdef]; field_simp; ring
    _ = (∫ x in (0 : ℝ)..ζ t₀, gt t₀ x) + ζs t₀ * g t₀ (ζ t₀) := by
        rw [hgt_cv, hsum_int]

/-! ### 2. Piecewise-`C²` integration by parts for odd 2-periodic extensions -/

/-- Joint continuity of `oddExt` when the `[0, 1]`-function vanishes at both endpoints. -/
lemma continuousOn_oddExt_param {g : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hgc : ContinuousOn (Function.uncurry g) (S ×ˢ Icc 0 1))
    (hg0 : ∀ r ∈ S, g r 0 = 0) (hg1 : ∀ r ∈ S, g r 1 = 0) :
    ContinuousOn (fun p : ℝ × ℝ => oddExt (g p.1) p.2) (S ×ˢ univ) := by
  intro p hp
  have hrS : p.1 ∈ S := hp.1
  set y := p.2
  set k : ℤ := ⌊(y + 1) / 2⌋
  have hm := triShift_mem y
  by_cases h1 : triShift y = -1
  · -- At an odd integer, `oddExt` vanishes and `|oddExt (g q.1) q.2| ≤ |g q.1 (triDist q.2)| → 0`
    have hval : oddExt (g p.1) y = 0 := by unfold oddExt; rw [h1]; norm_num
    rw [ContinuousWithinAt, hval]
    have hmap : ContinuousWithinAt (fun q : ℝ × ℝ => (q.1, triDist q.2)) (S ×ˢ univ) p :=
      continuousWithinAt_fst.prodMk (continuous_triDist.continuousAt.continuousWithinAt.comp
        continuousWithinAt_snd (mapsTo_univ _ _))
    have htd : triDist y = 1 := by unfold triDist; rw [h1]; norm_num
    have hcomp : ContinuousWithinAt (fun q : ℝ × ℝ => g q.1 (triDist q.2)) (S ×ˢ univ) p := by
      have h1' : ContinuousWithinAt (Function.uncurry g) (S ×ˢ Icc 0 1) (p.1, triDist y) :=
        hgc (p.1, triDist y) ⟨hrS, triDist_nonneg y, triDist_le_one y⟩
      exact ContinuousWithinAt.comp (g := Function.uncurry g) (f := fun q : ℝ × ℝ => (q.1, triDist q.2))
        h1' hmap fun q hq => ⟨hq.1, triDist_nonneg q.2, triDist_le_one q.2⟩
    have hlim : Tendsto (fun q : ℝ × ℝ => |g q.1 (triDist q.2)|) (𝓝[S ×ˢ univ] p) (𝓝 0) := by
      have h := hcomp.abs.tendsto
      rw [htd, hg1 p.1 hrS, abs_zero] at h
      exact h
    refine squeeze_zero_norm (fun q => ?_) hlim
    rw [Real.norm_eq_abs]
    exact abs_oddExt_le_evenExt_abs (f := g q.1) q.2
  · have hlo : 2 * (k : ℝ) - 1 < y := by
      have : -1 < triShift y := lt_of_le_of_ne hm.1 (Ne.symm h1)
      unfold triShift at this; linarith
    have hhi : y < 2 * (k : ℝ) + 1 := by
      have := hm.2; unfold triShift at this; linarith
    rcases lt_trichotomy (triShift y) 0 with hneg | hzero | hpos
    · have hlt0 : y < 2 * (k : ℝ) := by unfold triShift at hneg; linarith
      have hev : (fun q : ℝ × ℝ => oddExt (g q.1) q.2) =ᶠ[𝓝[S ×ˢ univ] p]
          fun q => -g q.1 (2 * (k : ℝ) - q.2) := by
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) :=
          isOpen_univ.prod isOpen_Ioo
        have hnhds : ((univ : Set ℝ) ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) ∈ 𝓝[S ×ˢ univ] p :=
          nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ _, hlo, hlt0⟩)
        filter_upwards [hnhds] with q hq
        have hfk : ⌊(q.2 + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
        have htz : triShift q.2 = q.2 - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        unfold oddExt; rw [htz]
        split_ifs with ha hb
        · linarith [hq.2.2]
        · ring_nf
        · exact (hb ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩).elim
      have hmem : 2 * (k : ℝ) - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hmap : ContinuousWithinAt (fun q : ℝ × ℝ => (q.1, 2 * (k : ℝ) - q.2)) (S ×ˢ univ) p :=
        continuousWithinAt_fst.prodMk (continuousWithinAt_const.sub continuousWithinAt_snd)
      have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, 2 * (k : ℝ) - q.2))
          (S ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) (S ×ˢ Icc 0 1) :=
        fun q hq => ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
      have hcomp : ContinuousWithinAt (fun q : ℝ × ℝ => -g q.1 (2 * (k : ℝ) - q.2))
          (S ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) p := by
        have h1' : ContinuousWithinAt (Function.uncurry g) (S ×ˢ Icc 0 1) (p.1, 2 * (k : ℝ) - y) :=
          hgc _ ⟨hrS, Ioo_subset_Icc_self hmem⟩
        exact (ContinuousWithinAt.comp (g := Function.uncurry g)
          (f := fun q : ℝ × ℝ => (q.1, 2 * (k : ℝ) - q.2))
          h1' (hmap.mono (prod_mono Subset.rfl (subset_univ _))) hmaps).neg
      have hnhdsEq : 𝓝[S ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))] p = 𝓝[S ×ˢ univ] p := by
        rw [show S ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ)) =
          ((univ : Set ℝ) ×ˢ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) ∩ (S ×ˢ univ) by
          ext ⟨a, b⟩; simp [and_comm]]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hlo, hlt0⟩))
      rw [ContinuousWithinAt, hnhdsEq] at hcomp
      exact (ContinuousWithinAt.congr_of_eventuallyEq hcomp hev (hev.self_of_nhdsWithin hp))
    · -- At an even integer, `oddExt` vanishes and `|oddExt (g q.1) q.2| ≤ |g q.1 (triDist q.2)| → 0`
      have hval : oddExt (g p.1) y = 0 := by unfold oddExt; rw [hzero]; norm_num
      rw [ContinuousWithinAt, hval]
      have hmap : ContinuousWithinAt (fun q : ℝ × ℝ => (q.1, triDist q.2)) (S ×ˢ univ) p :=
        continuousWithinAt_fst.prodMk (continuous_triDist.continuousAt.continuousWithinAt.comp
          continuousWithinAt_snd (mapsTo_univ _ _))
      have htd : triDist y = 0 := by unfold triDist; rw [hzero, abs_zero]
      have hcomp : ContinuousWithinAt (fun q : ℝ × ℝ => g q.1 (triDist q.2)) (S ×ˢ univ) p := by
        have h1' : ContinuousWithinAt (Function.uncurry g) (S ×ˢ Icc 0 1) (p.1, triDist y) :=
          hgc (p.1, triDist y) ⟨hrS, triDist_nonneg y, triDist_le_one y⟩
        exact ContinuousWithinAt.comp (g := Function.uncurry g) (f := fun q : ℝ × ℝ => (q.1, triDist q.2))
          h1' hmap fun q hq => ⟨hq.1, triDist_nonneg q.2, triDist_le_one q.2⟩
      have hlim : Tendsto (fun q : ℝ × ℝ => |g q.1 (triDist q.2)|) (𝓝[S ×ˢ univ] p) (𝓝 0) := by
        have h := hcomp.abs.tendsto
        rw [htd, hg0 p.1 hrS, abs_zero] at h
        exact h
      refine squeeze_zero_norm (fun q => ?_) hlim
      rw [Real.norm_eq_abs]
      exact abs_oddExt_le_evenExt_abs (f := g q.1) q.2
    · have hgt0 : 2 * (k : ℝ) < y := by unfold triShift at hpos; linarith
      have hev : (fun q : ℝ × ℝ => oddExt (g q.1) q.2) =ᶠ[𝓝[S ×ˢ univ] p]
          fun q => g q.1 (q.2 - 2 * (k : ℝ)) := by
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :=
          isOpen_univ.prod isOpen_Ioo
        have hnhds : ((univ : Set ℝ) ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) ∈ 𝓝[S ×ˢ univ] p :=
          nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ _, hgt0, hhi⟩)
        filter_upwards [hnhds] with q hq
        have hfk : ⌊(q.2 + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
        have htz : triShift q.2 = q.2 - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        unfold oddExt; rw [htz]
        have hposq : 0 < q.2 - 2 * (k : ℝ) := by linarith [hq.2.1]
        simp only [hposq, ↓reduceIte]
      have hmem : y - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hmap : ContinuousWithinAt (fun q : ℝ × ℝ => (q.1, q.2 - 2 * (k : ℝ))) (S ×ˢ univ) p :=
        continuousWithinAt_fst.prodMk (continuousWithinAt_snd.sub continuousWithinAt_const)
      have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, q.2 - 2 * (k : ℝ)))
          (S ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) (S ×ˢ Icc 0 1) :=
        fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      have hcomp : ContinuousWithinAt (fun q : ℝ × ℝ => g q.1 (q.2 - 2 * (k : ℝ)))
          (S ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) p := by
        have h1' : ContinuousWithinAt (Function.uncurry g) (S ×ˢ Icc 0 1) (p.1, y - 2 * (k : ℝ)) :=
          hgc _ ⟨hrS, Ioo_subset_Icc_self hmem⟩
        exact ContinuousWithinAt.comp (g := Function.uncurry g)
          (f := fun q : ℝ × ℝ => (q.1, q.2 - 2 * (k : ℝ)))
          h1' (hmap.mono (prod_mono Subset.rfl (subset_univ _))) hmaps
      have hnhdsEq : 𝓝[S ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)] p = 𝓝[S ×ˢ univ] p := by
        rw [show S ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) =
          ((univ : Set ℝ) ×ˢ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) ∩ (S ×ˢ univ) by
          ext ⟨a, b⟩; simp [and_comm]]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hgt0, hhi⟩))
      rw [ContinuousWithinAt, hnhdsEq] at hcomp
      exact (ContinuousWithinAt.congr_of_eventuallyEq hcomp hev (hev.self_of_nhdsWithin hp))

/-- On every open unit interval `(k, k + 1)` (`k : ℤ`), `evenExt f'` has derivative `oddExt f''`
and `oddExt f''` agrees there with a continuous function on `[k, k + 1]`. -/
lemma evenExt_hasDerivAt_Ioo {f' f'' : ℝ → ℝ}
    (hf'd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' z) z) (k : ℤ) {y : ℝ}
    (hy : y ∈ Ioo (k : ℝ) ((k + 1 : ℤ) : ℝ)) :
    HasDerivAt (evenExt f') (oddExt f'' y) y := by
  have hy2 : y < (k : ℝ) + 1 := by push_cast at hy; exact hy.2
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even `k = m + m`: `y ∈ (2m, 2m + 1)`
    have hlo : 2 * (m : ℝ) < y := by push_cast at hy; linarith [hy.1]
    have hhi : y < 2 * (m : ℝ) + 1 := by push_cast at hy; linarith [hy.2]
    have hev : evenExt f' =ᶠ[𝓝 y] fun z => f' (z - 2 * (m : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with z hz
      have hfk : ⌊(z + 1) / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      unfold evenExt triDist triShift
      rw [hfk, abs_of_pos (by linarith [hz.1])]
    have hfk : ⌊(y + 1) / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hodd : oddExt f'' y = f'' (y - 2 * (m : ℝ)) := by
      unfold oddExt triShift; rw [hfk]
      have hpos : 0 < y - 2 * (m : ℝ) := by linarith
      simp only [hpos, ↓reduceIte]
    rw [hodd]
    have hd0 : HasDerivAt f' (f'' (y - 2 * (m : ℝ))) (y - 2 * (m : ℝ)) :=
      hf'd (y - 2 * (m : ℝ)) ⟨by linarith, by linarith⟩
    have hd1 := hd0.comp y ((hasDerivAt_id' y).sub_const (2 * (m : ℝ)))
    exact (hd1.congr_deriv (by ring)).congr_of_eventuallyEq hev
  · -- Odd `k = 2m + 1`: `y ∈ (2m + 1, 2m + 2)`
    have hlo : 2 * (m : ℝ) + 1 < y := by push_cast at hy; linarith [hy.1]
    have hhi : y < 2 * (m : ℝ) + 2 := by push_cast at hy; linarith [hy.2]
    have hev : evenExt f' =ᶠ[𝓝 y] fun z => f' (2 * ((m + 1 : ℤ) : ℝ) - z) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with z hz
      have hfk : ⌊(z + 1) / 2⌋ = m + 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hz.1, hz.2]
      unfold evenExt triDist triShift
      rw [hfk, abs_of_neg (by push_cast; linarith [hz.2])]
      ring_nf
    have hfk : ⌊(y + 1) / 2⌋ = m + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hodd : oddExt f'' y = -f'' (2 * ((m + 1 : ℤ) : ℝ) - y) := by
      unfold oddExt triShift; rw [hfk]
      split_ifs with ha hb
      · push_cast at ha; linarith
      · ring_nf
      · exfalso; apply hb; push_cast; constructor <;> linarith
    rw [hodd]
    have hmem : 2 * ((m + 1 : ℤ) : ℝ) - y ∈ Ioo (0 : ℝ) 1 := by
      push_cast; constructor <;> linarith
    have hd0 : HasDerivAt f' (f'' (2 * ((m + 1 : ℤ) : ℝ) - y)) (2 * ((m + 1 : ℤ) : ℝ) - y) :=
      hf'd _ hmem
    have hd1 := hd0.comp y ((hasDerivAt_id' y).const_sub (2 * ((m + 1 : ℤ) : ℝ)))
    exact (hd1.congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- On `(k, k + 1)` (`k : ℤ`), `oddExt g` agrees with a continuous function on `[k, k + 1]`, hence
`φ * oddExt g` is `IntervalIntegrable` on `[k, k + 1]` for any continuous `φ`. -/
lemma intervalIntegrable_mul_oddExt {φ g : ℝ → ℝ} (hφc : Continuous φ)
    (hgc : ContinuousOn g (Icc 0 1)) (k : ℤ) :
    IntervalIntegrable (fun y => φ y * oddExt g y) volume (k : ℝ) ((k + 1 : ℤ) : ℝ) := by
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hc : ContinuousOn (fun y => φ y * g (y - 2 * (m : ℝ))) (Icc ((m + m : ℤ) : ℝ) ((m + m + 1 : ℤ) : ℝ)) :=
      hφc.continuousOn.mul (hgc.comp (continuousOn_id.sub continuousOn_const) fun y hy => by
        push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    refine (hc.intervalIntegrable_of_Icc hk_le).congr_ae ?_
    have hne : ∀ᵐ y ∂volume.restrict (uIoc ((m + m : ℤ) : ℝ) ((m + m + 1 : ℤ) : ℝ)),
        y ∈ Ioo ((m + m : ℤ) : ℝ) ((m + m + 1 : ℤ) : ℝ) := by
      rw [uIoc_of_le hk_le, ae_restrict_iff' measurableSet_Ioc]
      have h1 : ({((m + m + 1 : ℤ) : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [h1] with y hy hIoc
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hy⟩
    filter_upwards [hne] with y hy
    push_cast at hy
    have hfk : ⌊(y + 1) / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hodd : oddExt g y = g (y - 2 * (m : ℝ)) := by
      unfold oddExt triShift; rw [hfk]
      have hpos : 0 < y - 2 * (m : ℝ) := by linarith [hy.1]
      simp only [hpos, ↓reduceIte]
    rw [hodd]
  · have hc : ContinuousOn (fun y => φ y * (-g (2 * ((m + 1 : ℤ) : ℝ) - y)))
        (Icc ((2 * m + 1 : ℤ) : ℝ) ((2 * m + 1 + 1 : ℤ) : ℝ)) :=
      hφc.continuousOn.mul ((hgc.comp (continuousOn_const.sub continuousOn_id) fun y hy => by
        dsimp only [Pi.sub_apply, id]; push_cast at hy ⊢; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩).neg)
    refine (hc.intervalIntegrable_of_Icc hk_le).congr_ae ?_
    have hne : ∀ᵐ y ∂volume.restrict (uIoc ((2 * m + 1 : ℤ) : ℝ) ((2 * m + 1 + 1 : ℤ) : ℝ)),
        y ∈ Ioo ((2 * m + 1 : ℤ) : ℝ) ((2 * m + 1 + 1 : ℤ) : ℝ) := by
      rw [uIoc_of_le hk_le, ae_restrict_iff' measurableSet_Ioc]
      have h1 : ({((2 * m + 1 + 1 : ℤ) : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [h1] with y hy hIoc
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hy⟩
    filter_upwards [hne] with y hy
    push_cast at hy
    have hfk : ⌊(y + 1) / 2⌋ = m + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hy.1, hy.2]
    have hodd : oddExt g y = -g (2 * ((m + 1 : ℤ) : ℝ) - y) := by
      unfold oddExt triShift; rw [hfk]
      split_ifs with ha hb
      · push_cast at ha; linarith [hy.2]
      · ring_nf
      · exfalso; apply hb; push_cast; constructor <;> linarith [hy.1, hy.2]
    rw [hodd]

/-- **Piecewise-`C²` two integrations by parts for `oddExt`**:
for compactly supported `C²` test function `φ` and `f` on `[0, 1]` with `f(0) = f(1) = 0`,
`∫ φ * oddExt f'' = ∫ φ'' * oddExt f`. -/
theorem integral_mul_deriv2_oddExt {φ φ' φ'' f f' f'' : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ' : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hφ''c : Continuous φ'')
    (hsupp : ∀ y, L ≤ |y| → φ y = 0 ∧ φ' y = 0 ∧ φ'' y = 0)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hfd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'c : ContinuousOn f' (Icc 0 1))
    (hf'd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''c : ContinuousOn f'' (Icc 0 1)) :
    ∫ y, φ y * oddExt f'' y = ∫ y, φ'' y * oddExt f y := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ y).continuousAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.mpr fun y => (hφ' y).continuousAt
  have hW_deriv : ∀ y, HasDerivAt (oddExt f) (evenExt f' y) y :=
    oddExt_hasDerivAt hf0 hf1 (fun y hy => (hfd y hy).hasDerivWithinAt)
  have hWc : Continuous (oddExt f) := continuous_iff_continuousAt.mpr fun y => (hW_deriv y).continuousAt
  have hW'c : Continuous (evenExt f') :=
    hf'c.comp_continuous continuous_triDist fun y => ⟨triDist_nonneg y, triDist_le_one y⟩
  -- Choose `N : ℕ` with `max L 0 ≤ N`
  obtain ⟨N, hN⟩ := exists_nat_ge (max L 0)
  have hLN : L ≤ (N : ℝ) := le_trans (le_max_left _ _) hN
  have hN0 : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  -- Support of `φ`, `φ'`, `φ''` is contained in `[-N, N]`
  have hφ_zero : ∀ y, (N : ℝ) ≤ |y| → φ y = 0 := fun y hy => (hsupp y (le_trans hLN hy)).1
  have hφ'_zero : ∀ y, (N : ℝ) ≤ |y| → φ' y = 0 := fun y hy => (hsupp y (le_trans hLN hy)).2.1
  have hφ''_zero : ∀ y, (N : ℝ) ≤ |y| → φ'' y = 0 := fun y hy => (hsupp y (le_trans hLN hy)).2.2
  have hφN : φ (N : ℝ) = 0 := hφ_zero N (by rw [abs_of_nonneg (Nat.cast_nonneg N)])
  have hφnegN : φ (-(N : ℝ)) = 0 := hφ_zero (-N) (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg N)])
  -- Rewrite full-line integral `∫ φ * oddExt f''` as `∫_{-N}^N`
  have hfull1 : (∫ y, φ y * oddExt f'' y) = ∫ y in (-(N : ℝ))..(N : ℝ), φ y * oddExt f'' y := by
    rw [intervalIntegral.integral_of_le hN0]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have habs : (N : ℝ) ≤ |y| := by
      by_contra h
      push Not at h
      have hle := abs_lt.mp h
      exact hy ⟨hle.1, hle.2.le⟩
    rw [hφ_zero y habs, zero_mul]
  -- Rewrite full-line integral `∫ φ' * evenExt f'` as `∫_{-N}^N`
  have hfull2 : (∫ y, φ' y * evenExt f' y) = ∫ y in (-(N : ℝ))..(N : ℝ), φ' y * evenExt f' y := by
    rw [intervalIntegral.integral_of_le hN0]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have habs : (N : ℝ) ≤ |y| := by
      by_contra h
      push Not at h
      have hle := abs_lt.mp h
      exact hy ⟨hle.1, hle.2.le⟩
    rw [hφ'_zero y habs, zero_mul]
  -- Split `[-N, N]` into `2N` unit intervals `[k, k+1]` (`k = -N + i`, `i ∈ range (2*N)`)
  have hpart1 : (∫ y in (-(N : ℝ))..(N : ℝ), φ y * oddExt f'' y) =
      ∑ i ∈ Finset.range (2 * N),
        ∫ y in (((-(N : ℤ) + (i : ℤ) : ℤ) : ℝ))..(((-(N : ℤ) + (i : ℤ) + 1 : ℤ) : ℝ)),
          φ y * oddExt f'' y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun y => φ y * oddExt f'' y) (a := fun i : ℕ => ((-(N : ℤ) + (i : ℤ) : ℤ) : ℝ))
      (n := 2 * N) (fun i _ => by
        have e : ((-(N : ℤ) + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
            (((-(N : ℤ) + (i : ℤ)) + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [e]
        exact intervalIntegrable_mul_oddExt hφc hf''c (-(N : ℤ) + (i : ℤ)))
    have h0 : (((-(N : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ)) = -(N : ℝ) := by push_cast; ring
    have h2N : (((-(N : ℤ) + ((2 * N : ℕ) : ℤ) : ℤ) : ℝ)) = (N : ℝ) := by push_cast; ring
    rw [h0, h2N] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((-(N : ℤ) + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
        (((-(N : ℤ) + (i : ℤ)) + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e]
  have hpart2 : (∫ y in (-(N : ℝ))..(N : ℝ), φ' y * evenExt f' y) =
      ∑ i ∈ Finset.range (2 * N),
        ∫ y in (((-(N : ℤ) + (i : ℤ) : ℤ) : ℝ))..(((-(N : ℤ) + (i : ℤ) + 1 : ℤ) : ℝ)),
          φ' y * evenExt f' y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun y => φ' y * evenExt f' y) (a := fun i : ℕ => ((-(N : ℤ) + (i : ℤ) : ℤ) : ℝ))
      (n := 2 * N) (fun i _ => (hφ'c.mul hW'c).intervalIntegrable _ _)
    have h0 : (((-(N : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ)) = -(N : ℝ) := by push_cast; ring
    have h2N : (((-(N : ℤ) + ((2 * N : ℕ) : ℤ) : ℤ) : ℝ)) = (N : ℝ) := by push_cast; ring
    rw [h0, h2N] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((-(N : ℤ) + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
        (((-(N : ℤ) + (i : ℤ)) + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e]
  -- On each unit interval `[k, k+1]`, FTC gives `∫_k^{k+1} (φ' W' + φ W'') = [φ W']_k^{k+1}`
  have hunit : ∀ k : ℤ,
      (∫ y in (k : ℝ)..((k + 1 : ℤ) : ℝ), φ y * oddExt f'' y) +
        (∫ y in (k : ℝ)..((k + 1 : ℤ) : ℝ), φ' y * evenExt f' y) =
        φ ((k + 1 : ℤ) : ℝ) * evenExt f' ((k + 1 : ℤ) : ℝ) - φ (k : ℝ) * evenExt f' (k : ℝ) := by
    intro k
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hi1 := intervalIntegrable_mul_oddExt hφc hf''c k
    have hi2 : IntervalIntegrable (fun y => φ' y * evenExt f' y) volume (k : ℝ) ((k + 1 : ℤ) : ℝ) :=
      (hφ'c.mul hW'c).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk_le
      (f := fun y => φ y * evenExt f' y)
      (f' := fun y => φ y * oddExt f'' y + φ' y * evenExt f' y)
      (hφc.mul hW'c).continuousOn
      (fun y hy => by
        have h1 := (hφ y).mul (evenExt_hasDerivAt_Ioo hf'd k hy)
        exact h1.congr_deriv (by ring))
      (hi1.add hi2)
    exact hftc
  -- Sum over `i ∈ range (2 * N)` and telescope!
  have hfirst_ibp : (∫ y, φ y * oddExt f'' y) = -∫ y, φ' y * evenExt f' y := by
    have hsum : (∫ y, φ y * oddExt f'' y) + (∫ y, φ' y * evenExt f' y) = 0 := by
      rw [hfull1, hfull2, hpart1, hpart2, ← Finset.sum_add_distrib]
      have hstep : ∀ i ∈ Finset.range (2 * N),
          (∫ y in (((-(N : ℤ) + (i : ℤ) : ℤ) : ℝ))..(((-(N : ℤ) + (i : ℤ) + 1 : ℤ) : ℝ)),
              φ y * oddExt f'' y) +
            (∫ y in (((-(N : ℤ) + (i : ℤ) : ℤ) : ℝ))..(((-(N : ℤ) + (i : ℤ) + 1 : ℤ) : ℝ)),
              φ' y * evenExt f' y) =
            (fun j : ℕ => φ ((-(N : ℤ) + (j : ℤ) : ℤ) : ℝ) *
                evenExt f' ((-(N : ℤ) + (j : ℤ) : ℤ) : ℝ)) (i + 1) -
              (fun j : ℕ => φ ((-(N : ℤ) + (j : ℤ) : ℤ) : ℝ) *
                evenExt f' ((-(N : ℤ) + (j : ℤ) : ℤ) : ℝ)) i := by
        intro i _
        rw [hunit (-(N : ℤ) + (i : ℤ))]
        have e : ((-(N : ℤ) + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
            (((-(N : ℤ) + (i : ℤ)) + 1 : ℤ) : ℝ) := by push_cast; ring
        dsimp only
        rw [← e]
      rw [Finset.sum_congr rfl hstep,
        Finset.sum_range_sub (fun j : ℕ => φ ((-(N : ℤ) + (j : ℤ) : ℤ) : ℝ) *
          evenExt f' ((-(N : ℤ) + (j : ℤ) : ℤ) : ℝ)) (2 * N)]
      have h0 : (((-(N : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℝ)) = -(N : ℝ) := by push_cast; ring
      have h2N : (((-(N : ℤ) + ((2 * N : ℕ) : ℤ) : ℤ) : ℝ)) = (N : ℝ) := by push_cast; ring
      rw [h0, h2N, hφN, hφnegN]; ring
    linarith
  -- Second IBP: `oddExt f` is globally `C¹` with derivative `evenExt f'`
  have hK : ∀ g : ℝ → ℝ, (∀ y, (N : ℝ) ≤ |y| → g y = 0) → HasCompactSupport g := by
    intro g hg
    refine HasCompactSupport.intro (isCompact_Icc (a := -(N : ℝ)) (b := (N : ℝ))) fun y hy => ?_
    apply hg
    by_contra h
    push Not at h
    exact hy (abs_le.mp h.le)
  have hsφ' : HasCompactSupport φ' := hK φ' hφ'_zero
  have hsφ'' : HasCompactSupport φ'' := hK φ'' hφ''_zero
  have hsecond_ibp : (∫ y, φ' y * evenExt f' y) = -∫ y, φ'' y * oddExt f y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => hφ' y) (fun y _ => hW_deriv y)
      ((hφ'c.mul hW'c).integrable_of_hasCompactSupport hsφ'.mul_right)
      ((hφ''c.mul hWc).integrable_of_hasCompactSupport hsφ''.mul_right)
      ((hφ'c.mul hWc).integrable_of_hasCompactSupport hsφ'.mul_right)
  rw [hfirst_ibp, hsecond_ibp, neg_neg]

/-! ### 3. Duhamel representation and spatial derivative for `u_θ = u_yy + β(θ) y u_y` -/

/-- Helper: measurability of `oddExt` of a jointly continuous `[0, 1]`-function. -/
lemma measurable_oddExt_param {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Measurable (Function.uncurry fun r y => oddExt (g r) y) := by
  have ht : Measurable fun p : ℝ × ℝ => triShift p.2 := measurable_triShift.comp measurable_snd
  have hg1 : Measurable fun p : ℝ × ℝ => g p.1 (triShift p.2) :=
    hg.measurable.comp (measurable_fst.prodMk ht)
  have hg2 : Measurable fun p : ℝ × ℝ => -g p.1 (-triShift p.2) :=
    (hg.measurable.comp (measurable_fst.prodMk ht.neg)).neg
  have hpos : MeasurableSet {p : ℝ × ℝ | 0 < triShift p.2} :=
    measurableSet_lt measurable_const ht
  have hneg : MeasurableSet {p : ℝ × ℝ | triShift p.2 < 0 ∧ triShift p.2 ≠ -1} :=
    (measurableSet_lt ht measurable_const).inter (measurableSet_eq_fun ht measurable_const).compl
  unfold Function.uncurry oddExt
  exact Measurable.ite hpos hg1 (Measurable.ite hneg hg2 measurable_const)

set_option maxHeartbeats 800000 in
/-- Helper (Step 1a of `odd_duhamel_representation`): time derivative of the cutoff heat pairing. -/
private lemma odd_duhamel_cutoff_deriv {β : ℝ → ℝ} {u uy uyy uθ : ℝ → ℝ → ℝ}
    {T Mu Mf θ₀ θ a₁ b₁ R x r : ℝ}
    (huc : Continuous (Function.uncurry u))
    (huyc : Continuous (Function.uncurry uy))
    (huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1))
    (huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1))
    (hu_bdry : ∀ s ∈ Icc 0 T, u s 0 = 0 ∧ u s 1 = 0)
    (huθ_bdry : ∀ s ∈ Ioo 0 T, uθ s 0 = 0 ∧ uθ s 1 = 0)
    (hu_dx : ∀ s ∈ Icc 0 T, ∀ y, HasDerivAt (u s) (uy s y) y)
    (hu_dxx : ∀ s ∈ Ioc 0 T, ∀ y, HasDerivAt (uy s) (uyy s y) y)
    (hu_dt : ∀ s ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => u t y) (uθ s y) s ∧ uθ s y = uyy s y + β s * y * uy s y)
    (hU_bdd : ∀ s ∈ Icc 0 T, ∀ y, |oddExt (u s) y| ≤ Mu)
    (hMu0 : 0 ≤ Mu)
    (hF_bdd : ∀ s ∈ Icc 0 T, ∀ y, |oddExt (fun z => β s * z * uy s z) y| ≤ Mf)
    (hF_meas : Measurable (Function.uncurry fun s y => oddExt (fun z => β s * z * uy s z) y))
    (hθ₀ : 0 ≤ θ₀) (hθT : θ ≤ T)
    (ha₁ : θ₀ < a₁) (hb₁ : b₁ < θ) (hR : 0 < R) (hr : r ∈ Icc a₁ b₁) :
    HasDerivAt (fun s => ∫ y, heatKernel (θ - s) (x - y) * cutoffR R y * oddExt (u s) y)
      ((∫ y, heatKernel (θ - r) (x - y) * cutoffR R y * oddExt (fun z => β r * z * uy r z) y) +
        (∫ y, (2 * heatKernelY (θ - r) (x - y) * deriv (cutoffR R) y +
          heatKernel (θ - r) (x - y) * deriv (deriv (cutoffR R)) y) * oddExt (u r) y)) r := by
  set U : ℝ → ℝ → ℝ := fun s y => oddExt (u s) y with hUdef
  set Ut : ℝ → ℝ → ℝ := fun s y => oddExt (uθ s) y with hUtdef
  set F : ℝ → ℝ → ℝ := fun s y => oddExt (fun z => β s * z * uy s z) y with hFdef
  have hF_slice_meas : ∀ s, Measurable (F s) := fun s =>
    Measurable.comp (g := Function.uncurry F) (f := fun z => (s, z)) hF_meas
      (measurable_const.prodMk measurable_id)
  have hU_dt : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun t => U t y) (Ut s y) s := by
    intro s hs y
    have hs' : s ∈ Ioc 0 T := Ioo_subset_Ioc_self hs
    simp only [hUdef, hUtdef, oddExt]
    split_ifs with ha hb
    · exact (hu_dt s hs' (triShift y) ⟨ha.le, (triShift_mem y).2.le⟩).1
    · exact (hu_dt s hs' (-triShift y) ⟨by linarith [hb.1], by linarith [(triShift_mem y).1]⟩).1.neg
    · exact hasDerivAt_const s 0
  have hUt_eq : ∀ s ∈ Ioo 0 T, ∀ y, Ut s y = oddExt (uyy s) y + F s y := by
    intro s hs y
    have hs' : s ∈ Ioc 0 T := Ioo_subset_Ioc_self hs
    simp only [hUtdef, hFdef, oddExt]
    split_ifs with ha hb
    · exact (hu_dt s hs' (triShift y) ⟨ha.le, (triShift_mem y).2.le⟩).2
    · linarith [(hu_dt s hs' (-triShift y) ⟨by linarith [hb.1], by linarith [(triShift_mem y).1]⟩).2]
    · simp
  have hU_slice_cont : ∀ s ∈ Icc 0 T, Continuous (U s) := fun s hs =>
    continuous_oddExt (huc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hu_bdry s hs).1 (hu_bdry s hs).2
  set g : ℝ → ℝ := fun s => ∫ y, heatKernel (θ - s) (x - y) * cutoffR R y * U s y with hgdef
  set E : ℝ → ℝ := fun s => ∫ y, (2 * heatKernelY (θ - s) (x - y) * deriv (cutoffR R) y +
      heatKernel (θ - s) (x - y) * deriv (deriv (cutoffR R)) y) * U s y with hEdef
  set S : ℝ → ℝ := fun s => ∫ y, heatKernel (θ - s) (x - y) * cutoffR R y * F s y with hSdef
  have ha₁0 : 0 < a₁ := lt_of_le_of_lt hθ₀ ha₁
  have hb₁T : b₁ < T := lt_of_lt_of_le hb₁ hθT
  have hr0 : 0 < r := lt_of_lt_of_le ha₁0 hr.1
  have hrθ : r < θ := lt_of_le_of_lt hr.2 hb₁
  have hrT : r < T := lt_of_lt_of_le hrθ hθT
  have hTpos : 0 < θ - r := sub_pos.mpr hrθ
  set δr : ℝ := min (r / 2) ((θ - r) / 2)
  have hδr : 0 < δr := lt_min (by positivity) (by positivity)
  obtain ⟨Mtr, hMtr⟩ := (isCompact_Icc (a := r - δr) (b := r + δr) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (huθc.mono (prod_mono (fun s hs => by
      have : δr ≤ r / 2 := min_le_left _ _
      show 0 < s
      linarith [hs.1, hr0]) Subset.rfl))
  have hUtr_bdd : ∀ s ∈ Metric.ball r δr, ∀ y, |Ut s y| ≤ Mtr := by
    intro s hs y
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    refine (abs_oddExt_le_evenExt_abs (f := uθ s) y).trans ?_
    simpa [Real.norm_eq_abs] using hMtr (s, triDist y)
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, triDist_nonneg y, triDist_le_one y⟩
  have hMtr0 : 0 ≤ Mtr := le_trans (abs_nonneg _) (hUtr_bdd r (Metric.mem_ball_self hδr) 0)
  have hK_maj : ∀ s ∈ Metric.ball r δr, ∀ y,
      |(-(heatKernelXX (θ - s) (x - y)) * cutoffR R y * U s y +
        heatKernel (θ - s) (x - y) * cutoffR R y * Ut s y)| ≤
      ((majT (θ - r) x y * Mu +
        (√(4 * π * ((θ - r) / 2)))⁻¹ * Mtr) * cutoffR R y) := by
    intro s hs y
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hδ2 : δr ≤ (θ - r) / 2 := min_le_right _ _
    have hδ1 : δr ≤ r / 2 := min_le_left _ _
    have hσlo : (θ - r) / 2 ≤ θ - s := by linarith [hs.2]
    have hσhi : θ - s ≤ 3 * (θ - r) / 2 := by linarith [hs.1]
    have hσpos : 0 < θ - s := by linarith
    have hsI : s ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcut_nn := cutoffR_nonneg R y
    have h1 : |-(heatKernelXX (θ - s) (x - y)) * cutoffR R y * U s y| ≤
        majT (θ - r) x y * Mu * cutoffR R y := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hcut_nn]
      have hxx := abs_heatKernelXX_le (θ - s) (x - y) hσpos
      have hK := heatKernel_le_of_mem (by positivity : 0 < (θ - r) / 2) hσlo hσhi (x - y)
      have hpoly : (x - y) ^ 2 / (4 * (θ - s) ^ 2) + 1 / (2 * (θ - s)) ≤
          (x - y) ^ 2 / (θ - r) ^ 2 + 1 / (θ - r) := by
        have hsq : (θ - r) ^ 2 ≤ 4 * (θ - s) ^ 2 := by nlinarith
        have hlin : θ - r ≤ 2 * (θ - s) := by linarith
        exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq)
          (div_le_div_of_nonneg_left zero_le_one hTpos hlin)
      have hmaj : |heatKernelXX (θ - s) (x - y)| ≤ majT (θ - r) x y := by
        refine hxx.trans ?_
        unfold majT
        exact mul_le_mul hpoly hK (heatKernel_nonneg _ _) (by positivity)
      calc |heatKernelXX (θ - s) (x - y)| * cutoffR R y * |U s y|
          ≤ majT (θ - r) x y * cutoffR R y * Mu :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmaj hcut_nn) (hU_bdd s hsI y)
              (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) hmaj) hcut_nn)
        _ = majT (θ - r) x y * Mu * cutoffR R y := by ring
    have h2 : |heatKernel (θ - s) (x - y) * cutoffR R y * Ut s y| ≤
        (√(4 * π * ((θ - r) / 2)))⁻¹ * Mtr * cutoffR R y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), abs_of_nonneg hcut_nn]
      have hK : heatKernel (θ - s) (x - y) ≤ (√(4 * π * ((θ - r) / 2)))⁻¹ := by
        refine (heatKernel_le_of_mem (by positivity : 0 < (θ - r) / 2) hσlo hσhi (x - y)).trans ?_
        have hexp : Real.exp (-(1 / (4 * (3 * (θ - r) / 2))) * (x - y) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ 1 / (4 * (3 * (θ - r) / 2)) * (x - y) ^ 2 := by positivity
            linarith)
        calc (√(4 * π * ((θ - r) / 2)))⁻¹ *
              Real.exp (-(1 / (4 * (3 * (θ - r) / 2))) * (x - y) ^ 2)
            ≤ (√(4 * π * ((θ - r) / 2)))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (√(4 * π * ((θ - r) / 2)))⁻¹ := mul_one _
      have hUt_s := hUtr_bdd s (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact hs)) y
      calc heatKernel (θ - s) (x - y) * cutoffR R y * |Ut s y|
          ≤ (√(4 * π * ((θ - r) / 2)))⁻¹ * cutoffR R y * Mtr :=
            mul_le_mul (mul_le_mul_of_nonneg_right hK hcut_nn) hUt_s (abs_nonneg _) (by positivity)
        _ = (√(4 * π * ((θ - r) / 2)))⁻¹ * Mtr * cutoffR R y := by ring
    refine (abs_add_le _ _).trans ?_
    linarith
  have hbound_int : Integrable (fun y =>
      (majT (θ - r) x y * Mu + (√(4 * π * ((θ - r) / 2)))⁻¹ * Mtr) * cutoffR R y) volume := by
    have h1 : Integrable (fun y => majT (θ - r) x y * Mu * cutoffR R y) volume := by
      refine ((integrable_majT hTpos x).mul_const Mu).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (((integrable_majT hTpos x).aestronglyMeasurable.mul_const Mu).mul
          ((cutoffR_contDiff R 1).continuous.aestronglyMeasurable))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffR_nonneg R y)]
        have hmaj_nn : 0 ≤ majT (θ - r) x y := by unfold majT; positivity
        rw [abs_of_nonneg (mul_nonneg hmaj_nn hMu0)]
        exact mul_le_of_le_one_right (mul_nonneg hmaj_nn hMu0) (cutoffR_le_one R y)
    have h2 : Integrable (fun y => (√(4 * π * ((θ - r) / 2)))⁻¹ * Mtr * cutoffR R y) volume :=
      ((cutoffR_contDiff R 1).continuous.integrable_of_hasCompactSupport
        (cutoffR_hasCompactSupport hR)).const_mul _
    refine (h1.add h2).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
  have hUt_slice_cont : Continuous (Ut r) :=
    continuous_oddExt (ContinuousOn.comp (g := Function.uncurry uθ) (f := fun z => (r, z))
      huθc (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hr0, hz⟩))
      (huθ_bdry r ⟨hr0, hrT⟩).1 (huθ_bdry r ⟨hr0, hrT⟩).2
  have hdiff_g : HasDerivAt g
      (∫ y, (-(heatKernelXX (θ - r) (x - y)) * cutoffR R y * U r y +
        heatKernel (θ - r) (x - y) * cutoffR R y * Ut r y)) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s y => heatKernel (θ - s) (x - y) * cutoffR R y * U s y)
      (F' := fun s y => -(heatKernelXX (θ - s) (x - y)) * cutoffR R y * U s y +
        heatKernel (θ - s) (x - y) * cutoffR R y * Ut s y)
      (x₀ := r) (Metric.ball_mem_nhds r hδr) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds r hδr] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hδ1 : δr ≤ r / 2 := min_le_left _ _
      have hδ2 : δr ≤ (θ - r) / 2 := min_le_right _ _
      have hsI : s ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
        (cutoffR_contDiff R 1).continuous).mul (hU_slice_cont s hsI)).aestronglyMeasurable
    · exact ((((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
        (cutoffR_contDiff R 1).continuous).mul (hU_slice_cont r ⟨hr0.le, hrT.le⟩)).integrable_of_hasCompactSupport
        ((cutoffR_hasCompactSupport hR).mul_left.mul_right))
    · exact (((((heatKernelXX_continuous.comp (continuous_const.sub continuous_id)).neg.mul
        (cutoffR_contDiff R 1).continuous).mul (hU_slice_cont r ⟨hr0.le, hrT.le⟩)).add
        (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
        (cutoffR_contDiff R 1).continuous).mul hUt_slice_cont)).aestronglyMeasurable)
    · exact Eventually.of_forall fun y s hs => by
        rw [Real.norm_eq_abs]; exact hK_maj s hs y
    · refine Eventually.of_forall fun y s hs => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hδ1 : δr ≤ r / 2 := min_le_left _ _
      have hδ2 : δr ≤ (θ - r) / 2 := min_le_right _ _
      have hs_lt : s < θ := by linarith [hs.2]
      have hs_oo : s ∈ Ioo 0 T := ⟨by linarith [hs.1], lt_of_lt_of_le hs_lt hθT⟩
      have h1 := heatKernel_time_hasDerivAt (d := 1) one_pos hs_lt (x - y)
      simp only [one_mul] at h1
      have h2 := (h1.mul_const (cutoffR R y)).mul (hU_dt s hs_oo y)
      exact h2.congr_deriv (by ring)
  refine hdiff_g.congr_deriv ?_
  set φ : ℝ → ℝ := fun y => heatKernel (θ - r) (x - y) * cutoffR R y with hφdef
  set φ' : ℝ → ℝ := fun y => heatKernelY (θ - r) (x - y) * cutoffR R y +
      heatKernel (θ - r) (x - y) * deriv (cutoffR R) y with hφ'def
  set φ'' : ℝ → ℝ := fun y => heatKernelXX (θ - r) (x - y) * cutoffR R y +
      2 * heatKernelY (θ - r) (x - y) * deriv (cutoffR R) y +
      heatKernel (θ - r) (x - y) * deriv (deriv (cutoffR R)) y with hφ''def
  have hφd : ∀ y, HasDerivAt φ (φ' y) y := fun y =>
    ((heatKernel_sub_hasDerivAt hTpos x y).mul
      (((cutoffR_contDiff R 1).differentiable one_ne_zero y).hasDerivAt)).congr_deriv (by
        simp only [hφ'def])
  have hφ'd : ∀ y, HasDerivAt φ' (φ'' y) y := fun y => by
    have hc1 : HasDerivAt (cutoffR R) (deriv (cutoffR R) y) y :=
      ((cutoffR_contDiff R 1).differentiable one_ne_zero y).hasDerivAt
    have hc2 : HasDerivAt (deriv (cutoffR R)) (deriv (deriv (cutoffR R)) y) y :=
      ((cutoffR_contDiff R 2).differentiable_deriv_two y).hasDerivAt
    have h1 := (heatKernelY_sub_hasDerivAt hTpos x y).mul hc1
    have h2 := (heatKernel_sub_hasDerivAt hTpos x y).mul hc2
    exact (h1.add h2).congr_deriv (by simp only [hφ''def]; ring)
  have hφ''c : Continuous φ'' := by
    have h1 : Continuous (deriv (cutoffR R)) := (cutoffR_contDiff R 1).continuous_deriv le_rfl
    have h2 : Continuous (deriv (deriv (cutoffR R))) :=
      ((cutoffR_contDiff R 2).deriv').continuous_deriv le_rfl
    exact (((heatKernelXX_continuous.comp (continuous_const.sub continuous_id)).mul
      (cutoffR_contDiff R 1).continuous).add
      ((continuous_const.mul (heatKernelY_continuous.comp (continuous_const.sub continuous_id))).mul h1)).add
      ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul h2)
  have hsupp : ∀ y, 2 * R + 1 ≤ |y| → φ y = 0 ∧ φ' y = 0 ∧ φ'' y = 0 := fun y hy => by
    have hy' : 2 * R < |y| := by linarith
    have h0 := cutoffR_eq_zero hR hy'.le
    have ⟨h1, h2⟩ := cutoffR_deriv_eq_zero hR hy'
    simp only [hφdef, hφ'def, hφ''def, h0, h1, h2, mul_zero, add_zero, and_self]
  have hibp := integral_mul_deriv2_oddExt hφd hφ'd hφ''c hsupp
    (hu_bdry r ⟨hr0.le, hrT.le⟩).1 (hu_bdry r ⟨hr0.le, hrT.le⟩).2
    (fun y _ => hu_dx r ⟨hr0.le, hrT.le⟩ y)
    (huyc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun y _ => hu_dxx r ⟨hr0, hrT.le⟩ y)
    (ContinuousOn.comp (g := Function.uncurry uyy) (f := fun y => (r, y))
      huyyc (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hr0, hy⟩))
  have hint_term1 : Integrable (fun y => -(heatKernelXX (θ - r) (x - y)) * cutoffR R y * U r y) volume :=
    ((((heatKernelXX_continuous.comp (continuous_const.sub continuous_id)).neg.mul
      (cutoffR_contDiff R 1).continuous).mul (hU_slice_cont r ⟨hr0.le, hrT.le⟩)).integrable_of_hasCompactSupport
      ((cutoffR_hasCompactSupport hR).mul_left.mul_right))
  have hint_term2 : Integrable (fun y => φ y * Ut r y) volume :=
    (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
      (cutoffR_contDiff R 1).continuous).mul hUt_slice_cont).integrable_of_hasCompactSupport
      ((cutoffR_hasCompactSupport hR).mul_left.mul_right)
  have hint_F : Integrable (fun y => φ y * F r y) volume := by
    have hmaj : Integrable (fun y => heatKernel (θ - r) (x - y) * cutoffR R y * Mf) volume :=
      (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
        (cutoffR_contDiff R 1).continuous).mul continuous_const).integrable_of_hasCompactSupport
        ((cutoffR_hasCompactSupport hR).mul_left.mul_right)
    refine hmaj.mono' (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
      (cutoffR_contDiff R 1).continuous).aestronglyMeasurable.mul (hF_slice_meas r).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (cutoffR_nonneg R y))]
    exact mul_le_mul_of_nonneg_left (hF_bdd r ⟨hr0.le, hrT.le⟩ y)
      (mul_nonneg (heatKernel_nonneg _ _) (cutoffR_nonneg R y))
  have hint_uyy : Integrable (fun y => φ y * oddExt (uyy r) y) volume := by
    have e : (fun y => φ y * oddExt (uyy r) y) = fun y => φ y * Ut r y - φ y * F r y :=
      funext fun y => by rw [hUt_eq r ⟨hr0, hrT⟩ y]; ring
    rw [e]; exact hint_term2.sub hint_F
  have hint_E : Integrable (fun y => (2 * heatKernelY (θ - r) (x - y) * deriv (cutoffR R) y +
      heatKernel (θ - r) (x - y) * deriv (deriv (cutoffR R)) y) * U r y) volume := by
    have h1 : Continuous (deriv (cutoffR R)) := (cutoffR_contDiff R 1).continuous_deriv le_rfl
    have h2 : Continuous (deriv (deriv (cutoffR R))) :=
      ((cutoffR_contDiff R 2).deriv').continuous_deriv le_rfl
    have hs1 : HasCompactSupport (deriv (cutoffR R)) := (cutoffR_hasCompactSupport hR).deriv
    have hs2 : HasCompactSupport (deriv (deriv (cutoffR R))) := hs1.deriv
    refine (((((continuous_const.mul (heatKernelY_continuous.comp
      (continuous_const.sub continuous_id))).mul h1).add
      ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul h2)).mul
      (hU_slice_cont r ⟨hr0.le, hrT.le⟩))).integrable_of_hasCompactSupport ?_
    exact ((hs1.mul_left).add (hs2.mul_left)).mul_right
  have hint_term1_pos : Integrable (fun y => heatKernelXX (θ - r) (x - y) * cutoffR R y * U r y) volume :=
    hint_term1.neg.congr (Eventually.of_forall fun y => by simp only [Pi.neg_apply]; ring)
  have hsplit_ut : (∫ y, φ y * Ut r y) = (∫ y, φ y * oddExt (uyy r) y) + ∫ y, φ y * F r y := by
    rw [← integral_add hint_uyy hint_F]
    exact congrArg (MeasureTheory.integral volume) (funext fun y => by rw [hUt_eq r ⟨hr0, hrT⟩ y]; ring)
  have hsplit_ibp : (∫ y, φ'' y * U r y) =
      (∫ y, heatKernelXX (θ - r) (x - y) * cutoffR R y * U r y) + E r := by
    rw [hEdef, ← integral_add hint_term1_pos hint_E]
    exact congrArg (MeasureTheory.integral volume) (funext fun y => by simp only [hφ''def]; ring)
  rw [integral_add hint_term1 hint_term2, hsplit_ut, hibp, hsplit_ibp]
  have hcancel : (∫ y, -(heatKernelXX (θ - r) (x - y)) * cutoffR R y * U r y) +
      (∫ y, heatKernelXX (θ - r) (x - y) * cutoffR R y * U r y) = 0 := by
    rw [← integral_add hint_term1 hint_term1_pos]
    simp only [show ∀ y, -(heatKernelXX (θ - r) (x - y)) * cutoffR R y * U r y +
      heatKernelXX (θ - r) (x - y) * cutoffR R y * U r y = 0 by intro y; ring, integral_zero]
  simp only [hφdef]
  linarith only [hcancel]

set_option maxHeartbeats 800000 in
/-- Helper (Step 1 of `odd_duhamel_representation`): cutoff heat-pairing bound on `[a₁, b₁]`. -/
private lemma odd_duhamel_cutoff_bound {β : ℝ → ℝ} {u uy uyy uθ : ℝ → ℝ → ℝ}
    {T Mu Mf C₁ C₂ θ₀ θ a₁ b₁ R x : ℝ}
    (huc : Continuous (Function.uncurry u))
    (huyc : Continuous (Function.uncurry uy))
    (huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1))
    (huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1))
    (hu_bdry : ∀ r ∈ Icc 0 T, u r 0 = 0 ∧ u r 1 = 0)
    (huθ_bdry : ∀ r ∈ Ioo 0 T, uθ r 0 = 0 ∧ uθ r 1 = 0)
    (hu_dx : ∀ r ∈ Icc 0 T, ∀ y, HasDerivAt (u r) (uy r y) y)
    (hu_dxx : ∀ r ∈ Ioc 0 T, ∀ y, HasDerivAt (uy r) (uyy r y) y)
    (hu_dt : ∀ r ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => u s y) (uθ r y) r ∧ uθ r y = uyy r y + β r * y * uy r y)
    (hU_bdd : ∀ r ∈ Icc 0 T, ∀ y, |oddExt (u r) y| ≤ Mu)
    (hMu0 : 0 ≤ Mu)
    (hF_bdd : ∀ r ∈ Icc 0 T, ∀ y, |oddExt (fun z => β r * z * uy r z) y| ≤ Mf)
    (hF_meas : Measurable (Function.uncurry fun r y => oddExt (fun z => β r * z * uy r z) y))
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hcut_bds : ∀ r > 0, ∀ y, |deriv (cutoffR r) y| ≤ C₁ / r ∧ |deriv (deriv (cutoffR r)) y| ≤ C₂ / r ^ 2)
    (hθ₀ : 0 ≤ θ₀) (hθT : θ ≤ T)
    (ha₁ : θ₀ < a₁) (hab : a₁ < b₁) (hb₁ : b₁ < θ) (hR : 0 < R) :
    |(∫ y, heatKernel (θ - b₁) (x - y) * cutoffR R y * oddExt (u b₁) y) -
      (∫ y, heatKernel (θ - a₁) (x - y) * cutoffR R y * oddExt (u a₁) y) -
      (∫ r in a₁..b₁, ∫ y, heatKernel (θ - r) (x - y) * cutoffR R y *
        oddExt (fun z => β r * z * uy r z) y)| ≤
      (b₁ - a₁) * ((2 * C₁ / R * (1 / √(π * (θ - b₁))) + C₂ / R ^ 2) * Mu) := by
  set U : ℝ → ℝ → ℝ := fun r y => oddExt (u r) y with hUdef
  set Ut : ℝ → ℝ → ℝ := fun r y => oddExt (uθ r) y with hUtdef
  set F : ℝ → ℝ → ℝ := fun r y => oddExt (fun z => β r * z * uy r z) y with hFdef
  have hF_slice_meas : ∀ r, Measurable (F r) := fun r =>
    Measurable.comp (g := Function.uncurry F) (f := fun z => (r, z)) hF_meas
      (measurable_const.prodMk measurable_id)
  have hU_dt : ∀ r ∈ Ioo 0 T, ∀ y, HasDerivAt (fun s => U s y) (Ut r y) r := by
    intro r hr y
    have hr' : r ∈ Ioc 0 T := Ioo_subset_Ioc_self hr
    simp only [hUdef, hUtdef, oddExt]
    split_ifs with ha hb
    · exact (hu_dt r hr' (triShift y) ⟨ha.le, (triShift_mem y).2.le⟩).1
    · exact (hu_dt r hr' (-triShift y) ⟨by linarith [hb.1], by linarith [(triShift_mem y).1]⟩).1.neg
    · exact hasDerivAt_const r 0
  have hU_slice_cont : ∀ s ∈ Icc 0 T, Continuous (U s) := fun s hs =>
    continuous_oddExt (huc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hu_bdry s hs).1 (hu_bdry s hs).2
  set g : ℝ → ℝ := fun r => ∫ y, heatKernel (θ - r) (x - y) * cutoffR R y * U r y with hgdef
  set E : ℝ → ℝ := fun r => ∫ y, (2 * heatKernelY (θ - r) (x - y) * deriv (cutoffR R) y +
      heatKernel (θ - r) (x - y) * deriv (deriv (cutoffR R)) y) * U r y with hEdef
  set S : ℝ → ℝ := fun r => ∫ y, heatKernel (θ - r) (x - y) * cutoffR R y * F r y with hSdef
  have ha₁0 : 0 < a₁ := lt_of_le_of_lt hθ₀ ha₁
  have hb₁T : b₁ < T := lt_of_lt_of_le hb₁ hθT
  have hg_deriv : ∀ r ∈ Icc a₁ b₁, HasDerivAt g (S r + E r) r := fun r hr =>
    odd_duhamel_cutoff_deriv huc huyc huyyc huθc hu_bdry huθ_bdry hu_dx hu_dxx hu_dt
      hU_bdd hMu0 hF_bdd hF_meas hθ₀ hθT ha₁ hb₁ hR hr
  have hE_bdd : ∀ r ∈ Icc a₁ b₁, |E r| ≤ (2 * C₁ / R * (1 / √(π * (θ - b₁))) + C₂ / R ^ 2) * Mu := by
    intro r hr
    have hTr : 0 < θ - r := by linarith [hr.2, hb₁]
    have hTb : 0 < θ - b₁ := sub_pos.mpr hb₁
    have hTr_ge : θ - b₁ ≤ θ - r := by linarith [hr.2]
    have hmaj_int : Integrable (fun y =>
        (2 * C₁ / R * (|x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y)) +
          C₂ / R ^ 2 * heatKernel (θ - r) (x - y)) * Mu) volume :=
      (((((integrable_abs_heatKernel_x hTr).comp_sub_left x).const_mul (2 * C₁ / R)).add
        (((integrable_heatKernel_sub hTr x).const_mul (C₂ / R ^ 2)))).mul_const Mu)
    have hmaj_val : (∫ y, (2 * C₁ / R * (|x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y)) +
          C₂ / R ^ 2 * heatKernel (θ - r) (x - y)) * Mu) =
        (2 * C₁ / R * (1 / √(π * (θ - r))) + C₂ / R ^ 2) * Mu := by
      rw [integral_mul_const, integral_add
        (((integrable_abs_heatKernel_x hTr).comp_sub_left x).const_mul _)
        ((integrable_heatKernel_sub hTr x).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun z => |z| / (2 * (θ - r)) * heatKernel (θ - r) z) volume x,
        integral_abs_heatKernel_x hTr, integral_heatKernel_sub hTr x, mul_one]
    have h1 : |E r| ≤ (2 * C₁ / R * (1 / √(π * (θ - r))) + C₂ / R ^ 2) * Mu := by
      rw [← hmaj_val, ← Real.norm_eq_abs, hEdef]
      refine norm_integral_le_of_norm_le hmaj_int (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hY : |heatKernelY (θ - r) (x - y)| = |x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y) := by
        unfold heatKernelY
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (θ - r)),
          abs_of_nonneg (heatKernel_nonneg _ _)]
      have hcb := hcut_bds R hR y
      have htri : |2 * heatKernelY (θ - r) (x - y) * deriv (cutoffR R) y +
          heatKernel (θ - r) (x - y) * deriv (deriv (cutoffR R)) y| ≤
          2 * C₁ / R * (|x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y)) +
            C₂ / R ^ 2 * heatKernel (θ - r) (x - y) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_two, hY]
          have hKnn : 0 ≤ |x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y) :=
            mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _)
          calc 2 * (|x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y)) * |deriv (cutoffR R) y|
              ≤ 2 * (|x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y)) * (C₁ / R) :=
                mul_le_mul_of_nonneg_left hcb.1 (by positivity)
            _ = 2 * C₁ / R * (|x - y| / (2 * (θ - r)) * heatKernel (θ - r) (x - y)) := by ring
        · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
          calc heatKernel (θ - r) (x - y) * |deriv (deriv (cutoffR R)) y|
              ≤ heatKernel (θ - r) (x - y) * (C₂ / R ^ 2) :=
                mul_le_mul_of_nonneg_left hcb.2 (heatKernel_nonneg _ _)
            _ = C₂ / R ^ 2 * heatKernel (θ - r) (x - y) := by ring
      exact mul_le_mul htri (hU_bdd r ⟨le_trans ha₁0.le hr.1, le_trans hr.2 hb₁T.le⟩ y)
        (abs_nonneg _)
        (add_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _)))
          (mul_nonneg (by positivity) (heatKernel_nonneg _ _)))
    refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) hMu0)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hTb))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hTr_ge Real.pi_pos.le))
  have hS_int : IntervalIntegrable S volume a₁ b₁ := by
    have hmeas : Measurable (fun r => ∫ y, (if r < θ then heatKernel (θ - r) (x - y) else 0) *
        cutoffR R y * F r y) := by
      have hk : Measurable (fun p : ℝ × ℝ => if p.1 < θ then heatKernel (θ - p.1) (x - p.2) else 0) := by
        have h1 : Measurable (fun p : ℝ × ℝ => heatKernel (θ - p.1) (x - p.2)) := by
          unfold heatKernel; fun_prop
        exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 measurable_const
      exact ((hk.mul ((cutoffR_contDiff R 1).continuous.measurable.comp measurable_snd)).mul
        hF_meas).stronglyMeasurable.integral_prod_right'.measurable
    refine IntervalIntegrable.mono_fun' (g := fun _ => Mf) intervalIntegrable_const ?_ ?_
    · refine hmeas.aestronglyMeasurable.congr ?_
      rw [uIoc_of_le hab.le]
      change ∀ᵐ r ∂volume.restrict (Ioc a₁ b₁), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun r hr => ?_
      have hrθ : r < θ := lt_of_le_of_lt hr.2 hb₁
      simp only [S, hrθ, ↓reduceIte]
    · rw [uIoc_of_le hab.le]
      change ∀ᵐ r ∂volume.restrict (Ioc a₁ b₁), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun r hr => ?_
      dsimp only
      rw [Real.norm_eq_abs]
      have hrθ : r < θ := lt_of_le_of_lt hr.2 hb₁
      have h1 := abs_heatSG_le (T := θ - r) (M := Mf) (φ := fun y => cutoffR R y * F r y)
        (((cutoffR_contDiff R 1).continuous.aestronglyMeasurable).mul (hF_slice_meas r).aestronglyMeasurable)
        (fun y => by
          rw [abs_mul, abs_of_nonneg (cutoffR_nonneg R y)]
          calc cutoffR R y * |F r y| ≤ 1 * Mf :=
                mul_le_mul (cutoffR_le_one R y)
                  (hF_bdd r ⟨le_trans ha₁0.le hr.1.le, le_trans hr.2 hb₁T.le⟩ y) (abs_nonneg _) zero_le_one
            _ = Mf := one_mul _)
        (sub_pos.mpr hrθ).le x
      simpa [S, heatSG, mul_assoc] using h1
  have hE_int : IntervalIntegrable E volume a₁ b₁ := by
    have hEc : ContinuousOn E (Icc a₁ b₁) := by
      intro r hr
      have hTr : 0 < θ - r := sub_pos.mpr (lt_of_le_of_lt hr.2 hb₁)
      have h1 : ContinuousAt (fun s => ∫ y, 2 * heatKernelY (θ - s) (x - y) * deriv (cutoffR R) y * U s y) r := by
        have h := continuousAt_heatConvX_param (T := fun s => θ - s) (xx := fun _ => x)
          (g := fun s y => -(2 * deriv (cutoffR R) y * U s y)) (M := 2 * (C₁ / R) * Mu)
          (continuousAt_const.sub continuousAt_id) continuousAt_const hTr ?_ ?_ ?_
        · refine h.congr (Eventually.of_forall fun s => ?_)
          exact congrArg (MeasureTheory.integral volume)
            (funext fun y => by unfold heatKernelX heatKernelY; ring)
        · filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le ha₁0 hr.1) (lt_of_le_of_lt hr.2 hb₁T)] with s hs
          exact ((continuous_const.mul ((cutoffR_contDiff R 1).continuous_deriv le_rfl)).mul
            (hU_slice_cont s (Ioo_subset_Icc_self hs))).neg.aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le ha₁0 hr.1) (lt_of_le_of_lt hr.2 hb₁T)] with s hs y
          rw [abs_neg, abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut_bds R hR y).1 two_pos.le)
            (hU_bdd s (Ioo_subset_Icc_self hs) y) (abs_nonneg _) (by positivity)
        · intro y
          exact (continuousAt_const.mul (hU_dt r ⟨lt_of_lt_of_le ha₁0 hr.1, lt_of_le_of_lt hr.2 hb₁T⟩ y).continuousAt).neg
      have h2 : ContinuousAt (fun s => ∫ y, heatKernel (θ - s) (x - y) * deriv (deriv (cutoffR R)) y * U s y) r := by
        have h := continuousAt_heatConv_param (T := fun s => θ - s) (xx := fun _ => x)
          (g := fun s y => deriv (deriv (cutoffR R)) y * U s y) (M := C₂ / R ^ 2 * Mu)
          (continuousAt_const.sub continuousAt_id) continuousAt_const hTr ?_ ?_ ?_
        · refine h.congr (Eventually.of_forall fun s => ?_)
          exact congrArg (MeasureTheory.integral volume) (funext fun y => by ring)
        · filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le ha₁0 hr.1) (lt_of_le_of_lt hr.2 hb₁T)] with s hs
          exact ((((cutoffR_contDiff R 2).deriv').continuous_deriv le_rfl).mul
            (hU_slice_cont s (Ioo_subset_Icc_self hs))).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le ha₁0 hr.1) (lt_of_le_of_lt hr.2 hb₁T)] with s hs y
          rw [abs_mul]
          exact mul_le_mul (hcut_bds R hR y).2 (hU_bdd s (Ioo_subset_Icc_self hs) y)
            (abs_nonneg _) (by positivity)
        · intro y
          exact continuousAt_const.mul (hU_dt r ⟨lt_of_lt_of_le ha₁0 hr.1, lt_of_le_of_lt hr.2 hb₁T⟩ y).continuousAt
      have heq_E : ∀ s ∈ Icc a₁ b₁,
          (∫ y, 2 * heatKernelY (θ - s) (x - y) * deriv (cutoffR R) y * U s y) +
            (∫ y, heatKernel (θ - s) (x - y) * deriv (deriv (cutoffR R)) y * U s y) = E s := by
        intro s hs
        have hsI : s ∈ Icc 0 T := ⟨le_trans ha₁0.le hs.1, le_trans hs.2 hb₁T.le⟩
        have hc1 := (cutoffR_contDiff R 1).continuous_deriv le_rfl
        have hc2 := ((cutoffR_contDiff R 2).deriv').continuous_deriv le_rfl
        have hs1 := (cutoffR_hasCompactSupport hR).deriv
        have hs2 := hs1.deriv
        have hi1 : Integrable (fun y => 2 * heatKernelY (θ - s) (x - y) * deriv (cutoffR R) y * U s y) volume :=
          ((((continuous_const.mul (heatKernelY_continuous.comp (continuous_const.sub continuous_id))).mul hc1).mul
            (hU_slice_cont s hsI)).integrable_of_hasCompactSupport ((hs1.mul_left).mul_right))
        have hi2 : Integrable (fun y => heatKernel (θ - s) (x - y) * deriv (deriv (cutoffR R)) y * U s y) volume :=
          ((((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul hc2).mul
            (hU_slice_cont s hsI)).integrable_of_hasCompactSupport ((hs2.mul_left).mul_right))
        rw [hEdef, ← integral_add hi1 hi2]
        exact congrArg (MeasureTheory.integral volume) (funext fun y => by ring)
      exact ((h1.add h2).continuousWithinAt).congr (fun s hs => (heq_E s hs).symm) (heq_E r hr).symm
    exact hEc.intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hg_deriv r (by rwa [uIcc_of_le hab.le] at hr)) (hS_int.add hE_int)
  rw [intervalIntegral.integral_add hS_int hE_int] at hftc
  have hsub : g b₁ - g a₁ - ∫ r in a₁..b₁, S r = ∫ r in a₁..b₁, E r := by linarith only [hftc]
  rw [show (∫ y, heatKernel (θ - b₁) (x - y) * cutoffR R y * oddExt (u b₁) y) -
      (∫ y, heatKernel (θ - a₁) (x - y) * cutoffR R y * oddExt (u a₁) y) -
      (∫ r in a₁..b₁, ∫ y, heatKernel (θ - r) (x - y) * cutoffR R y * F r y) =
      g b₁ - g a₁ - ∫ r in a₁..b₁, S r from rfl, hsub, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₁) (b := b₁) (f := E)
    (C := (2 * C₁ / R * (1 / √(π * (θ - b₁))) + C₂ / R ^ 2) * Mu) fun r hr => by
      rw [uIoc_of_le hab.le] at hr
      rw [Real.norm_eq_abs]
      exact hE_bdd r ⟨hr.1.le, hr.2⟩
  rw [abs_of_pos (sub_pos.mpr hab), mul_comm] at hbd
  exact hbd

set_option maxHeartbeats 800000 in
/-- **Exact Duhamel representation on any subinterval `[θ₀, θ₁] ⊆ [0, T]`** for a classical
solution `u` of `u_θ = u_yy + β(θ) y u_y` on `[0, T] × [0, 1]` with `u(θ, 0) = u(θ, 1) = 0`. -/
theorem odd_duhamel_representation {β : ℝ → ℝ} {u uy uyy uθ : ℝ → ℝ → ℝ} {T : ℝ}
    (hβc : Continuous β)
    (huc : Continuous (Function.uncurry u))
    (huyc : Continuous (Function.uncurry uy))
    (huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1))
    (huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1))
    (hu_bdry : ∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0)
    (hu_dx : ∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y)
    (hu_dxx : ∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y)
    (hu_dt : ∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => u r y) (uθ θ y) θ ∧ uθ θ y = uyy θ y + β θ * y * uy θ y)
    {θ₀ θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ : θ₀ < θ) (hθT : θ ≤ T) (x : ℝ) :
    oddExt (u θ) x = heatSG (θ - θ₀) (oddExt (u θ₀)) x +
      ∫ r in θ₀..θ, heatSG (θ - r) (oddExt (fun z => β r * z * uy r z)) x := by
  set U : ℝ → ℝ → ℝ := fun r y => oddExt (u r) y with hUdef
  set F : ℝ → ℝ → ℝ := fun r y => oddExt (fun z => β r * z * uy r z) y with hFdef
  have huθ_bdry : ∀ r ∈ Ioo 0 T, uθ r 0 = 0 ∧ uθ r 1 = 0 := by
    intro r hr
    constructor
    · have h0 : HasDerivAt (fun t => u t 0) 0 r :=
        (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun t ht =>
            (hu_bdry t (Ioo_subset_Icc_self ht)).1)
      exact (hu_dt r (Ioo_subset_Ioc_self hr) 0 ⟨le_rfl, zero_le_one⟩).1.unique h0
    · have h1 : HasDerivAt (fun t => u t 1) 0 r :=
        (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun t ht =>
            (hu_bdry t (Ioo_subset_Icc_self ht)).2)
      exact (hu_dt r (Ioo_subset_Ioc_self hr) 1 ⟨zero_le_one, le_rfl⟩).1.unique h1
  have hUc : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ) :=
    continuousOn_oddExt_param (huc.continuousOn.mono (subset_univ _))
      (fun r hr => (hu_bdry r hr).1) (fun r hr => (hu_bdry r hr).2)
  have hU_slice_cont : ∀ s ∈ Icc 0 T, Continuous (U s) := fun s hs =>
    continuous_oddExt (huc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hu_bdry s hs).1 (hu_bdry s hs).2
  have hU_time_cont : ∀ y, Continuous (fun s => U s y) := fun y => by
    unfold U oddExt
    split_ifs
    · exact huc.comp (continuous_id.prodMk continuous_const)
    · exact (huc.comp (continuous_id.prodMk continuous_const)).neg
    · exact continuous_const
  obtain ⟨Mu, hMu⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    huc.continuousOn
  have hU_bdd : ∀ r ∈ Icc 0 T, ∀ y, |U r y| ≤ Mu := fun r hr y => by
    refine (abs_oddExt_le_evenExt_abs (f := u r) y).trans ?_
    simpa [Real.norm_eq_abs] using hMu (r, triDist y) ⟨hr, triDist_nonneg y, triDist_le_one y⟩
  have hMu0 : 0 ≤ Mu := le_trans (abs_nonneg _) (hU_bdd θ ⟨le_trans hθ₀ hθ.le, hθT⟩ 0)
  have hF_raw_cont : Continuous (Function.uncurry fun r z => β r * z * uy r z) :=
    ((hβc.comp continuous_fst).mul continuous_snd).mul huyc
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF_raw_cont.continuousOn
  have hF_bdd : ∀ r ∈ Icc 0 T, ∀ y, |F r y| ≤ Mf := fun r hr y => by
    refine (abs_oddExt_le_evenExt_abs (f := fun z => β r * z * uy r z) y).trans ?_
    simpa [Real.norm_eq_abs] using hMf (r, triDist y) ⟨hr, triDist_nonneg y, triDist_le_one y⟩
  have hF_meas : Measurable (Function.uncurry F) := measurable_oddExt_param hF_raw_cont
  have hF_slice_meas : ∀ r, Measurable (F r) := fun r =>
    Measurable.comp (g := Function.uncurry F) (f := fun z => (r, z)) hF_meas
      (measurable_const.prodMk measurable_id)
  obtain ⟨C₁, C₂, hC₁0, hC₂0, hcut_bds⟩ := cutoffR_deriv_bounds
  -- Step 2: Send `R = (n + 1 : ℝ) → ∞` to drop `cutoffR R` on `[a₁, b₁]`
  have hpair : ∀ a₁ b₁ : ℝ, θ₀ < a₁ → a₁ < b₁ → b₁ < θ →
      heatSG (θ - b₁) (U b₁) x - heatSG (θ - a₁) (U a₁) x =
        ∫ r in a₁..b₁, heatSG (θ - r) (F r) x := by
    intro a₁ b₁ ha₁ hab hb₁
    have hlim_U : ∀ s ∈ Icc a₁ b₁,
        Tendsto (fun n : ℕ => ∫ y, heatKernel (θ - s) (x - y) * cutoffR ((n : ℝ) + 1) y * U s y)
          atTop (𝓝 (heatSG (θ - s) (U s) x)) := by
      intro s hs
      have hTs : 0 < θ - s := sub_pos.mpr (lt_of_le_of_lt hs.2 hb₁)
      have hsI : s ∈ Icc 0 T := ⟨by linarith [hθ₀, ha₁, hs.1], by linarith [hs.2, hb₁, hθT]⟩
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y => heatKernel (θ - s) (x - y) * Mu) ?_
        ((integrable_heatKernel_sub hTs x).mul_const Mu) ?_ ?_
      · intro n
        exact (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
          (cutoffR_contDiff ((n : ℝ) + 1) 1).continuous).mul (hU_slice_cont s hsI)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _),
          abs_of_nonneg (cutoffR_nonneg _ _)]
        calc heatKernel (θ - s) (x - y) * cutoffR ((n : ℝ) + 1) y * |U s y|
            ≤ heatKernel (θ - s) (x - y) * 1 * Mu :=
              mul_le_mul (mul_le_mul_of_nonneg_left (cutoffR_le_one _ _) (heatKernel_nonneg _ _))
                (hU_bdd s hsI y) (abs_nonneg _) (mul_nonneg (heatKernel_nonneg _ _) zero_le_one)
          _ = heatKernel (θ - s) (x - y) * Mu := by ring
      · refine Eventually.of_forall fun y => ?_
        have h1 := ((tendsto_const_nhds (x := heatKernel (θ - s) (x - y))).mul
          (tendsto_cutoffR y)).mul (tendsto_const_nhds (x := U s y))
        simpa [mul_one] using h1
    have hlim_F : Tendsto (fun n : ℕ =>
        ∫ r in a₁..b₁, ∫ y, heatKernel (θ - r) (x - y) * cutoffR ((n : ℝ) + 1) y * F r y)
        atTop (𝓝 (∫ r in a₁..b₁, heatSG (θ - r) (F r) x)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => Mf)
        ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n => ?_
        have hmeas : Measurable (fun r => ∫ y, (if r < θ then heatKernel (θ - r) (x - y) else 0) *
            cutoffR ((n : ℝ) + 1) y * F r y) := by
          have hk : Measurable (fun p : ℝ × ℝ => if p.1 < θ then heatKernel (θ - p.1) (x - p.2) else 0) := by
            have h1 : Measurable (fun p : ℝ × ℝ => heatKernel (θ - p.1) (x - p.2)) := by
              unfold heatKernel; fun_prop
            exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 measurable_const
          exact ((hk.mul ((cutoffR_contDiff ((n : ℝ) + 1) 1).continuous.measurable.comp
            measurable_snd)).mul hF_meas).stronglyMeasurable.integral_prod_right'.measurable
        refine hmeas.aestronglyMeasurable.congr ?_
        rw [uIoc_of_le hab.le]
        change ∀ᵐ r ∂volume.restrict (Ioc a₁ b₁), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun r hr => ?_
        have hrθ : r < θ := lt_of_le_of_lt hr.2 hb₁
        simp only [hrθ, ↓reduceIte]
      · refine Eventually.of_forall fun n => Eventually.of_forall fun r hr => ?_
        rw [uIoc_of_le hab.le] at hr
        rw [Real.norm_eq_abs]
        have hrθ : r < θ := lt_of_le_of_lt hr.2 hb₁
        have hrI : r ∈ Icc 0 T := ⟨by linarith [hθ₀, ha₁, hr.1], by linarith [hr.2, hb₁, hθT]⟩
        have h1 := abs_heatSG_le (T := θ - r) (M := Mf)
          (φ := fun y => cutoffR ((n : ℝ) + 1) y * F r y)
          (((cutoffR_contDiff ((n : ℝ) + 1) 1).continuous.aestronglyMeasurable).mul
            (hF_slice_meas r).aestronglyMeasurable)
          (fun y => by
            rw [abs_mul, abs_of_nonneg (cutoffR_nonneg _ _)]
            calc cutoffR ((n : ℝ) + 1) y * |F r y| ≤ 1 * Mf :=
                  mul_le_mul (cutoffR_le_one _ _) (hF_bdd r hrI y) (abs_nonneg _) zero_le_one
              _ = Mf := one_mul _)
          (sub_pos.mpr hrθ).le x
        simpa [heatSG, mul_assoc] using h1
      · refine Eventually.of_forall fun r hr => ?_
        rw [uIoc_of_le hab.le] at hr
        have hTr : 0 < θ - r := sub_pos.mpr (lt_of_le_of_lt hr.2 hb₁)
        have hrI : r ∈ Icc 0 T := ⟨by linarith [hθ₀, ha₁, hr.1], by linarith [hr.2, hb₁, hθT]⟩
        refine tendsto_integral_of_dominated_convergence
          (bound := fun y => heatKernel (θ - r) (x - y) * Mf) ?_
          ((integrable_heatKernel_sub hTr x).mul_const Mf) ?_ ?_
        · intro n
          exact (((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
            (cutoffR_contDiff ((n : ℝ) + 1) 1).continuous).aestronglyMeasurable.mul
            (hF_slice_meas r).aestronglyMeasurable)
        · intro n
          refine Eventually.of_forall fun y => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _),
            abs_of_nonneg (cutoffR_nonneg _ _)]
          calc heatKernel (θ - r) (x - y) * cutoffR ((n : ℝ) + 1) y * |F r y|
              ≤ heatKernel (θ - r) (x - y) * 1 * Mf :=
                mul_le_mul (mul_le_mul_of_nonneg_left (cutoffR_le_one _ _) (heatKernel_nonneg _ _))
                  (hF_bdd r hrI y) (abs_nonneg _) (mul_nonneg (heatKernel_nonneg _ _) zero_le_one)
            _ = heatKernel (θ - r) (x - y) * Mf := by ring
        · refine Eventually.of_forall fun y => ?_
          have h1 := ((tendsto_const_nhds (x := heatKernel (θ - r) (x - y))).mul
            (tendsto_cutoffR y)).mul (tendsto_const_nhds (x := F r y))
          simpa [mul_one] using h1
    have hdiff_lim := ((hlim_U b₁ ⟨hab.le, le_rfl⟩).sub (hlim_U a₁ ⟨le_rfl, hab.le⟩)).sub hlim_F
    have hzero : Tendsto (fun n : ℕ =>
        (b₁ - a₁) * ((2 * C₁ / ((n : ℝ) + 1) * (1 / √(π * (θ - b₁))) + C₂ / ((n : ℝ) + 1) ^ 2) * Mu))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => 2 * C₁ / ((n : ℝ) + 1) * (1 / √(π * (θ - b₁)))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv).mul tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => C₂ / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow] using hinv.pow 2
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hsq
      simpa using tendsto_const_nhds.mul ((h1.add h2).mul tendsto_const_nhds)
    have hnorm0 : Tendsto (fun n : ℕ =>
        ‖(∫ y, heatKernel (θ - b₁) (x - y) * cutoffR ((n : ℝ) + 1) y * U b₁ y) -
          (∫ y, heatKernel (θ - a₁) (x - y) * cutoffR ((n : ℝ) + 1) y * U a₁ y) -
          (∫ r in a₁..b₁, ∫ y, heatKernel (θ - r) (x - y) * cutoffR ((n : ℝ) + 1) y * F r y)‖)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by
          rw [Real.norm_eq_abs]
          exact odd_duhamel_cutoff_bound huc huyc huyyc huθc hu_bdry huθ_bdry hu_dx hu_dxx hu_dt
            hU_bdd hMu0 hF_bdd hF_meas hC₁0 hC₂0 hcut_bds hθ₀ hθT ha₁ hab hb₁ (by positivity))
        hzero
    have heq0 := tendsto_nhds_unique hdiff_lim.norm hnorm0
    rw [norm_eq_zero] at heq0
    linarith only [heq0]
  -- Step 3: Integrability of `r ↦ heatSG (θ - r) (F r) x` on `[θ₀, θ]`
  have hSF_int : IntervalIntegrable (fun r => heatSG (θ - r) (F r) x) volume θ₀ θ := by
    have hmeas : Measurable (fun r => ∫ y, (if r < θ then heatKernel (θ - r) (x - y) else 0) * F r y) := by
      have hk : Measurable (fun p : ℝ × ℝ => if p.1 < θ then heatKernel (θ - p.1) (x - p.2) else 0) := by
        have h1 : Measurable (fun p : ℝ × ℝ => heatKernel (θ - p.1) (x - p.2)) := by
          unfold heatKernel; fun_prop
        exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 measurable_const
      exact (hk.mul hF_meas).stronglyMeasurable.integral_prod_right'.measurable
    refine IntervalIntegrable.mono_fun' (g := fun _ => Mf) intervalIntegrable_const ?_ ?_
    · refine hmeas.aestronglyMeasurable.congr ?_
      rw [uIoc_of_le hθ.le]
      change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
      filter_upwards [hne] with r hr hIoc
      have hrθ : r < θ := lt_of_le_of_ne hIoc.2 hr
      simp only [heatSG, hrθ, ↓reduceIte]
    · rw [uIoc_of_le hθ.le]
      change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun r hr => ?_
      dsimp only
      rw [Real.norm_eq_abs]
      exact abs_heatSG_le (hF_slice_meas r).aestronglyMeasurable
        (hF_bdd r ⟨le_trans hθ₀ hr.1.le, le_trans hr.2 hθT⟩) (sub_nonneg.mpr hr.2) x
  -- Step 4: Send `a₁ ↓ θ₀` for fixed `b₁ ∈ (θ₀, θ)`
  have hpair_left : ∀ b₁ ∈ Ioo θ₀ θ,
      heatSG (θ - b₁) (U b₁) x - heatSG (θ - θ₀) (U θ₀) x =
        ∫ r in θ₀..b₁, heatSG (θ - r) (F r) x := by
    intro b₁ hb₁
    have hlim_a : Tendsto (fun a₁ => heatSG (θ - a₁) (U a₁) x) (𝓝[>] θ₀)
        (𝓝 (heatSG (θ - θ₀) (U θ₀) x)) := by
      have h1 : ContinuousWithinAt (fun a₁ => ∫ y, heatKernel (θ - a₁) (x - y) * U a₁ y) (Icc θ₀ θ) θ₀ := by
        have hTpos : 0 < θ - θ₀ := sub_pos.mpr hθ
        set σ := (θ - θ₀) / 2 with hσdef
        set S := 3 * (θ - θ₀) / 2 with hSdef
        have hσ0 : 0 < σ := by positivity
        refine continuousWithinAt_of_dominated
          (bound := fun y => Mu * (Real.exp (1 / (4 * S)) *
            ((√(4 * π * σ))⁻¹ * Real.exp (-(1 / (8 * S)) * (x - y) ^ 2)))) ?_ ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have hsI : s ∈ Icc 0 T := ⟨le_trans hθ₀ hs.1, le_trans hs.2 hθT⟩
          exact ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
            (hU_slice_cont s hsI)).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds θ₀ hσ0)] with s hs hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
          have hlo : σ ≤ θ - s := by linarith [hball.2, hσdef]
          have hhi : θ - s ≤ S := by linarith [hball.1, hσdef, hSdef]
          have hsI : s ∈ Icc 0 T := ⟨le_trans hθ₀ hs.1, le_trans hs.2 hθT⟩
          refine Eventually.of_forall fun y => ?_
          have hK := heatKernel_shift_le hσ0 hlo hhi (show |(x - y) - (x - y)| ≤ 1 by simp)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm Mu]
          exact mul_le_mul hK (hU_bdd s hsI y) (abs_nonneg _) (le_trans (heatKernel_nonneg _ _) hK)
        · exact ((((integrable_exp_neg_mul_sq (b := 1 / (8 * S)) (by positivity)).comp_sub_left x).const_mul _).const_mul _).const_mul Mu
        · refine Eventually.of_forall fun y => ?_
          have hk : ContinuousWithinAt (fun s => heatKernel (θ - s) (x - y)) (Icc θ₀ θ) θ₀ := by
            have hc := ContinuousAt.comp (g := fun p : ℝ × ℝ => heatKernel p.1 p.2)
              (f := fun s => (θ - s, x - y))
              (heatKernel_jointly_continuous.continuousAt
                ((isOpen_Ioi.prod isOpen_univ).mem_nhds
                  (show ((θ - θ₀, x - y) : ℝ × ℝ) ∈ Ioi 0 ×ˢ univ from ⟨hTpos, mem_univ _⟩)))
              ((continuousAt_const.sub continuousAt_id).prodMk continuousAt_const)
            exact hc.continuousWithinAt
          exact hk.mul (hU_time_cont y).continuousAt.continuousWithinAt
      have hmono : 𝓝[>] θ₀ ≤ 𝓝[Icc θ₀ θ] θ₀ := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT hθ] with s hs
        exact Ioo_subset_Icc_self hs
      exact h1.tendsto.mono_left hmono
    have hlim_int : Tendsto (fun a₁ => ∫ r in a₁..b₁, heatSG (θ - r) (F r) x) (𝓝[>] θ₀)
        (𝓝 (∫ r in θ₀..b₁, heatSG (θ - r) (F r) x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun a₁ : ℝ => Mf * (a₁ - θ₀)) (𝓝[>] θ₀) (𝓝 0) := by
        have hc : Continuous fun a₁ : ℝ => Mf * (a₁ - θ₀) := by fun_prop
        simpa [sub_self, mul_zero] using (hc.continuousAt (x := θ₀)).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioo_mem_nhdsGT hb₁.1] with a₁ ha₁
      have hint_sub : IntervalIntegrable (fun r => heatSG (θ - r) (F r) x) volume θ₀ b₁ :=
        hSF_int.mono_set (by rw [uIcc_of_le hθ.le, uIcc_of_le hb₁.1.le]; exact Icc_subset_Icc le_rfl hb₁.2.le)
      have hint_ab : IntervalIntegrable (fun r => heatSG (θ - r) (F r) x) volume a₁ b₁ :=
        hSF_int.mono_set (by rw [uIcc_of_le hθ.le, uIcc_of_le ha₁.2.le]; exact Icc_subset_Icc ha₁.1.le hb₁.2.le)
      have hint_0a : IntervalIntegrable (fun r => heatSG (θ - r) (F r) x) volume θ₀ a₁ :=
        hSF_int.mono_set (by rw [uIcc_of_le hθ.le, uIcc_of_le ha₁.1.le]; exact Icc_subset_Icc le_rfl (le_trans ha₁.2.le hb₁.2.le))
      have heq : (∫ r in a₁..b₁, heatSG (θ - r) (F r) x) - (∫ r in θ₀..b₁, heatSG (θ - r) (F r) x) =
          -(∫ r in θ₀..a₁, heatSG (θ - r) (F r) x) := by
        have := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
        linarith
      rw [norm_norm, heq, norm_neg]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₀) (b := a₁)
        (f := fun r => heatSG (θ - r) (F r) x) (C := Mf) fun r hr => by
          rw [uIoc_of_le ha₁.1.le] at hr
          rw [Real.norm_eq_abs]
          exact abs_heatSG_le (hF_slice_meas r).aestronglyMeasurable
            (hF_bdd r ⟨le_trans hθ₀ hr.1.le, by linarith [hr.2, ha₁.2, hb₁.2, hθT]⟩)
            (by linarith [hr.2, ha₁.2, hb₁.2]) x
      rw [abs_of_pos (sub_pos.mpr ha₁.1)] at hbd
      exact hbd
    have hEq : (fun a₁ => heatSG (θ - b₁) (U b₁) x - heatSG (θ - a₁) (U a₁) x) =ᶠ[𝓝[>] θ₀]
        fun a₁ => ∫ r in a₁..b₁, heatSG (θ - r) (F r) x := by
      filter_upwards [Ioo_mem_nhdsGT hb₁.1] with a₁ ha₁
      exact hpair a₁ b₁ ha₁.1 ha₁.2 hb₁.2
    exact tendsto_nhds_unique ((tendsto_const_nhds.sub hlim_a).congr' hEq) hlim_int
  -- Step 5: Send `b₁ = θ - δ ↑ θ` (i.e. `δ ↓ 0`) using `tendsto_heatConv`!
  have hlim_Uθ : Tendsto (fun δ => heatSG δ (U (θ - δ)) x) (𝓝[>] 0) (𝓝 (U θ x)) := by
    refine tendsto_heatConv (v := fun δ y => U (θ - δ) y) (M := Mu) (c := U θ x) (x₀ := x) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hθ)] with δ hδ
      have hsI : θ - δ ∈ Icc 0 T := ⟨by linarith [hδ.2, hθ₀], by linarith [hδ.1, hθT]⟩
      exact (hU_slice_cont (θ - δ) hsI).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hθ)] with δ hδ y
      exact hU_bdd (θ - δ) ⟨by linarith [hδ.2, hθ₀], by linarith [hδ.1, hθT]⟩ y
    · intro ε hε
      have hcw : ContinuousWithinAt (Function.uncurry U) (Icc 0 T ×ˢ univ) (θ, x) :=
        hUc (θ, x) ⟨⟨le_trans hθ₀ hθ.le, hθT⟩, mem_univ x⟩
      obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.mp hcw ε hε
      refine ⟨η, hη, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hθ), Ioo_mem_nhdsGT hη] with δ hδ1 hδ2 y hy
      have hp : (θ - δ, y) ∈ Icc 0 T ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith [hδ1.2, hθ₀], by linarith [hδ1.1, hθT]⟩, mem_univ y⟩
      have hdist : dist (θ - δ, y) (θ, x) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |θ - δ - θ| = δ := by rw [show θ - δ - θ = -δ by ring, abs_neg, abs_of_pos hδ1.1]
        rw [h1]
        exact max_lt hδ2.2 hy
      have := hηc hp hdist
      rw [Real.dist_eq] at this
      exact this.le
  have hlim_intθ : Tendsto (fun δ => ∫ r in θ₀..(θ - δ), heatSG (θ - r) (F r) x) (𝓝[>] 0)
      (𝓝 (∫ r in θ₀..θ, heatSG (θ - r) (F r) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun δ : ℝ => Mf * δ) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using ((continuous_const_mul Mf).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hθ)] with δ hδ
    have hint1 : IntervalIntegrable (fun r => heatSG (θ - r) (F r) x) volume θ₀ (θ - δ) :=
      hSF_int.mono_set (by rw [uIcc_of_le hθ.le, uIcc_of_le (by linarith [hδ.2])]; exact Icc_subset_Icc le_rfl (by linarith [hδ.1]))
    have hint2 : IntervalIntegrable (fun r => heatSG (θ - r) (F r) x) volume (θ - δ) θ :=
      hSF_int.mono_set (by rw [uIcc_of_le hθ.le, uIcc_of_le (by linarith [hδ.1])]; exact Icc_subset_Icc (by linarith [hδ.2]) le_rfl)
    have heq : (∫ r in θ₀..(θ - δ), heatSG (θ - r) (F r) x) - (∫ r in θ₀..θ, heatSG (θ - r) (F r) x) =
        -(∫ r in (θ - δ)..θ, heatSG (θ - r) (F r) x) := by
      have := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      linarith
    rw [norm_norm, heq, norm_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ - δ) (b := θ)
      (f := fun r => heatSG (θ - r) (F r) x) (C := Mf) fun r hr => by
        rw [uIoc_of_le (by linarith [hδ.1])] at hr
        rw [Real.norm_eq_abs]
        exact abs_heatSG_le (hF_slice_meas r).aestronglyMeasurable
          (hF_bdd r ⟨by linarith [hr.1, hδ.2, hθ₀], le_trans hr.2 hθT⟩) (sub_nonneg.mpr hr.2) x
    rw [show θ - (θ - δ) = δ by ring, abs_of_pos hδ.1] at hbd
    exact hbd
  have hEq : (fun δ => heatSG δ (U (θ - δ)) x - heatSG (θ - θ₀) (U θ₀) x) =ᶠ[𝓝[>] 0]
      fun δ => ∫ r in θ₀..(θ - δ), heatSG (θ - r) (F r) x := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hθ)] with δ hδ
    have h := hpair_left (θ - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    simpa [sub_sub_cancel] using h
  have hres := tendsto_nhds_unique ((hlim_Uθ.sub_const _).congr' hEq) hlim_intθ
  linarith only [hres]

set_option maxHeartbeats 800000 in
/-- **Spatial derivative of the odd Duhamel representation** on `[θ₀, θ₁] ⊆ [0, T]`:
for `θ₀ < θ ≤ T` and `y ∈ [0, 1]`,
`uy θ y = heatSGx (θ - θ₀) (oddExt (u θ₀)) y + ∫ r in θ₀..θ, heatSGx (θ - r) (oddExt (β r * · * uy r)) y`. -/
theorem odd_duhamel_deriv {β : ℝ → ℝ} {u uy uyy uθ : ℝ → ℝ → ℝ} {T : ℝ}
    (hβc : Continuous β)
    (huc : Continuous (Function.uncurry u))
    (huyc : Continuous (Function.uncurry uy))
    (huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1))
    (huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1))
    (hu_bdry : ∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0)
    (hu_dx : ∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y)
    (hu_dxx : ∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y)
    (hu_dt : ∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => u r y) (uθ θ y) θ ∧ uθ θ y = uyy θ y + β θ * y * uy θ y)
    {θ₀ θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ : θ₀ < θ) (hθT : θ ≤ T) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    uy θ y = heatSGx (θ - θ₀) (oddExt (u θ₀)) y +
      ∫ r in θ₀..θ, heatSGx (θ - r) (oddExt (fun z => β r * z * uy r z)) y := by
  set F : ℝ → ℝ → ℝ := fun r z => oddExt (fun w => β r * w * uy r w) z with hFdef
  have hθI : θ ∈ Icc 0 T := ⟨le_trans hθ₀ hθ.le, hθT⟩
  have hθ₀I : θ₀ ∈ Icc 0 T := ⟨hθ₀, le_trans hθ.le hθT⟩
  -- Left side is the derivative of `oddExt (u θ)` at `y`
  have hL : HasDerivAt (oddExt (u θ)) (uy θ y) y := by
    have h := oddExt_hasDerivAt (hu_bdry θ hθI).1 (hu_bdry θ hθI).2
      (fun z _ => (hu_dx θ hθI z).hasDerivWithinAt) y
    simpa [evenExt, triDist_of_mem_Icc hy.1 hy.2] using h
  -- First term on RHS: `heatSG (θ - θ₀) (oddExt (u θ₀))`
  obtain ⟨Mu, hMu⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    huc.continuousOn
  have hU0_cont : Continuous (oddExt (u θ₀)) :=
    continuous_oddExt (huc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hu_bdry θ₀ hθ₀I).1 (hu_bdry θ₀ hθ₀I).2
  have hU0_bdd : ∀ z, |oddExt (u θ₀) z| ≤ Mu := fun z =>
    (abs_oddExt_le_evenExt_abs (f := u θ₀) z).trans (by
      simpa [Real.norm_eq_abs] using hMu (θ₀, triDist z) ⟨hθ₀I, triDist_nonneg z, triDist_le_one z⟩)
  have hR1 : HasDerivAt (heatSG (θ - θ₀) (oddExt (u θ₀))) (heatSGx (θ - θ₀) (oddExt (u θ₀)) y) y :=
    hasDerivAt_heatSG_x (sub_pos.mpr hθ) hU0_cont.aestronglyMeasurable hU0_bdd y
  -- Second term on RHS: differentiate under the `r`-integral
  have hF_raw_cont : Continuous (Function.uncurry fun r z => β r * z * uy r z) :=
    ((hβc.comp continuous_fst).mul continuous_snd).mul huyc
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF_raw_cont.continuousOn
  have hF_bdd : ∀ r ∈ Icc 0 T, ∀ z, |F r z| ≤ Mf := fun r hr z =>
    (abs_oddExt_le_evenExt_abs (f := fun w => β r * w * uy r w) z).trans (by
      simpa [Real.norm_eq_abs] using hMf (r, triDist z) ⟨hr, triDist_nonneg z, triDist_le_one z⟩)
  have hF_meas : Measurable (Function.uncurry F) := measurable_oddExt_param hF_raw_cont
  have hF_slice_meas : ∀ r, Measurable (F r) := fun r =>
    Measurable.comp (g := Function.uncurry F) (f := fun z => (r, z)) hF_meas
      (measurable_const.prodMk measurable_id)
  have hbound_int : IntervalIntegrable (fun r => Mf * (1 / √(π * (θ - r)))) volume θ₀ θ := by
    have hrpow : IntervalIntegrable (fun r => (θ - r) ^ (-(1 / 2 : ℝ))) volume θ₀ θ := by
      have h1 : IntervalIntegrable (fun s => s ^ (-(1 / 2 : ℝ))) volume 0 (θ - θ₀) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_sub_left θ
      simpa [sub_zero, sub_sub_cancel] using h2.symm
    refine (hrpow.const_mul (Mf / √π)).congr_ae ?_
    rw [uIoc_of_le hθ.le]
    change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
    filter_upwards [hne] with r hr hIoc
    have hTr : 0 < θ - r := sub_pos.mpr (lt_of_le_of_ne hIoc.2 hr)
    rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hTr.le, ← Real.sqrt_eq_rpow]
    ring
  have hR2 : HasDerivAt (fun z => ∫ r in θ₀..θ, heatSG (θ - r) (F r) z)
      (∫ r in θ₀..θ, heatSGx (θ - r) (F r) y) y := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z r => heatSG (θ - r) (F r) z)
      (F' := fun z r => heatSGx (θ - r) (F r) z)
      (bound := fun r => Mf * (1 / √(π * (θ - r)))) (Metric.ball_mem_nhds y one_pos)
      ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun z => ?_
      have hmeas : Measurable (fun r => ∫ w, (if r < θ then heatKernel (θ - r) (z - w) else 0) * F r w) := by
        have hk : Measurable (fun p : ℝ × ℝ => if p.1 < θ then heatKernel (θ - p.1) (z - p.2) else 0) := by
          have h1 : Measurable (fun p : ℝ × ℝ => heatKernel (θ - p.1) (z - p.2)) := by
            unfold heatKernel; fun_prop
          exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 measurable_const
        exact (hk.mul hF_meas).stronglyMeasurable.integral_prod_right'.measurable
      refine hmeas.aestronglyMeasurable.congr ?_
      rw [uIoc_of_le hθ.le]
      change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
      filter_upwards [hne] with r hr hIoc
      have hrθ : r < θ := lt_of_le_of_ne hIoc.2 hr
      simp only [heatSG, hrθ, ↓reduceIte]
    · have hmeas : Measurable (fun r => ∫ w, (if r < θ then heatKernel (θ - r) (y - w) else 0) * F r w) := by
        have hk : Measurable (fun p : ℝ × ℝ => if p.1 < θ then heatKernel (θ - p.1) (y - p.2) else 0) := by
          have h1 : Measurable (fun p : ℝ × ℝ => heatKernel (θ - p.1) (y - p.2)) := by
            unfold heatKernel; fun_prop
          exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 measurable_const
        exact (hk.mul hF_meas).stronglyMeasurable.integral_prod_right'.measurable
      refine IntervalIntegrable.mono_fun' (g := fun _ => Mf) intervalIntegrable_const ?_ ?_
      · refine hmeas.aestronglyMeasurable.congr ?_
        rw [uIoc_of_le hθ.le]
        change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
        filter_upwards [hne] with r hr hIoc
        have hrθ : r < θ := lt_of_le_of_ne hIoc.2 hr
        simp only [heatSG, hrθ, ↓reduceIte]
      · rw [uIoc_of_le hθ.le]
        change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun r hr => ?_
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_heatSG_le (hF_slice_meas r).aestronglyMeasurable
          (hF_bdd r ⟨le_trans hθ₀ hr.1.le, le_trans hr.2 hθT⟩) (sub_nonneg.mpr hr.2) y
    · have hmeas : Measurable (fun r => ∫ w, (if r < θ then heatKernelX (θ - r) (y - w) else 0) * F r w) := by
        have hk : Measurable (fun p : ℝ × ℝ => if p.1 < θ then heatKernelX (θ - p.1) (y - p.2) else 0) := by
          have h1 : Measurable (fun p : ℝ × ℝ => heatKernelX (θ - p.1) (y - p.2)) := by
            unfold heatKernelX heatKernel; fun_prop
          exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) h1 measurable_const
        exact (hk.mul hF_meas).stronglyMeasurable.integral_prod_right'.measurable
      refine hmeas.aestronglyMeasurable.congr ?_
      rw [uIoc_of_le hθ.le]
      change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
      filter_upwards [hne] with r hr hIoc
      have hrθ : r < θ := lt_of_le_of_ne hIoc.2 hr
      simp only [heatSGx, hrθ, ↓reduceIte]
    · have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
      filter_upwards [hne] with r hr hIoc z _
      rw [uIoc_of_le hθ.le] at hIoc
      have hTr : 0 < θ - r := sub_pos.mpr (lt_of_le_of_ne hIoc.2 hr)
      rw [Real.norm_eq_abs]
      exact abs_heatSGx_le hTr (hF_bdd r ⟨le_trans hθ₀ hIoc.1.le, le_trans hIoc.2 hθT⟩) z
    · have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
      filter_upwards [hne] with r hr hIoc z _
      rw [uIoc_of_le hθ.le] at hIoc
      have hTr : 0 < θ - r := sub_pos.mpr (lt_of_le_of_ne hIoc.2 hr)
      exact hasDerivAt_heatSG_x hTr (hF_slice_meas r).aestronglyMeasurable
        (hF_bdd r ⟨le_trans hθ₀ hIoc.1.le, le_trans hIoc.2 hθT⟩) z
  have hEq : oddExt (u θ) = fun z =>
      heatSG (θ - θ₀) (oddExt (u θ₀)) z + ∫ r in θ₀..θ, heatSG (θ - r) (F r) z :=
    funext fun z => odd_duhamel_representation hβc huc huyc huyyc huθc hu_bdry hu_dx hu_dxx hu_dt
      hθ₀ hθ hθT z
  rw [hEq] at hL
  exact hL.unique (hR1.add hR2)

/-! ### 4. Short-time weighted gradient smoothing in `u`-variables -/

/-- Integrability of the beta-kernel `(√(b - r) * √(r - a))⁻¹` on `[a, b]`. -/
lemma intervalIntegrable_inv_sqrt_mul_sqrt {a b : ℝ} (hab : a < b) :
    IntervalIntegrable (fun r => (√(b - r) * √(r - a))⁻¹) volume a b := by
  set m := (a + b) / 2 with hmdef
  have ham : a < m := by linarith
  have hmb : m < b := by linarith
  have hpos : 0 < (b - a) / 2 := by linarith
  have hmeas : Measurable fun r => (√(b - r) * √(r - a))⁻¹ := by fun_prop
  have hInt1_maj : IntervalIntegrable (fun r => (√((b - a) / 2))⁻¹ * (r - a) ^ (-(1 / 2 : ℝ))) volume a m := by
    have h1 : IntervalIntegrable (fun s => s ^ (-(1 / 2 : ℝ))) volume 0 (m - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_self] using (h1.comp_sub_right a).const_mul (√((b - a) / 2))⁻¹
  have hInt2_maj : IntervalIntegrable (fun r => (√((b - a) / 2))⁻¹ * (b - r) ^ (-(1 / 2 : ℝ))) volume m b := by
    have h1 : IntervalIntegrable (fun s => s ^ (-(1 / 2 : ℝ))) volume 0 (b - m) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_zero, sub_sub_cancel] using (h1.comp_sub_left b).symm.const_mul (√((b - a) / 2))⁻¹
  have h1 : IntervalIntegrable (fun r => (√(b - r) * √(r - a))⁻¹) volume a m := by
    refine hInt1_maj.mono_fun' hmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le ham.le]
    change ∀ᵐ r ∂volume.restrict (Ioc a m), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_inv,
      Real.rpow_neg (sub_pos.mpr hr.1).le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_le_sqrt (by linarith [hr.2]))) (by positivity)
  have h2 : IntervalIntegrable (fun r => (√(b - r) * √(r - a))⁻¹) volume m b := by
    refine hInt2_maj.mono_fun' hmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le hmb.le]
    change ∀ᵐ r ∂volume.restrict (Ioc m b), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ({b} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton b
    filter_upwards [hne] with r hr hIoc
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_inv, mul_comm,
      Real.rpow_neg (sub_pos.mpr (lt_of_le_of_ne hIoc.2 hr)).le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_le_sqrt (by linarith [hIoc.1]))) (by positivity)
  exact h1.trans h2

/-- Elementary Volterra beta-integral bound: `∫_a^b (√(b - r) * √(r - a))⁻¹ dr ≤ 4` for `a < b`. -/
lemma integral_inv_sqrt_mul_sqrt_le {a b : ℝ} (hab : a < b) :
    (∫ r in a..b, (√(b - r) * √(r - a))⁻¹) ≤ 4 := by
  set m := (a + b) / 2 with hmdef
  have ham : a < m := by linarith
  have hmb : m < b := by linarith
  have hhalf : m - a = (b - a) / 2 := by ring
  have hhalf2 : b - m = (b - a) / 2 := by ring
  have hpos : 0 < (b - a) / 2 := by linarith
  -- Integrability on `[a, m]` and `[m, b]`
  have hInt1_maj : IntervalIntegrable (fun r => (√((b - a) / 2))⁻¹ * (r - a) ^ (-(1 / 2 : ℝ))) volume a m := by
    have h1 : IntervalIntegrable (fun s => s ^ (-(1 / 2 : ℝ))) volume 0 (m - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := h1.comp_sub_right a
    simpa [sub_self] using h2.const_mul (√((b - a) / 2))⁻¹
  have hInt2_maj : IntervalIntegrable (fun r => (√((b - a) / 2))⁻¹ * (b - r) ^ (-(1 / 2 : ℝ))) volume m b := by
    have h1 : IntervalIntegrable (fun s => s ^ (-(1 / 2 : ℝ))) volume 0 (b - m) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := h1.comp_sub_left b
    simpa [sub_zero, sub_sub_cancel] using h2.symm.const_mul (√((b - a) / 2))⁻¹
  have hmeas : Measurable fun r => (√(b - r) * √(r - a))⁻¹ := by fun_prop
  have hInt1 : IntervalIntegrable (fun r => (√(b - r) * √(r - a))⁻¹) volume a m := by
    refine hInt1_maj.mono_fun' hmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le ham.le]
    change ∀ᵐ r ∂volume.restrict (Ioc a m), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hra : 0 < r - a := sub_pos.mpr hr.1
    have hbr : (b - a) / 2 ≤ b - r := by linarith [hr.2]
    rw [mul_inv, Real.rpow_neg hra.le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hbr)) (by positivity)
  have hInt2 : IntervalIntegrable (fun r => (√(b - r) * √(r - a))⁻¹) volume m b := by
    refine hInt2_maj.mono_fun' hmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le hmb.le]
    change ∀ᵐ r ∂volume.restrict (Ioc m b), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ({b} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton b
    filter_upwards [hne] with r hr hIoc
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbr : 0 < b - r := sub_pos.mpr (lt_of_le_of_ne hIoc.2 hr)
    have hra : (b - a) / 2 ≤ r - a := by linarith [hIoc.1]
    rw [mul_inv, mul_comm, Real.rpow_neg hbr.le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hra)) (by positivity)
  have hval1 : (∫ r in a..m, (√((b - a) / 2))⁻¹ * (r - a) ^ (-(1 / 2 : ℝ))) = 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral.integral_comp_sub_right (fun s => s ^ (-(1 / 2 : ℝ))) a (a := a) (b := m)
    rw [sub_self, hhalf] at h1
    rw [h1, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have e : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow]
    have hsne : √((b - a) / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
  have hval2 : (∫ r in m..b, (√((b - a) / 2))⁻¹ * (b - r) ^ (-(1 / 2 : ℝ))) = 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral.integral_comp_sub_left (fun s => s ^ (-(1 / 2 : ℝ))) b (a := m) (b := b)
    rw [sub_self, hhalf2] at h1
    rw [h1, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have e : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow]
    have hsne : √((b - a) / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
  have hle1 : (∫ r in a..m, (√(b - r) * √(r - a))⁻¹) ≤ 2 := by
    rw [← hval1]
    refine intervalIntegral.integral_mono_ae_restrict ham.le hInt1 hInt1_maj ?_
    change ∀ᵐ r ∂volume.restrict (Icc a m), _
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ({a} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton a
    filter_upwards [hne] with r hr hIcc
    have hra : 0 < r - a := sub_pos.mpr (lt_of_le_of_ne hIcc.1 (Ne.symm hr))
    have hbr : (b - a) / 2 ≤ b - r := by linarith [hIcc.2]
    rw [mul_inv, Real.rpow_neg hra.le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hbr)) (by positivity)
  have hle2 : (∫ r in m..b, (√(b - r) * √(r - a))⁻¹) ≤ 2 := by
    rw [← hval2]
    refine intervalIntegral.integral_mono_ae_restrict hmb.le hInt2 hInt2_maj ?_
    change ∀ᵐ r ∂volume.restrict (Icc m b), _
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ({b} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton b
    filter_upwards [hne] with r hr hIcc
    have hbr : 0 < b - r := sub_pos.mpr (lt_of_le_of_ne hIcc.2 hr)
    have hra : (b - a) / 2 ≤ r - a := by linarith [hIcc.1]
    rw [mul_inv, mul_comm, Real.rpow_neg hbr.le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hra)) (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  linarith

/-- Numerical helper: `Real.exp 1 / √π ≤ 3`. -/
lemma exp_one_div_sqrt_pi_le : Real.exp 1 / √π ≤ 3 := by
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hpi : 1 ≤ √π := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Short-time weighted `L^∞` gradient smoothing in `u`-variables** via Volterra absorption. -/
theorem short_time_u_grad_sup {β : ℝ → ℝ} {u uy uyy uθ : ℝ → ℝ → ℝ} {T θ₀ θ₁ B Bβ S₀ : ℝ}
    (hβc : Continuous β)
    (huc : Continuous (Function.uncurry u))
    (huyc : Continuous (Function.uncurry uy))
    (huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1))
    (huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1))
    (hu_bdry : ∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0)
    (hu_dx : ∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y)
    (hu_dxx : ∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y)
    (hu_dt : ∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => u r y) (uθ θ y) θ ∧ uθ θ y = uyy θ y + β θ * y * uy θ y)
    (hθ₀ : 0 ≤ θ₀) (hθ01 : θ₀ < θ₁) (hθ₁T : θ₁ ≤ T)
    (hB : 0 ≤ B) (hBsmall : 8 * B ^ 2 * (θ₁ - θ₀) ≤ 1)
    (hBβ : 0 ≤ Bβ) (hβbdd : ∀ r ∈ Icc θ₀ θ₁, |β r| ≤ Bβ)
    (hBβsmall : Bβ * √(θ₁ - θ₀) ≤ 1 / 100)
    (hS₀ : ∀ y ∈ Icc (0 : ℝ) 1, Real.exp (B * y ^ 2) * |u θ₀ y| ≤ S₀) :
    ∀ θ ∈ Ioc θ₀ θ₁, ∀ y ∈ Icc (0 : ℝ) 1,
      Real.exp (B * y ^ 2) * |uy θ y| ≤ 12 / √(θ - θ₀) * S₀ := by
  have hS₀nn : 0 ≤ S₀ := le_trans (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    (hS₀ 0 ⟨le_rfl, zero_le_one⟩)
  -- Define continuous objective `Q(θ, y) = √(θ - θ₀) * exp(B y²) * |uy θ y|` on compact `[θ₀, θ₁] × [0, 1]`
  set Q : ℝ × ℝ → ℝ := fun p => √(p.1 - θ₀) * Real.exp (B * p.2 ^ 2) * |uy p.1 p.2| with hQdef
  have hQc : Continuous Q :=
    ((Real.continuous_sqrt.comp (continuous_fst.sub continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2)))).mul huyc.abs
  have hK : IsCompact (Icc θ₀ θ₁ ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc θ₀ θ₁ ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(θ₀, 0), ⟨le_rfl, hθ01.le⟩, le_rfl, zero_le_one⟩
  obtain ⟨pstar, hpstar, hmax⟩ := hK.exists_isMaxOn hne hQc.continuousOn
  set M := Q pstar with hMdef
  have hMnn : 0 ≤ M := by
    have h0 : Q (θ₀, 0) ≤ Q pstar :=
      hmax (show (θ₀, (0 : ℝ)) ∈ Icc θ₀ θ₁ ×ˢ Icc 0 1 from ⟨⟨le_rfl, hθ01.le⟩, le_rfl, zero_le_one⟩)
    simp only [hQdef, sub_self, Real.sqrt_zero, zero_mul] at h0
    exact h0
  -- Prove `M ≤ 12 * S₀`
  have hMle : M ≤ 12 * S₀ := by
    rcases hpstar.1.1.eq_or_lt with h0 | hpos
    · -- `pstar.1 = θ₀`, so `M = 0 ≤ 12 * S₀`
      have : M = 0 := by simp [hMdef, hQdef, ← h0]
      linarith
    · -- `θ₀ < pstar.1 ≤ θ₁`
      set θ := pstar.1
      set y := pstar.2
      have hθT : θ ≤ T := le_trans hpstar.1.2 hθ₁T
      have hΔ : 0 < θ - θ₀ := sub_pos.mpr hpos
      have hΔle : θ - θ₀ ≤ θ₁ - θ₀ := by linarith [hpstar.1.2]
      have hdu := odd_duhamel_deriv hβc huc huyc huyyc huθc hu_bdry hu_dx hu_dxx hu_dt
        hθ₀ hpos hθT hpstar.2
      set F : ℝ → ℝ → ℝ := fun r z => oddExt (fun w => β r * w * uy r w) z
      have hW_eq : Real.exp (B * y ^ 2) = triWeight B y := by
        unfold triWeight; rw [triDist_of_mem_Icc hpstar.2.1 hpstar.2.2]
      -- First term bound via `weighted_heatSGx_sup`
      have hterm1 : triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y| ≤
          6 / √(θ - θ₀) * S₀ := by
        have h1 := weighted_heatSGx_sup hΔ hB (oddExt_neg (u θ₀)) (oddExt_add_two (u θ₀))
          (fun η hη => by
            have hW : triWeight B η = Real.exp (B * η ^ 2) := by
              unfold triWeight; rw [triDist_of_mem_Icc hη.1 hη.2]
            rw [hW]
            exact (mul_le_mul_of_nonneg_left (abs_oddExt_le_evenExt_abs (f := u θ₀) η) (Real.exp_pos _).le).trans
              (by rw [triDist_of_mem_Icc hη.1 hη.2]; exact hS₀ η hη)) y
        have hexp : Real.exp (8 * B ^ 2 * (θ - θ₀)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left hΔle (by positivity)) hBsmall)
        have hpi : 2 * Real.exp (8 * B ^ 2 * (θ - θ₀)) / √(π * (θ - θ₀)) ≤ 6 / √(θ - θ₀) := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          calc 2 * Real.exp (8 * B ^ 2 * (θ - θ₀)) / (√π * √(θ - θ₀))
              = (2 * (Real.exp (8 * B ^ 2 * (θ - θ₀)) / √π)) / √(θ - θ₀) := by ring
            _ ≤ (2 * (Real.exp 1 / √π)) / √(θ - θ₀) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)) two_pos.le) (Real.sqrt_nonneg _)
            _ ≤ 6 / √(θ - θ₀) :=
                div_le_div_of_nonneg_right (by linarith [exp_one_div_sqrt_pi_le]) (Real.sqrt_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_right hpi hS₀nn)
      -- Integral term bound via `weighted_heatSGx_sup` + `integral_inv_sqrt_mul_sqrt_le`
      have hF_bound : ∀ r ∈ Ioo θ₀ θ,
          triWeight B y * |heatSGx (θ - r) (F r) y| ≤
            6 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹ := by
        intro r hr
        have hrI : r ∈ Icc θ₀ θ₁ := ⟨hr.1.le, le_trans hr.2.le hpstar.1.2⟩
        have hTr : 0 < θ - r := sub_pos.mpr hr.2
        have hra : 0 < r - θ₀ := sub_pos.mpr hr.1
        have h1 := weighted_heatSGx_sup (g := F r) hTr hB
          (oddExt_neg (fun w => β r * w * uy r w)) (oddExt_add_two (fun w => β r * w * uy r w))
          (S := Bβ * M / √(r - θ₀))
          (fun η hη => by
            have hW : triWeight B η = Real.exp (B * η ^ 2) := by
              unfold triWeight; rw [triDist_of_mem_Icc hη.1 hη.2]
            rw [hW]
            have hf : |F r η| ≤ Bβ * |uy r η| := by
              refine (abs_oddExt_le_evenExt_abs (f := fun w => β r * w * uy r w) η).trans ?_
              rw [triDist_of_mem_Icc hη.1 hη.2, abs_mul, abs_mul, abs_of_nonneg hη.1]
              calc |β r| * η * |uy r η| ≤ Bβ * 1 * |uy r η| :=
                    mul_le_mul_of_nonneg_right (mul_le_mul (hβbdd r hrI) hη.2 hη.1 hBβ) (abs_nonneg _)
                _ = Bβ * |uy r η| := by ring
            have hQle : Q (r, η) ≤ M :=
              hmax (show (r, η) ∈ Icc θ₀ θ₁ ×ˢ Icc 0 1 from ⟨hrI, hη⟩)
            change √(r - θ₀) * Real.exp (B * η ^ 2) * |uy r η| ≤ M at hQle
            have hdiv : Real.exp (B * η ^ 2) * |uy r η| ≤ M / √(r - θ₀) := by
              rw [le_div_iff₀' (Real.sqrt_pos.mpr hra), ← mul_assoc]; exact hQle
            calc Real.exp (B * η ^ 2) * |F r η|
                ≤ Real.exp (B * η ^ 2) * (Bβ * |uy r η|) :=
                  mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
              _ = Bβ * (Real.exp (B * η ^ 2) * |uy r η|) := by ring
              _ ≤ Bβ * (M / √(r - θ₀)) := mul_le_mul_of_nonneg_left hdiv hBβ
              _ = Bβ * M / √(r - θ₀) := by ring) y
        have hexp : Real.exp (8 * B ^ 2 * (θ - r)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left (by linarith [hr.1, hpstar.1.2])
            (by positivity)) hBsmall)
        have hpi : 2 * Real.exp (8 * B ^ 2 * (θ - r)) / √(π * (θ - r)) ≤ 6 / √(θ - r) := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          calc 2 * Real.exp (8 * B ^ 2 * (θ - r)) / (√π * √(θ - r))
              = (2 * (Real.exp (8 * B ^ 2 * (θ - r)) / √π)) / √(θ - r) := by ring
            _ ≤ (2 * (Real.exp 1 / √π)) / √(θ - r) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)) two_pos.le) (Real.sqrt_nonneg _)
            _ ≤ 6 / √(θ - r) :=
                div_le_div_of_nonneg_right (by linarith [exp_one_div_sqrt_pi_le]) (Real.sqrt_nonneg _)
        refine h1.trans ?_
        calc 2 * Real.exp (8 * B ^ 2 * (θ - r)) / √(π * (θ - r)) * (Bβ * M / √(r - θ₀))
            ≤ 6 / √(θ - r) * (Bβ * M / √(r - θ₀)) :=
              mul_le_mul_of_nonneg_right hpi (by positivity)
          _ = 6 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹ := by
              rw [mul_inv]; ring
      have hterm2 : triWeight B y * |∫ r in θ₀..θ, heatSGx (θ - r) (F r) y| ≤ 24 * Bβ * M := by
        have hint_beta := intervalIntegrable_inv_sqrt_mul_sqrt hpos
        have hWnn : 0 ≤ triWeight B y := (triWeight_pos B y).le
        rw [← abs_of_nonneg hWnn, ← abs_mul, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le hpos.le (f := fun r => triWeight B y * heatSGx (θ - r) (F r) y)
          (g := fun r => 6 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹) ?_ (hint_beta.const_mul _)
        · refine hle_int.trans ?_
          rw [intervalIntegral.integral_const_mul]
          have h4 := integral_inv_sqrt_mul_sqrt_le hpos
          calc 6 * Bβ * M * (∫ r in θ₀..θ, (√(θ - r) * √(r - θ₀))⁻¹)
              ≤ 6 * Bβ * M * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 24 * Bβ * M := by ring
        · have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
          filter_upwards [hne] with r hr hIoc
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hWnn]
          exact hF_bound r ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hr⟩
      -- Combine and absorb `(24 / 100) M ≤ (1/2) M`!
      have hcomb : Real.exp (B * y ^ 2) * |uy θ y| ≤ 6 / √(θ - θ₀) * S₀ + 24 * Bβ * M := by
        rw [hW_eq, hdu]
        have htri := abs_add_le (heatSGx (θ - θ₀) (oddExt (u θ₀)) y)
          (∫ r in θ₀..θ, heatSGx (θ - r) (F r) y)
        have hmul := mul_le_mul_of_nonneg_left htri (triWeight_pos B y).le
        linarith only [hmul, hterm1, hterm2]
      have hM_ineq : M ≤ 6 * S₀ + 24 * (Bβ * √(θ₁ - θ₀)) * M := by
        have h1 := mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg (θ - θ₀))
        have hsq : √(θ - θ₀) * (6 / √(θ - θ₀) * S₀) = 6 * S₀ := by
          have hsne : √(θ - θ₀) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
          field_simp
        have h2 : √(θ - θ₀) * (24 * Bβ * M) ≤ 24 * (Bβ * √(θ₁ - θ₀)) * M := by
          have hsr := Real.sqrt_le_sqrt hΔle
          calc √(θ - θ₀) * (24 * Bβ * M) = 24 * (Bβ * √(θ - θ₀)) * M := by ring
            _ ≤ 24 * (Bβ * √(θ₁ - θ₀)) * M :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsr hBβ) (by positivity)) hMnn
        have hM_eq : M = √(θ - θ₀) * (Real.exp (B * y ^ 2) * |uy θ y|) := by
          simp only [hMdef, hQdef]; ring
        linarith only [h1, hsq, h2, hM_eq]
      nlinarith only [hM_ineq, hBβsmall, hMnn]
  -- Conclude for all `θ ∈ (θ₀, θ₁]` and `y ∈ [0, 1]`
  intro θ hθ y hy
  have hQ : Q (θ, y) ≤ M :=
    hmax (show (θ, y) ∈ Icc θ₀ θ₁ ×ˢ Icc 0 1 from ⟨Ioc_subset_Icc_self hθ, hy⟩)
  change √(θ - θ₀) * Real.exp (B * y ^ 2) * |uy θ y| ≤ M at hQ
  have hΔ : 0 < θ - θ₀ := sub_pos.mpr hθ.1
  rw [div_mul_eq_mul_div, le_div_iff₀' (Real.sqrt_pos.mpr hΔ), ← mul_assoc]
  exact hQ.trans hMle

set_option maxHeartbeats 800000 in
/-- **Short-time weighted `L¹` gradient smoothing in `u`-variables** via Volterra absorption and Tonelli. -/
theorem short_time_u_grad_L1 {β : ℝ → ℝ} {u uy uyy uθ : ℝ → ℝ → ℝ} {T θ₀ θ₁ B Bβ : ℝ}
    (hβc : Continuous β)
    (huc : Continuous (Function.uncurry u))
    (huyc : Continuous (Function.uncurry uy))
    (huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1))
    (huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1))
    (hu_bdry : ∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0)
    (hu_dx : ∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y)
    (hu_dxx : ∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y)
    (hu_dt : ∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => u r y) (uθ θ y) θ ∧ uθ θ y = uyy θ y + β θ * y * uy θ y)
    (hθ₀ : 0 ≤ θ₀) (hθ01 : θ₀ < θ₁) (hθ₁T : θ₁ ≤ T)
    (hB : 0 ≤ B) (hBsmall : 8 * B ^ 2 * (θ₁ - θ₀) ≤ 1)
    (hBβ : 0 ≤ Bβ) (hβbdd : ∀ r ∈ Icc θ₀ θ₁, |β r| ≤ Bβ)
    (hBβsmall : Bβ * √(θ₁ - θ₀) ≤ 1 / 100) :
    ∀ θ ∈ Ioc θ₀ θ₁,
      (∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |uy θ y|) ≤
        24 / √(θ - θ₀) * ∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |u θ₀ y| := by
  set I₀ : ℝ := ∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |u θ₀ y| with hI₀def
  have hI₀nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg zero_le_one fun y _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  -- Objective `Q(θ) = √(θ - θ₀) * ∫_0^1 exp(B y²) |uy θ y| dy` is continuous on compact `[θ₀, θ₁]`
  set J : ℝ → ℝ := fun θ => ∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |uy θ y| with hJdef
  have hJc : Continuous J := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    obtain ⟨My, hMy⟩ := (isCompact_Icc (a := θ - 1) (b := θ + 1) |>.prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn huyc.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => Real.exp B * My) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun r => ?_
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (huyc.comp (continuous_const.prodMk continuous_id)).abs).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : θ - 1 < θ) (by linarith : θ < θ + 1)] with r hr
      refine Eventually.of_forall fun y hy => ?_
      rw [uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
      have hsq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      have hE : Real.exp (B * y ^ 2) ≤ Real.exp B := Real.exp_le_exp.mpr (by nlinarith)
      have hU : |uy r y| ≤ My := by
        simpa [Real.norm_eq_abs] using hMy (r, y) ⟨hr, hy.1.le, hy.2⟩
      exact mul_le_mul hE hU (abs_nonneg _) (Real.exp_pos _).le
    · refine Eventually.of_forall fun y _ => ?_
      exact continuousAt_const.mul ((huyc.comp (continuous_id.prodMk continuous_const)).abs.continuousAt)
  set Q : ℝ → ℝ := fun θ => √(θ - θ₀) * J θ with hQdef
  have hQc : Continuous Q := (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).mul hJc
  obtain ⟨θstar, hθstar, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨θ₀, le_rfl, hθ01.le⟩ hQc.continuousOn
  set M := Q θstar with hMdef
  have hMnn : 0 ≤ M := by
    have h0 : Q θ₀ ≤ Q θstar := hmax (show θ₀ ∈ Icc θ₀ θ₁ from ⟨le_rfl, hθ01.le⟩)
    simp only [hQdef, sub_self, Real.sqrt_zero, zero_mul] at h0
    exact h0
  -- Prove `M ≤ 24 * I₀`
  have hMle : M ≤ 24 * I₀ := by
    rcases hθstar.1.eq_or_lt with h0 | hpos
    · have : M = 0 := by simp [hMdef, hQdef, ← h0]
      linarith
    · set θ := θstar
      have hθT : θ ≤ T := le_trans hθstar.2 hθ₁T
      have hΔ : 0 < θ - θ₀ := sub_pos.mpr hpos
      have hΔle : θ - θ₀ ≤ θ₁ - θ₀ := by linarith [hθstar.2]
      set F : ℝ → ℝ → ℝ := fun r z => oddExt (fun w => β r * w * uy r w) z
      have hF_raw_cont : Continuous (Function.uncurry fun r z => β r * z * uy r z) :=
        ((hβc.comp continuous_fst).mul continuous_snd).mul huyc
      obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        hF_raw_cont.continuousOn
      have hF_bdd : ∀ r ∈ Icc 0 T, ∀ z, |F r z| ≤ Mf := fun r hr z =>
        (abs_oddExt_le_evenExt_abs (f := fun w => β r * w * uy r w) z).trans (by
          simpa [Real.norm_eq_abs] using hMf (r, triDist z) ⟨hr, triDist_nonneg z, triDist_le_one z⟩)
      have hF_meas : Measurable (Function.uncurry F) := measurable_oddExt_param hF_raw_cont
      have hF_slice_meas : ∀ r, Measurable (F r) := fun r =>
        measurable_oddExt (((continuous_const.mul continuous_id).mul
          (huyc.comp (continuous_const.prodMk continuous_id))).measurable)
      obtain ⟨Mu, hMu⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        huc.continuousOn
      have hθ₀I : θ₀ ∈ Icc 0 T := ⟨hθ₀, le_trans hθ01.le hθ₁T⟩
      have hU0_cont : Continuous (oddExt (u θ₀)) :=
        continuous_oddExt (huc.comp (continuous_const.prodMk continuous_id)).continuousOn
          (hu_bdry θ₀ hθ₀I).1 (hu_bdry θ₀ hθ₀I).2
      have hU0_bdd : ∀ z, |oddExt (u θ₀) z| ≤ Mu := fun z =>
        (abs_oddExt_le_evenExt_abs (f := u θ₀) z).trans (by
          simpa [Real.norm_eq_abs] using hMu (θ₀, triDist z) ⟨hθ₀I, triDist_nonneg z, triDist_le_one z⟩)
      -- Term 1: `∫_0^1 triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y| dy ≤ 12 / √(θ - θ₀) * I₀`
      have hterm1 : (∫ y in (0 : ℝ)..1, triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y|) ≤
          12 / √(θ - θ₀) * I₀ := by
        have h1 := weighted_heatSGx_L1 hΔ hB hU0_cont.measurable hU0_bdd
          (oddExt_neg (u θ₀)) (oddExt_add_two (u θ₀))
        have hI0eq : (∫ η in (0 : ℝ)..1, triWeight B η * |oddExt (u θ₀) η|) = I₀ := by
          refine intervalIntegral.integral_congr fun η hη => ?_
          rw [uIcc_of_le zero_le_one] at hη
          have hW : triWeight B η = Real.exp (B * η ^ 2) := by
            unfold triWeight; rw [triDist_of_mem_Icc hη.1 hη.2]
          rw [hW]
          rcases hη.1.eq_or_lt with rfl | hposη
          · simp [oddExt_zero, (hu_bdry θ₀ hθ₀I).1]
          · rcases hη.2.eq_or_lt with rfl | hltη
            · simp [oddExt_one, (hu_bdry θ₀ hθ₀I).2]
            · rw [oddExt_of_Ioo _ hposη hltη]
        rw [hI0eq] at h1
        have hexp : Real.exp (8 * B ^ 2 * (θ - θ₀)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left hΔle (by positivity)) hBsmall)
        have hpi : 4 * Real.exp (8 * B ^ 2 * (θ - θ₀)) / √(π * (θ - θ₀)) ≤ 12 / √(θ - θ₀) := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          calc 4 * Real.exp (8 * B ^ 2 * (θ - θ₀)) / (√π * √(θ - θ₀))
              = (4 * (Real.exp (8 * B ^ 2 * (θ - θ₀)) / √π)) / √(θ - θ₀) := by ring
            _ ≤ (4 * (Real.exp 1 / √π)) / √(θ - θ₀) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
            _ ≤ 12 / √(θ - θ₀) :=
                div_le_div_of_nonneg_right (by linarith [exp_one_div_sqrt_pi_le]) (Real.sqrt_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_right hpi hI₀nn)
      -- Term 2: use `ENNReal` Tonelli (`lintegral_lintegral_swap`) on `g(r, y) = triWeight B y * |heatSGx (θ - r) (F r) y|`
      set g : ℝ → ℝ → ℝ := fun r y =>
        if r ∈ Ioo θ₀ θ then triWeight B y * |heatSGx (θ - r) (F r) y| else 0 with hgdef
      have hg_nn : ∀ r y, 0 ≤ g r y := fun r y => by
        simp only [hgdef]; split_ifs
        · exact mul_nonneg (triWeight_pos B y).le (abs_nonneg _)
        · exact le_rfl
      have hg_meas : Measurable (Function.uncurry g) := by
        have hker : Measurable (fun p : (ℝ × ℝ) × ℝ =>
            (if p.1.1 < θ then heatKernelX (θ - p.1.1) (p.1.2 - p.2) else 0) * F p.1.1 p.2) := by
          have hk : Measurable (fun p : (ℝ × ℝ) × ℝ =>
              if p.1.1 < θ then heatKernelX (θ - p.1.1) (p.1.2 - p.2) else 0) := by
            have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernelX (θ - p.1.1) (p.1.2 - p.2)) := by
              unfold heatKernelX heatKernel; fun_prop
            exact Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
              h1 measurable_const
          exact hk.mul (Measurable.comp (g := Function.uncurry F)
            (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) hF_meas
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        have hsg : Measurable (fun p : ℝ × ℝ => ∫ z,
            (if p.1 < θ then heatKernelX (θ - p.1) (p.2 - z) else 0) * F p.1 z) :=
          hker.stronglyMeasurable.integral_prod_right'.measurable
        have hprod : Measurable (fun p : ℝ × ℝ =>
            if p.1 ∈ Ioo θ₀ θ then
              triWeight B p.2 * |∫ z, (if p.1 < θ then heatKernelX (θ - p.1) (p.2 - z) else 0) * F p.1 z|
            else 0) :=
          Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
            (((triWeight_continuous B).measurable.comp measurable_snd).mul
              (continuous_abs.measurable.comp hsg))
            measurable_const
        have heq_g : (fun p : ℝ × ℝ =>
            if p.1 ∈ Ioo θ₀ θ then
              triWeight B p.2 * |∫ z, (if p.1 < θ then heatKernelX (θ - p.1) (p.2 - z) else 0) * F p.1 z|
            else 0) = Function.uncurry g := by
          funext p
          simp only [Function.uncurry, hgdef]
          by_cases hp : p.1 ∈ Ioo θ₀ θ
          · simp only [hp, hp.2, ↓reduceIte, heatSGx]
          · simp only [hp, ↓reduceIte]
        rw [← heq_g]
        exact hprod
      -- Slice `L¹` bound for each `r ∈ (θ₀, θ)` via `weighted_heatSGx_L1`
      have hslice : ∀ r ∈ Ioo θ₀ θ,
          (∫ y in Ioc (0 : ℝ) 1, g r y) ≤ 12 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹ := by
        intro r hr
        have hrI : r ∈ Icc θ₀ θ₁ := ⟨hr.1.le, le_trans hr.2.le hθstar.2⟩
        have hrT : r ∈ Icc 0 T := ⟨le_trans hθ₀ hrI.1, le_trans hrI.2 hθ₁T⟩
        have hTr : 0 < θ - r := sub_pos.mpr hr.2
        have hra : 0 < r - θ₀ := sub_pos.mpr hr.1
        have h1 := weighted_heatSGx_L1 hTr hB (hF_slice_meas r) (hF_bdd r hrT)
          (oddExt_neg _) (oddExt_add_two _)
        have heq_L : (∫ y in Ioc (0 : ℝ) 1, g r y) =
            ∫ y in (0 : ℝ)..1, triWeight B y * |heatSGx (θ - r) (F r) y| := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
          simp only [hgdef, hr, ↓reduceIte]
        rw [heq_L]
        have hF_int_le : (∫ η in (0 : ℝ)..1, triWeight B η * |F r η|) ≤ Bβ * J r := by
          rw [hJdef, ← intervalIntegral.integral_const_mul]
          have hIntL : IntervalIntegrable (fun η => triWeight B η * |F r η|) volume 0 1 :=
            IntervalIntegrable.mono_fun' (g := fun _ => Real.exp B * Mf) intervalIntegrable_const
              (((triWeight_continuous B).measurable.mul
                (continuous_abs.measurable.comp (hF_slice_meas r))).aestronglyMeasurable)
              (Eventually.of_forall fun η => by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (triWeight_pos B η), abs_abs]
                have htd : triDist η ^ 2 ≤ 1 := by nlinarith [triDist_nonneg η, triDist_le_one η]
                have hW : triWeight B η ≤ Real.exp B := Real.exp_le_exp.mpr (by nlinarith)
                exact mul_le_mul hW (hF_bdd r hrT η) (abs_nonneg _) (Real.exp_pos _).le)
          have hIntR : IntervalIntegrable (fun η => Bβ * (Real.exp (B * η ^ 2) * |uy r η|)) volume 0 1 :=
            ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
              (huyc.comp (continuous_const.prodMk continuous_id)).abs)).intervalIntegrable 0 1)
          refine intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun η hη => ?_
          have hW : triWeight B η = Real.exp (B * η ^ 2) := by
            unfold triWeight; rw [triDist_of_mem_Icc hη.1 hη.2]
          rw [hW]
          have hf : |F r η| ≤ Bβ * |uy r η| := by
            refine (abs_oddExt_le_evenExt_abs (f := fun w => β r * w * uy r w) η).trans ?_
            rw [triDist_of_mem_Icc hη.1 hη.2, abs_mul, abs_mul, abs_of_nonneg hη.1]
            calc |β r| * η * |uy r η| ≤ Bβ * 1 * |uy r η| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (hβbdd r hrI) hη.2 hη.1 hBβ) (abs_nonneg _)
              _ = Bβ * |uy r η| := by ring
          calc Real.exp (B * η ^ 2) * |F r η|
              ≤ Real.exp (B * η ^ 2) * (Bβ * |uy r η|) := mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
            _ = Bβ * (Real.exp (B * η ^ 2) * |uy r η|) := by ring
        have hJr : J r ≤ M / √(r - θ₀) := by
          rw [le_div_iff₀' (Real.sqrt_pos.mpr hra)]
          exact hmax hrI
        have hexp : Real.exp (8 * B ^ 2 * (θ - r)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left (by linarith [hr.1, hθstar.2])
            (by positivity)) hBsmall)
        have hpi : 4 * Real.exp (8 * B ^ 2 * (θ - r)) / √(π * (θ - r)) ≤ 12 / √(θ - r) := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          calc 4 * Real.exp (8 * B ^ 2 * (θ - r)) / (√π * √(θ - r))
              = (4 * (Real.exp (8 * B ^ 2 * (θ - r)) / √π)) / √(θ - r) := by ring
            _ ≤ (4 * (Real.exp 1 / √π)) / √(θ - r) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
            _ ≤ 12 / √(θ - r) :=
                div_le_div_of_nonneg_right (by linarith [exp_one_div_sqrt_pi_le]) (Real.sqrt_nonneg _)
        have hFnn : 0 ≤ ∫ η in (0 : ℝ)..1, triWeight B η * |F r η| :=
          intervalIntegral.integral_nonneg zero_le_one fun η _ =>
            mul_nonneg (triWeight_pos B η).le (abs_nonneg _)
        refine h1.trans ?_
        calc 4 * Real.exp (8 * B ^ 2 * (θ - r)) / √(π * (θ - r)) *
              (∫ η in (0 : ℝ)..1, triWeight B η * |F r η|)
            ≤ 12 / √(θ - r) * (Bβ * (M / √(r - θ₀))) :=
              mul_le_mul hpi (hF_int_le.trans (mul_le_mul_of_nonneg_left hJr hBβ)) hFnn (by positivity)
          _ = 12 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹ := by rw [mul_inv]; ring
      -- Tonelli swap in `ENNReal` to bound `∫_0^1 (∫_{θ₀}^θ g r y dr) dy ≤ 48 * Bβ * M`
      have hterm2_tonelli : (∫⁻ y in Ioc (0 : ℝ) 1, ∫⁻ r in Ioc θ₀ θ, ENNReal.ofReal (g r y)) ≤
          ENNReal.ofReal (48 * Bβ * M) := by
        have hswap := MeasureTheory.lintegral_lintegral_swap (μ := volume.restrict (Ioc (0 : ℝ) 1))
          (ν := volume.restrict (Ioc θ₀ θ)) (f := fun y r => ENNReal.ofReal (g r y))
          (ENNReal.measurable_ofReal.comp
            (Measurable.comp (g := Function.uncurry g) (f := fun p : ℝ × ℝ => (p.2, p.1))
              hg_meas measurable_swap)).aemeasurable
        rw [hswap]
        have hint_beta := intervalIntegrable_inv_sqrt_mul_sqrt hpos
        have hstep : ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ),
            (∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (g r y)) ≤
              ENNReal.ofReal (12 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹) := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
          filter_upwards [hne] with r hr hIoc
          have hr_oo : r ∈ Ioo θ₀ θ := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hr⟩
          have hrT : r ∈ Icc 0 T := ⟨le_trans hθ₀ hr_oo.1.le, le_trans hr_oo.2.le hθT⟩
          have hgi : IntegrableOn (g r) (Ioc 0 1) volume := by
            have hgb : ∀ y ∈ Ioc (0 : ℝ) 1, ‖g r y‖ ≤ Real.exp B * (Mf * (1 / √(π * (θ - r)))) := by
              intro y _
              rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn r y)]
              simp only [hgdef, hr_oo, ↓reduceIte]
              have htd : triDist y ^ 2 ≤ 1 := by nlinarith [triDist_nonneg y, triDist_le_one y]
              have hW : triWeight B y ≤ Real.exp B := Real.exp_le_exp.mpr (by nlinarith)
              exact mul_le_mul hW (abs_heatSGx_le (sub_pos.mpr hr_oo.2) (hF_bdd r hrT) y)
                (abs_nonneg _) (Real.exp_pos _).le
            refine IntegrableOn.of_bound measure_Ioc_lt_top
              ((Measurable.comp (g := Function.uncurry g) (f := fun y => (r, y))
                hg_meas (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
              (Real.exp B * (Mf * (1 / √(π * (θ - r))))) ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            exact Eventually.of_forall hgb
          rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun y => hg_nn r y)]
          exact ENNReal.ofReal_le_ofReal (hslice r hr_oo)
        have hle1 := lintegral_mono_ae hstep
        have hint_on : IntegrableOn (fun r => 12 * Bβ * M * (√(θ - r) * √(r - θ₀))⁻¹) (Ioc θ₀ θ) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le).mp (hint_beta.const_mul _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on
          (Eventually.of_forall fun r => by positivity)] at hle1
        refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [← intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_const_mul]
        calc 12 * Bβ * M * (∫ r in θ₀..θ, (√(θ - r) * √(r - θ₀))⁻¹)
            ≤ 12 * Bβ * M * 4 := mul_le_mul_of_nonneg_left (integral_inv_sqrt_mul_sqrt_le hpos) (by positivity)
          _ = 48 * Bβ * M := by ring
      -- Bound `J θ` via `odd_duhamel_deriv` in `ENNReal` and convert back to `ℝ`!
      have hJ_enn : ENNReal.ofReal (J θ) ≤
          ENNReal.ofReal (12 / √(θ - θ₀) * I₀) + ENNReal.ofReal (48 * Bβ * M) := by
        have hJ_int : IntegrableOn (fun y => Real.exp (B * y ^ 2) * |uy θ y|) (Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
              (huyc.comp (continuous_const.prodMk continuous_id)).abs).intervalIntegrable 0 1)
        rw [hJdef]; dsimp only
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hJ_int
            (Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
        have hpt_enn : ∀ y ∈ Ioc (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (B * y ^ 2) * |uy θ y|) ≤
              ENNReal.ofReal (triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y|) +
                ∫⁻ r in Ioc θ₀ θ, ENNReal.ofReal (g r y) := by
          intro y hy
          have hyI : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
          have hW : Real.exp (B * y ^ 2) = triWeight B y := by
            unfold triWeight; rw [triDist_of_mem_Icc hyI.1 hyI.2]
          have hdu := odd_duhamel_deriv hβc huc huyc huyyc huθc hu_bdry hu_dx hu_dxx hu_dt
            hθ₀ hpos hθT hyI
          have hWnn : 0 ≤ triWeight B y := (triWeight_pos B y).le
          have htri : Real.exp (B * y ^ 2) * |uy θ y| ≤
              triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y| +
                triWeight B y * |∫ r in θ₀..θ, heatSGx (θ - r) (F r) y| := by
            rw [hW, hdu]
            have h1 := abs_add_le (heatSGx (θ - θ₀) (oddExt (u θ₀)) y)
              (∫ r in θ₀..θ, heatSGx (θ - r) (F r) y)
            have h2 := mul_le_mul_of_nonneg_left h1 hWnn
            linarith only [h2]
          refine (ENNReal.ofReal_le_ofReal htri).trans ?_
          rw [ENNReal.ofReal_add (mul_nonneg hWnn (abs_nonneg _)) (mul_nonneg hWnn (abs_nonneg _))]
          gcongr
          have hgi_r : IntegrableOn (fun r => g r y) (Ioc θ₀ θ) volume := by
            have hmaj : IntervalIntegrable (fun r => Real.exp B * (Mf * (1 / √(π * (θ - r))))) volume θ₀ θ := by
              have hrpow : IntervalIntegrable (fun r => (θ - r) ^ (-(1 / 2 : ℝ))) volume θ₀ θ := by
                have h1 : IntervalIntegrable (fun s => s ^ (-(1 / 2 : ℝ))) volume 0 (θ - θ₀) :=
                  intervalIntegral.intervalIntegrable_rpow' (by norm_num)
                simpa [sub_zero, sub_sub_cancel] using (h1.comp_sub_left θ).symm
              refine (hrpow.const_mul (Real.exp B * Mf / √π)).congr_ae ?_
              rw [uIoc_of_le hpos.le]
              change ∀ᵐ r ∂volume.restrict (Ioc θ₀ θ), _
              rw [ae_restrict_iff' measurableSet_Ioc]
              have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
              filter_upwards [hne] with r hr hIoc
              have hTr : 0 < θ - r := sub_pos.mpr (lt_of_le_of_ne hIoc.2 hr)
              rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hTr.le, ← Real.sqrt_eq_rpow]
              ring
            refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le).mp hmaj).mono'
              ((Measurable.comp (g := Function.uncurry g) (f := fun r => (r, y))
                hg_meas (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
            filter_upwards [hne] with r hr hIoc
            have hr_oo : r ∈ Ioo θ₀ θ := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hr⟩
            have hrT : r ∈ Icc 0 T := ⟨le_trans hθ₀ hr_oo.1.le, le_trans hr_oo.2.le hθT⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn r y)]
            simp only [hgdef, hr_oo, ↓reduceIte]
            have htd : triDist y ^ 2 ≤ 1 := by nlinarith [triDist_nonneg y, triDist_le_one y]
            have hWle : triWeight B y ≤ Real.exp B := Real.exp_le_exp.mpr (by nlinarith)
            exact mul_le_mul hWle (abs_heatSGx_le (sub_pos.mpr hr_oo.2) (hF_bdd r hrT) y)
              (abs_nonneg _) (Real.exp_pos _).le
          rw [← ofReal_integral_eq_lintegral_ofReal hgi_r (Eventually.of_forall fun r => hg_nn r y)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← intervalIntegral.integral_of_le hpos.le, ← abs_of_nonneg hWnn, ← abs_mul,
            ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hpos.le ?_
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le).mpr hgi_r)
          have hne : ({θ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton θ
          filter_upwards [hne] with r hr hIoc
          have hr_oo : r ∈ Ioo θ₀ θ := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hr⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hWnn]
          simp only [hgdef, hr_oo, ↓reduceIte, le_rfl]
        have hstep1 := setLIntegral_mono_ae (by
            have h1 : AEMeasurable (fun y => ENNReal.ofReal (triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y|))
                (volume.restrict (Ioc 0 1)) := by
              have hsgx : Continuous (heatSGx (θ - θ₀) (oddExt (u θ₀))) :=
                continuous_iff_continuousAt.mpr fun z =>
                  (hasDerivAt_heatSGx_x hΔ hU0_cont.aestronglyMeasurable hU0_bdd z).continuousAt
              exact (ENNReal.continuous_ofReal.comp ((triWeight_continuous B).mul hsgx.abs)).aemeasurable
            have h2 : AEMeasurable (fun y => ∫⁻ r in Ioc θ₀ θ, ENNReal.ofReal (g r y))
                (volume.restrict (Ioc 0 1)) :=
              (ENNReal.measurable_ofReal.comp
                (Measurable.comp (g := Function.uncurry g) (f := fun p : ℝ × ℝ => (p.2, p.1))
                  hg_meas measurable_swap)).lintegral_prod_right'.aemeasurable
            exact h1.add h2)
          (Eventually.of_forall fun y hy => hpt_enn y hy)
        refine hstep1.trans ?_
        rw [lintegral_add_left']
        · refine add_le_add ?_ hterm2_tonelli
          have hsgx : Continuous (heatSGx (θ - θ₀) (oddExt (u θ₀))) :=
            continuous_iff_continuousAt.mpr fun z =>
              (hasDerivAt_heatSGx_x hΔ hU0_cont.aestronglyMeasurable hU0_bdd z).continuousAt
          have hi1 : IntegrableOn (fun y => triWeight B y * |heatSGx (θ - θ₀) (oddExt (u θ₀)) y|)
              (Ioc 0 1) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
              (((triWeight_continuous B).mul hsgx.abs).intervalIntegrable 0 1)
          rw [← ofReal_integral_eq_lintegral_ofReal hi1
            (Eventually.of_forall fun y => mul_nonneg (triWeight_pos B y).le (abs_nonneg _)),
            ← intervalIntegral.integral_of_le zero_le_one]
          exact ENNReal.ofReal_le_ofReal hterm1
        · have hsgx : Continuous (heatSGx (θ - θ₀) (oddExt (u θ₀))) :=
            continuous_iff_continuousAt.mpr fun z =>
              (hasDerivAt_heatSGx_x hΔ hU0_cont.aestronglyMeasurable hU0_bdd z).continuousAt
          exact (ENNReal.continuous_ofReal.comp ((triWeight_continuous B).mul hsgx.abs)).aemeasurable
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hJ_enn
      have hJle : J θ ≤ 12 / √(θ - θ₀) * I₀ + 48 * Bβ * M :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hJ_enn
      -- Multiply by `√(θ - θ₀)` and absorb `(48 / 100) M ≤ (1/2) M`!
      have hM_ineq : M ≤ 12 * I₀ + 48 * (Bβ * √(θ₁ - θ₀)) * M := by
        have h1 := mul_le_mul_of_nonneg_left hJle (Real.sqrt_nonneg (θ - θ₀))
        have hsq : √(θ - θ₀) * (12 / √(θ - θ₀) * I₀) = 12 * I₀ := by
          have hsne : √(θ - θ₀) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
          field_simp
        have h2 : √(θ - θ₀) * (48 * Bβ * M) ≤ 48 * (Bβ * √(θ₁ - θ₀)) * M := by
          have hsr := Real.sqrt_le_sqrt hΔle
          calc √(θ - θ₀) * (48 * Bβ * M) = 48 * (Bβ * √(θ - θ₀)) * M := by ring
            _ ≤ 48 * (Bβ * √(θ₁ - θ₀)) * M :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsr hBβ) (by positivity)) hMnn
        have hM_eq : M = √(θ - θ₀) * J θ := rfl
        linarith only [h1, hsq, h2, hM_eq]
      nlinarith only [hM_ineq, hBβsmall, hMnn]
  -- Conclude for all `θ ∈ (θ₀, θ₁]`
  intro θ hθ
  have hQ : √(θ - θ₀) * J θ ≤ M := hmax (Ioc_subset_Icc_self hθ)
  have hΔ : 0 < θ - θ₀ := sub_pos.mpr hθ.1
  rw [div_mul_eq_mul_div, le_div_iff₀' (Real.sqrt_pos.mpr hΔ)]
  exact hQ.trans hMle

end ThermoBlowup.GradTransport
