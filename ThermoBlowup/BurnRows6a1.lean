/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 6a1: Standalone Building Blocks for Prepared Intermediate Rows (`preinterv4`)

Provides five self-contained, profile-independent analytic tools used in `BurnRows6a.lean` to prove
`preinterv4:ambient`, `preinterv4:pin`, `preinterv4:sector`, and `preinterv4:transition`:

1. **`ode_l2_interval_bootstrap`**: elementary 1D ODE bootstrap on any interval `[x₀, x₁]` of
   length `h > 0`: if `‖w'' x‖ ≤ B₁ ‖w' x‖ + B₂ ‖w x‖ + M_f`, `2 h (B₁ + B₂ h) ≤ 1/2`, and
   `∫_{x₀}^{x₁} ‖w‖² ≤ L2_sq`, then `sup_{[x₀, x₁]} ‖w'‖` and `sup_{[x₀, x₁]} ‖w‖` are controlled
   explicitly by `√L2_sq` and `M_f` (used for the `c / a` adjoining-interval extensions on the
   transition band in `preinterv4:transition`).
2. **`cutoff_weak_identity_and_energy`**: for any `u ∈ ouDomain ha` solving
   `(z - commonOp) u = F` and any bounded `C¹` cutoff `0 ≤ ρ ≤ 1` with `|ρ'| ≤ C₁`, proves the
   exact weak commutator identity `(A + B)(A - B) = A² - B² + (BA - AB)` with `A = (ρ u)'`,
   `B = ρ' u`, yielding BOTH:
   * **`hot_cutoff_energy_real`**: when `E + z.re - μ - (1 - ν) a / 2 ≥ c_E > 0` on `supp ρ`,
     `ν ‖(ρ u)'‖² + (c_E / 2) ‖ρ u‖² ≤ ‖ρ F‖² / (2 c_E) + ‖ρ' u‖²` (zero `a` loss!);
   * **`remote_hot_tail_sector`**: on the sector `-(11/20) ‖z‖ ≤ z.re`, `10 a ≤ ‖z‖`,
     `∫ E |ρ u|² dm + (‖z‖ / 32) ‖ρ u‖² ≤ 1024 ‖ρ F‖² / ‖z‖ + 140 ‖ρ' u‖²` (no `hcoer`, no `u'`!).
3. **`preinter_step2_sector`**: the sector analogue of `BurnRows3c.prelow_step2_hot_and_remote`,
   replacing `remote_hot_tail_ibp` with `remote_hot_tail_sector` (so `hcoer` is not needed).
4. **`hot_adj_u_and_frame_sector`**: on the sector `4225 ≤ ‖z‖`, `38025 a² ≤ ‖z‖`, extends the
   local reaction column `Φ_z √r h` and its frame `B_z Φ_z √r h` across the hot adjoining interval
   `[x(Z), B_hi]` (with `B_hi ≤ 3/2`) using `hot_cutoff_energy_real` + `AgmonScalar.sobolev` +
   `GreenIdent9.frame_mid` / `frame_hot`.
5. **`sector_ambient_col_at`**: proves the ambient column gain `‖Φ_z √r h‖_X ≤ N(a) / √Ps · ‖h‖`
   on the wider sector `Re z ≥ -(1/192) ‖z‖`, `A₀ a² ≤ ‖z‖ ≤ Ps² / a¹²` by splitting `[0, xZ]`
   (`CutRows.row_le`) and `(xZ, ∞)` (Cauchy–Schwarz between `‖√E u‖_X` and `‖x u‖_X` from
   `AgmonScalar.sector_energy_coercive`).
-/
import ThermoBlowup.BurnRows3c
import ThermoBlowup.BurnRows4
import ThermoBlowup.AgmonFrameK6

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.AgmonScalar ThermoBlowup.SectorFrame ThermoBlowup.GreenIdent ThermoBlowup.R10

/-! ### Section 1: Elementary 1D ODE `L² → C¹` interval bootstrap -/

section OdeBootstrap

/-- **Elementary 1D ODE `L² → C¹` bootstrap on `[x₀, x₁]`**:
if `w, w' : ℝ → ℂ` are continuous on `[x₀, x₁]` (`h = x₁ - x₀ > 0`), `HasDerivAt w (w' x) x`
on `[x₀, x₁]`, `HasDerivAt w' (w'' x) x` on `(x₀, x₁)` with
`‖w'' x‖ ≤ B₁ ‖w' x‖ + B₂ ‖w x‖ + M_f`, smallness `2 h (B₁ + B₂ h) ≤ 1/2`, and
`∫ x in x₀..x₁, ‖w x‖² ≤ L2_sq`, then for every `x ∈ [x₀, x₁]`,
`‖w' x‖ ≤ 2 (12 / (h √h) + 2 B₂ √h) √(3 L2_sq) + 4 h M_f` and
`‖w x‖ ≤ √(3 L2_sq / h) + h · (that bound)`. -/
theorem ode_l2_interval_bootstrap {x₀ x₁ B₁ B₂ M_f L2_sq : ℝ}
    {w w' w'' : ℝ → ℂ}
    (hx : x₀ < x₁) (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂) (hMf : 0 ≤ M_f) (hL2 : 0 ≤ L2_sq)
    (hwc : ContinuousOn w (Icc x₀ x₁)) (hw'c : ContinuousOn w' (Icc x₀ x₁))
    (hwd : ∀ x ∈ Icc x₀ x₁, HasDerivAt w (w' x) x)
    (hw'd : ∀ x ∈ Ioo x₀ x₁, HasDerivAt w' (w'' x) x)
    (hode : ∀ x ∈ Ioo x₀ x₁, ‖w'' x‖ ≤ B₁ * ‖w' x‖ + B₂ * ‖w x‖ + M_f)
    (hsm : 2 * (x₁ - x₀) * (B₁ + B₂ * (x₁ - x₀)) ≤ 1 / 2)
    (hint : ∫ x in x₀..x₁, ‖w x‖ ^ 2 ≤ L2_sq) :
    let h := x₁ - x₀
    let W' := 2 * (12 / (h * Real.sqrt h) + 2 * B₂ * Real.sqrt h) * Real.sqrt (3 * L2_sq) + 4 * h * M_f
    ∀ x ∈ Icc x₀ x₁,
      ‖w' x‖ ≤ W' ∧ ‖w x‖ ≤ Real.sqrt (3 * L2_sq / h) + h * W' := by
  intro h W'
  have hh : 0 < h := sub_pos.mpr hx
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsh2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  -- Attained maxima `Mw` of `‖w‖` and `Mw'` of `‖w'‖` on compact `Icc x₀ x₁`
  have hne : (Icc x₀ x₁).Nonempty := nonempty_Icc.mpr hx.le
  obtain ⟨xm, hxm, hMw⟩ := isCompact_Icc.exists_isMaxOn hne hwc.norm
  obtain ⟨xm', hxm', hMw'⟩ := isCompact_Icc.exists_isMaxOn hne hw'c.norm
  let Mw : ℝ := ‖w xm‖
  let Mw' : ℝ := ‖w' xm'‖
  have hMw_le : ∀ x ∈ Icc x₀ x₁, ‖w x‖ ≤ Mw := fun x hx' => hMw hx'
  have hMw'_le : ∀ x ∈ Icc x₀ x₁, ‖w' x‖ ≤ Mw' := fun x hx' => hMw' hx'
  have hMw0 : 0 ≤ Mw := norm_nonneg _
  have hMw'0 : 0 ≤ Mw' := norm_nonneg _
  -- Step 1: Pick `s₁ ∈ [x₀, x₀ + h/3]` and `s₂ ∈ [x₁ - h/3, x₁]` with `‖w sᵢ‖ ≤ √(3 L2_sq / h)`
  have hne1 : (Icc x₀ (x₀ + h / 3)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hne2 : (Icc (x₁ - h / 3) x₁).Nonempty := nonempty_Icc.mpr (by linarith)
  have hsub1 : Icc x₀ (x₀ + h / 3) ⊆ Icc x₀ x₁ := fun t ht => ⟨ht.1, by dsimp only [h] at ht; linarith [ht.2]⟩
  have hsub2 : Icc (x₁ - h / 3) x₁ ⊆ Icc x₀ x₁ := fun t ht => ⟨by dsimp only [h] at ht; linarith [ht.1], ht.2⟩
  obtain ⟨s₁, hs₁, hmin1⟩ := isCompact_Icc.exists_isMinOn hne1 ((hwc.mono hsub1).norm.pow 2)
  obtain ⟨s₂, hs₂, hmin2⟩ := isCompact_Icc.exists_isMinOn hne2 ((hwc.mono hsub2).norm.pow 2)
  have hint_all : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume x₀ x₁ :=
    (hwc.norm.pow 2).intervalIntegrable_of_Icc hx.le
  have hs₁_bd : ‖w s₁‖ ≤ Real.sqrt (3 * L2_sq / h) := by
    have hle1 : ∫ t in x₀..(x₀ + h / 3), ‖w s₁‖ ^ 2 ≤ ∫ t in x₀..(x₀ + h / 3), ‖w t‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint_all.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by dsimp only [h]; linarith⟩))))
        fun t ht => hmin1 ht
    have hle2 : ∫ t in x₀..(x₀ + h / 3), ‖w t‖ ^ 2 ≤ ∫ t in x₀..x₁, ‖w t‖ ^ 2 := by
      have hm1 : x₀ + h / 3 ∈ uIcc x₀ x₁ :=
        Set.mem_uIcc.mpr (Or.inl ⟨by dsimp only [h]; linarith only [hh], by dsimp only [h]; linarith only [hh]⟩)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hm1))
        (hint_all.mono_set (uIcc_subset_uIcc hm1 right_mem_uIcc))
      have hnn : 0 ≤ ∫ t in (x₀ + h / 3)..x₁, ‖w t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by dsimp only [h]; linarith only [hh]) fun _ _ => sq_nonneg _
      linarith only [hsplit, hnn]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle1
    have hsq : ‖w s₁‖ ^ 2 ≤ 3 * L2_sq / h := by
      rw [le_div_iff₀ hh]; nlinarith only [hle1, hle2, hint, hh]
    rw [← Real.sqrt_sq (norm_nonneg (w s₁))]
    exact Real.sqrt_le_sqrt hsq
  have hs₂_bd : ‖w s₂‖ ≤ Real.sqrt (3 * L2_sq / h) := by
    have hle1 : ∫ t in (x₁ - h / 3)..x₁, ‖w s₂‖ ^ 2 ≤ ∫ t in (x₁ - h / 3)..x₁, ‖w t‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint_all.mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by dsimp only [h]; linarith, by linarith⟩)) right_mem_uIcc))
        fun t ht => hmin2 ht
    have hle2 : ∫ t in (x₁ - h / 3)..x₁, ‖w t‖ ^ 2 ≤ ∫ t in x₀..x₁, ‖w t‖ ^ 2 := by
      have hm2 : x₁ - h / 3 ∈ uIcc x₀ x₁ :=
        Set.mem_uIcc.mpr (Or.inl ⟨by dsimp only [h]; linarith only [hh], by dsimp only [h]; linarith only [hh]⟩)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hm2))
        (hint_all.mono_set (uIcc_subset_uIcc hm2 right_mem_uIcc))
      have hnn : 0 ≤ ∫ t in x₀..(x₁ - h / 3), ‖w t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by dsimp only [h]; linarith only [hh]) fun _ _ => sq_nonneg _
      linarith only [hsplit, hnn]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle1
    have hsq : ‖w s₂‖ ^ 2 ≤ 3 * L2_sq / h := by
      rw [le_div_iff₀ hh]; nlinarith only [hle1, hle2, hint, hh]
    rw [← Real.sqrt_sq (norm_nonneg (w s₂))]
    exact Real.sqrt_le_sqrt hsq
  -- Step 2: Mean Value Theorem on `[s₁, s₂]` for `Re w` and `Im w`
  have hs₁₂_gap : h / 3 ≤ s₂ - s₁ := by dsimp only [h] at hs₁ hs₂ ⊢; linarith only [hs₁.2, hs₂.1]
  have hs₁₂ : s₁ < s₂ := by linarith only [hs₁₂_gap, hh]
  have hs_sub : Icc s₁ s₂ ⊆ Icc x₀ x₁ := fun t ht =>
    ⟨(hsub1 hs₁).1.trans ht.1, ht.2.trans (hsub2 hs₂).2⟩
  have hw_re_d : ∀ t ∈ Ioo s₁ s₂, HasDerivAt (fun u => (w u).re) (w' t).re t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hwd t (hs_sub ⟨ht.1.le, ht.2.le⟩))
  have hw_im_d : ∀ t ∈ Ioo s₁ s₂, HasDerivAt (fun u => (w u).im) (w' t).im t := fun t ht =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hwd t (hs_sub ⟨ht.1.le, ht.2.le⟩))
  obtain ⟨t₁, ht₁, hslope1⟩ := exists_hasDerivAt_eq_slope (fun u => (w u).re) (fun u => (w' u).re)
    hs₁₂ (Complex.continuous_re.comp_continuousOn (hwc.mono hs_sub)) hw_re_d
  obtain ⟨t₂, ht₂, hslope2⟩ := exists_hasDerivAt_eq_slope (fun u => (w u).im) (fun u => (w' u).im)
    hs₁₂ (Complex.continuous_im.comp_continuousOn (hwc.mono hs_sub)) hw_im_d
  have hsq_split : Real.sqrt (3 * L2_sq / h) = Real.sqrt (3 * L2_sq) / Real.sqrt h :=
    Real.sqrt_div (by positivity) h
  have ht₁_bd : |(w' t₁).re| ≤ 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) := by
    rw [hslope1, abs_div, abs_of_pos (sub_pos.mpr hs₁₂)]
    have hnum : |(w s₂).re - (w s₁).re| ≤ 2 * (Real.sqrt (3 * L2_sq) / Real.sqrt h) := by
      calc |(w s₂).re - (w s₁).re| ≤ |(w s₂).re| + |(w s₁).re| := abs_sub _ _
        _ ≤ ‖w s₂‖ + ‖w s₁‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
        _ ≤ Real.sqrt (3 * L2_sq / h) + Real.sqrt (3 * L2_sq / h) := add_le_add hs₂_bd hs₁_bd
        _ = 2 * (Real.sqrt (3 * L2_sq) / Real.sqrt h) := by rw [hsq_split]; ring
    calc |(w s₂).re - (w s₁).re| / (s₂ - s₁)
        ≤ (2 * (Real.sqrt (3 * L2_sq) / Real.sqrt h)) / (h / 3) :=
          div_le_div₀ (by positivity) hnum (by positivity) hs₁₂_gap
      _ = 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) := by field_simp [hh.ne', hsh.ne']; ring
  have ht₂_bd : |(w' t₂).im| ≤ 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) := by
    rw [hslope2, abs_div, abs_of_pos (sub_pos.mpr hs₁₂)]
    have hnum : |(w s₂).im - (w s₁).im| ≤ 2 * (Real.sqrt (3 * L2_sq) / Real.sqrt h) := by
      calc |(w s₂).im - (w s₁).im| ≤ |(w s₂).im| + |(w s₁).im| := abs_sub _ _
        _ ≤ ‖w s₂‖ + ‖w s₁‖ := add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
        _ ≤ Real.sqrt (3 * L2_sq / h) + Real.sqrt (3 * L2_sq / h) := add_le_add hs₂_bd hs₁_bd
        _ = 2 * (Real.sqrt (3 * L2_sq) / Real.sqrt h) := by rw [hsq_split]; ring
    calc |(w s₂).im - (w s₁).im| / (s₂ - s₁)
        ≤ (2 * (Real.sqrt (3 * L2_sq) / Real.sqrt h)) / (h / 3) :=
          div_le_div₀ (by positivity) hnum (by positivity) hs₁₂_gap
      _ = 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) := by field_simp [hh.ne', hsh.ne']; ring
  -- Step 3: MVT bound on `‖w x‖ ≤ ‖w s₁‖ + h * Mw'` and `‖w' x‖ ≤ |(w' t₁).re| + |(w' t₂).im| + 2 h (B₁ Mw' + B₂ Mw + M_f)`
  have hMw_bound : Mw ≤ Real.sqrt (3 * L2_sq / h) + h * Mw' := by
    have hdiff : ‖w xm - w s₁‖ ≤ Mw' * ‖xm - s₁‖ := by
      have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := w) (f' := w') (s := Icc x₀ x₁) (C := Mw')
        (fun t ht => (hwd t ht).hasDerivWithinAt)
        (fun t ht => hMw'_le t ht) (convex_Icc x₀ x₁) (hsub1 hs₁) hxm
      simpa only [Real.dist_eq, dist_eq_norm] using hconv
    have hdist : ‖xm - s₁‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith only [hxm.1, hxm.2, (hsub1 hs₁).1, (hsub1 hs₁).2, show h = x₁ - x₀ from rfl]
    have htri : ‖w xm‖ ≤ ‖w s₁‖ + ‖w xm - w s₁‖ := by
      simpa only [add_sub_cancel] using norm_add_le (w s₁) (w xm - w s₁)
    calc Mw = ‖w xm‖ := rfl
      _ ≤ ‖w s₁‖ + Mw' * ‖xm - s₁‖ := htri.trans (add_le_add le_rfl hdiff)
      _ ≤ Real.sqrt (3 * L2_sq / h) + Mw' * h := add_le_add hs₁_bd (mul_le_mul_of_nonneg_left hdist hMw'0)
      _ = Real.sqrt (3 * L2_sq / h) + h * Mw' := by ring
  let M2 : ℝ := B₁ * Mw' + B₂ * Mw + M_f
  have hM20 : 0 ≤ M2 := by dsimp only [M2]; positivity
  have hlip_re : ∀ a b : ℝ, a ∈ Icc x₀ x₁ → b ∈ Icc x₀ x₁ → |(w' a).re - (w' b).re| ≤ M2 * |a - b| := by
    intro a b ha' hb'
    rcases lt_trichotomy a b with hab | rfl | hab
    · have hsub_ab : Icc a b ⊆ Icc x₀ x₁ := fun t ht => ⟨ha'.1.trans ht.1, ht.2.trans hb'.2⟩
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun u => (w' u).re) (fun u => (w'' u).re) hab
        (Complex.continuous_re.comp_continuousOn (hw'c.mono hsub_ab))
        (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hw'd t ⟨ha'.1.trans_lt ht.1, ht.2.trans_le hb'.2⟩))
      have hbd : |(w'' c).re| ≤ M2 :=
        (Complex.abs_re_le_norm _).trans ((hode c ⟨ha'.1.trans_lt hc.1, hc.2.trans_le hb'.2⟩).trans
          (by dsimp only [M2]; gcongr
              · exact hMw'_le c (hsub_ab ⟨hc.1.le, hc.2.le⟩)
              · exact hMw_le c (hsub_ab ⟨hc.1.le, hc.2.le⟩)))
      have hba : 0 < b - a := sub_pos.mpr hab
      rw [abs_sub_comm, abs_sub_comm a b, abs_of_pos hba]
      rw [hsc, abs_div, abs_of_pos hba, div_le_iff₀ hba] at hbd
      linarith only [hbd]
    · simp
    · have hsub_ba : Icc b a ⊆ Icc x₀ x₁ := fun t ht => ⟨hb'.1.trans ht.1, ht.2.trans ha'.2⟩
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun u => (w' u).re) (fun u => (w'' u).re) hab
        (Complex.continuous_re.comp_continuousOn (hw'c.mono hsub_ba))
        (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hw'd t ⟨hb'.1.trans_lt ht.1, ht.2.trans_le ha'.2⟩))
      have hbd : |(w'' c).re| ≤ M2 :=
        (Complex.abs_re_le_norm _).trans ((hode c ⟨hb'.1.trans_lt hc.1, hc.2.trans_le ha'.2⟩).trans
          (by dsimp only [M2]; gcongr
              · exact hMw'_le c (hsub_ba ⟨hc.1.le, hc.2.le⟩)
              · exact hMw_le c (hsub_ba ⟨hc.1.le, hc.2.le⟩)))
      have hab' : 0 < a - b := sub_pos.mpr hab
      rw [abs_of_pos hab']
      rw [hsc, abs_div, abs_of_pos hab', div_le_iff₀ hab'] at hbd
      linarith only [hbd]
  have hlip_im : ∀ a b : ℝ, a ∈ Icc x₀ x₁ → b ∈ Icc x₀ x₁ → |(w' a).im - (w' b).im| ≤ M2 * |a - b| := by
    intro a b ha' hb'
    rcases lt_trichotomy a b with hab | rfl | hab
    · have hsub_ab : Icc a b ⊆ Icc x₀ x₁ := fun t ht => ⟨ha'.1.trans ht.1, ht.2.trans hb'.2⟩
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun u => (w' u).im) (fun u => (w'' u).im) hab
        (Complex.continuous_im.comp_continuousOn (hw'c.mono hsub_ab))
        (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
          (hw'd t ⟨ha'.1.trans_lt ht.1, ht.2.trans_le hb'.2⟩))
      have hbd : |(w'' c).im| ≤ M2 :=
        (Complex.abs_im_le_norm _).trans ((hode c ⟨ha'.1.trans_lt hc.1, hc.2.trans_le hb'.2⟩).trans
          (by dsimp only [M2]; gcongr
              · exact hMw'_le c (hsub_ab ⟨hc.1.le, hc.2.le⟩)
              · exact hMw_le c (hsub_ab ⟨hc.1.le, hc.2.le⟩)))
      have hba : 0 < b - a := sub_pos.mpr hab
      rw [abs_sub_comm, abs_sub_comm a b, abs_of_pos hba]
      rw [hsc, abs_div, abs_of_pos hba, div_le_iff₀ hba] at hbd
      linarith only [hbd]
    · simp
    · have hsub_ba : Icc b a ⊆ Icc x₀ x₁ := fun t ht => ⟨hb'.1.trans ht.1, ht.2.trans ha'.2⟩
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope (fun u => (w' u).im) (fun u => (w'' u).im) hab
        (Complex.continuous_im.comp_continuousOn (hw'c.mono hsub_ba))
        (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
          (hw'd t ⟨hb'.1.trans_lt ht.1, ht.2.trans_le ha'.2⟩))
      have hbd : |(w'' c).im| ≤ M2 :=
        (Complex.abs_im_le_norm _).trans ((hode c ⟨hb'.1.trans_lt hc.1, hc.2.trans_le ha'.2⟩).trans
          (by dsimp only [M2]; gcongr
              · exact hMw'_le c (hsub_ba ⟨hc.1.le, hc.2.le⟩)
              · exact hMw_le c (hsub_ba ⟨hc.1.le, hc.2.le⟩)))
      have hab' : 0 < a - b := sub_pos.mpr hab
      rw [abs_of_pos hab']
      rw [hsc, abs_div, abs_of_pos hab', div_le_iff₀ hab'] at hbd
      linarith only [hbd]
  have ht₁_mem : t₁ ∈ Icc x₀ x₁ := hs_sub ⟨ht₁.1.le, ht₁.2.le⟩
  have ht₂_mem : t₂ ∈ Icc x₀ x₁ := hs_sub ⟨ht₂.1.le, ht₂.2.le⟩
  have hMw'_bound : Mw' ≤ 12 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) + 2 * h * M2 := by
    have hre : |(w' xm').re| ≤ 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) + h * M2 := by
      have h1 := hlip_re xm' t₁ hxm' ht₁_mem
      have h2 : |xm' - t₁| ≤ h := abs_le.mpr ⟨by linarith only [hxm'.1, ht₁_mem.2, show h = x₁ - x₀ from rfl],
        by linarith only [hxm'.2, ht₁_mem.1, show h = x₁ - x₀ from rfl]⟩
      have h3 : |(w' xm').re| ≤ |(w' t₁).re| + |(w' xm').re - (w' t₁).re| := by
        simpa only [add_sub_cancel] using abs_add_le (w' t₁).re ((w' xm').re - (w' t₁).re)
      have h4 : M2 * |xm' - t₁| ≤ h * M2 := by nlinarith only [h2, hM20]
      linarith only [h3, ht₁_bd, h1, h4]
    have him : |(w' xm').im| ≤ 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) + h * M2 := by
      have h1 := hlip_im xm' t₂ hxm' ht₂_mem
      have h2 : |xm' - t₂| ≤ h := abs_le.mpr ⟨by linarith only [hxm'.1, ht₂_mem.2, show h = x₁ - x₀ from rfl],
        by linarith only [hxm'.2, ht₂_mem.1, show h = x₁ - x₀ from rfl]⟩
      have h3 : |(w' xm').im| ≤ |(w' t₂).im| + |(w' xm').im - (w' t₂).im| := by
        simpa only [add_sub_cancel] using abs_add_le (w' t₂).im ((w' xm').im - (w' t₂).im)
      have h4 : M2 * |xm' - t₂| ≤ h * M2 := by nlinarith only [h2, hM20]
      linarith only [h3, ht₂_bd, h1, h4]
    calc Mw' = ‖w' xm'‖ := rfl
      _ ≤ |(w' xm').re| + |(w' xm').im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 12 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) + 2 * h * M2 := by
          linarith only [hre, him,
            show 6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) +
                6 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) =
              12 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) by ring]
  -- Step 4: Eliminate `Mw` and absorb `2 h (B₁ + B₂ h) ≤ 1/2` into LHS
  have hMw'_fin : Mw' ≤ W' := by
    have hsub_Mw : 2 * h * M2 ≤ 2 * h * (B₁ + B₂ * h) * Mw' +
        2 * B₂ * Real.sqrt h * Real.sqrt (3 * L2_sq) + 2 * h * M_f := by
      have h1 : B₂ * Mw ≤ B₂ * (Real.sqrt (3 * L2_sq) / Real.sqrt h) + B₂ * h * Mw' := by
        rw [← hsq_split]; nlinarith only [hMw_bound, hB2]
      have h2 : 2 * h * (B₂ * (Real.sqrt (3 * L2_sq) / Real.sqrt h)) =
          2 * B₂ * Real.sqrt h * Real.sqrt (3 * L2_sq) := by
        have : h / Real.sqrt h = Real.sqrt h := by
          rw [div_eq_iff hsh.ne', Real.mul_self_sqrt hh.le]
        calc 2 * h * (B₂ * (Real.sqrt (3 * L2_sq) / Real.sqrt h))
            = 2 * B₂ * (h / Real.sqrt h) * Real.sqrt (3 * L2_sq) := by ring
          _ = 2 * B₂ * Real.sqrt h * Real.sqrt (3 * L2_sq) := by rw [this]
      dsimp only [M2]
      nlinarith only [h1, h2, hh]
    have habs : 2 * h * (B₁ + B₂ * h) * Mw' ≤ (1 / 2) * Mw' :=
      mul_le_mul_of_nonneg_right hsm hMw'0
    dsimp only [W']
    linarith only [hMw'_bound, hsub_Mw, habs,
      show 2 * (12 / (h * Real.sqrt h) + 2 * B₂ * Real.sqrt h) * Real.sqrt (3 * L2_sq) =
        2 * (12 * Real.sqrt (3 * L2_sq) / (h * Real.sqrt h) + 2 * B₂ * Real.sqrt h * Real.sqrt (3 * L2_sq)) by ring]
  have hMw_fin : Mw ≤ Real.sqrt (3 * L2_sq / h) + h * W' :=
    hMw_bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMw'_fin hh.le))
  exact fun x hx' => ⟨(hMw'_le x hx').trans hMw'_fin, (hMw_le x hx').trans hMw_fin⟩

end OdeBootstrap

/-! ### Section 2: Unified `C¹` cutoff weak energy identity (real-part + sector) -/

section CutoffWeakEnergy

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Helper: `L²(ouMeasure a)` norm squared of `toLp f` equals `∫ ‖f x‖² ∂(ouMeasure a)`. -/
private lemma integral_complex_re {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := by
  simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hf).symm

private lemma integral_complex_im {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := by
  simpa only [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hf).symm

private lemma integral_complex_ofReal {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ := by
  simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hf).symm

private lemma norm_sq_eq_re_inner_L2 (f : 𝓗) : ‖f‖ ^ 2 = (inner ℂ f f).re := by
  have h : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := inner_self_ofReal f
  rw [h, Complex.ofReal_re]

/-- Helper: `L²(ouMeasure a)` norm squared of `toLp f` equals `∫ ‖f x‖² ∂(ouMeasure a)`. -/
private lemma norm_sq_toLp_ou {f : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure a)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) := by
  rw [norm_sq_eq_re_inner_L2, L2.inner_def, integral_complex_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Helper: `inner ℂ (toLp f) (toLp g)` equals `∫ conj (f x) * g x ∂(ouMeasure a)`. -/
private lemma inner_toLp_ou {f g : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure a))
    (hg : MemLp g 2 (ouMeasure a)) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂(ouMeasure a) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]; ring

/-- Helper: `2 Re ⟨x f, f'⟩ = a ‖x f‖² - ‖f‖²` for `Nice a f f'`. -/
private lemma moment_identity_inner (ha : 0 < a) {f f' : ℝ → ℂ} (hf : Nice a f f') :
    2 * (inner ℂ (hf.memX.toLp (fun x : ℝ => (x : ℂ) * f x)) (hf.memD.toLp f')).re =
      a * ‖hf.memX.toLp (fun x : ℝ => (x : ℂ) * f x)‖ ^ 2 - ‖hf.memL.toLp f‖ ^ 2 := by
  have hm := hf.moment_identity ha
  rw [norm_sq_toLp_ou hf.memX, norm_sq_toLp_ou hf.memL, inner_toLp_ou hf.memX hf.memD]
  have hint_in : Integrable (fun x : ℝ => conj ((x : ℂ) * f x) * f' x) (ouMeasure a) :=
    (L2.integrable_inner (hf.memX.toLp (fun x : ℝ => (x : ℂ) * f x)) (hf.memD.toLp f')).congr (by
      filter_upwards [hf.memX.coeFn_toLp, hf.memD.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]; ring)
  rw [integral_complex_re hint_in, ← integral_const_mul]
  have hcongr : ∫ x, 2 * (conj ((x : ℂ) * f x) * f' x).re ∂(ouMeasure a) =
      ∫ x, x * (2 * inner ℝ (f x) (f' x)) ∂(ouMeasure a) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [real_inner_eq, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]; ring
  rw [hcongr]; exact hm

/-- **Master `C¹` cutoff weak identity**: for `u : ouDomain ha`, a real-valued `C¹` cutoff `ρ`
with `0 ≤ ρ ≤ 1` and `|ρ'| ≤ C₁`, letting `w = ρ u`, `w' = ρ' u + ρ u'`, and `B = ρ' u`:
`⟨ρ² u, z u - commonOp u⟩ = z ‖w‖² + ν ‖w'‖² + (1-ν) a ⟨x w, w'⟩ - ⟨w, V w⟩ + E_comm`,
where `E_comm = ν (⟨B, w'⟩ - ⟨w', B⟩ - ‖B‖²) - (1-ν) a ⟨x w, B⟩`. -/
lemma cutoff_weak_identity (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {V : ℝ → ℝ} (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    {z : ℂ} (u : ouDomain ha) {ρ ρ' : ℝ → ℝ} {C₁ : ℝ}
    (hρd : ∀ x, HasDerivAt ρ (ρ' x) x) (hρ'c : Continuous ρ')
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (_hC₁0 : 0 ≤ C₁) (hρ'b : ∀ x, |ρ' x| ≤ C₁) :
    let y := ouRep ha (u : 𝓗)
    let y' := ouRepD ha u
    let w : ℝ → ℂ := fun x => (ρ x : ℂ) * y x
    let w' : ℝ → ℂ := fun x => (ρ' x : ℂ) * y x + (ρ x : ℂ) * y' x
    let b : ℝ → ℂ := fun x => (ρ' x : ℂ) * y x
    have hy : Nice a y y' := nice_ouRep ha u
    have hρb : ∀ x, |ρ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hρ1 x
    have hw : Nice a w w' := hy.mul_weight hρd hρ'c hρb hρ'b
    have hw₂ : Nice a (fun x => (ρ x : ℂ) * w x)
        (fun x => (ρ' x : ℂ) * w x + (ρ x : ℂ) * w' x) :=
      hw.mul_weight hρd hρ'c hρb hρ'b
    have hb : MemLp b 2 (ouMeasure a) := memLp_real_mul hρ'c.measurable hρ'b hy.memL
    let Wv : 𝓗 := hw.memL.toLp w
    let Wd : 𝓗 := hw.memD.toLp w'
    let XW : 𝓗 := hw.memX.toLp (fun x : ℝ => (x : ℂ) * w x)
    let Bv : 𝓗 := hb.toLp b
    inner ℂ (hw₂.memL.toLp (fun x => (ρ x : ℂ) * w x))
        (z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u) =
      z * ((‖Wv‖ ^ 2 : ℝ) : ℂ) + (ν : ℂ) * ((‖Wd‖ ^ 2 : ℝ) : ℂ) +
        (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Wd -
        inner ℂ Wv (mulOp V hV hK0 hK Wv) +
        ((ν : ℂ) * (inner ℂ Bv Wd - inner ℂ Wd Bv - ((‖Bv‖ ^ 2 : ℝ) : ℂ)) -
          (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Bv) := by
  intro y y' w w' b hy hρb hw hw₂ hb Wv Wd XW Bv
  have hweak := inner_commonOp_weak ha hν1 hν2 V hV hK0 hK u hw₂
  rw [inner_sub_right, inner_smul_right, hweak]
  have hUy : (u : 𝓗) = hy.memL.toLp y :=
    Lp.ext ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1.trans hy.memL.coeFn_toLp.symm)
  have hDy : dLp ha u = hy.memD.toLp y' := rfl
  have hXy : dilOp ha u = ((Lp.memLp (dilOp ha u)).ae_eq (dilOp_ae ha u)).toLp (fun x : ℝ => (x : ℂ) * y' x) :=
    Lp.ext ((dilOp_ae ha u).trans ((Lp.memLp (dilOp ha u)).ae_eq (dilOp_ae ha u)).coeFn_toLp.symm)
  have hmem_xy' : MemLp (fun x : ℝ => (x : ℂ) * y' x) 2 (ouMeasure a) :=
    (Lp.memLp (dilOp ha u)).ae_eq (dilOp_ae ha u)
  have hρ_conj : ∀ x, conj ((ρ x : ℂ)) = (ρ x : ℂ) := fun x => Complex.conj_ofReal _
  have hρ'_conj : ∀ x, conj ((ρ' x : ℂ)) = (ρ' x : ℂ) := fun x => Complex.conj_ofReal _
  -- (1) `⟨ρ² u, u⟩ = ‖w‖²`
  have ht1 : inner ℂ (hw₂.memL.toLp (fun x => (ρ x : ℂ) * w x)) (u : 𝓗) = ((‖Wv‖ ^ 2 : ℝ) : ℂ) := by
    rw [hUy, inner_toLp_ou hw₂.memL hy.memL, norm_sq_toLp_ou hw.memL,
      integral_complex_ofReal (integrable_sq_of_memLp hw.memL)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [w, map_mul, hρ_conj]
    have hmul : (ρ x : ℂ) * ((ρ x : ℂ) * conj (y x)) * y x =
        ((ρ x : ℂ) * y x) * conj ((ρ x : ℂ) * y x) := by
      simp only [map_mul, hρ_conj]; ring
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- (2) `⟨ρ² u, V u⟩ = ⟨w, V w⟩`
  have ht2 : inner ℂ (hw₂.memL.toLp (fun x => (ρ x : ℂ) * w x)) (mulOp V hV hK0 hK (u : 𝓗)) =
      inner ℂ Wv (mulOp V hV hK0 hK Wv) := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw₂.memL.coeFn_toLp, hw.memL.coeFn_toLp,
      mulOp_ae V hV hK0 hK (u : 𝓗), mulOp_ae V hV hK0 hK Wv,
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1] with x h1 h2 h3 h4 h5
    rw [h1, h3, h4, h2, h5]
    simp only [RCLike.inner_apply, w, map_mul, hρ_conj]; ring
  -- (3) `⟨ρ² u, x u'⟩ = ⟨x w, w'⟩ - ⟨x w, b⟩`
  have ht3 : inner ℂ (hw₂.memL.toLp (fun x => (ρ x : ℂ) * w x)) (dilOp ha u) =
      inner ℂ XW Wd - inner ℂ XW Bv := by
    dsimp only [XW, Wd, Bv]
    rw [hXy, inner_toLp_ou hw₂.memL hmem_xy', inner_toLp_ou hw.memX hw.memD, inner_toLp_ou hw.memX hb]
    have hIxw1 : Integrable (fun x : ℝ => conj ((x : ℂ) * w x) * w' x) (ouMeasure a) :=
      (L2.integrable_inner XW Wd).congr (by
        filter_upwards [hw.memX.coeFn_toLp, hw.memD.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply]; ring)
    have hIxw2 : Integrable (fun x : ℝ => conj ((x : ℂ) * w x) * b x) (ouMeasure a) :=
      (L2.integrable_inner XW Bv).congr (by
        filter_upwards [hw.memX.coeFn_toLp, hb.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply]; ring)
    rw [← integral_sub hIxw1 hIxw2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [w, w', b, map_mul, hρ_conj, Complex.conj_ofReal]; ring
  -- (4) `⟨(ρ² u)', u'⟩ = ‖w'‖² + ⟨b, w'⟩ - ⟨w', b⟩ - ‖b‖²`
  have ht4 : inner ℂ (hw₂.memD.toLp (fun x => (ρ' x : ℂ) * w x + (ρ x : ℂ) * w' x)) (dLp ha u) =
      ((‖Wd‖ ^ 2 : ℝ) : ℂ) + inner ℂ Bv Wd - inner ℂ Wd Bv - ((‖Bv‖ ^ 2 : ℝ) : ℂ) := by
    have hnormWd : ((‖Wd‖ ^ 2 : ℝ) : ℂ) = inner ℂ Wd Wd := (inner_self_ofReal Wd).symm
    have hnormBv : ((‖Bv‖ ^ 2 : ℝ) : ℂ) = inner ℂ Bv Bv := (inner_self_ofReal Bv).symm
    rw [hnormWd, hnormBv, hDy]
    dsimp only [Wd, Bv]
    rw [inner_toLp_ou hw₂.memD hy.memD, inner_toLp_ou hw.memD hw.memD, inner_toLp_ou hb hw.memD,
      inner_toLp_ou hw.memD hb, inner_toLp_ou hb hb]
    have hI1 : Integrable (fun x => conj (w' x) * w' x) (ouMeasure a) :=
      (L2.integrable_inner Wd Wd).congr (by filter_upwards [hw.memD.coeFn_toLp] with x hx; rw [hx, RCLike.inner_apply]; ring)
    have hI2 : Integrable (fun x => conj (b x) * w' x) (ouMeasure a) :=
      (L2.integrable_inner Bv Wd).congr (by
        filter_upwards [hb.coeFn_toLp, hw.memD.coeFn_toLp] with x h1 h2; rw [h1, h2, RCLike.inner_apply]; ring)
    have hI3 : Integrable (fun x => conj (w' x) * b x) (ouMeasure a) :=
      (L2.integrable_inner Wd Bv).congr (by
        filter_upwards [hw.memD.coeFn_toLp, hb.coeFn_toLp] with x h1 h2; rw [h1, h2, RCLike.inner_apply]; ring)
    have hI4 : Integrable (fun x => conj (b x) * b x) (ouMeasure a) :=
      (L2.integrable_inner Bv Bv).congr (by filter_upwards [hb.coeFn_toLp] with x hx; rw [hx, RCLike.inner_apply]; ring)
    have hI12 : Integrable (fun x => conj (w' x) * w' x + conj (b x) * w' x) (ouMeasure a) := hI1.add hI2
    have hI123 : Integrable (fun x => conj (w' x) * w' x + conj (b x) * w' x - conj (w' x) * b x) (ouMeasure a) :=
      hI12.sub hI3
    rw [← integral_add hI1 hI2, ← integral_sub hI12 hI3, ← integral_sub hI123 hI4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [w, w', b, map_add, map_mul, hρ_conj, hρ'_conj]; ring
  rw [ht1, ht2, ht3, ht4]
  ring

/-- **Real-part hot cutoff energy** (with ZERO `a` loss): if `u ∈ ouDomain ha` solves
`(z - commonOp) u = F` and `0 ≤ ρ ≤ 1` is `C¹` with `|ρ'| ≤ C₁`, such that on `{x ≥ 0 | ρ x ≠ 0}`
the shifted potential obeys `E x + z.re - μ - (1 - ν) a / 2 ≥ c_E > 0`, then
`ν ‖(ρ u)'‖² + (c_E / 2) ‖ρ u‖² ≤ ‖ρ F‖² / (2 c_E) + ‖ρ' u‖²`. -/
theorem hot_cutoff_energy_real (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {z : ℂ} (u : ouDomain ha) {F : 𝓗}
    (hu : z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = F)
    {ρ ρ' : ℝ → ℝ} {C₁ c_E : ℝ} (hcE : 0 < c_E)
    (hρd : ∀ x, HasDerivAt ρ (ρ' x) x) (hρ'c : Continuous ρ')
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (hC₁0 : 0 ≤ C₁) (hρ'b : ∀ x, |ρ' x| ≤ C₁)
    (hcoer_supp : ∀ x, 0 ≤ x → ρ x ≠ 0 → c_E ≤ Pr.E x + z.re - Pr.μ - (1 - ν) * a / 2) :
    let y := ouRep ha (u : 𝓗)
    let y' := ouRepD ha u
    let w : ℝ → ℂ := fun x => (ρ x : ℂ) * y x
    let w' : ℝ → ℂ := fun x => (ρ' x : ℂ) * y x + (ρ x : ℂ) * y' x
    have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun x => (hρd x).continuousAt
    have hρb : ∀ x, |ρ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hρ1 x
    ν * (∫ x, ‖w' x‖ ^ 2 ∂(ouMeasure a)) + (c_E / 2) * (∫ x, ‖w x‖ ^ 2 ∂(ouMeasure a)) ≤
      ‖mulOp ρ hρc.measurable zero_le_one hρb F‖ ^ 2 / (2 * c_E) +
        (∫ x, |ρ' x| ^ 2 * ‖y x‖ ^ 2 ∂(ouMeasure a)) := by
  intro y y' w w' hρc hρb
  have hy : Nice a y y' := nice_ouRep ha u
  have hw : Nice a w w' := hy.mul_weight hρd hρ'c hρb hρ'b
  have hw₂ : Nice a (fun x => (ρ x : ℂ) * w x)
      (fun x => (ρ' x : ℂ) * w x + (ρ x : ℂ) * w' x) :=
    hw.mul_weight hρd hρ'c hρb hρ'b
  have hb : MemLp (fun x => (ρ' x : ℂ) * y x) 2 (ouMeasure a) :=
    memLp_real_mul hρ'c.measurable hρ'b hy.memL
  let Wv : 𝓗 := hw.memL.toLp w
  let Wd : 𝓗 := hw.memD.toLp w'
  let XW : 𝓗 := hw.memX.toLp (fun x : ℝ => (x : ℂ) * w x)
  let Bv : 𝓗 := hb.toLp (fun x => (ρ' x : ℂ) * y x)
  have hid := cutoff_weak_identity (z := z) ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u
    hρd hρ'c hρ0 hρ1 hC₁0 hρ'b
  dsimp only at hid
  rw [hu] at hid
  -- Rewrite LHS `⟨ρ² u, F⟩ = ⟨ρ u, ρ F⟩`
  let ρF : 𝓗 := mulOp ρ hρc.measurable zero_le_one hρb F
  have hlhs : inner ℂ (hw₂.memL.toLp (fun x => (ρ x : ℂ) * w x)) F = inner ℂ Wv ρF := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw₂.memL.coeFn_toLp, hw.memL.coeFn_toLp,
      mulOp_ae ρ hρc.measurable zero_le_one hρb F] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, Complex.conj_ofReal]; ring
  rw [hlhs] at hid
  -- Take real part of `hid`
  have hre := congrArg Complex.re hid
  -- Purely imaginary term `⟨Bv, Wd⟩ - ⟨Wd, Bv⟩` has zero real part!
  have him_zero : (inner ℂ Bv Wd - inner ℂ Wd Bv).re = 0 := by
    rw [Complex.sub_re, ← inner_conj_symm Wd Bv, Complex.conj_re, sub_self]
  -- Moment identity `2 Re ⟨XW, Wd⟩ = a ‖XW‖² - ‖Wv‖²`
  have hmom : 2 * (inner ℂ XW Wd).re = a * ‖XW‖ ^ 2 - ‖Wv‖ ^ 2 := moment_identity_inner ha hw
  -- Potential term `-Re ⟨Wv, (μ - E) Wv⟩ = ∫ (E - μ) |w|² dm`
  have hpot : -(inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv)).re =
      ∫ x, (Pr.E x - Pr.μ) * ‖w x‖ ^ 2 ∂(ouMeasure a) := by
    rw [L2.inner_def, integral_complex_re (L2.integrable_inner Wv _), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hw.memL.coeFn_toLp,
      mulOp_ae Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv] with x h1 h2
    dsimp only [Wv] at h2 ⊢
    rw [h2, h1, RCLike.inner_apply]
    have he : Pr.Vm.f x = Pr.μ - Pr.E x := rfl
    rw [he]
    have hmul : ((Pr.μ - Pr.E x : ℝ) : ℂ) * w x * conj (w x) =
        (((Pr.μ - Pr.E x) * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [hmul, Complex.ofReal_re]; ring
  -- Evaluate `hre` cleanly
  have hre_eval : (inner ℂ Wv ρF).re =
      z.re * ‖Wv‖ ^ 2 + ν * ‖Wd‖ ^ 2 + (1 - ν) * a * (inner ℂ XW Wd).re +
        (∫ x, (Pr.E x - Pr.μ) * ‖w x‖ ^ 2 ∂(ouMeasure a)) -
        ν * ‖Bv‖ ^ 2 - (1 - ν) * a * (inner ℂ XW Bv).re := by
    have hpot' : -(inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv)).re =
        ∫ x, (Pr.E x - Pr.μ) * ‖w x‖ ^ 2 ∂(ouMeasure a) := hpot
    dsimp only [Wv, Wd, XW, Bv, w, w', y, y'] at hre hpot' him_zero ⊢
    rw [hre]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, him_zero]
    linarith only [hpot']
  -- Lower bound `z.re * ‖Wv‖² - ((1-ν) a / 2) ‖Wv‖² + ∫ (E - μ) |w|² dm ≥ c_E * ‖Wv‖²`
  have hcoer_int : c_E * ‖Wv‖ ^ 2 ≤
      (z.re - (1 - ν) * a / 2) * ‖Wv‖ ^ 2 + ∫ x, (Pr.E x - Pr.μ) * ‖w x‖ ^ 2 ∂(ouMeasure a) := by
    rw [norm_sq_toLp_ou hw.memL]
    have hI1 : Integrable (fun x => ‖w x‖ ^ 2) (ouMeasure a) := integrable_sq_of_memLp hw.memL
    have hI2 : Integrable (fun x => (Pr.E x - Pr.μ) * ‖w x‖ ^ 2) (ouMeasure a) := by
      have hbd : ∀ x, |(Pr.E x - Pr.μ) * ‖w x‖ ^ 2| ≤ Pr.Vm.K * ‖w x‖ ^ 2 := fun x => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w x‖)]
        have h1 : |Pr.E x - Pr.μ| = |Pr.Vm.f x| := by
          have : Pr.E x - Pr.μ = -Pr.Vm.f x := by show Pr.E x - Pr.μ = -(Pr.μ - Pr.E x); ring
          rw [this, abs_neg]
        rw [h1]; exact mul_le_mul_of_nonneg_right (Pr.Vm.bound x) (sq_nonneg _)
      refine (hI1.const_mul Pr.Vm.K).mono'
        ((Pr.hE.sub measurable_const).aestronglyMeasurable.mul (hw.memL.aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd x)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI1.const_mul _) hI2]
    refine integral_mono_ae (hI1.const_mul _) ((hI1.const_mul _).add hI2) ?_
    have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
      (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with x hx
    by_cases hρx : ρ x = 0
    · simp only [w, hρx, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, le_rfl]
    · have hcx := hcoer_supp x hx.le hρx
      have hwn : 0 ≤ ‖w x‖ ^ 2 := sq_nonneg _
      nlinarith only [hcx, hwn]
  -- Absorb `(1 - ν) a Re ⟨XW, Bv⟩ ≤ (1 - ν) (a²/2) ‖XW‖² + ((1 - ν)/2) ‖Bv‖²`
  have hcross : (1 - ν) * a * (inner ℂ XW Bv).re ≤
      (1 - ν) * (a ^ 2 / 2) * ‖XW‖ ^ 2 + ((1 - ν) / 2) * ‖Bv‖ ^ 2 := by
    have h1 : (inner ℂ XW Bv).re ≤ ‖XW‖ * ‖Bv‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : a * (‖XW‖ * ‖Bv‖) ≤ (a ^ 2 / 2) * ‖XW‖ ^ 2 + (1 / 2) * ‖Bv‖ ^ 2 := by
      nlinarith only [sq_nonneg (a * ‖XW‖ - ‖Bv‖)]
    have h1ν : 0 ≤ 1 - ν := by linarith only [hν2]
    calc (1 - ν) * a * (inner ℂ XW Bv).re
        ≤ (1 - ν) * (a * (‖XW‖ * ‖Bv‖)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ha.le) h1ν
      _ ≤ (1 - ν) * ((a ^ 2 / 2) * ‖XW‖ ^ 2 + (1 / 2) * ‖Bv‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 h1ν
      _ = (1 - ν) * (a ^ 2 / 2) * ‖XW‖ ^ 2 + ((1 - ν) / 2) * ‖Bv‖ ^ 2 := by ring
  -- Absorb `Re ⟨Wv, ρF⟩ ≤ (c_E / 2) ‖Wv‖² + ‖ρF‖² / (2 c_E)`
  have hrhs_cs : (inner ℂ Wv ρF).re ≤ (c_E / 2) * ‖Wv‖ ^ 2 + ‖ρF‖ ^ 2 / (2 * c_E) := by
    have h1 : (inner ℂ Wv ρF).re ≤ ‖Wv‖ * ‖ρF‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : 0 ≤ (Real.sqrt c_E * ‖Wv‖ - ‖ρF‖ / Real.sqrt c_E) ^ 2 := sq_nonneg _
    have hsq : Real.sqrt c_E ^ 2 = c_E := Real.sq_sqrt hcE.le
    have hne : Real.sqrt c_E ≠ 0 := (Real.sqrt_pos.mpr hcE).ne'
    have h3 : ‖Wv‖ * ‖ρF‖ ≤ (c_E / 2) * ‖Wv‖ ^ 2 + ‖ρF‖ ^ 2 / (2 * c_E) := by
      have hexp : (Real.sqrt c_E * ‖Wv‖ - ‖ρF‖ / Real.sqrt c_E) ^ 2 =
          c_E * ‖Wv‖ ^ 2 - 2 * (‖Wv‖ * ‖ρF‖) + ‖ρF‖ ^ 2 / c_E := by
        field_simp [hne]; rw [hsq]; ring
      linarith only [h2, hexp, show ‖ρF‖ ^ 2 / (2 * c_E) = (‖ρF‖ ^ 2 / c_E) / 2 by ring]
    linarith only [h1, h3]
  have hBv_eq : ‖Bv‖ ^ 2 = ∫ x, |ρ' x| ^ 2 * ‖y x‖ ^ 2 ∂(ouMeasure a) := by
    rw [norm_sq_toLp_ou hb]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hBv_coeff : ν + (1 - ν) / 2 ≤ 1 := by linarith only [hν2]
  have hBv_le : (ν + (1 - ν) / 2) * ‖Bv‖ ^ 2 ≤ ‖Bv‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hBv_coeff
  rw [← norm_sq_toLp_ou hw.memD, ← norm_sq_toLp_ou hw.memL, ← hBv_eq]
  have hmom_sub : (1 - ν) * a * (inner ℂ XW Wd).re =
      (1 - ν) * (a ^ 2 / 2) * ‖XW‖ ^ 2 - ((1 - ν) * a / 2) * ‖Wv‖ ^ 2 := by
    linarith only [congrArg (fun t => ((1 - ν) * a / 2) * t) hmom]
  linarith only [hre_eval, hmom_sub, hcoer_int, hcross, hrhs_cs, hBv_le]

/-- **Rotated sector cutoff energy (`remote_hot_tail_sector` master)**: on the sector
`-(11/20) ‖z‖ ≤ z.re`, `10 a ≤ ‖z‖`, for ANY `u ∈ ouDomain ha` solving `(z - commonOp) u = F`
and ANY `C¹` cutoff `0 ≤ ρ ≤ 1` with `|ρ'| ≤ C₁`,
`∫ E |ρ u|² dm + (‖z‖ / 32) ‖ρ u‖² ≤ 1024 ‖ρ F‖² / ‖z‖ + 140 ‖ρ' u‖²`
(using ONLY `ρ' u` — NO `u'`, NO `ρ''`, NO `hcoer`!). -/
theorem cutoff_energy_sector (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμa : Pr.μ ≤ a) {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖)
    (u : ouDomain ha) {F : 𝓗}
    (hu : z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = F)
    {ρ ρ' : ℝ → ℝ} {C₁ : ℝ}
    (hρd : ∀ x, HasDerivAt ρ (ρ' x) x) (hρ'c : Continuous ρ')
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (hC₁0 : 0 ≤ C₁) (hρ'b : ∀ x, |ρ' x| ≤ C₁) :
    let y := ouRep ha (u : 𝓗)
    let w : ℝ → ℂ := fun x => (ρ x : ℂ) * y x
    have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun x => (hρd x).continuousAt
    have hρb : ∀ x, |ρ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hρ1 x
    (∫ x, Pr.E x * ‖w x‖ ^ 2 ∂(ouMeasure a)) + (‖z‖ / 32) * (∫ x, ‖w x‖ ^ 2 ∂(ouMeasure a)) ≤
      1024 / ‖z‖ * ‖mulOp ρ hρc.measurable zero_le_one hρb F‖ ^ 2 +
        140 * (∫ x, |ρ' x| ^ 2 * ‖y x‖ ^ 2 ∂(ouMeasure a)) := by
  intro y w hρc hρb
  have hzpos : 0 < ‖z‖ := by linarith only [hzR, ha]
  let y' := ouRepD ha u
  let w' : ℝ → ℂ := fun x => (ρ' x : ℂ) * y x + (ρ x : ℂ) * y' x
  have hy : Nice a y y' := nice_ouRep ha u
  have hw : Nice a w w' := hy.mul_weight hρd hρ'c hρb hρ'b
  have hw₂ : Nice a (fun x => (ρ x : ℂ) * w x)
      (fun x => (ρ' x : ℂ) * w x + (ρ x : ℂ) * w' x) :=
    hw.mul_weight hρd hρ'c hρb hρ'b
  have hb : MemLp (fun x => (ρ' x : ℂ) * y x) 2 (ouMeasure a) :=
    memLp_real_mul hρ'c.measurable hρ'b hy.memL
  let Wv : 𝓗 := hw.memL.toLp w
  let Wd : 𝓗 := hw.memD.toLp w'
  let XW : 𝓗 := hw.memX.toLp (fun x : ℝ => (x : ℂ) * w x)
  let Bv : 𝓗 := hb.toLp (fun x => (ρ' x : ℂ) * y x)
  let ρF : 𝓗 := mulOp ρ hρc.measurable zero_le_one hρb F
  let P_in : ℂ := inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv)
  let E_comm : ℂ := (ν : ℂ) * (inner ℂ Bv Wd - inner ℂ Wd Bv - ((‖Bv‖ ^ 2 : ℝ) : ℂ)) -
    (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Bv
  have hid := cutoff_weak_identity (z := z) ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u
    hρd hρ'c hρ0 hρ1 hC₁0 hρ'b
  dsimp only at hid
  rw [hu] at hid
  have hlhs : inner ℂ (hw₂.memL.toLp (fun x => (ρ x : ℂ) * w x)) F = inner ℂ Wv ρF := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw₂.memL.coeFn_toLp, hw.memL.coeFn_toLp,
      mulOp_ae ρ hρc.measurable zero_le_one hρb F] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, Complex.conj_ofReal]; ring
  rw [hlhs] at hid
  -- Apply `AgmonScalar.agmon_core_B` with `L = 0`, `B = inner Wv ρF - E_comm`
  have hmom : 2 * (inner ℂ XW Wd).re = a * ‖XW‖ ^ 2 - ‖Wv‖ ^ 2 := moment_identity_inner ha hw
  have hPi : P_in.im = 0 := by
    dsimp only [P_in]; rw [L2.inner_def, integral_complex_im (L2.integrable_inner Wv _)]
    have h0 : (fun x => (inner ℂ ((Wv : ℝ → ℂ) x) ((mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv : ℝ → ℂ) x)).im) =ᵐ[ouMeasure a]
        fun _ => (0 : ℝ) := by
      filter_upwards [hw.memL.coeFn_toLp, mulOp_ae Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv] with x h1 h2
      dsimp only [Wv] at h2 ⊢
      rw [h2, h1, RCLike.inner_apply]
      have hmul : ((Pr.Vm.f x : ℝ) : ℂ) * w x * conj (w x) = (((Pr.Vm.f x * ‖w x‖ ^ 2 : ℝ) : ℂ)) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hmul, Complex.ofReal_im]
    rw [integral_congr_ae h0, integral_zero]
  have hP_eq : Pr.μ * ‖Wv‖ ^ 2 - P_in.re = ∫ x, Pr.E x * ‖w x‖ ^ 2 ∂(ouMeasure a) := by
    have h1 : P_in.re = ∫ x, (Pr.μ - Pr.E x) * ‖w x‖ ^ 2 ∂(ouMeasure a) := by
      dsimp only [P_in]; rw [L2.inner_def, integral_complex_re (L2.integrable_inner Wv _)]
      refine integral_congr_ae ?_
      filter_upwards [hw.memL.coeFn_toLp, mulOp_ae Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv] with x h1 h2
      dsimp only [Wv] at h2 ⊢
      rw [h2, h1, RCLike.inner_apply]
      have he : Pr.Vm.f x = Pr.μ - Pr.E x := rfl
      rw [he]
      have hmul : ((Pr.μ - Pr.E x : ℝ) : ℂ) * w x * conj (w x) =
          (((Pr.μ - Pr.E x) * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [norm_sq_toLp_ou hw.memL, h1, ← integral_const_mul]
    have hI1 : Integrable (fun x => Pr.μ * ‖w x‖ ^ 2) (ouMeasure a) :=
      (integrable_sq_of_memLp hw.memL).const_mul Pr.μ
    have hI2 : Integrable (fun x => (Pr.μ - Pr.E x) * ‖w x‖ ^ 2) (ouMeasure a) := by
      refine ((integrable_sq_of_memLp hw.memL).const_mul Pr.Vm.K).mono'
        ((measurable_const.sub Pr.hE).aestronglyMeasurable.mul (hw.memL.aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w x‖)]
          exact mul_le_mul_of_nonneg_right (Pr.Vm.bound x) (sq_nonneg _))
    rw [← integral_sub hI1 hI2]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hcore := agmon_core_B (L := 0) ha hν1 hν2 hμa hz hzR (by simp)
    (V := Wv) (Vd := Wd) (XV := XW) (P := P_in) (B := inner ℂ Wv ρF - E_comm) hmom hPi
    (by
      have h0 : inner ℂ Wv ρF - E_comm -
          (z * ((‖Wv‖ ^ 2 : ℝ) : ℂ) + (ν : ℂ) * ((‖Wd‖ ^ 2 : ℝ) : ℂ) +
            (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Wd - P_in) = 0 := by
        linear_combination hid
      rw [h0, norm_zero]; positivity)
  -- Bound `2 ‖inner Wv ρF - E_comm‖`
  have hBtri : ‖inner ℂ Wv ρF - E_comm‖ ≤ ‖Wv‖ * ‖ρF‖ + ‖E_comm‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) le_rfl)
  have hEcomm_bd : ‖E_comm‖ ≤ 2 * ν * ‖Bv‖ * ‖Wd‖ + ν * ‖Bv‖ ^ 2 + (1 - ν) * a * ‖XW‖ * ‖Bv‖ := by
    dsimp only [E_comm]
    have h1ν : 0 ≤ 1 - ν := by linarith only [hν2]
    have hν0 : 0 ≤ ν := by linarith only [hν1]
    have ht1 : ‖(ν : ℂ) * (inner ℂ Bv Wd - inner ℂ Wd Bv - ((‖Bv‖ ^ 2 : ℝ) : ℂ))‖ ≤
        2 * ν * ‖Bv‖ * ‖Wd‖ + ν * ‖Bv‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0]
      have ha1 : ‖inner ℂ Bv Wd - inner ℂ Wd Bv - ((‖Bv‖ ^ 2 : ℝ) : ℂ)‖ ≤
          ‖inner ℂ Bv Wd‖ + ‖inner ℂ Wd Bv‖ + ‖((‖Bv‖ ^ 2 : ℝ) : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hb1 : ‖inner ℂ Bv Wd‖ ≤ ‖Bv‖ * ‖Wd‖ := norm_inner_le_norm _ _
      have hb2 : ‖inner ℂ Wd Bv‖ ≤ ‖Wd‖ * ‖Bv‖ := norm_inner_le_norm _ _
      have hb3 : ‖((‖Bv‖ ^ 2 : ℝ) : ℂ)‖ = ‖Bv‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [ha1, hb1, hb2, hb3, hν0]
    have ht2 : ‖(((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Bv‖ ≤ (1 - ν) * a * ‖XW‖ * ‖Bv‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1ν ha.le)]
      calc (1 - ν) * a * ‖inner ℂ XW Bv‖
          ≤ (1 - ν) * a * (‖XW‖ * ‖Bv‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (mul_nonneg h1ν ha.le)
        _ = (1 - ν) * a * ‖XW‖ * ‖Bv‖ := by ring
    exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  -- Young's inequalities to absorb `2 ‖E_comm‖` and `2 ‖Wv‖ ‖ρF‖` into `hcore`
  have hy1 : 4 * ν * ‖Bv‖ * ‖Wd‖ ≤ (ν / 8) * ‖Wd‖ ^ 2 + 32 * ν * ‖Bv‖ ^ 2 := by
    have hν0 : 0 ≤ ν / 8 := by linarith only [hν1]
    have := mul_nonneg hν0 (sq_nonneg (‖Wd‖ - 16 * ‖Bv‖))
    nlinarith only [this]
  have hy2 : 2 * (1 - ν) * a * ‖XW‖ * ‖Bv‖ ≤ (1 - ν) * (a ^ 2 / 16) * ‖XW‖ ^ 2 + 16 * (1 - ν) * ‖Bv‖ ^ 2 := by
    have h1ν : 0 ≤ 1 - ν := by linarith only [hν2]
    have := mul_nonneg h1ν (sq_nonneg (a * ‖XW‖ / 4 - 4 * ‖Bv‖))
    nlinarith only [this]
  have hy3 : 2 * ‖Wv‖ * ‖ρF‖ ≤ (‖z‖ / 32) * ‖Wv‖ ^ 2 + (32 / ‖z‖) * ‖ρF‖ ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (‖z‖ / 32) * ‖Wv‖ - ‖ρF‖ / Real.sqrt (‖z‖ / 32))
    have hne : Real.sqrt (‖z‖ / 32) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt (‖z‖ / 32) ^ 2 = ‖z‖ / 32 := Real.sq_sqrt (by positivity)
    have hexp : (Real.sqrt (‖z‖ / 32) * ‖Wv‖ - ‖ρF‖ / Real.sqrt (‖z‖ / 32)) ^ 2 =
        (‖z‖ / 32) * ‖Wv‖ ^ 2 - 2 * ‖Wv‖ * ‖ρF‖ + (32 / ‖z‖) * ‖ρF‖ ^ 2 := by
      field_simp [hne, hzpos.ne']; rw [h2]; ring
    linarith only [hsq, hexp]
  have hBv_eq : ‖Bv‖ ^ 2 = ∫ x, |ρ' x| ^ 2 * ‖y x‖ ^ 2 ∂(ouMeasure a) := by
    rw [norm_sq_toLp_ou hb]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hcoeff_B : 34 * ν + 16 * (1 - ν) ≤ 140 := by linarith only [hν1, hν2]
  have h32_1024 : 32 / ‖z‖ * ‖ρF‖ ^ 2 ≤ 1024 / ‖z‖ * ‖ρF‖ ^ 2 := by
    have : 0 ≤ ‖ρF‖ ^ 2 / ‖z‖ := by positivity
    linarith only [this, show 32 / ‖z‖ * ‖ρF‖ ^ 2 = 32 * (‖ρF‖ ^ 2 / ‖z‖) by ring,
      show 1024 / ‖z‖ * ‖ρF‖ ^ 2 = 1024 * (‖ρF‖ ^ 2 / ‖z‖) by ring]
  rw [← hP_eq, ← norm_sq_toLp_ou hw.memL, ← hBv_eq]
  nlinarith only [hcore, hBtri, hEcomm_bd, hy1, hy2, hy3, hcoeff_B, h32_1024, sq_nonneg ‖Bv‖]

end CutoffWeakEnergy

/-! ### Section 3: Sector Step 2 (hot Kato barrier + rotated sector remote tail) -/

section PreInterStep2Sector

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Sector version of `BurnRows3c.prelow_step2_hot_and_remote`**: identical hot Kato barrier on
`[s, 3]`, hot trace at `x_h`, and `[7/4, 2]` bounds, with the remote `[2, ∞)` tail proved via
`cutoff_energy_sector` (no `hcoer` hypothesis required; works on the full sector
`-(11/20) ‖z‖ ≤ z.re`, `10 a ≤ ‖z‖`, `‖z‖ ≤ P`!). -/
theorem preinter_step2_sector (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    {P H J N_g M_ord M_c s x_h : ℝ} {z : ℂ}
    (hP12 : (10 : ℝ) ^ 12 ≤ P) (haP : a ≤ P / 1000) (_hH6 : 6 ≤ H) (hJ0 : 0 ≤ J)
    (hNg0 : 0 ≤ N_g) (_hMord0 : 0 ≤ M_ord) (hMc0 : 0 ≤ M_c)
    (hzP : ‖z‖ ≤ P) (hzsec : -(11 / 20 * ‖z‖) ≤ z.re) (hz10a : 10 * a ≤ ‖z‖)
    (hzre : -(P / 4) ≤ z.re)
    (hs1 : 1 ≤ s) (hs_xh : s + 1 / P ≤ x_h) (hxh_74 : x_h + 1 / P ≤ 7 / 4)
    (hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2)
    (hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))))
    (hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20))
    (hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (x_h - 1 / P - s))) ≤ P ^ (-H - 20))
    (hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20))
    (U : (ouDomain ha).prod (ouDomain ha)) {g : 𝓗 × 𝓗}
    (hU : z • (U : 𝓗 × 𝓗) - coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g)
    {gu gv : ℝ → ℂ} (hguc : ContinuousOn gu (Ici 0)) (hgvc : ContinuousOn gv (Ici 0))
    (hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    (hgu_tail : ∀ x, s ≤ x → ‖gu x‖ ≤ N_g * P ^ (-H) * (1 + x) ^ J)
    (hU2n : ‖(U : 𝓗 × 𝓗).2‖ ≤ M_ord)
    (hcoarse : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ M_c * P ^ 8 ∧ ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ M_c * P ^ 8) :
    let u := ouRep ha (U : 𝓗 × 𝓗).1
    let u' := ouRepD ha (U : 𝓗 × 𝓗).1
    let M_bar := 4001 * M_c + 4000 * (4 : ℝ) ^ J * N_g
    let M_hd := M_bar + (4 : ℝ) ^ J * N_g + M_c
    let C_J := 3 * ((Nat.ceil (2 * J))! : ℝ) * Real.exp 2
    (∀ x ∈ Icc (x_h - 1 / P) (9 / 4), ‖u x‖ ≤ M_bar * P ^ (-H - 2)) ∧
    (‖u x_h‖ + P⁻¹ * ‖u' x_h‖ ≤ 60 * M_hd * P ^ (-H - 2)) ∧
    (∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u x‖ ^ 2 ≤
      (2300 * M_bar ^ 2 + 250 * C_J * N_g ^ 2 + 250 * M_ord ^ 2) * P ^ (-(2 * H))) := by
  intro u u' M_bar M_hd C_J
  have hP0 : 0 < P := by linarith only [hP12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have h1P : (0 : ℝ) < 1 / P := by positivity
  have h4J0 : 0 ≤ (4 : ℝ) ^ J := Real.rpow_nonneg (by norm_num) J
  have hMbar0 : 0 ≤ M_bar := by simp only [M_bar]; positivity
  have hMhd0 : 0 ≤ M_hd := by simp only [M_hd]; linarith only [hMbar0, h4J0, hNg0, hMc0, mul_nonneg h4J0 hNg0]
  have hMbar_hd : M_bar ≤ M_hd := by simp only [M_hd]; linarith only [hMc0, mul_nonneg h4J0 hNg0]
  -- Classical coupled ODE on `(0, ∞)`
  obtain ⟨hu_d, hv_d, hu'_d, _⟩ :=
    coupled_res_classical Pr ha hν1 hν2 hν0 hEc hFc U hU hguc hgvc hgu_ae hgv_ae
  let v := ouRep ha (U : 𝓗 × 𝓗).2
  let u'' : ℝ → ℂ := fun x => (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x +
    (z - (Pr.μ : ℂ) + (Pr.E x : ℂ)) * u x + (Pr.F x : ℂ) * v x - gu x)
  let F_u : ℝ → ℂ := fun x => gu x - (Pr.F x : ℂ) * v x
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  have hode_kato : ∀ x ∈ Ioo s 3,
      -(ν : ℂ) * u'' x + ((a * x : ℝ) : ℂ) * u' x +
        (((Pr.E x + z.re - Pr.μ : ℝ) : ℂ) + (z.im : ℂ) * I) * u x = F_u x := fun x _ => by
    have hzc : (((Pr.E x + z.re - Pr.μ : ℝ) : ℂ) + (z.im : ℂ) * I) =
        z - (Pr.μ : ℂ) + (Pr.E x : ℂ) := by
      have := (Complex.re_add_im z).symm; push_cast; linear_combination -this
    rw [hzc]; dsimp only [u'', F_u]; field_simp [hνc]; ring
  -- Part 1: Hot Kato barrier on `[s, 3]`
  have hγ_sm : ν * (1 / 100 : ℝ) ^ 2 + a * 3 * (1 / 100 : ℝ) / P ≤ (1 / 2000 : ℝ) / 2 := by
    have haP' : a / P ≤ 1 / 1000 := (div_le_iff₀ hP0).mpr (by linarith only [haP])
    have e : a * 3 * (1 / 100 : ℝ) / P = (3 / 100 : ℝ) * (a / P) := by ring
    rw [e]; linarith only [hν2, haP']
  have hE_kato : ∀ x ∈ Ioo s 3, (1 / 2000 : ℝ) * P ^ 2 ≤ Pr.E x + z.re - Pr.μ := fun x hx => by
    have hE := (hE_s3 x ⟨hx.1.le, hx.2.le⟩).1
    have hzm : P / 4 + 1 ≤ P ^ 2 / 18000 := by nlinarith only [hP12]
    linarith only [hE, hzre, hμ1, hzm]
  let Mbl : ℝ := 4000 * M_c * P ^ 9
  let Mbr : ℝ := M_c * P ^ 8
  let Ms : ℝ := 4000 * (4 : ℝ) ^ J * N_g * P ^ (-H - 2)
  have hF_kato : ∀ x ∈ Ioo s 3,
      ‖F_u x‖ ≤ ((1 / 2000 : ℝ) / 2) * P ^ 2 *
        (Mbl * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + Ms) := fun x hx => by
    have hx0 : 0 ≤ x := by linarith only [hs1, hx.1]
    have hgu_b : ‖gu x‖ ≤ N_g * P ^ (-H) * (4 : ℝ) ^ J :=
      (hgu_tail x hx.1.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith only [hx0]) (by linarith only [hx.2]) hJ0) (by positivity))
    have hF_b : ‖(Pr.F x : ℂ) * v x‖ ≤ M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 x)]
      calc Pr.F x * ‖v x‖
          ≤ (P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))) * (M_c * P ^ 8) :=
            mul_le_mul (hF_s3 x ⟨hx.1.le, hx.2.le⟩) (hcoarse x ⟨hx0, hx.2.le⟩).2 (norm_nonneg _) (by positivity)
        _ = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by ring
    have hP_pow : P ^ 2 * P ^ (-H - 2) = P ^ (-H) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
    have hrhs_eq : ((1 / 2000 : ℝ) / 2) * P ^ 2 *
        (Mbl * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + Ms) =
        M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + N_g * P ^ (-H) * (4 : ℝ) ^ J := by
      dsimp only [Mbl, Ms]
      calc ((1 / 2000 : ℝ) / 2) * P ^ 2 *
            (4000 * M_c * P ^ 9 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) +
              4000 * (4 : ℝ) ^ J * N_g * P ^ (-H - 2))
          = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) +
              N_g * (P ^ 2 * P ^ (-H - 2)) * (4 : ℝ) ^ J := by ring
        _ = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) +
              N_g * P ^ (-H) * (4 : ℝ) ^ J := by rw [hP_pow]
    rw [hrhs_eq]
    calc ‖F_u x‖ ≤ ‖gu x‖ + ‖(Pr.F x : ℂ) * v x‖ := norm_sub_le _ _
      _ ≤ N_g * P ^ (-H) * (4 : ℝ) ^ J + M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
          add_le_add hgu_b hF_b
      _ = M_c * P ^ 11 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) + N_g * P ^ (-H) * (4 : ℝ) ^ J := by ring
  have hs3 : s < 3 := by linarith only [hs_xh, hxh_74, h1P]
  have hs_bd : ‖u s‖ ≤ Mbl := by
    have h1 := (hcoarse s ⟨by linarith only [hs1], hs3.le⟩).1
    have hP89 : P ^ 8 ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
    dsimp only [Mbl]; nlinarith only [h1, hP89, hMc0, pow_nonneg hP0.le 8]
  have hb_bd : ‖u 3‖ ≤ Mbr := (hcoarse 3 ⟨by norm_num, le_rfl⟩).1
  have hbar := hot_kato_barrier ha hν0 hP0 (by norm_num : (0 : ℝ) < 1 / 2000)
    (by norm_num : (0 : ℝ) < 1 / 100) (by linarith only [hs1]) hs3 (by positivity) (by positivity)
    (by positivity) hγ_sm hE_kato hu_d (fun x hx => hu'_d x (by linarith only [hs1, hx.1]))
    hode_kato hF_kato hs_bd hb_bd
  have hbar_sub : ∀ x ∈ Icc (x_h - 1 / P) (9 / 4), ‖u x‖ ≤ M_bar * P ^ (-H - 2) := fun x hx => by
    have h1 := hbar x ⟨by linarith only [hs_xh, hx.1], by linarith only [hx.2]⟩
    have he1 : Real.exp (-((1 / 100 : ℝ) * P * (x - s))) ≤ P ^ (-H - 20) :=
      (Real.exp_le_exp.mpr (by nlinarith only [hP0, hx.1])).trans hexp_xh
    have he2 : Real.exp (-((1 / 100 : ℝ) * P * (3 - x))) ≤ P ^ (-H - 20) :=
      (Real.exp_le_exp.mpr (by nlinarith only [hP0, hx.2])).trans hexp_end
    have hP9 : P ^ 9 * P ^ (-H - 20) ≤ P ^ (-H - 2) := by
      rw [← Real.rpow_natCast P 9, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
    have hP8 : P ^ 8 * P ^ (-H - 20) ≤ P ^ (-H - 2) := by
      rw [← Real.rpow_natCast P 8, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
    have ht1 : Mbl * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) ≤ 4000 * M_c * P ^ (-H - 2) := by
      dsimp only [Mbl]
      calc 4000 * M_c * P ^ 9 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))
          ≤ 4000 * M_c * P ^ 9 * P ^ (-H - 20) := mul_le_mul_of_nonneg_left he1 (by positivity)
        _ = 4000 * M_c * (P ^ 9 * P ^ (-H - 20)) := by ring
        _ ≤ 4000 * M_c * P ^ (-H - 2) := mul_le_mul_of_nonneg_left hP9 (by positivity)
    have ht2 : Mbr * Real.exp (-((1 / 100 : ℝ) * P * (3 - x))) ≤ M_c * P ^ (-H - 2) := by
      dsimp only [Mbr]
      calc M_c * P ^ 8 * Real.exp (-((1 / 100 : ℝ) * P * (3 - x)))
          ≤ M_c * P ^ 8 * P ^ (-H - 20) := mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = M_c * (P ^ 8 * P ^ (-H - 20)) := by ring
        _ ≤ M_c * P ^ (-H - 2) := mul_le_mul_of_nonneg_left hP8 (by positivity)
    calc ‖u x‖ ≤ 4000 * M_c * P ^ (-H - 2) + M_c * P ^ (-H - 2) + Ms := by linarith only [h1, ht1, ht2]
      _ = M_bar * P ^ (-H - 2) := by dsimp only [M_bar, Ms]; ring
  -- Part 2: Hot trace derivative at `x_h` via `ode_deriv_on_interval`
  have htrace_xh : ‖u x_h‖ + P⁻¹ * ‖u' x_h‖ ≤ 60 * M_hd * P ^ (-H - 2) := by
    let a₀ := x_h - 1 / (2 * P)
    let b₀ := x_h + 1 / (2 * P)
    have hab : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith only [show (0 : ℝ) < 1 / (2 * P) by positivity]
    have hlen : b₀ - a₀ = 1 / P := by dsimp only [a₀, b₀]; field_simp [hP0.ne']; ring
    have h12P : 1 / (2 * P) ≤ 1 / P := by rw [div_le_div_iff₀ (by positivity) hP0]; linarith only [hP0]
    have h12P' : 1 / (2 * P) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hP12]
    have hsub_bar : Icc a₀ b₀ ⊆ Icc (x_h - 1 / P) (9 / 4) := fun t ht =>
      ⟨by dsimp only [a₀] at ht; linarith only [ht.1, h12P],
       by dsimp only [b₀] at ht; linarith only [ht.2, hxh_74, h12P]⟩
    have hsub_s3 : Icc a₀ b₀ ⊆ Icc s 3 := fun t ht =>
      ⟨by have := (hsub_bar ht).1; linarith only [this, hs_xh],
       by have := (hsub_bar ht).2; linarith only [this]⟩
    have hsub_pos : ∀ t ∈ Icc a₀ b₀, 0 < t := fun t ht => by linarith only [hs1, (hsub_s3 ht).1]
    have hu_b : ∀ t ∈ Icc a₀ b₀, ‖u t‖ ≤ M_bar * P ^ (-H - 2) := fun t ht => hbar_sub t (hsub_bar ht)
    have hu''_b : ∀ t ∈ Icc a₀ b₀, ‖u'' t‖ ≤ 6 * a * ‖u' t‖ + 12 * M_hd * P ^ (-H) := fun t ht => by
      have ht_s3 := hsub_s3 ht
      have ht0 : 0 ≤ t := (hsub_pos t ht).le
      have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        exact (inv_le_comm₀ hν0 (by norm_num)).mpr (by linarith only [hν1])
      have ht1 : ‖((a * t : ℝ) : ℂ) * u' t‖ ≤ 3 * a * ‖u' t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le ht0)]
        have h3a : a * t ≤ 3 * a := by nlinarith only [ht_s3.2, ha]
        exact mul_le_mul_of_nonneg_right h3a (norm_nonneg (u' t))
      have ht2 : ‖(z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t‖ ≤ 5 * M_bar * P ^ (-H) := by
        rw [norm_mul]
        have hc : ‖z - (Pr.μ : ℂ) + (Pr.E t : ℂ)‖ ≤ 5 * P ^ 2 := by
          have htri : ‖z - (Pr.μ : ℂ) + (Pr.E t : ℂ)‖ ≤ ‖z‖ + ‖(Pr.μ : ℂ)‖ + ‖(Pr.E t : ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hμ0, abs_of_nonneg (Pr.hE0 t)] at htri
          nlinarith only [htri, hzP, hμ1, (hE_s3 t ht_s3).2, hP12]
        have hPpow : P ^ 2 * P ^ (-H - 2) = P ^ (-H) := by
          rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
        calc ‖z - (Pr.μ : ℂ) + (Pr.E t : ℂ)‖ * ‖u t‖
            ≤ (5 * P ^ 2) * (M_bar * P ^ (-H - 2)) := mul_le_mul hc (hu_b t ht) (norm_nonneg _) (by positivity)
          _ = 5 * M_bar * (P ^ 2 * P ^ (-H - 2)) := by ring
          _ = 5 * M_bar * P ^ (-H) := by rw [hPpow]
      have ht3 : ‖(Pr.F t : ℂ) * v t‖ ≤ M_c * P ^ (-H) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 t)]
        have he1 : Real.exp (-((1 / 100 : ℝ) * P * (t - s))) ≤ P ^ (-H - 20) :=
          (Real.exp_le_exp.mpr (by nlinarith only [hP0, (hsub_bar ht).1])).trans hexp_xh
        have hP11 : P ^ 11 * P ^ (-H - 20) ≤ P ^ (-H) := by
          rw [← Real.rpow_natCast P 11, ← Real.rpow_add hP0]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
        calc Pr.F t * ‖v t‖
            ≤ (P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (t - s)))) * (M_c * P ^ 8) :=
              mul_le_mul (hF_s3 t ht_s3) (hcoarse t ⟨ht0, ht_s3.2⟩).2 (norm_nonneg _) (by positivity)
          _ ≤ (P ^ 3 * P ^ (-H - 20)) * (M_c * P ^ 8) := by gcongr
          _ = M_c * (P ^ 11 * P ^ (-H - 20)) := by ring
          _ ≤ M_c * P ^ (-H) := mul_le_mul_of_nonneg_left hP11 hMc0
      have ht4 : ‖gu t‖ ≤ (4 : ℝ) ^ J * N_g * P ^ (-H) :=
        (hgu_tail t ht_s3.1).trans (by
          have h1t : (1 + t) ^ J ≤ (4 : ℝ) ^ J := Real.rpow_le_rpow (by linarith only [ht0]) (by linarith only [ht_s3.2]) hJ0
          calc N_g * P ^ (-H) * (1 + t) ^ J ≤ N_g * P ^ (-H) * (4 : ℝ) ^ J := mul_le_mul_of_nonneg_left h1t (by positivity)
            _ = (4 : ℝ) ^ J * N_g * P ^ (-H) := by ring)
      have htri : ‖((a * t : ℝ) : ℂ) * u' t + (z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t +
          (Pr.F t : ℂ) * v t - gu t‖ ≤
          3 * a * ‖u' t‖ + 6 * M_hd * P ^ (-H) := by
        have h0 : ‖((a * t : ℝ) : ℂ) * u' t + (z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t +
            (Pr.F t : ℂ) * v t - gu t‖ ≤
            ‖((a * t : ℝ) : ℂ) * u' t‖ + ‖(z - (Pr.μ : ℂ) + (Pr.E t : ℂ)) * u t‖ +
              ‖(Pr.F t : ℂ) * v t‖ + ‖gu t‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        have hPH : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP0.le _
        have hsum : 5 * M_bar + M_c + (4 : ℝ) ^ J * N_g ≤ 6 * M_hd := by
          dsimp only [M_hd]; linarith only [hMbar0, hMc0, mul_nonneg h4J0 hNg0]
        calc _ ≤ 3 * a * ‖u' t‖ + 5 * M_bar * P ^ (-H) + M_c * P ^ (-H) + (4 : ℝ) ^ J * N_g * P ^ (-H) := by
              linarith only [h0, ht1, ht2, ht3, ht4]
          _ = 3 * a * ‖u' t‖ + (5 * M_bar + M_c + (4 : ℝ) ^ J * N_g) * P ^ (-H) := by ring
          _ ≤ 3 * a * ‖u' t‖ + (6 * M_hd) * P ^ (-H) := by gcongr
          _ = _ := by ring
      dsimp only [u'']; rw [norm_mul]
      calc ‖(ν : ℂ)⁻¹‖ * _ ≤ 2 * (3 * a * ‖u' t‖ + 6 * M_hd * P ^ (-H)) :=
            mul_le_mul hνi htri (norm_nonneg _) zero_le_two
        _ = 6 * a * ‖u' t‖ + 12 * M_hd * P ^ (-H) := by ring
    have hsm : 6 * a * (b₀ - a₀) ≤ 1 / 2 := by
      rw [hlen, mul_one_div, div_le_iff₀ hP0]; linarith only [haP, hP0]
    have hu''c : ContinuousOn u'' (Icc a₀ b₀) := by
      have hsub0 : Icc a₀ b₀ ⊆ Ici 0 := fun t ht => (hsub_pos t ht).le
      have hcu : ContinuousOn u (Icc a₀ b₀) :=
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).1⟩)).1.mono hsub0
      have hcu' : ContinuousOn u' (Icc a₀ b₀) := fun t ht => (hu'_d t (hsub_pos t ht)).continuousAt.continuousWithinAt
      have hcv : ContinuousOn v (Icc a₀ b₀) :=
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).1.mono hsub0
      have hcE : ContinuousOn (fun t : ℝ => (Pr.E t : ℂ)) (Icc a₀ b₀) :=
        (Complex.continuous_ofReal.comp hEc).continuousOn
      have hcF : ContinuousOn (fun t : ℝ => (Pr.F t : ℂ)) (Icc a₀ b₀) :=
        (Complex.continuous_ofReal.comp hFc).continuousOn
      have hcax : ContinuousOn (fun t : ℝ => ((a * t : ℝ) : ℂ)) (Icc a₀ b₀) := by fun_prop
      dsimp only [u'']
      exact continuousOn_const.mul
        (((hcax.mul hcu').add (((continuousOn_const (c := z - (Pr.μ : ℂ))).add hcE).mul hcu)).add
          (hcF.mul hcv) |>.sub (hguc.mono hsub0))
    have hder := ode_deriv_bound_on_interval hab (by positivity) (by positivity) (by positivity) hsm
      (fun t ht => hu_d t (hsub_pos t ht)) (fun t ht => hu'_d t (hsub_pos t ht)) hu''c hu_b hu''_b
      x_h ⟨by dsimp only [a₀]; linarith only [show (0 : ℝ) < 1 / (2 * P) by positivity],
        by dsimp only [b₀]; linarith only [show (0 : ℝ) < 1 / (2 * P) by positivity]⟩
    have hP1 : P ^ (-H - 2) * P = P ^ (-H - 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one P]
      rw [← Real.rpow_add hP0]; congr 1; ring
    have hP2 : P ^ (-H) / P = P ^ (-H - 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one P]
      rw [← Real.rpow_sub hP0]
    have hdu : ‖u' x_h‖ ≤ 59 * M_hd * P ^ (-H - 1) := by
      rw [hlen] at hder
      have h1 : 4 / (1 / P) * (M_bar * P ^ (-H - 2)) = 4 * M_bar * P ^ (-H - 1) := by
        calc 4 / (1 / P) * (M_bar * P ^ (-H - 2))
            = 4 * M_bar * (P ^ (-H - 2) * P) := by field_simp [hP0.ne']
          _ = 4 * M_bar * P ^ (-H - 1) := by rw [hP1]
      have h2 : 2 * (1 / P) * (12 * M_hd * P ^ (-H)) = 24 * M_hd * P ^ (-H - 1) := by
        calc 2 * (1 / P) * (12 * M_hd * P ^ (-H)) = 24 * M_hd * (P ^ (-H) / P) := by ring
          _ = 24 * M_hd * P ^ (-H - 1) := by rw [hP2]
      rw [h1, h2] at hder
      have hPH1 : 0 ≤ P ^ (-H - 1) := Real.rpow_nonneg hP0.le _
      nlinarith only [hder, hMbar_hd, hMhd0, hPH1]
    have hu_xh := hbar_sub x_h ⟨by linarith only [h1P], by linarith only [hxh_74, h1P]⟩
    have hPinv : P⁻¹ * P ^ (-H - 1) = P ^ (-H - 2) := by
      rw [← Real.rpow_neg_one P, ← Real.rpow_add hP0]; congr 1; ring
    have h2 : P⁻¹ * ‖u' x_h‖ ≤ 59 * M_hd * P ^ (-H - 2) := by
      calc P⁻¹ * ‖u' x_h‖ ≤ P⁻¹ * (59 * M_hd * P ^ (-H - 1)) :=
            mul_le_mul_of_nonneg_left hdu (inv_nonneg.mpr hP0.le)
        _ = 59 * M_hd * (P⁻¹ * P ^ (-H - 1)) := by ring
        _ = 59 * M_hd * P ^ (-H - 2) := by rw [hPinv]
    have hPH2 : 0 ≤ P ^ (-H - 2) := Real.rpow_nonneg hP0.le _
    nlinarith only [hu_xh, h2, hMbar_hd, hPH2]
  -- Part 3: Rotated sector remote tail via `cutoff_energy_sector` with `ρ = remoteChi`!
  have hrem_fin : ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u x‖ ^ 2 ≤
      (2300 * M_bar ^ 2 + 250 * C_J * N_g ^ 2 + 250 * M_ord ^ 2) * P ^ (-(2 * H)) := by
    let U1 : ouDomain ha := ⟨(U : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp U.2).1⟩
    let F_lp : 𝓗 := g.1 + Pr.Bm.op (U : 𝓗 × 𝓗).2
    have hU1_eq : z • (U1 : 𝓗) - commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound U1 = F_lp := by
      have h1 := congrArg Prod.fst hU
      simp only [coupledOp, blockOp, couplingOp_apply, Prod.smul_fst, Prod.fst_sub, Prod.fst_add] at h1
      dsimp only [F_lp, U1]; rw [← h1]; abel
    have hρc : Continuous remoteChi :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_remoteChi x).continuousAt
    have hρ'c : Continuous remoteChi' :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_remoteChi' x).continuousAt
    have hρb : ∀ x, |remoteChi x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (remoteChi_bounds x).1]; exact (remoteChi_bounds x).2.1
    have hsec_c := cutoff_energy_sector Pr ha hν1 hν2.le (by linarith only [hμ1, ha1])
      hzsec hz10a U1 hU1_eq hasDerivAt_remoteChi hρ'c
      (fun x => (remoteChi_bounds x).1) (fun x => (remoteChi_bounds x).2.1)
      (by norm_num : (0 : ℝ) ≤ 8) (fun x => (remoteChi_bounds x).2.2.1)
    -- Lower bound LHS by `∫_{x > 2} E(x) ouW a x ‖u x‖²`
    have hlhs_le : ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u x‖ ^ 2 ≤
        ∫ x, Pr.E x * ‖(remoteChi x : ℂ) * u x‖ ^ 2 ∂(ouMeasure a) := by
      rw [integral_ouMeasure_real]
      have hI_all : IntegrableOn (fun x => ouW a x * (Pr.E x * ‖(remoteChi x : ℂ) * u x‖ ^ 2)) (Ioi 0) := by
        have hw_mem := ((nice_ouRep ha U1).mul_weight hasDerivAt_remoteChi hρ'c hρb
          (fun x => (remoteChi_bounds x).2.2.1)).memL
        have hI' : IntegrableOn (fun x => (Pr.Vm.K + Pr.μ) * (ouW a x * ‖(remoteChi x : ℂ) * u x‖ ^ 2)) (Ioi 0) :=
          (integrableOn_sq_of_memLp ha hw_mem).const_mul (Pr.Vm.K + Pr.μ)
        refine hI'.mono'
          (((continuous_ouW a).continuousOn.mul (hEc.continuousOn.mul
            (((Complex.continuous_ofReal.comp hρc).continuousOn.mul
              ((ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)).1.mono Ioi_subset_Ici_self)).norm.pow 2))).aestronglyMeasurable
            measurableSet_Ioi)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos a x).le (mul_nonneg (Pr.hE0 x) (sq_nonneg _)))]
            have hEK : Pr.E x ≤ Pr.Vm.K + Pr.μ := by
              have h1 := (abs_le.mp (Pr.Vm.bound x)).1
              have h2 : Pr.Vm.f x = Pr.μ - Pr.E x := rfl
              linarith only [h1, h2]
            have hnn : 0 ≤ ouW a x * ‖(remoteChi x : ℂ) * u x‖ ^ 2 :=
              mul_nonneg (ouW_pos a x).le (sq_nonneg _)
            calc ouW a x * (Pr.E x * ‖(remoteChi x : ℂ) * u x‖ ^ 2)
                = Pr.E x * (ouW a x * ‖(remoteChi x : ℂ) * u x‖ ^ 2) := by ring
              _ ≤ (Pr.Vm.K + Pr.μ) * (ouW a x * ‖(remoteChi x : ℂ) * u x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hEK hnn))
      calc ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖u x‖ ^ 2
          = ∫ x in Ioi (2 : ℝ), ouW a x * (Pr.E x * ‖(remoteChi x : ℂ) * u x‖ ^ 2) :=
            setIntegral_congr_fun measurableSet_Ioi fun x hx => by
              rw [(remoteChi_eq_one (mem_Ioi.mp hx).le), Complex.ofReal_one, one_mul]; ring
        _ ≤ ∫ x in Ioi (0 : ℝ), ouW a x * (Pr.E x * ‖(remoteChi x : ℂ) * u x‖ ^ 2) :=
            setIntegral_mono_set hI_all
              (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (mul_nonneg (Pr.hE0 x) (sq_nonneg _)))
              (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
    -- Bound `∫ |remoteChi' x|² ‖u x‖² ∂(ouMeasure a) ≤ 16 * M_bar² * P ^ (-(2 * H))`
    have hcomm_bd : ∫ x, |remoteChi' x| ^ 2 * ‖u x‖ ^ 2 ∂(ouMeasure a) ≤
        16 * M_bar ^ 2 * P ^ (-(2 * H)) := by
      rw [integral_ouMeasure_real]
      have hsupp : EqOn (fun x => ouW a x * (|remoteChi' x| ^ 2 * ‖u x‖ ^ 2))
          (Set.indicator (Ioc (7 / 4) 2) (fun x => ouW a x * (|remoteChi' x| ^ 2 * ‖u x‖ ^ 2))) (Ioi 0) := by
        intro x _
        by_cases hx : x ∈ Ioc (7 / 4 : ℝ) 2
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have h0 : remoteChi' x = 0 := by
            rcases le_or_gt x (7 / 4) with h1 | h1
            · exact remoteChi'_eq_zero_of_le h1
            · exact remoteChi'_eq_zero_of_ge (by by_contra hlt; push Not at hlt; exact hx ⟨h1, hlt.le⟩)
          dsimp only; rw [h0, abs_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hsupp,
        setIntegral_indicator measurableSet_Ioc,
        show Ioi (0 : ℝ) ∩ Ioc (7 / 4 : ℝ) 2 = Ioc (7 / 4 : ℝ) 2 by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
          · exact fun h => h.2
          · exact fun h => ⟨by linarith only [h.1], h⟩]
      have hpt : ∀ x ∈ Ioc (7 / 4 : ℝ) 2,
          ouW a x * (|remoteChi' x| ^ 2 * ‖u x‖ ^ 2) ≤ 64 * M_bar ^ 2 * P ^ (-(2 * H)) := fun x hx => by
        have hou1 : ouW a x ≤ 1 := by unfold ouW; rw [Real.exp_le_one_iff]; nlinarith only [ha, sq_nonneg x]
        have hbu : ‖u x‖ ≤ M_bar * P ^ (-H - 2) := hbar_sub x ⟨by linarith only [hxh_74, h1P, hx.1], by linarith only [hx.2]⟩
        have hPsq : (P ^ (-H - 2)) ^ 2 ≤ P ^ (-(2 * H)) := by
          rw [← Real.rpow_mul_natCast hP0.le]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
        have h1 : |remoteChi' x| ^ 2 ≤ 64 := by
          have := (remoteChi_bounds x).2.2.1; nlinarith only [this, abs_nonneg (remoteChi' x)]
        calc ouW a x * (|remoteChi' x| ^ 2 * ‖u x‖ ^ 2)
            ≤ 1 * (64 * (M_bar * P ^ (-H - 2)) ^ 2) := by
              gcongr
          _ = 64 * M_bar ^ 2 * (P ^ (-H - 2)) ^ 2 := by ring
          _ ≤ 64 * M_bar ^ 2 * P ^ (-(2 * H)) := by gcongr
      have hIc : IntegrableOn (fun x => ouW a x * (|remoteChi' x| ^ 2 * ‖u x‖ ^ 2)) (Ioc (7 / 4) 2) :=
        ((continuous_ouW a).continuousOn.mul
          ((hρ'c.abs.pow 2).continuousOn.mul
            (((ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)).1.mono
              (fun x hx => show (0 : ℝ) ≤ x by linarith only [hx.1])).norm.pow 2))).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      calc ∫ x in Ioc (7 / 4 : ℝ) 2, ouW a x * (|remoteChi' x| ^ 2 * ‖u x‖ ^ 2)
          ≤ ∫ _ in Ioc (7 / 4 : ℝ) 2, (64 * M_bar ^ 2 * P ^ (-(2 * H))) :=
            setIntegral_mono_on hIc (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt
        _ = (2 - 7 / 4 : ℝ) * (64 * M_bar ^ 2 * P ^ (-(2 * H))) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
        _ = 16 * M_bar ^ 2 * P ^ (-(2 * H)) := by ring
    -- Bound `‖mulOp remoteChi F_lp‖² ≤ (2 C_J N_g² + 2 M_ord²) * P ^ (-(2 * H))`
    have hpoly := integrableOn_poly_ouW (a := a) (J := J) ha1 hJ0
    have hρF_bd : ‖mulOp remoteChi hρc.measurable zero_le_one hρb F_lp‖ ^ 2 ≤
        (2 * C_J * N_g ^ 2 + 2 * M_ord ^ 2) * P ^ (-(2 * H)) := by
      rw [norm_sq_eq_re_inner_L2, L2.inner_def, integral_complex_re (L2.integrable_inner _ _), integral_ouMeasure_real]
      have hFae : (mulOp remoteChi hρc.measurable zero_le_one hρb F_lp : ℝ → ℂ) =ᵐ[ouMeasure a]
          fun x => (remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x) := by
        filter_upwards [mulOp_ae remoteChi hρc.measurable zero_le_one hρb F_lp,
          Lp.coeFn_add g.1 (Pr.Bm.op (U : 𝓗 × 𝓗).2), hgu_ae,
          Pr.Bm.op_ae (U : 𝓗 × 𝓗).2,
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).2.1]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
        have hBm : Pr.Bm.f x = -Pr.F x := rfl
        rw [hBm]; dsimp only [v]; push_cast; ring
      have hcongr : ∫ x in Ioi (0 : ℝ), ouW a x *
            (inner ℂ ((mulOp remoteChi hρc.measurable zero_le_one hρb F_lp : ℝ → ℂ) x)
              ((mulOp remoteChi hρc.measurable zero_le_one hρb F_lp : ℝ → ℂ) x)).re =
          ∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2 := by
        have h0 : ∫ x in Ioi (0 : ℝ), ouW a x *
              (inner ℂ ((mulOp remoteChi hρc.measurable zero_le_one hρb F_lp : ℝ → ℂ) x)
                ((mulOp remoteChi hρc.measurable zero_le_one hρb F_lp : ℝ → ℂ) x)).re =
            ∫ x in Ioi (0 : ℝ), ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(ouMeasure_ac a).ae_le hFae] with x hx
          rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [h0]
        have hsupp : EqOn (fun x => ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2)
            (Set.indicator (Ioi (7 / 4)) (fun x => ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2))
            (Ioi 0) := by
          intro x _
          by_cases hx : 7 / 4 < x
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]
            dsimp only
            rw [remoteChi_eq_zero (le_of_not_gt hx), Complex.ofReal_zero,
              zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioi,
          show Ioi (0 : ℝ) ∩ Ioi (7 / 4 : ℝ) = Ioi (7 / 4 : ℝ) by
            ext x; simp only [mem_inter_iff, mem_Ioi]; constructor
            · exact fun h => h.2
            · exact fun h => ⟨by linarith only [h], h⟩]
      rw [hcongr]
      have hv_all : IntegrableOn (fun x => ouW a x * ‖v x‖ ^ 2) (Ioi 0) :=
        integrableOn_sq_of_memLp ha
          ((Lp.memLp (U : 𝓗 × 𝓗).2).ae_eq
            (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).2.1)
      have hD1 : IntegrableOn (fun x => 2 * N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J))) (Ioi (7 / 4)) :=
        (hpoly.1.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _
      have hD2 : IntegrableOn (fun x => 2 * P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2)) (Ioi (7 / 4)) :=
        (hv_all.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _
      have hpt : ∀ x ∈ Ioi (7 / 4 : ℝ),
          ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2 ≤
            2 * N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J)) +
              2 * P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2) := fun x hx => by
        have hx74 : 7 / 4 < x := mem_Ioi.mp hx
        have h1 : ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2 ≤
            2 * ‖gu x‖ ^ 2 + 2 * (Pr.F x * ‖v x‖) ^ 2 := by
          have ha1 : ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ≤ ‖gu x‖ + Pr.F x * ‖v x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (remoteChi_bounds x).1]
            calc remoteChi x * ‖gu x - (Pr.F x : ℂ) * v x‖
                ≤ 1 * ‖gu x - (Pr.F x : ℂ) * v x‖ := mul_le_mul_of_nonneg_right (remoteChi_bounds x).2.1 (norm_nonneg _)
              _ ≤ ‖gu x‖ + ‖(Pr.F x : ℂ) * v x‖ := by rw [one_mul]; exact norm_sub_le _ _
              _ = ‖gu x‖ + Pr.F x * ‖v x‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 x)]
          nlinarith only [ha1, sq_nonneg (‖gu x‖ - Pr.F x * ‖v x‖), norm_nonneg ((remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x))]
        have hgu2 : ‖gu x‖ ^ 2 ≤ N_g ^ 2 * P ^ (-(2 * H)) * (1 + x) ^ (2 * J) := by
          have hb := pow_le_pow_left₀ (norm_nonneg _) (hgu_tail x (by linarith only [hs_xh, hxh_74, h1P, hx74])) 2
          have hP2H : (P ^ (-H)) ^ 2 = P ^ (-(2 * H)) := by rw [← Real.rpow_mul_natCast hP0.le]; congr 1; ring
          have h1x2J : ((1 + x) ^ J) ^ 2 = (1 + x) ^ (2 * J) := by
            rw [← Real.rpow_mul_natCast (by linarith only [hx74])]; congr 1; ring
          calc ‖gu x‖ ^ 2 ≤ (N_g * P ^ (-H) * (1 + x) ^ J) ^ 2 := hb
            _ = N_g ^ 2 * (P ^ (-H)) ^ 2 * ((1 + x) ^ J) ^ 2 := by ring
            _ = N_g ^ 2 * P ^ (-(2 * H)) * (1 + x) ^ (2 * J) := by rw [hP2H, h1x2J]
        have hFv2 : (Pr.F x * ‖v x‖) ^ 2 ≤ P ^ (-(2 * H)) * ‖v x‖ ^ 2 := by
          have hF2 : Pr.F x ^ 2 ≤ P ^ (-(2 * H)) := by
            have h0 := pow_le_pow_left₀ (Pr.hF0 x) (hF_74 x hx74.le) 2
            rw [← Real.rpow_mul_natCast hP0.le] at h0
            exact h0.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith))
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hF2 (sq_nonneg _)
        have hm0 := (ouW_pos a x).le
        have hstep := mul_le_mul_of_nonneg_left (h1.trans (add_le_add
          (mul_le_mul_of_nonneg_left hgu2 zero_le_two) (mul_le_mul_of_nonneg_left hFv2 zero_le_two))) hm0
        linarith only [hstep,
          show ouW a x * (2 * (N_g ^ 2 * P ^ (-(2 * H)) * (1 + x) ^ (2 * J)) + 2 * (P ^ (-(2 * H)) * ‖v x‖ ^ 2)) =
            2 * N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J)) +
              2 * P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2) by ring]
      have hmeas : AEStronglyMeasurable
          (fun x => ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2)
          (volume.restrict (Ioi (7 / 4))) := by
        have hsub0 : Ioi (7 / 4 : ℝ) ⊆ Ici 0 := fun x hx => show (0 : ℝ) ≤ x by linarith only [mem_Ioi.mp hx]
        have hcv : ContinuousOn v (Ioi (7 / 4)) :=
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)).1.mono hsub0
        exact ((continuous_ouW a).continuousOn.mul
          (((Complex.continuous_ofReal.comp hρc).continuousOn.mul
            ((hguc.mono hsub0).sub ((Complex.continuous_ofReal.comp hFc).continuousOn.mul hcv))).norm.pow 2)).aestronglyMeasurable
          measurableSet_Ioi
      have hD_sum : IntegrableOn (fun x => 2 * N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J)) +
          2 * P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2)) (Ioi (7 / 4)) := hD1.add hD2
      have hI_lhs : IntegrableOn (fun x => ouW a x * ‖(remoteChi x : ℂ) * (gu x - (Pr.F x : ℂ) * v x)‖ ^ 2)
          (Ioi (7 / 4)) :=
        hD_sum.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos a x).le (sq_nonneg _))]; exact hpt x hx))
      have hmono := (setIntegral_mono_on hI_lhs hD_sum measurableSet_Ioi hpt).trans_eq (integral_add hD1 hD2)
      have hb1 : ∫ x in Ioi (7 / 4 : ℝ), 2 * N_g ^ 2 * P ^ (-(2 * H)) * (ouW a x * (1 + x) ^ (2 * J)) ≤
          2 * C_J * N_g ^ 2 * P ^ (-(2 * H)) := by
        rw [integral_const_mul]
        have hsub : ∫ x in Ioi (7 / 4 : ℝ), ouW a x * (1 + x) ^ (2 * J) ≤ C_J :=
          (setIntegral_mono_set hpoly.1
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
              mul_nonneg (ouW_pos a x).le (Real.rpow_nonneg (by linarith only [mem_Ioi.mp hx]) _)))
            (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))).trans hpoly.2
        calc _ ≤ 2 * N_g ^ 2 * P ^ (-(2 * H)) * C_J := mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = 2 * C_J * N_g ^ 2 * P ^ (-(2 * H)) := by ring
      have hb2 : ∫ x in Ioi (7 / 4 : ℝ), 2 * P ^ (-(2 * H)) * (ouW a x * ‖v x‖ ^ 2) ≤
          2 * M_ord ^ 2 * P ^ (-(2 * H)) := by
        rw [integral_const_mul]
        have hsub : ∫ x in Ioi (7 / 4 : ℝ), ouW a x * ‖v x‖ ^ 2 ≤ M_ord ^ 2 := by
          have h1 := setIntegral_mono_set hv_all
            (ae_of_all _ fun x => mul_nonneg (ouW_pos a x).le (sq_nonneg _))
            (Eventually.of_forall (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 4)))
          rw [← integral_ouMeasure_real,
            ← norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp U.2).2⟩)] at h1
          exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hU2n 2)
        calc _ ≤ 2 * P ^ (-(2 * H)) * M_ord ^ 2 := mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = 2 * M_ord ^ 2 * P ^ (-(2 * H)) := by ring
      linarith only [hmono, hb1, hb2]
    -- Combine `hlhs_le`, `hsec_c`, `hcomm_bd`, `hρF_bd` using `1024 / ‖z‖ ≤ 1024 / 10 ≤ 125`
    have hz10 : 10 ≤ ‖z‖ := by linarith only [hz10a, ha1]
    have h1024_le : 1024 / ‖z‖ ≤ 125 := by rw [div_le_iff₀ (by positivity)]; linarith only [hz10]
    have hnn_int : 0 ≤ (‖z‖ / 32) * (∫ x, ‖(remoteChi x : ℂ) * u x‖ ^ 2 ∂(ouMeasure a)) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have hterm1 : 1024 / ‖z‖ * ‖mulOp remoteChi hρc.measurable zero_le_one hρb F_lp‖ ^ 2 ≤
        (250 * C_J * N_g ^ 2 + 250 * M_ord ^ 2) * P ^ (-(2 * H)) := by
      calc _ ≤ 125 * ((2 * C_J * N_g ^ 2 + 2 * M_ord ^ 2) * P ^ (-(2 * H))) :=
            mul_le_mul h1024_le hρF_bd (sq_nonneg _) (by norm_num)
        _ = (250 * C_J * N_g ^ 2 + 250 * M_ord ^ 2) * P ^ (-(2 * H)) := by ring
    have hterm2 : 140 * (∫ x, |remoteChi' x| ^ 2 * ‖u x‖ ^ 2 ∂(ouMeasure a)) ≤
        2300 * M_bar ^ 2 * P ^ (-(2 * H)) := by
      have h0 : 0 ≤ M_bar ^ 2 * P ^ (-(2 * H)) := by positivity
      calc _ ≤ 140 * (16 * M_bar ^ 2 * P ^ (-(2 * H))) := mul_le_mul_of_nonneg_left hcomm_bd (by norm_num)
        _ ≤ 2300 * M_bar ^ 2 * P ^ (-(2 * H)) := by linarith only [h0]
    linarith only [hlhs_le, hsec_c, hnn_int, hterm1, hterm2]
  exact ⟨hbar_sub, htrace_xh, hrem_fin⟩

end PreInterStep2Sector

/-! ### Section 4: Hot adjoining interval extension & ambient column gain on the sector -/

section HotAdjAndAmbientCol

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Explicit `C¹` bump `hotBump xL xR`: rises via `quinticStep` from `0` to `1` on `[xL, xR]`
and falls via `1 - quinticStep` from `1` to `0` on `[3/2, 2]`, equal to `1` on `[xR, 3/2]`,
and supported in `[xL, 2]`. -/
noncomputable def hotBump (xL xR x : ℝ) : ℝ :=
  quinticStep ((x - xL) / (xR - xL)) * (1 - quinticStep (2 * (x - 3 / 2)))

noncomputable def hotBump' (xL xR x : ℝ) : ℝ :=
  (xR - xL)⁻¹ * quinticStep' ((x - xL) / (xR - xL)) * (1 - quinticStep (2 * (x - 3 / 2))) +
    quinticStep ((x - xL) / (xR - xL)) * (-(2 * quinticStep' (2 * (x - 3 / 2))))

private lemma quinticStep_bounds (t : ℝ) : 0 ≤ quinticStep t ∧ quinticStep t ≤ 1 := by
  unfold quinticStep
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    have ht0 : 0 ≤ t := h0.le
    have ht1 : 0 ≤ 1 - t := by linarith only [h1]
    have hlow : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (6 * (1 - t) ^ 2 + 3 * (1 - t) + 1) := by ring
    have hhi : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) = (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
    refine ⟨by rw [hlow]; positivity, by linarith only [hhi, show 0 ≤ (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) by positivity]⟩

private lemma quinticStep_eq_zero {t : ℝ} (ht : t ≤ 0) : quinticStep t = 0 := by
  unfold quinticStep; simp [ht]

private lemma quinticStep_eq_one {t : ℝ} (ht : 1 ≤ t) : quinticStep t = 1 := by
  unfold quinticStep; simp [show ¬ t ≤ 0 by linarith only [ht], ht]

private lemma quinticStep'_bounds (t : ℝ) : 0 ≤ quinticStep' t ∧ |quinticStep' t| ≤ 2 := by
  unfold quinticStep'
  split_ifs with h0 h1
  · simp
  · simp
  · push Not at h0 h1
    have hfac : 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 = 30 * (t * (1 - t)) ^ 2 := by ring
    have hnn : 0 ≤ 30 * (t * (1 - t)) ^ 2 := by positivity
    have hmax : t * (1 - t) ≤ 1 / 4 := by nlinarith only [sq_nonneg (t - 1 / 2)]
    have hprod0 : 0 ≤ t * (1 - t) := mul_nonneg h0.le (by linarith only [h1])
    have hle : 30 * (t * (1 - t)) ^ 2 ≤ 2 := by nlinarith only [hmax, hprod0]
    rw [hfac, abs_of_nonneg hnn]
    exact ⟨hnn, hle⟩

private lemma quinticStep'_eq_zero_left {t : ℝ} (ht : t ≤ 0) : quinticStep' t = 0 := by
  unfold quinticStep'; simp [ht]

private lemma quinticStep'_eq_zero_right {t : ℝ} (ht : 1 ≤ t) : quinticStep' t = 0 := by
  unfold quinticStep'; simp [show ¬ t ≤ 0 by linarith only [ht], ht]

lemma hasDerivAt_hotBump {xL xR : ℝ} (x : ℝ) :
    HasDerivAt (hotBump xL xR) (hotBump' xL xR x) x := by
  have h1 : HasDerivAt (fun t => (t - xL) / (xR - xL)) (xR - xL)⁻¹ x := by
    have := ((hasDerivAt_id x).sub_const xL).div_const (xR - xL)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => quinticStep ((t - xL) / (xR - xL)))
      ((xR - xL)⁻¹ * quinticStep' ((x - xL) / (xR - xL))) x :=
    ((hasDerivAt_quinticStep _).comp x h1).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t => 2 * (t - 3 / 2)) 2 x := by
    have := ((hasDerivAt_id x).sub_const (3 / 2 : ℝ)).const_mul 2
    exact this.congr_deriv (by ring)
  have h4 : HasDerivAt (fun t => 1 - quinticStep (2 * (t - 3 / 2)))
      (-(2 * quinticStep' (2 * (x - 3 / 2)))) x := by
    have := ((hasDerivAt_quinticStep _).comp x h3).const_sub 1
    exact this.congr_deriv (by ring)
  exact (h2.mul h4).congr_deriv (by unfold hotBump'; ring)

lemma continuous_hotBump' {xL xR : ℝ} : Continuous (hotBump' xL xR) := by
  have hq : Continuous quinticStep :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_quinticStep t).continuousAt
  have hq' : Continuous quinticStep' :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_quinticStep' t).continuousAt
  unfold hotBump'; fun_prop

lemma hotBump_props {xL xR : ℝ} (hLR : xL < xR) (_hR32 : xR ≤ 3 / 2) (x : ℝ) :
    0 ≤ hotBump xL xR x ∧ hotBump xL xR x ≤ 1 ∧
    |hotBump' xL xR x| ≤ 2 * (xR - xL)⁻¹ + 4 ∧
    (x ≤ xL ∨ 2 ≤ x → hotBump xL xR x = 0) ∧
    (x ∈ Icc xR (3 / 2) → hotBump xL xR x = 1) ∧
    (x ∉ Ioo xL xR ∧ x ∉ Ioo (3 / 2) 2 → hotBump' xL xR x = 0) := by
  have hq1 := quinticStep_bounds ((x - xL) / (xR - xL))
  have hq2 := quinticStep_bounds (2 * (x - 3 / 2))
  have hq1' := quinticStep'_bounds ((x - xL) / (xR - xL))
  have hq2' := quinticStep'_bounds (2 * (x - 3 / 2))
  have hd : 0 < xR - xL := sub_pos.mpr hLR
  refine ⟨mul_nonneg hq1.1 (by linarith only [hq2.2]),
    by unfold hotBump; nlinarith only [hq1.1, hq1.2, hq2.1, hq2.2], ?_, ?_, ?_, ?_⟩
  · unfold hotBump'
    have htri := abs_add_le ((xR - xL)⁻¹ * quinticStep' ((x - xL) / (xR - xL)) * (1 - quinticStep (2 * (x - 3 / 2))))
      (quinticStep ((x - xL) / (xR - xL)) * -(2 * quinticStep' (2 * (x - 3 / 2))))
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd), abs_of_nonneg (sub_nonneg.mpr hq2.2),
      abs_mul, abs_neg, abs_mul, abs_of_nonneg hq1.1, abs_two] at htri
    have ht1 : (xR - xL)⁻¹ * |quinticStep' ((x - xL) / (xR - xL))| * (1 - quinticStep (2 * (x - 3 / 2))) ≤
        2 * (xR - xL)⁻¹ := by
      have : |quinticStep' ((x - xL) / (xR - xL))| * (1 - quinticStep (2 * (x - 3 / 2))) ≤ 2 * 1 :=
        mul_le_mul hq1'.2 (by linarith only [hq2.1]) (by linarith only [hq2.2]) zero_le_two
      calc _ = (xR - xL)⁻¹ * (|quinticStep' ((x - xL) / (xR - xL))| * (1 - quinticStep (2 * (x - 3 / 2)))) := by ring
        _ ≤ (xR - xL)⁻¹ * (2 * 1) := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hd.le)
        _ = 2 * (xR - xL)⁻¹ := by ring
    have ht2 : quinticStep ((x - xL) / (xR - xL)) * (2 * |quinticStep' (2 * (x - 3 / 2))|) ≤ 4 := by
      have : 2 * |quinticStep' (2 * (x - 3 / 2))| ≤ 4 := by linarith only [hq2'.2]
      nlinarith only [hq1.1, hq1.2, this, abs_nonneg (quinticStep' (2 * (x - 3 / 2)))]
    linarith only [htri, ht1, ht2]
  · rintro (h1 | h2)
    · unfold hotBump
      have : (x - xL) / (xR - xL) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) hd.le
      rw [quinticStep_eq_zero this, zero_mul]
    · unfold hotBump
      rw [quinticStep_eq_one (show 1 ≤ 2 * (x - 3 / 2) by linarith only [h2]), sub_self, mul_zero]
  · intro hx
    unfold hotBump
    have h1 : 1 ≤ (x - xL) / (xR - xL) := (one_le_div hd).mpr (by linarith only [hx.1])
    have h2 : 2 * (x - 3 / 2) ≤ 0 := by linarith only [hx.2]
    rw [quinticStep_eq_one h1, quinticStep_eq_zero h2, sub_zero, mul_one]
  · rintro ⟨h1, h2⟩
    unfold hotBump'
    have hq1z : quinticStep' ((x - xL) / (xR - xL)) = 0 := by
      rcases le_or_gt x xL with h | h
      · exact quinticStep'_eq_zero_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hd.le)
      · have hge : xR ≤ x := by by_contra hlt; push Not at hlt; exact h1 ⟨h, hlt⟩
        exact quinticStep'_eq_zero_right ((one_le_div hd).mpr (by linarith only [hge]))
    have hq2z : quinticStep' (2 * (x - 3 / 2)) = 0 := by
      rcases le_or_gt x (3 / 2) with h | h
      · exact quinticStep'_eq_zero_left (by linarith only [h])
      · have hge : 2 ≤ x := by by_contra hlt; push Not at hlt; exact h2 ⟨h, hlt⟩
        exact quinticStep'_eq_zero_right (by linarith only [hge])
    rw [hq1z, hq2z]; ring

/-- **Hot adjoining interval bound for `u = Φ_z (√r h)`** via `hot_cutoff_energy_real` +
`AgmonScalar.sobolev`: for `xL = x(Z/2) < xR = x(Z) ≤ 3/2`, if `|u| ≤ M_loc * ‖h‖` on `[xL, xR]`,
`‖√E u‖ ≤ M_SE * ‖h‖`, `E ≥ Ps² / 1800` on `[xL, 2]`, `|z.re| + a + 1 ≤ Ps² / 3600`,
`r ≤ Ps^{-20}` on `[xL, 2]`, and `ouW a x ≤ C_w / Ps` on `[xL, xR]`, then for EVERY
`x ∈ Icc xR (3/2)`:
`‖conjRep ha u x‖ ≤ (4 * (M_u / √Ps)) * ‖h‖` (where `M_u` depends ONLY polynomially on `M_loc, M_SE, C_w, a, Z`)!
In particular, on any `[xR, B_hi] ⊆ [xR, 3/2]` where `exp(a x²/4) ≤ C_g √Ps`, `‖ouRep ha u x‖ ≤ 4 C_g M_u ‖h‖`! -/
theorem hot_adj_conjRep_bound (Pr : CoupledProfile) (ha : 0 < a) (_ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) (_hμ1 : Pr.μ ≤ 1)
    {Ps xL xR M_loc M_SE C_w : ℝ} {z : ℂ}
    (hPs16 : 16 ≤ Ps) (haPs : a ≤ Ps ^ 2 / 3600)
    (hxL0 : 0 < xL) (hLR : xL < xR) (hR32 : xR ≤ 3 / 2)
    (_hMloc0 : 0 ≤ M_loc) (_hMSE0 : 0 ≤ M_SE) (hCw0 : 0 ≤ C_w)
    (hz_small : |z.re| + (1 - ν) * a / 2 + Pr.μ ≤ Ps ^ 2 / 3600)
    (hE_hot : ∀ x ∈ Icc xL 2, Ps ^ 2 / 1800 ≤ Pr.E x)
    (hr_hot : ∀ x ∈ Icc xL 2, ν⁻¹ * Pr.F x ≤ Ps ^ (-(20 : ℝ)))
    (hm_tr : ∀ x ∈ Icc xL xR, ouW a x ≤ C_w / Ps)
    (hlen_lo : 1 / Ps ≤ xR - xL)
    (u : ouDomain ha) (h : 𝓗)
    (hu : z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u =
      (Pr.Sr hν0).op h)
    (hloc : ∀ x ∈ Icc xL xR, ‖ouRep ha (u : 𝓗) x‖ ≤ M_loc * ‖h‖)
    (hSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ M_SE * ‖h‖) :
    let K_bump : ℝ := 16 * C_w * M_loc ^ 2 + 28800 * M_SE ^ 2 + 1
    ∀ x ∈ Icc xR (3 / 2),
      ‖conjRep ha (u : 𝓗) x‖ ≤ 20 * Real.sqrt (Real.sqrt (K_bump ^ 2)) / Real.sqrt Ps * ‖h‖ := by
  intro K_bump x hx
  have hPs0 : 0 < Ps := by linarith only [hPs16]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs16]
  have hKb0 : 0 ≤ K_bump := by dsimp only [K_bump]; positivity
  let ρ := hotBump xL xR
  let ρ' := hotBump' xL xR
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_hotBump t).continuousAt
  have hρb : ∀ t, |ρ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hotBump_props hLR hR32 t).1]; exact (hotBump_props hLR hR32 t).2.1
  have hcoer : ∀ t, 0 ≤ t → ρ t ≠ 0 → Ps ^ 2 / 3600 ≤ Pr.E t + z.re - Pr.μ - (1 - ν) * a / 2 := fun t _ hne => by
    have ht : t ∈ Icc xL 2 := by
      by_contra hnot; apply hne; apply (hotBump_props hLR hR32 t).2.2.2.1
      by_contra hor; push Not at hor; exact hnot ⟨hor.1.le, hor.2.le⟩
    have hE := hE_hot t ht
    have hza : -z.re + (1 - ν) * a / 2 + Pr.μ ≤ Ps ^ 2 / 3600 := by
      linarith only [hz_small, neg_le_abs z.re]
    linarith only [hE, hza]
  have hen := hot_cutoff_energy_real Pr ha hν1 hν2 u hu (c_E := Ps ^ 2 / 3600) (by positivity)
    hasDerivAt_hotBump continuous_hotBump'
    (fun t => (hotBump_props hLR hR32 t).1) (fun t => (hotBump_props hLR hR32 t).2.1)
    (by have := sub_pos.mpr hLR; positivity) (fun t => (hotBump_props hLR hR32 t).2.2.1) hcoer
  -- Bound `‖mulOp ρ (Sr h)‖² / (2 * (Ps² / 3600)) ≤ ‖h‖²` using `r ≤ Ps^{-20}`
  have hsrc_bd' : ‖mulOp ρ hρc.measurable zero_le_one hρb ((Pr.Sr hν0).op h)‖ ^ 2 /
      (2 * (Ps ^ 2 / 3600)) ≤ ‖h‖ ^ 2 := by
    have h1 : ‖mulOp ρ hρc.measurable zero_le_one hρb ((Pr.Sr hν0).op h)‖ ^ 2 ≤ Ps ^ (-(20 : ℝ)) * ‖h‖ ^ 2 := by
      rw [norm_sq_eq_re_inner_L2, norm_sq_eq_re_inner_L2, L2.inner_def, L2.inner_def,
        integral_complex_re (L2.integrable_inner _ _), integral_complex_re (L2.integrable_inner _ _), ← integral_const_mul]
      have hI_l : Integrable (fun t => (inner ℂ ((mulOp ρ hρc.measurable zero_le_one hρb ((Pr.Sr hν0).op h) : ℝ → ℂ) t)
          ((mulOp ρ hρc.measurable zero_le_one hρb ((Pr.Sr hν0).op h) : ℝ → ℂ) t)).re) (ouMeasure a) := by
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp (L2.integrable_inner _ _)
      have hI_r : Integrable (fun t => (inner ℂ ((h : ℝ → ℂ) t) ((h : ℝ → ℂ) t)).re) (ouMeasure a) := by
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp (L2.integrable_inner _ _)
      refine integral_mono_ae hI_l (hI_r.const_mul _) ?_
      filter_upwards [mulOp_ae ρ hρc.measurable zero_le_one hρb ((Pr.Sr hν0).op h),
        (Pr.Sr hν0).op_ae h] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply, RCLike.inner_apply, Complex.mul_conj, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re]
      by_cases hρt : ρ t = 0
      · simp only [hρt, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (Real.rpow_nonneg hPs0.le _) (sq_nonneg _)
      · have htI : t ∈ Icc xL 2 := by
          by_contra hnot; apply hρt; apply (hotBump_props hLR hR32 t).2.2.2.1
          by_contra hor; push Not at hor; exact hnot ⟨hor.1.le, hor.2.le⟩
        have hr20 : (Pr.Sr hν0).f t ^ 2 ≤ Ps ^ (-(20 : ℝ)) := by
          show Real.sqrt (ν⁻¹ * Pr.F t) ^ 2 ≤ Ps ^ (-(20 : ℝ))
          rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))]
          exact hr_hot t htI
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hotBump_props hLR hR32 t).1, mul_pow, mul_pow, sq_abs]
        have hρ2 : ρ t ^ 2 ≤ 1 := by nlinarith only [(hotBump_props hLR hR32 t).1, (hotBump_props hLR hR32 t).2.1]
        calc ρ t ^ 2 * ((Pr.Sr hν0).f t ^ 2 * ‖(h : ℝ → ℂ) t‖ ^ 2)
            ≤ 1 * (Ps ^ (-(20 : ℝ)) * ‖(h : ℝ → ℂ) t‖ ^ 2) := by gcongr
          _ = Ps ^ (-(20 : ℝ)) * ‖(h : ℝ → ℂ) t‖ ^ 2 := one_mul _
    have hrat : Ps ^ (-(20 : ℝ)) / (2 * (Ps ^ 2 / 3600)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h16 : (1800 : ℝ) ≤ Ps ^ 22 := by
        calc (1800 : ℝ) ≤ 16 ^ 3 := by norm_num
          _ ≤ Ps ^ 3 := pow_le_pow_left₀ (by norm_num) hPs16 3
          _ ≤ Ps ^ 22 := pow_le_pow_right₀ hPs1 (by norm_num)
      have hP20 : Ps ^ (-(20 : ℝ)) = 1 / Ps ^ 20 := by
        rw [Real.rpow_neg hPs0.le, one_div]; norm_cast
      rw [hP20, div_le_iff₀ (by positivity)]
      nlinarith only [h16, show 2 * (Ps ^ 2 / 3600) * Ps ^ 20 = Ps ^ 22 / 1800 by ring]
    calc _ ≤ (Ps ^ (-(20 : ℝ)) * ‖h‖ ^ 2) / (2 * (Ps ^ 2 / 3600)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (Ps ^ (-(20 : ℝ)) / (2 * (Ps ^ 2 / 3600))) * ‖h‖ ^ 2 := by ring
      _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
      _ = ‖h‖ ^ 2 := one_mul _
  -- Bound `∫ |ρ' t|² ‖u t‖² ∂(ouMeasure a) ≤ (16 C_w M_loc² + 28800 M_SE²) ‖h‖²`
  have hcomm_bd : ∫ t, |ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2 ∂(ouMeasure a) ≤
      (16 * C_w * M_loc ^ 2 + 28800 * M_SE ^ 2) * ‖h‖ ^ 2 := by
    rw [integral_ouMeasure_real]
    have hd : 0 < xR - xL := sub_pos.mpr hLR
    have hsupp : EqOn (fun t => ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2))
        (Set.indicator (Ioo xL xR) (fun t => ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)) +
         Set.indicator (Ioo (3 / 2) 2) (fun t => ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)))
        (Ioi 0) := by
      intro t _
      simp only [Pi.add_apply]
      by_cases h1 : t ∈ Ioo xL xR
      · have h2 : t ∉ Ioo (3 / 2 : ℝ) 2 := fun hm => by linarith only [h1.2, hR32, hm.1]
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      · by_cases h2 : t ∈ Ioo (3 / 2 : ℝ) 2
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
          have hz := (hotBump_props hLR hR32 t).2.2.2.2.2 ⟨h1, h2⟩
          dsimp only [ρ']
          rw [hz, abs_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
    have hI_all : IntegrableOn (fun t => ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)) (Ioi 0) := by
      have hM : MemLp (fun t => (ρ' t : ℂ) * ouRep ha (u : 𝓗) t) 2 (ouMeasure a) :=
        memLp_real_mul continuous_hotBump'.measurable (fun t => (hotBump_props hLR hR32 t).2.2.1) (nice_ouRep ha u).memL
      have hsq := integrableOn_sq_of_memLp ha hM
      refine hsq.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hI1 : IntegrableOn (Set.indicator (Ioo xL xR)
        (fun t => ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2))) (Ioi 0) :=
      hI_all.indicator measurableSet_Ioo
    have hI2 : IntegrableOn (Set.indicator (Ioo (3 / 2) 2)
        (fun t => ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2))) (Ioi 0) :=
      hI_all.indicator measurableSet_Ioo
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp]
    simp only [Pi.add_apply]
    rw [integral_add hI1 hI2,
      setIntegral_indicator measurableSet_Ioo, setIntegral_indicator measurableSet_Ioo,
      show Ioi (0 : ℝ) ∩ Ioo xL xR = Ioo xL xR by
        ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; exact ⟨fun h => h.2, fun h => ⟨hxL0.trans h.1, h⟩⟩,
      show Ioi (0 : ℝ) ∩ Ioo (3 / 2 : ℝ) 2 = Ioo (3 / 2 : ℝ) 2 by
        ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; exact ⟨fun h => h.2, fun h => ⟨by linarith only [h.1], h⟩⟩]
    -- First integral on `Ioo xL xR`: `|ρ'| ≤ 2/(xR-xL)`, `ouW ≤ C_w / Ps`, `|u| ≤ M_loc ‖h‖`, length `xR-xL`
    have hpart1 : ∫ t in Ioo xL xR, ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2) ≤
        16 * C_w * M_loc ^ 2 * ‖h‖ ^ 2 := by
      have hpt : ∀ t ∈ Ioo xL xR, ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2) ≤
          (C_w / Ps) * ((2 * (xR - xL)⁻¹) ^ 2 * (M_loc * ‖h‖) ^ 2) := fun t ht => by
        have hq2z : quinticStep' (2 * (t - 3 / 2)) = 0 := quinticStep'_eq_zero_left (by linarith only [ht.2, hR32])
        have hρ't : |ρ' t| ≤ 2 * (xR - xL)⁻¹ := by
          dsimp only [ρ', hotBump']; rw [hq2z, mul_zero, neg_zero, mul_zero, add_zero,
            abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd),
            abs_of_nonneg (sub_nonneg.mpr (quinticStep_bounds (2 * (t - 3 / 2))).2)]
          have h1 := (quinticStep'_bounds ((t - xL) / (xR - xL))).2
          have h2 : 1 - quinticStep (2 * (t - 3 / 2)) ≤ 1 := by linarith only [(quinticStep_bounds (2 * (t - 3 / 2))).1]
          have h3 : |quinticStep' ((t - xL) / (xR - xL))| * (1 - quinticStep (2 * (t - 3 / 2))) ≤ 2 :=
            (mul_le_mul h1 h2 (sub_nonneg.mpr (quinticStep_bounds _).2) zero_le_two).trans (by norm_num)
          calc (xR - xL)⁻¹ * |quinticStep' ((t - xL) / (xR - xL))| * (1 - quinticStep (2 * (t - 3 / 2)))
              = (xR - xL)⁻¹ * (|quinticStep' ((t - xL) / (xR - xL))| * (1 - quinticStep (2 * (t - 3 / 2)))) := by ring
            _ ≤ (xR - xL)⁻¹ * 2 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hd.le)
            _ = 2 * (xR - xL)⁻¹ := by ring
        have hm := hm_tr t ⟨ht.1.le, ht.2.le⟩
        have hu' := hloc t ⟨ht.1.le, ht.2.le⟩
        gcongr
      calc ∫ t in Ioo xL xR, ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)
          ≤ ∫ _ in Ioo xL xR, (C_w / Ps) * ((2 * (xR - xL)⁻¹) ^ 2 * (M_loc * ‖h‖) ^ 2) :=
            setIntegral_mono_on (hI_all.mono_set (fun t ht => hxL0.trans ht.1))
              (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo hpt
        _ = (xR - xL) * ((C_w / Ps) * ((2 * (xR - xL)⁻¹) ^ 2 * (M_loc * ‖h‖) ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hLR.le]
        _ = (4 * C_w * M_loc ^ 2 * ‖h‖ ^ 2) * (1 / (Ps * (xR - xL))) := by field_simp [hd.ne', hPs0.ne']; ring
        _ ≤ (4 * C_w * M_loc ^ 2 * ‖h‖ ^ 2) * 1 := by
            gcongr; rw [div_le_one (by positivity)]
            have := mul_le_mul_of_nonneg_left hlen_lo hPs0.le
            rwa [mul_one_div_cancel hPs0.ne'] at this
        _ ≤ 16 * C_w * M_loc ^ 2 * ‖h‖ ^ 2 := by
            have : 0 ≤ C_w * M_loc ^ 2 * ‖h‖ ^ 2 := by positivity
            linarith only [this]
    -- Second integral on `Ioo (3/2) 2`: `|ρ'| ≤ 4`, `1 ≤ 1800 E / Ps²` → `≤ 28800 M_SE² ‖h‖²`
    have hpart2 : ∫ t in Ioo (3 / 2 : ℝ) 2, ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2) ≤
        28800 * M_SE ^ 2 * ‖h‖ ^ 2 := by
      have hSE_int : ∫ t in Ioi (0 : ℝ), ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2) =
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by
        rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (u : 𝓗) from rfl,
          norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound (mem_formDomain_of_ouDomain ha u),
          integral_ouMeasure_real]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        show ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2) = ouW a t * (Real.sqrt (Pr.E t) ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)
        rw [Real.sq_sqrt (Pr.hE0 t)]
      have hSE_Ioi : IntegrableOn (fun t => ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2)) (Ioi 0) := by
        have h1 := integrableOn_sq_of_memLp ha (Lp.memLp ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)))
        refine h1.congr ?_
        filter_upwards [(ouMeasure_ac a).ae_le (Pr.SE.op_ae (u : 𝓗)),
          (ouMeasure_ac a).ae_le (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1] with t h1 h2
        rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        show ouW a t * (Real.sqrt (Pr.E t) ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2) = ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2)
        rw [Real.sq_sqrt (Pr.hE0 t)]
      have hpt : ∀ t ∈ Ioo (3 / 2 : ℝ) 2,
          ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2) ≤
            (28800 / Ps ^ 2) * (ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2)) := fun t ht => by
        have hq1z : quinticStep' ((t - xL) / (xR - xL)) = 0 :=
          quinticStep'_eq_zero_right ((one_le_div hd).mpr (by linarith only [ht.1, hR32]))
        have hρ't : |ρ' t| ≤ 4 := by
          dsimp only [ρ', hotBump']; rw [hq1z, mul_zero, zero_mul, zero_add,
            abs_mul, abs_neg, abs_mul, abs_two,
            abs_of_nonneg (quinticStep_bounds ((t - xL) / (xR - xL))).1]
          have h1 := (quinticStep_bounds ((t - xL) / (xR - xL))).2
          have h2 := (quinticStep'_bounds (2 * (t - 3 / 2))).2
          nlinarith only [h1, h2, (quinticStep_bounds ((t - xL) / (xR - xL))).1,
            abs_nonneg (quinticStep' (2 * (t - 3 / 2)))]
        have hEt : 16 ≤ (28800 / Ps ^ 2) * Pr.E t := by
          have hE := hE_hot t ⟨by linarith only [hLR, hR32, ht.1], ht.2.le⟩
          have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 28800 / Ps ^ 2 by positivity)
          have e : (28800 / Ps ^ 2) * (Ps ^ 2 / 1800) = 16 := by field_simp [hPs0.ne']; norm_num
          linarith only [h1, e]
        have hρ2 : |ρ' t| ^ 2 ≤ 16 := by nlinarith only [hρ't, abs_nonneg (ρ' t)]
        calc ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)
            ≤ ouW a t * (((28800 / Ps ^ 2) * Pr.E t) * ‖ouRep ha (u : 𝓗) t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hρ2.trans hEt) (sq_nonneg _)) (ouW_pos a t).le
          _ = (28800 / Ps ^ 2) * (ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2)) := by ring
      have hsub : Ioo (3 / 2 : ℝ) 2 ⊆ Ioi 0 := fun t ht => mem_Ioi.mpr (by linarith only [ht.1])
      calc ∫ t in Ioo (3 / 2 : ℝ) 2, ouW a t * (|ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2)
          ≤ ∫ t in Ioo (3 / 2 : ℝ) 2, (28800 / Ps ^ 2) * (ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2)) :=
            setIntegral_mono_on (hI_all.mono_set hsub) ((hSE_Ioi.mono_set hsub).const_mul _) measurableSet_Ioo hpt
        _ = (28800 / Ps ^ 2) * ∫ t in Ioo (3 / 2 : ℝ) 2, ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2) :=
            integral_const_mul _ _
        _ ≤ (28800 / Ps ^ 2) * ∫ t in Ioi (0 : ℝ), ouW a t * (Pr.E t * ‖ouRep ha (u : 𝓗) t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hSE_Ioi
              (ae_of_all _ fun t => mul_nonneg (ouW_pos a t).le (mul_nonneg (Pr.hE0 t) (sq_nonneg _)))
              (Eventually.of_forall hsub)) (by positivity)
        _ = (28800 / Ps ^ 2) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by rw [hSE_int]
        _ ≤ 28800 * (M_SE * ‖h‖) ^ 2 := by
            have h1 : 28800 / Ps ^ 2 ≤ 28800 := div_le_self (by norm_num) (one_le_pow₀ hPs1)
            exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hSE 2) (sq_nonneg _) (by norm_num)
        _ = 28800 * M_SE ^ 2 * ‖h‖ ^ 2 := by ring
    linarith only [hpart1, hpart2]
  -- Extract `∫ ‖w'‖² ≤ 2 K_bump ‖h‖²` and `∫ ‖w‖² ≤ 7200 K_bump / Ps² * ‖h‖²`, apply `AgmonScalar.sobolev`!
  let w : ℝ → ℂ := fun t => (ρ t : ℂ) * ouRep ha (u : 𝓗) t
  let w' : ℝ → ℂ := fun t => (ρ' t : ℂ) * ouRep ha (u : 𝓗) t + (ρ t : ℂ) * ouRepD ha u t
  have hw_nice : Nice a w w' := (nice_ouRep ha u).mul_weight hasDerivAt_hotBump continuous_hotBump'
    hρb (fun t => (hotBump_props hLR hR32 t).2.2.1)
  have hI0 : 0 ≤ ∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a) := integral_nonneg fun _ => sq_nonneg _
  have hI'0 : 0 ≤ ∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a) := integral_nonneg fun _ => sq_nonneg _
  have hsum_en : ν * (∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a)) + (Ps ^ 2 / 7200) * (∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a)) ≤
      K_bump * ‖h‖ ^ 2 := by
    have he1 : Ps ^ 2 / 3600 / 2 = Ps ^ 2 / 7200 := by ring
    rw [he1] at hen
    have h1 : ‖mulOp ρ hρc.measurable zero_le_one hρb ((Pr.Sr hν0).op h)‖ ^ 2 / (2 * (Ps ^ 2 / 3600)) +
        (∫ t, |ρ' t| ^ 2 * ‖ouRep ha (u : 𝓗) t‖ ^ 2 ∂(ouMeasure a)) ≤ K_bump * ‖h‖ ^ 2 := by
      dsimp only [K_bump]; linarith only [hsrc_bd', hcomm_bd]
    exact hen.trans h1
  have hIw' : ∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a) ≤ 2 * K_bump * ‖h‖ ^ 2 := by
    have h1 : (1 / 2 : ℝ) * (∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a)) ≤ ν * (∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a)) :=
      mul_le_mul_of_nonneg_right hν1 hI'0
    have h2 : 0 ≤ (Ps ^ 2 / 7200) * (∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a)) := mul_nonneg (by positivity) hI0
    linarith only [h1, h2, hsum_en]
  have hIw : ∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a) ≤ 7200 * K_bump / Ps ^ 2 * ‖h‖ ^ 2 := by
    have h1 : 0 ≤ ν * (∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a)) := mul_nonneg hν0.le hI'0
    have h2 : (Ps ^ 2 / 7200) * (∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a)) ≤ K_bump * ‖h‖ ^ 2 := by
      linarith only [h1, hsum_en]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 7200 / Ps ^ 2 by positivity)
    have e1 : (7200 / Ps ^ 2) * ((Ps ^ 2 / 7200) * (∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a))) =
        ∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a) := by field_simp [hPs0.ne']
    have e2 : (7200 / Ps ^ 2) * (K_bump * ‖h‖ ^ 2) = 7200 * K_bump / Ps ^ 2 * ‖h‖ ^ 2 := by ring
    linarith only [h3, e1, e2]
  have hsob := hw_nice.sobolev ha (show 0 ≤ x by linarith only [hxL0, hLR, hx.1])
  have hcw_eq : Nice.cw a w x = conjRep ha (u : 𝓗) x := by
    unfold Nice.cw w; dsimp only [ρ]
    rw [(hotBump_props hLR hR32 x).2.2.2.2.1 hx, Complex.ofReal_one, one_mul,
      ouRep_eq_conjRep ha (u : 𝓗) x, ← mul_assoc]
    have e : ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ) * ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -(a * x ^ 2) / 4 + a * x ^ 2 / 4 = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    rw [e, one_mul]
  rw [hcw_eq] at hsob
  have ha2_le : a / 2 * (7200 * K_bump / Ps ^ 2 * ‖h‖ ^ 2) ≤ K_bump * ‖h‖ ^ 2 := by
    calc a / 2 * (7200 * K_bump / Ps ^ 2 * ‖h‖ ^ 2)
        = (3600 * a / Ps ^ 2) * (K_bump * ‖h‖ ^ 2) := by ring
      _ ≤ 1 * (K_bump * ‖h‖ ^ 2) := by
          gcongr; rw [div_le_one (sq_pos_of_pos hPs0)]
          have := mul_le_mul_of_nonneg_left haPs (show (0 : ℝ) ≤ 3600 by norm_num)
          linarith only [this, show 3600 * (Ps ^ 2 / 3600) = Ps ^ 2 by ring]
      _ = K_bump * ‖h‖ ^ 2 := one_mul _
  have h4th : ‖conjRep ha (u : 𝓗) x‖ ^ 4 ≤ (20 * Real.sqrt (Real.sqrt (K_bump ^ 2)) / Real.sqrt Ps * ‖h‖) ^ 4 := by
    have hinner : ∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a) + a / 2 * ∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a) ≤
        3 * K_bump * ‖h‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hIw (show 0 ≤ a / 2 by positivity)
      linarith only [hIw', h1, ha2_le]
    have hprod : 4 * (∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a)) *
        (∫ t, ‖w' t‖ ^ 2 ∂(ouMeasure a) + a / 2 * ∫ t, ‖w t‖ ^ 2 ∂(ouMeasure a)) ≤
        86400 * K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4 := by
      calc _ ≤ 4 * (7200 * K_bump / Ps ^ 2 * ‖h‖ ^ 2) * (3 * K_bump * ‖h‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hIw (by norm_num)) hinner
              (add_nonneg hI'0 (mul_nonneg (by positivity) hI0)) (by positivity)
        _ = 86400 * K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4 := by ring
    have hrhs4 : (20 * Real.sqrt (Real.sqrt (K_bump ^ 2)) / Real.sqrt Ps * ‖h‖) ^ 4 =
        160000 * K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4 := by
      have hsq1 : Real.sqrt (Real.sqrt (K_bump ^ 2)) ^ 4 = K_bump ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (sq_nonneg _)]
      have hsq2 : Real.sqrt Ps ^ 4 = Ps ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hPs0.le]
      rw [mul_pow, div_pow, mul_pow, hsq1, hsq2]; norm_num
    have hnn : 0 ≤ K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4 := by positivity
    linarith only [hsob, hprod, hrhs4, hnn,
      show 86400 * K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4 = 86400 * (K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4) by ring,
      show 160000 * K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4 = 160000 * (K_bump ^ 2 / Ps ^ 2 * ‖h‖ ^ 4) by ring]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4th

/-- **Extended frame bound on `Icc 0 B_hi`** via `GreenIdent9.frame_mid` + `frame_hot`:
for any `u : ouDomain ha` with `‖ouRep ha u y‖ ≤ S` on `Ioc 0 B_hi`, `‖Pr.SE.op u‖ ≤ M_SE`,
and `c_hot * Ps² / (1 + y)² ≤ Pr.E y` on `Ioi B_hi`, bounds `‖ouRep ha (frameOp ... u) x‖`
for ALL `x ∈ Icc 0 B_hi`. -/
theorem frame_extended_on_Icc (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) {z : ℂ} (hGood : (thermalData ha).Good z)
    (hR4225 : 4225 ≤ ‖z‖) (haR : a ^ 2 ≤ ‖z‖)
    {B_hi Ps c_hot S M_SE : ℝ} (hB0 : 0 ≤ B_hi) (haB : 2 * (a * B_hi) ≤ Real.sqrt ‖z‖ / 65)
    (hPs0 : 0 < Ps) (hc0 : 0 < c_hot) (hS0 : 0 ≤ S) (hMSE0 : 0 ≤ M_SE)
    (hE_hot : ∀ y, B_hi < y → c_hot * Ps ^ 2 / (1 + y) ^ 2 ≤ Pr.E y)
    (u : ouDomain ha) (hSu : ∀ y ∈ Icc 0 B_hi, ‖ouRep ha (u : 𝓗) y‖ ≤ S)
    (hSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ M_SE) {x : ℝ} (hx : x ∈ Icc 0 B_hi) :
    ‖ouRep ha (frameOp ha z hGood.ne_zero ν Pr.μ (u : 𝓗)) x‖ ≤
      ν * S + 2 ^ 16 * (1 + x) ^ 2 * S +
        Real.sqrt (3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * Real.sqrt ‖z‖ / ouW a x) *
          (M_SE / (Real.sqrt c_hot * Ps)) := by
  have hx0 : 0 ≤ x := hx.1
  have hxB : x ≤ B_hi := hx.2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hfrid := frame_identity ha hGood hx0 u ν Pr.μ
  have I1 := integrableOn_phys_mul ha hGood hx0 u
  have I2 := integrableOn_dil_mul ha hGood hx0 u
  have IF : IntegrableOn (fun y => frameKernel ha ν Pr.μ z x y * ouRep ha (u : 𝓗) y) (Ioi 0) := by
    have := (I1.const_mul ((1 - ν) * z - Pr.μ)).sub (I2.const_mul ((((1 - ν) * a : ℝ) : ℂ)))
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
    simp only [frameKernel, Pi.sub_apply]; ring
  have hsplit : ∫ y in Ioi 0, frameKernel ha ν Pr.μ z x y * ouRep ha (u : 𝓗) y =
      (∫ y in Ioc 0 B_hi, frameKernel ha ν Pr.μ z x y * ouRep ha (u : 𝓗) y) +
        ∫ y in Ioi B_hi, frameKernel ha ν Pr.μ z x y * ouRep ha (u : 𝓗) y := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB0, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (IF.mono_set Ioc_subset_Ioi_self) (IF.mono_set (Ioi_subset_Ioi hB0))]
  have hmid := frame_mid ha hν1 hν2 hμ0 hμ1 hGood hR4225 haR hx0 hxB haB
    (IF.mono_set Ioc_subset_Ioi_self) hS0 (fun y hy => hSu y ⟨hy.1.le, hy.2⟩)
  -- Hot weighted mass `∫_{y > B_hi} ouW a y ‖u y‖² / (1 + y)² ≤ M_SE² / (c_hot * Ps²)`
  have hSE_Ioi : IntegrableOn (fun y => ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) (Ioi 0) := by
    have h1 := integrableOn_sq_of_memLp ha (Lp.memLp ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)))
    refine h1.congr ?_
    filter_upwards [(ouMeasure_ac a).ae_le (Pr.SE.op_ae (u : 𝓗)),
      (ouMeasure_ac a).ae_le (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1] with y h1 h2
    rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    show ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
      ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)
    rw [Real.sq_sqrt (Pr.hE0 y)]
  have hSE_eq : ∫ y in Ioi (0 : ℝ), ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by
    rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (u : 𝓗) from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound (mem_formDomain_of_ouDomain ha u),
      integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    show ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
      ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2)
    rw [Real.sq_sqrt (Pr.hE0 y)]
  have hYm : AEStronglyMeasurable (ouRep ha (u : 𝓗)) (volume.restrict (Ioi B_hi)) :=
    ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1.mono (Ioi_subset_Ici hB0)).aestronglyMeasurable
      measurableSet_Ioi
  have hpt_hot : ∀ y ∈ Ioi B_hi,
      ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2 ≤
        (1 / (c_hot * Ps ^ 2)) * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := fun y hy => by
    have hE := hE_hot y hy
    have h1y : 0 < 1 + y := by linarith only [hB0, mem_Ioi.mp hy]
    have hinv : 1 / (1 + y) ^ 2 ≤ Pr.E y / (c_hot * Ps ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1y) (by positivity), one_mul]
      rwa [div_le_iff₀ (sq_pos_of_pos h1y)] at hE
    calc ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2
        = (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) * (1 / (1 + y) ^ 2) := by ring
      _ ≤ (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) * (Pr.E y / (c_hot * Ps ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
      _ = (1 / (c_hot * Ps ^ 2)) * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := by ring
  have hmI : IntegrableOn (fun y => ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2) (Ioi B_hi) :=
    ((hSE_Ioi.mono_set (Ioi_subset_Ioi hB0)).const_mul _).mono'
      ((((continuous_ouW a).continuousOn.mul
        (((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1.mono (Ioi_subset_Ici hB0)).norm.pow 2)).div
        ((continuous_id.const_add (1 : ℝ)).pow 2).continuousOn fun y hy => by
          dsimp only [Pi.pow_apply, id_eq]
          exact pow_ne_zero 2 (by linarith only [hB0, mem_Ioi.mp hy])).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => by
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (ouW_pos a y).le (sq_nonneg _)) (sq_nonneg _))]
        exact hpt_hot y hy))
  have hmB : ∫ y in Ioi B_hi, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2 ≤
      (M_SE / (Real.sqrt c_hot * Ps)) ^ 2 := by
    calc _ ≤ ∫ y in Ioi B_hi, (1 / (c_hot * Ps ^ 2)) * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) :=
          setIntegral_mono_on hmI ((hSE_Ioi.mono_set (Ioi_subset_Ioi hB0)).const_mul _) measurableSet_Ioi hpt_hot
      _ = (1 / (c_hot * Ps ^ 2)) * ∫ y in Ioi B_hi, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) :=
          integral_const_mul _ _
      _ ≤ (1 / (c_hot * Ps ^ 2)) * ∫ y in Ioi 0, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hSE_Ioi
            (ae_of_all _ fun y => mul_nonneg (ouW_pos a y).le (mul_nonneg (Pr.hE0 y) (sq_nonneg _)))
            (Eventually.of_forall (Ioi_subset_Ioi hB0))) (by positivity)
      _ = (1 / (c_hot * Ps ^ 2)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by rw [hSE_eq]
      _ ≤ (1 / (c_hot * Ps ^ 2)) * M_SE ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSE 2) (by positivity)
      _ = (M_SE / (Real.sqrt c_hot * Ps)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hc0.le]; ring
  obtain ⟨-, hhotb⟩ := frame_hot ha hν1 hν2 hμ0 hμ1 hGood hR4225 haR hx0 hB0 hYm hmI
  have hhotb' : ‖∫ y in Ioi B_hi, frameKernel ha ν Pr.μ z x y * ouRep ha (u : 𝓗) y‖ ≤
      Real.sqrt (3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * Real.sqrt ‖z‖ / ouW a x) *
        (M_SE / (Real.sqrt c_hot * Ps)) := by
    refine hhotb.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc Real.sqrt (∫ y in Ioi B_hi, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2)
        ≤ Real.sqrt ((M_SE / (Real.sqrt c_hot * Ps)) ^ 2) := Real.sqrt_le_sqrt hmB
      _ = M_SE / (Real.sqrt c_hot * Ps) := Real.sqrt_sq (by positivity)
  have hYx : ‖ouRep ha (u : 𝓗) x‖ ≤ S := hSu x hx
  rw [hfrid, hsplit]
  have h1 : ‖(ν : ℂ) * ouRep ha (u : 𝓗) x‖ ≤ ν * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    exact mul_le_mul_of_nonneg_left hYx hν0.le
  exact ((norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add hmid hhotb')))).trans
    (le_of_eq (by ring))

/-- **Sector ambient column gain `‖Φ_z √r h‖_X ≤ N(a) / √Ps · ‖h‖`** on the wider sector:
splits `(0, ∞)` into `(0, xZ]` (where `‖conjRep ha u y‖ ≤ K_conj / √Ps * ‖h‖`) and `(xZ, ∞)`
(Cauchy–Schwarz between `∫_{xZ}^∞ (1 + y)^{-2} |u|² dm ≤ M_SE² / (c_hot Ps²) ‖h‖²` and
`∫_{xZ}^∞ (1 + y)² |u|² dm ≤ N_x ‖h‖²` from `AgmonScalar.sector_energy_coercive` applied to
`⟨u, √r h⟩ = ⟨√r u, h⟩`)! -/
theorem sector_ambient_col_at (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ1 : Pr.μ ≤ 1)
    {z : ℂ} (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖)
    {Ps x₁ xZ c_hot Λ_r K_conj M_SE : ℝ}
    (hPs0 : 0 < Ps) (_hx₁0 : 0 ≤ x₁) (hxZ0 : 0 < xZ) (hxZ2 : xZ ≤ 2)
    (hc0 : 0 < c_hot) (hΛ0 : 0 ≤ Λ_r) (_hKc0 : 0 ≤ K_conj) (hMSE0 : 0 ≤ M_SE)
    (hE_hot : ∀ y, xZ < y → c_hot * Ps ^ 2 / (1 + y) ^ 2 ≤ Pr.E y)
    (hr_in : ∀ y, x₁ ≤ y → y < xZ → ν⁻¹ * Pr.F y ≤ Λ_r * Pr.E y)
    (hr_out : ∀ y, 0 < y → y ∉ Ico x₁ xZ → ν⁻¹ * Pr.F y ≤ 1)
    (u : ouDomain ha) (h : 𝓗)
    (hu : z • (u : 𝓗) - commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u =
      (Pr.Sr hν0).op h)
    (hconj : ∀ y ∈ Icc 0 xZ, ‖conjRep ha (u : 𝓗) y‖ ≤ K_conj / Real.sqrt Ps * ‖h‖)
    (hSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ M_SE * ‖h‖)
    (hu_coarse : ‖(u : 𝓗)‖ ≤ M_SE * ‖h‖) :
    ‖(u : 𝓗)‖ ≤
      Real.sqrt (2 * K_conj ^ 2 +
        (M_SE / Real.sqrt c_hot) *
          Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2))) /
        Real.sqrt Ps * ‖h‖ := by
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hf := mem_formDomain_of_ouDomain ha u
  have hnorm_split : ‖(u : 𝓗)‖ ^ 2 =
      (∫ y in Ioc 0 xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) +
        (∫ y in Ioi xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) := by
    rw [norm_sq_eq_integral_ouRep ha hf, integral_ouMeasure_real]
    have hI := integrableOn_sq_of_memLp ha ((Lp.memLp (u : 𝓗)).ae_eq (ouRep_spec ha hf).2.1)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hxZ0.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hxZ0.le))]
  -- Part A: `(0, xZ]` via `hconj`
  have hpartA : ∫ y in Ioc 0 xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 ≤
      2 * K_conj ^ 2 / Ps * ‖h‖ ^ 2 := by
    have hI : IntegrableOn (fun y => ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) (Ioc 0 xZ) :=
      (integrableOn_sq_of_memLp ha ((Lp.memLp (u : 𝓗)).ae_eq (ouRep_spec ha hf).2.1)).mono_set
        Ioc_subset_Ioi_self
    have hpt : ∀ y ∈ Ioc 0 xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 ≤ (K_conj / Real.sqrt Ps * ‖h‖) ^ 2 :=
      fun y hy => by
        have heq : ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 = ‖conjRep ha (u : 𝓗) y‖ ^ 2 := by
          rw [ouRep_eq_conjRep ha (u : 𝓗) y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
          unfold ouW; rw [← mul_assoc, ← Real.exp_add]
          have : -(a * y ^ 2 / 2) + (2 : ℕ) * (a * y ^ 2 / 4) = 0 := by push_cast; ring
          rw [this, Real.exp_zero, one_mul]
        rw [heq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hconj y ⟨hy.1.le, hy.2⟩) 2
    calc ∫ y in Ioc 0 xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2
        ≤ ∫ _ in Ioc 0 xZ, (K_conj / Real.sqrt Ps * ‖h‖) ^ 2 :=
          setIntegral_mono_on hI (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt
      _ = (xZ - 0) * (K_conj / Real.sqrt Ps * ‖h‖) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxZ0.le]
      _ ≤ 2 * (K_conj ^ 2 / Ps * ‖h‖ ^ 2) := by
          rw [sub_zero, mul_pow, div_pow, Real.sq_sqrt hPs0.le]
          exact mul_le_mul_of_nonneg_right hxZ2 (by positivity)
      _ = 2 * K_conj ^ 2 / Ps * ‖h‖ ^ 2 := by ring
  -- Part B: `(xZ, ∞)` via Cauchy–Schwarz between `∫ (1+y)^{-2} |u|² dm` and `∫ (1+y)² |u|² dm`
  -- Step B1: `‖Sr u‖ ≤ (√Λ_r * M_SE + M_SE) ‖h‖`
  have hSru_bd : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ≤ (Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖ := by
    have hsq : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤
        Λ_r * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 + ‖(u : 𝓗)‖ ^ 2 := by
      rw [show ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) =
            mulOp (Pr.Sr hν0).f (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound (u : 𝓗) from rfl,
        show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) =
            mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (u : 𝓗) from rfl,
        norm_sq_mulOp_ouRep ha (Pr.Sr hν0).meas (Pr.Sr hν0).K0 (Pr.Sr hν0).bound hf,
        norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hf,
        norm_sq_eq_integral_ouRep ha hf]
      have hI1 : Integrable (fun y => (Pr.Sr hν0).f y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) (ouMeasure a) :=
        (integrable_sq_of_memLp (Lp.memLp (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)))).congr (by
          filter_upwards [(Pr.Sr hν0).op_ae (u : 𝓗), (ouRep_spec ha hf).2.1] with y h1 h2
          rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])
      have hI2 : Integrable (fun y => Pr.SE.f y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) (ouMeasure a) :=
        (integrable_sq_of_memLp (Lp.memLp ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)))).congr (by
          filter_upwards [Pr.SE.op_ae (u : 𝓗), (ouRep_spec ha hf).2.1] with y h1 h2
          rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])
      have hI3 : Integrable (fun y => ‖ouRep ha (u : 𝓗) y‖ ^ 2) (ouMeasure a) :=
        integrable_sq_of_memLp ((Lp.memLp (u : 𝓗)).ae_eq (ouRep_spec ha hf).2.1)
      rw [← integral_const_mul, ← integral_add (hI2.const_mul Λ_r) hI3]
      refine integral_mono_ae hI1 ((hI2.const_mul Λ_r).add hI3) ?_
      have hpos : ∀ᵐ y ∂(ouMeasure a), 0 < y :=
        (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hpos] with y hy
      have hSr2 : (Pr.Sr hν0).f y ^ 2 = ν⁻¹ * Pr.F y :=
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 y))
      have hSE2 : Pr.SE.f y ^ 2 = Pr.E y := Real.sq_sqrt (Pr.hE0 y)
      rw [hSr2, hSE2]
      by_cases hyI : y ∈ Ico x₁ xZ
      · have h1 := hr_in y hyI.1 hyI.2
        have h2 : 0 ≤ ‖ouRep ha (u : 𝓗) y‖ ^ 2 := sq_nonneg _
        nlinarith only [h1, h2]
      · have h1 := hr_out y hy hyI
        have h2 : 0 ≤ Λ_r * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) :=
          mul_nonneg hΛ0 (mul_nonneg (Pr.hE0 y) (sq_nonneg _))
        have h3 : 0 ≤ ‖ouRep ha (u : 𝓗) y‖ ^ 2 := sq_nonneg _
        nlinarith only [h1, h2, h3]
    have hsq2 : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤ ((Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖) ^ 2 := by
      have h1 : Λ_r * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤ (Real.sqrt Λ_r * M_SE * ‖h‖) ^ 2 := by
        calc Λ_r * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2
            ≤ Λ_r * (M_SE * ‖h‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSE 2) hΛ0
          _ = (Real.sqrt Λ_r * M_SE * ‖h‖) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hΛ0]; ring
      have h2 : ‖(u : 𝓗)‖ ^ 2 ≤ (M_SE * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_coarse 2
      have h3 : 0 ≤ (Real.sqrt Λ_r * M_SE * ‖h‖) * (M_SE * ‖h‖) := by positivity
      linarith only [hsq, h1, h2, h3,
        show ((Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖) ^ 2 =
          (Real.sqrt Λ_r * M_SE * ‖h‖) ^ 2 + (M_SE * ‖h‖) ^ 2 +
            2 * ((Real.sqrt Λ_r * M_SE * ‖h‖) * (M_SE * ‖h‖)) by ring]
    nlinarith only [hsq2, norm_nonneg (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)),
      show 0 ≤ (Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖ by positivity]
  -- Step B2: `‖x u‖² ≤ 32 (√Λ_r M_SE + M_SE) / ((1 - ν) a²) * ‖h‖²` via `cutoff_weak_identity` (`ρ ≡ 1`) + `agmon_core_B`
  have hxu_sq : ∫ y in Ioi (0 : ℝ), ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) ≤
      32 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2) * ‖h‖ ^ 2 := by
    have hVμ : ∀ y, Pr.Vm.f y ≤ Pr.μ := fun y => by show Pr.μ - Pr.E y ≤ Pr.μ; linarith only [Pr.hE0 y]
    have hsymm : inner ℂ (u : 𝓗) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h) =
        inner ℂ (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)) h := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Pr.Sr hν0).op_ae h, (Pr.Sr hν0).op_ae (u : 𝓗)] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    have hinner_bd : ‖inner ℂ (u : 𝓗) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)‖ ≤
        (Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖ ^ 2 := by
      rw [hsymm]
      calc ‖inner ℂ (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)) h‖
          ≤ ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ := norm_inner_le_norm _ _
        _ ≤ ((Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right hSru_bd (norm_nonneg h)
        _ = (Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖ ^ 2 := by ring
    have hy : Nice a (ouRep ha (u : 𝓗)) (ouRepD ha u) := nice_ouRep ha u
    let Wv : 𝓗 := hy.memL.toLp (ouRep ha (u : 𝓗))
    let Wd : 𝓗 := hy.memD.toLp (ouRepD ha u)
    let XW : 𝓗 := hy.memX.toLp (fun x : ℝ => (x : ℂ) * ouRep ha (u : 𝓗) x)
    have hWv_eq : Wv = (u : 𝓗) := Lp.ext (hy.memL.coeFn_toLp.trans (ouRep_spec ha hf).2.1.symm)
    have hweak := inner_commonOp_weak ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u hy
    have hid : inner ℂ (u : 𝓗) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h) =
        z * ((‖Wv‖ ^ 2 : ℝ) : ℂ) + (ν : ℂ) * ((‖Wd‖ ^ 2 : ℝ) : ℂ) +
          (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Wd -
          inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv) := by
      have hVeq : inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u : 𝓗)) =
          inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv) := by
        rw [hWv_eq]
      have hWd_eq : dLp ha u = Wd := rfl
      have hdil_eq : inner ℂ Wv (dilOp ha u) = inner ℂ XW Wd := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hy.memL.coeFn_toLp, dilOp_ae ha u, hy.memX.coeFn_toLp, hy.memD.coeFn_toLp]
          with x h1 h2 h3 h4
        dsimp only [Wv, XW, Wd]
        rw [h1, h2, h3, h4, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
      have h1 : inner ℂ (u : 𝓗) (z • (u : 𝓗)) = z * ((‖Wv‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, ← hWv_eq, inner_self_ofReal]
      have h2 : inner ℂ (u : 𝓗) (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) =
          -(ν : ℂ) * ((‖Wd‖ ^ 2 : ℝ) : ℂ) - (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Wd +
            inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv) := by
        rw [← hWv_eq]
        change inner ℂ (hy.memL.toLp (ouRep ha (u : 𝓗))) (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) = _
        rw [hweak]
        change -(ν : ℂ) * inner ℂ Wd (dLp ha u) - (((1 - ν) * a : ℝ) : ℂ) * inner ℂ Wv (dilOp ha u) +
          inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (u : 𝓗)) = _
        rw [hWd_eq, hdil_eq, hVeq, inner_self_ofReal]
      rw [← hu, inner_sub_right, h1, h2]; ring
    have hmom : 2 * (inner ℂ XW Wd).re = a * ‖XW‖ ^ 2 - ‖Wv‖ ^ 2 := moment_identity_inner ha hy
    let P_in := inner ℂ Wv (mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv)
    have hPi : P_in.im = 0 := by
      dsimp only [P_in]; rw [L2.inner_def, integral_complex_im (L2.integrable_inner Wv _)]
      have h0 : (fun x => (inner ℂ ((Wv : ℝ → ℂ) x)
          ((mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv : ℝ → ℂ) x)).im) =ᵐ[ouMeasure a]
          fun _ => (0 : ℝ) := by
        filter_upwards [hy.memL.coeFn_toLp, mulOp_ae Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Wv] with x h1 h2
        dsimp only [Wv] at h2 ⊢
        rw [h2, h1, RCLike.inner_apply]
        have hmul : ((Pr.Vm.f x : ℝ) : ℂ) * ouRep ha (u : 𝓗) x * conj (ouRep ha (u : 𝓗) x) =
            (((Pr.Vm.f x * ‖ouRep ha (u : 𝓗) x‖ ^ 2 : ℝ) : ℂ)) := by
          rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [hmul, Complex.ofReal_im]
      rw [integral_congr_ae h0, integral_zero]
    have hcore := agmon_core_B (μ := Pr.μ) (L := 0) ha hν1 hν2.le (by linarith only [hμ1, ha1]) hz hzR (by simp)
      (V := Wv) (Vd := Wd) (XV := XW) (P := P_in)
      (B := inner ℂ (u : 𝓗) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) hmom hPi
      (by rw [hid, sub_self, norm_zero]; positivity)
    have hpot0 : 0 ≤ Pr.μ * ‖Wv‖ ^ 2 - P_in.re := potE_nonneg hVμ Wv
    have hXW_eq : ‖XW‖ ^ 2 = ∫ y in Ioi (0 : ℝ), ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) := by
      rw [norm_sq_toLp_ou hy.memX, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [norm_ofReal_mul_sq]
    have h1 : (1 - ν) * (a ^ 2 / 2) * ‖XW‖ ^ 2 ≤ 16 * ((Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖ ^ 2) := by
      have hWd0 : 0 ≤ ν * ‖Wd‖ ^ 2 := mul_nonneg hν0.le (sq_nonneg _)
      have hWv0 : 0 ≤ ‖z‖ / 16 * ‖Wv‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hcore, hinner_bd, hpot0, hWd0, hWv0]
    rw [← hXW_eq]
    have hpos_c : 0 < (1 - ν) * (a ^ 2 / 2) := by positivity
    rw [show 32 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2) * ‖h‖ ^ 2 =
      16 * ((Real.sqrt Λ_r * M_SE + M_SE) * ‖h‖ ^ 2) / ((1 - ν) * (a ^ 2 / 2)) by
      field_simp [h1ν.ne', ha.ne']; ring,
      le_div_iff₀ hpos_c]
    linarith only [h1]
  -- Step B3: Cauchy–Schwarz on `Ioi xZ`
  have hpartB : ∫ y in Ioi xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 ≤
      (M_SE / Real.sqrt c_hot) *
        Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) / Ps * ‖h‖ ^ 2 := by
    let f₁ : ℝ → ℝ := fun y => Real.sqrt (ouW a y) * ‖ouRep ha (u : 𝓗) y‖ / (1 + y)
    let f₂ : ℝ → ℝ := fun y => Real.sqrt (ouW a y) * (1 + y) * ‖ouRep ha (u : 𝓗) y‖
    have hSE_Ioi : IntegrableOn (fun y => ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) (Ioi 0) := by
      have h1 := integrableOn_sq_of_memLp ha (Lp.memLp ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)))
      refine h1.congr ?_
      filter_upwards [(ouMeasure_ac a).ae_le (Pr.SE.op_ae (u : 𝓗)),
        (ouMeasure_ac a).ae_le (ouRep_spec ha hf).2.1] with y h1 h2
      rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      show ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
        ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)
      rw [Real.sq_sqrt (Pr.hE0 y)]
    have hSE_eq : ∫ y in Ioi (0 : ℝ), ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by
      rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound (u : 𝓗) from rfl,
        norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hf, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      show ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) =
        ouW a y * (Real.sqrt (Pr.E y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2)
      rw [Real.sq_sqrt (Pr.hE0 y)]
    have h1_sq : ∀ y, f₁ y ^ 2 = ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2 := fun y => by
      dsimp only [f₁]; rw [div_pow, mul_pow, Real.sq_sqrt (ouW_pos a y).le]
    have h2_sq : ∀ y, f₂ y ^ 2 = ouW a y * (1 + y) ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2 := fun y => by
      dsimp only [f₂]; rw [mul_pow, mul_pow, Real.sq_sqrt (ouW_pos a y).le]
    have hprod_eq : ∀ y ∈ Ioi xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 = f₁ y * f₂ y := fun y hy => by
      have h1y : (1 + y) ≠ 0 := by linarith only [hxZ0, mem_Ioi.mp hy]
      dsimp only [f₁, f₂]
      calc ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2
          = (Real.sqrt (ouW a y) * Real.sqrt (ouW a y)) * ‖ouRep ha (u : 𝓗) y‖ ^ 2 := by
            rw [Real.mul_self_sqrt (ouW_pos a y).le]
        _ = Real.sqrt (ouW a y) * ‖ouRep ha (u : 𝓗) y‖ / (1 + y) *
              (Real.sqrt (ouW a y) * (1 + y) * ‖ouRep ha (u : 𝓗) y‖) := by field_simp [h1y]
    have hIf1 : IntegrableOn (fun y => f₁ y ^ 2) (Ioi xZ) := by
      have hsub := Ioi_subset_Ioi hxZ0.le
      refine ((hSE_Ioi.mono_set hsub).const_mul (1 / (c_hot * Ps ^ 2))).mono'
        ((((Real.continuous_sqrt.comp (continuous_ouW a)).continuousOn.mul
          ((ouRep_spec ha hf).1.mono (Ioi_subset_Ici hxZ0.le)).norm |>.div
          (continuous_id.const_add (1 : ℝ)).continuousOn fun y hy => by
            dsimp only [id_eq]; linarith only [hxZ0, mem_Ioi.mp hy]).pow 2).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => by
          rw [Real.norm_of_nonneg (sq_nonneg _), h1_sq]
          have h1y : 0 < 1 + y := by linarith only [hxZ0, mem_Ioi.mp hy]
          have hE := hE_hot y hy
          have hinv : 1 / (1 + y) ^ 2 ≤ Pr.E y / (c_hot * Ps ^ 2) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos h1y) (by positivity), one_mul]
            rwa [div_le_iff₀ (sq_pos_of_pos h1y)] at hE
          calc ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2
              = (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) * (1 / (1 + y) ^ 2) := by ring
            _ ≤ (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) * (Pr.E y / (c_hot * Ps ^ 2)) :=
                mul_le_mul_of_nonneg_left hinv (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
            _ = (1 / (c_hot * Ps ^ 2)) * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := by ring))
    have hI0_u : IntegrableOn (fun y => ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) (Ioi 0) :=
      integrableOn_sq_of_memLp ha ((Lp.memLp (u : 𝓗)).ae_eq (ouRep_spec ha hf).2.1)
    have hI0_xu : IntegrableOn (fun y => ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) (Ioi 0) :=
      (integrableOn_sq_of_memLp ha (nice_ouRep ha u).memX).congr_fun
        (fun y _ => by dsimp only; rw [norm_ofReal_mul_sq]) measurableSet_Ioi
    have hIf2 : IntegrableOn (fun y => f₂ y ^ 2) (Ioi xZ) := by
      have hsub := Ioi_subset_Ioi hxZ0.le
      refine (((hI0_u.mono_set hsub).const_mul 2).add ((hI0_xu.mono_set hsub).const_mul 2)).mono'
        ((((Real.continuous_sqrt.comp (continuous_ouW a)).aestronglyMeasurable.mul
          (continuous_const.add continuous_id).aestronglyMeasurable).mul
          (((ouRep_spec ha hf).1.mono (Ioi_subset_Ici hxZ0.le)).aestronglyMeasurable measurableSet_Ioi).norm).pow 2)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y _ => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _), h2_sq]
          have h1 : (1 + y) ^ 2 ≤ 2 + 2 * y ^ 2 := by nlinarith only [sq_nonneg (1 - y)]
          have h2 : 0 ≤ ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 := mul_nonneg (ouW_pos a y).le (sq_nonneg _)
          nlinarith only [h1, h2]))
    have hB1 : ∫ y in Ioi xZ, f₁ y ^ 2 ≤ (M_SE ^ 2 / (c_hot * Ps ^ 2)) * ‖h‖ ^ 2 := by
      have hsub := Ioi_subset_Ioi hxZ0.le
      calc ∫ y in Ioi xZ, f₁ y ^ 2
          ≤ ∫ y in Ioi xZ, (1 / (c_hot * Ps ^ 2)) * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) :=
            setIntegral_mono_on hIf1 ((hSE_Ioi.mono_set hsub).const_mul _) measurableSet_Ioi fun y hy => by
              rw [h1_sq]; have h1y : 0 < 1 + y := by linarith only [hxZ0, mem_Ioi.mp hy]
              have hE := hE_hot y hy
              have hinv : 1 / (1 + y) ^ 2 ≤ Pr.E y / (c_hot * Ps ^ 2) := by
                rw [div_le_div_iff₀ (sq_pos_of_pos h1y) (by positivity), one_mul]
                rwa [div_le_iff₀ (sq_pos_of_pos h1y)] at hE
              calc ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 / (1 + y) ^ 2
                  = (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) * (1 / (1 + y) ^ 2) := by ring
                _ ≤ (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) * (Pr.E y / (c_hot * Ps ^ 2)) :=
                    mul_le_mul_of_nonneg_left hinv (mul_nonneg (ouW_pos a y).le (sq_nonneg _))
                _ = (1 / (c_hot * Ps ^ 2)) * (ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := by ring
        _ = (1 / (c_hot * Ps ^ 2)) * ∫ y in Ioi xZ, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) :=
            integral_const_mul _ _
        _ ≤ (1 / (c_hot * Ps ^ 2)) * ∫ y in Ioi 0, ouW a y * (Pr.E y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hSE_Ioi
              (ae_of_all _ fun y => mul_nonneg (ouW_pos a y).le (mul_nonneg (Pr.hE0 y) (sq_nonneg _)))
              (Eventually.of_forall hsub)) (by positivity)
        _ = (1 / (c_hot * Ps ^ 2)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 := by rw [hSE_eq]
        _ ≤ (1 / (c_hot * Ps ^ 2)) * (M_SE * ‖h‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSE 2) (by positivity)
        _ = (M_SE ^ 2 / (c_hot * Ps ^ 2)) * ‖h‖ ^ 2 := by ring
    have hB2 : ∫ y in Ioi xZ, f₂ y ^ 2 ≤
        (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) * ‖h‖ ^ 2 := by
      have hsub := Ioi_subset_Ioi hxZ0.le
      have hI_sum : IntegrableOn (fun y => 2 * (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) +
          2 * (ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2))) (Ioi xZ) :=
        ((hI0_u.mono_set hsub).const_mul 2).add ((hI0_xu.mono_set hsub).const_mul 2)
      calc ∫ y in Ioi xZ, f₂ y ^ 2
          ≤ ∫ y in Ioi xZ, (2 * (ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) +
              2 * (ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2))) :=
            setIntegral_mono_on hIf2 hI_sum
              measurableSet_Ioi fun y _ => by
                rw [h2_sq]
                have h1 : (1 + y) ^ 2 ≤ 2 + 2 * y ^ 2 := by nlinarith only [sq_nonneg (1 - y)]
                have h2 : 0 ≤ ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 := mul_nonneg (ouW_pos a y).le (sq_nonneg _)
                nlinarith only [h1, h2]
        _ = 2 * (∫ y in Ioi xZ, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) +
              2 * (∫ y in Ioi xZ, ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) := by
            rw [integral_add ((hI0_u.mono_set hsub).const_mul 2) ((hI0_xu.mono_set hsub).const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (∫ y in Ioi 0, ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2) +
              2 * (∫ y in Ioi 0, ouW a y * (y ^ 2 * ‖ouRep ha (u : 𝓗) y‖ ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left (setIntegral_mono_set hI0_u
                (ae_of_all _ fun y => mul_nonneg (ouW_pos a y).le (sq_nonneg _))
                (Eventually.of_forall hsub)) zero_le_two)
              (mul_le_mul_of_nonneg_left (setIntegral_mono_set hI0_xu
                (ae_of_all _ fun y => mul_nonneg (ouW_pos a y).le (mul_nonneg (sq_nonneg y) (sq_nonneg _)))
                (Eventually.of_forall hsub)) zero_le_two)
        _ ≤ 2 * (M_SE * ‖h‖) ^ 2 + 2 * (32 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2) * ‖h‖ ^ 2) := by
            have hu_int : ∫ y in Ioi (0 : ℝ), ouW a y * ‖ouRep ha (u : 𝓗) y‖ ^ 2 = ‖(u : 𝓗)‖ ^ 2 := by
              rw [norm_sq_eq_integral_ouRep ha hf, integral_ouMeasure_real]
            rw [hu_int]
            exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_coarse 2) zero_le_two)
              (mul_le_mul_of_nonneg_left hxu_sq zero_le_two)
        _ ≤ (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) * ‖h‖ ^ 2 := by
            have : 0 ≤ M_SE ^ 2 * ‖h‖ ^ 2 := by positivity
            linarith only [this, show 2 * (M_SE * ‖h‖) ^ 2 + 2 * (32 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2) * ‖h‖ ^ 2) =
              (2 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) * ‖h‖ ^ 2 by ring]
    -- Apply real Cauchy–Schwarz `∫ f₁ f₂ ≤ √(∫ f₁²) * √(∫ f₂²)`
    have hcs : ∫ y in Ioi xZ, f₁ y * f₂ y ≤
        Real.sqrt (∫ y in Ioi xZ, f₁ y ^ 2) * Real.sqrt (∫ y in Ioi xZ, f₂ y ^ 2) := by
      have h1_pos : ∀ y ∈ Ioi xZ, 0 ≤ f₁ y := fun y hy => by
        dsimp only [f₁]; exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by linarith only [hxZ0, mem_Ioi.mp hy])
      have h2_pos : ∀ y ∈ Ioi xZ, 0 ≤ f₂ y := fun y hy => by
        dsimp only [f₂]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hxZ0, mem_Ioi.mp hy])) (norm_nonneg _)
      have hprod_int : IntegrableOn (fun y => f₁ y * f₂ y) (Ioi xZ) :=
        (hI0_u.mono_set (Ioi_subset_Ioi hxZ0.le)).congr_fun (fun y hy => hprod_eq y hy) measurableSet_Ioi
      -- Elementary `a b ≤ (t/2) a² + (1/(2t)) b²` with `t = √(∫ f₂²) / √(∫ f₁²)`
      let I₁ := ∫ y in Ioi xZ, f₁ y ^ 2
      let I₂ := ∫ y in Ioi xZ, f₂ y ^ 2
      have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
      have hI₂0 : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
      rcases hI₁0.eq_or_lt with h1z | h1p
      · have h0 : ∀ᵐ y ∂(volume.restrict (Ioi xZ)), f₁ y ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hIf1).mp h1z.symm
        have hmul0 : ∀ᵐ y ∂(volume.restrict (Ioi xZ)), f₁ y * f₂ y = 0 :=
          h0.mono fun y hy => by rw [sq_eq_zero_iff.mp hy, zero_mul]
        rw [integral_congr_ae hmul0, integral_zero]; positivity
      · rcases hI₂0.eq_or_lt with h2z | h2p
        · have h0 : ∀ᵐ y ∂(volume.restrict (Ioi xZ)), f₂ y ^ 2 = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hIf2).mp h2z.symm
          have hmul0 : ∀ᵐ y ∂(volume.restrict (Ioi xZ)), f₁ y * f₂ y = 0 :=
            h0.mono fun y hy => by rw [sq_eq_zero_iff.mp hy, mul_zero]
          rw [integral_congr_ae hmul0, integral_zero]; positivity
        · let t : ℝ := Real.sqrt I₂ / Real.sqrt I₁
          have ht0 : 0 < t := div_pos (Real.sqrt_pos.mpr h2p) (Real.sqrt_pos.mpr h1p)
          have hpt : ∀ y ∈ Ioi xZ, f₁ y * f₂ y ≤ (t / 2) * f₁ y ^ 2 + (1 / (2 * t)) * f₂ y ^ 2 := fun y _ => by
            have hsq := sq_nonneg (Real.sqrt t * f₁ y - f₂ y / Real.sqrt t)
            have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
            have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
            have hexp : (Real.sqrt t * f₁ y - f₂ y / Real.sqrt t) ^ 2 =
                t * f₁ y ^ 2 - 2 * (f₁ y * f₂ y) + f₂ y ^ 2 / t := by
              field_simp [hst]; rw [hst2]; ring
            linarith only [hsq, hexp, show (1 / (2 * t)) * f₂ y ^ 2 = (f₂ y ^ 2 / t) / 2 by ring]
          have hI_cs : IntegrableOn (fun y => (t / 2) * f₁ y ^ 2 + (1 / (2 * t)) * f₂ y ^ 2) (Ioi xZ) :=
            (hIf1.const_mul (t / 2)).add (hIf2.const_mul (1 / (2 * t)))
          have hmono := setIntegral_mono_on hprod_int hI_cs measurableSet_Ioi hpt
          rw [integral_add (hIf1.const_mul _) (hIf2.const_mul _), integral_const_mul, integral_const_mul] at hmono
          have heval : t / 2 * I₁ + 1 / (2 * t) * I₂ = Real.sqrt I₁ * Real.sqrt I₂ := by
            dsimp only [t]
            have h1 : Real.sqrt I₁ ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
            have h2 : Real.sqrt I₂ ≠ 0 := (Real.sqrt_pos.mpr h2p).ne'
            have hs1 : Real.sqrt I₁ ^ 2 = I₁ := Real.sq_sqrt h1p.le
            have hs2 : Real.sqrt I₂ ^ 2 = I₂ := Real.sq_sqrt h2p.le
            field_simp [h1, h2]
            calc Real.sqrt I₂ ^ 2 * I₁ + Real.sqrt I₁ ^ 2 * I₂
                = I₂ * I₁ + I₁ * I₂ := by rw [hs1, hs2]
              _ = I₂ * I₁ * 2 := by ring
              _ = Real.sqrt I₂ ^ 2 * Real.sqrt I₁ ^ 2 * 2 := by rw [hs1, hs2]
          exact hmono.trans_eq heval
    rw [setIntegral_congr_fun measurableSet_Ioi hprod_eq]
    have hs1 : Real.sqrt (∫ y in Ioi xZ, f₁ y ^ 2) ≤ (M_SE / (Real.sqrt c_hot * Ps)) * ‖h‖ := by
      calc _ ≤ Real.sqrt ((M_SE ^ 2 / (c_hot * Ps ^ 2)) * ‖h‖ ^ 2) := Real.sqrt_le_sqrt hB1
        _ = (M_SE / (Real.sqrt c_hot * Ps)) * ‖h‖ := by
            rw [← Real.sqrt_sq (show 0 ≤ (M_SE / (Real.sqrt c_hot * Ps)) * ‖h‖ by positivity)]
            congr 1; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hc0.le]
    have hs2 : Real.sqrt (∫ y in Ioi xZ, f₂ y ^ 2) ≤
        Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) * ‖h‖ := by
      calc _ ≤ Real.sqrt ((4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) * ‖h‖ ^ 2) :=
            Real.sqrt_le_sqrt hB2
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg h)]
    calc ∫ y in Ioi xZ, f₁ y * f₂ y
        ≤ ((M_SE / (Real.sqrt c_hot * Ps)) * ‖h‖) *
            (Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) * ‖h‖) :=
          hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = (M_SE / Real.sqrt c_hot) *
            Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) / Ps * ‖h‖ ^ 2 := by
          ring
  -- Add Part A + Part B and take square root!
  have hsum : ‖(u : 𝓗)‖ ^ 2 ≤
      (2 * K_conj ^ 2 + (M_SE / Real.sqrt c_hot) *
        Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2))) / Ps * ‖h‖ ^ 2 := by
    rw [hnorm_split]
    linarith only [hpartA, hpartB,
      show 2 * K_conj ^ 2 / Ps * ‖h‖ ^ 2 +
          (M_SE / Real.sqrt c_hot) *
            Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2)) / Ps * ‖h‖ ^ 2 =
        (2 * K_conj ^ 2 + (M_SE / Real.sqrt c_hot) *
          Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2))) / Ps * ‖h‖ ^ 2 by ring]
  have hrhs_sq : (Real.sqrt (2 * K_conj ^ 2 + (M_SE / Real.sqrt c_hot) *
      Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2))) /
      Real.sqrt Ps * ‖h‖) ^ 2 =
    (2 * K_conj ^ 2 + (M_SE / Real.sqrt c_hot) *
      Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2))) / Ps * ‖h‖ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hPs0.le]
  rw [← Real.sqrt_sq (norm_nonneg (u : 𝓗)), ← Real.sqrt_sq (by positivity : 0 ≤
    Real.sqrt (2 * K_conj ^ 2 + (M_SE / Real.sqrt c_hot) *
      Real.sqrt (4 * M_SE ^ 2 + 64 * (Real.sqrt Λ_r * M_SE + M_SE) / ((1 - ν) * a ^ 2))) /
      Real.sqrt Ps * ‖h‖)]
  exact Real.sqrt_le_sqrt (hsum.trans_eq hrhs_sq.symm)

end HotAdjAndAmbientCol

end ThermoBlowup.BurnRows
