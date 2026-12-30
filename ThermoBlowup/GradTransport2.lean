/-
Copyright (c) 2026. All rights reserved.

# Track G, File 2: Odd 2-periodic extension, weighted heat-derivative bounds, and global classical existence for `u_θ = u_yy + β(θ) y u_y` on `[0, T] × [0, 1]`

This file establishes Milestone G2 (Part 1) for Theorem `coldgradv5:theorem`:

1. **The even 2-periodic triangle distance `triDist y = dist(y, 2ℤ)`**:
   `0 ≤ triDist y ≤ 1`, even, 2-periodic, 1-Lipschitz (`abs_triDist_sub_le`), equals `y` on
   `[0, 1]`, and `triDist y ^ 2` is smooth away from `2ℤ + 1`.
2. **The odd 2-periodic extension `oddExt f`** and even 2-periodic extension `evenExt f`:
   preserves measurability, bounds, continuity (when `f 0 = f 1 = 0`), `C¹` regularity
   (`oddExt_hasDerivAt`), and odd/2-periodic symmetry under `heatSG` and `heatSGx`.
3. **Weighted `L^∞` and `L¹` bounds on `heatSGx t g`** with weight `W_B(y) = exp(B * triDist y ^ 2)`:
   * `weighted_heatSGx_sup`: `W_B(y) |∂_y S(t) g(y)| ≤ 2 exp(8 B² t) / √(π t) * S`;
   * `weighted_heatSGx_L1`: `∫_0^1 W_B |∂_y S(t) g| ≤ 4 exp(8 B² t) / √(π t) * ∫_0^1 W_B |g|`.
4. **Global classical existence (`dirichlet_drift_exists`)**:
   For any `T > 0`, `C¹` drift coefficient `β` on `[0, T]`, and `C¹` odd 2-periodic initial datum
   `u₀`, there exists a classical solution `u` of
   `u_θ = u_yy + β(θ) y u_y` on `(0, T] × [0, 1]`, `u(θ, 0) = u(θ, 1) = 0`, `u(0, y) = u₀(y)`,
   with `u, u_y` jointly continuous on `[0, T] × [0, 1]`, `u_θ, u_yy` jointly continuous on
   `(0, T] × [0, 1]`, and `u ≥ 0` whenever `u₀ ≥ 0` on `[0, 1]`.

   Proof: the integrating factor `v(θ, y) = exp(β(θ) y² / 4) u(θ, y)` eliminates the first-order
   drift and solves `v_θ = v_yy + c̃(θ, y) v` with an even 2-periodic potential `c̃`; the global
   Bielecki contraction on `ℝ × ℝ →ᵇ ℝ` yields an odd 2-periodic mild solution `v` on `[0, T]` in
   one step, whose source `h = c̃ v` is globally `C¹` in space (since `v` vanishes at all integers,
   cancelling the corners of `triDist²` at odd integers), so `DuhamelOp.lean` upgrades `v` directly
   to a global `C^{1,2}` classical solution.
-/
import ThermoBlowup.DuhamelOp
import ThermoBlowup.LocalExistence
import ThermoBlowup.ParabolicComparison
import ThermoBlowup.MovingIntegral
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.Prod

open Real Set MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal

namespace ThermoBlowup.GradTransport

/-! ### 1. The even 2-periodic triangle distance `triDist` -/

/-- The representative of `y mod 2` in `[-1, 1)`. -/
noncomputable def triShift (y : ℝ) : ℝ := y - 2 * (⌊(y + 1) / 2⌋ : ℝ)

/-- The even 2-periodic distance from `y` to `2ℤ`, taking values in `[0, 1]`. -/
noncomputable def triDist (y : ℝ) : ℝ := |triShift y|

lemma triShift_mem (y : ℝ) : -1 ≤ triShift y ∧ triShift y < 1 := by
  unfold triShift
  have h1 : (⌊(y + 1) / 2⌋ : ℝ) ≤ (y + 1) / 2 := Int.floor_le _
  have h2 : (y + 1) / 2 < (⌊(y + 1) / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

lemma triDist_nonneg (y : ℝ) : 0 ≤ triDist y := abs_nonneg _

lemma triDist_le_one (y : ℝ) : triDist y ≤ 1 := by
  unfold triDist
  have h := triShift_mem y
  rw [abs_le]
  exact ⟨h.1, h.2.le⟩

lemma triShift_add_two (y : ℝ) : triShift (y + 2) = triShift y := by
  unfold triShift
  have h : (y + 2 + 1) / 2 = (y + 1) / 2 + (1 : ℤ) := by push_cast; ring
  rw [h, Int.floor_add_intCast]
  push_cast
  ring

lemma triDist_add_two (y : ℝ) : triDist (y + 2) = triDist y := by
  unfold triDist; rw [triShift_add_two]

lemma triDist_periodic : Function.Periodic triDist 2 := triDist_add_two

lemma triShift_eq_of_Ico {y : ℝ} (h0 : -1 ≤ y) (h1 : y < 1) : triShift y = y := by
  unfold triShift
  have hf : ⌊(y + 1) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hf]
  simp

lemma triShift_one : triShift 1 = -1 := by
  unfold triShift
  have hf : ⌊((1 : ℝ) + 1) / 2⌋ = 1 := by norm_num
  rw [hf]
  norm_num

lemma triDist_of_mem_Icc {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : triDist y = y := by
  rcases h1.lt_or_eq with hlt | heq
  · unfold triDist
    rw [triShift_eq_of_Ico (by linarith) hlt, abs_of_nonneg h0]
  · subst heq
    unfold triDist
    rw [triShift_one]
    norm_num

lemma triShift_neg_of_ne {y : ℝ} (h : triShift y ≠ -1) : triShift (-y) = -triShift y := by
  have hm := triShift_mem y
  have hgt : -1 < triShift y := lt_of_le_of_ne hm.1 h.symm
  unfold triShift at hgt hm ⊢
  set k : ℤ := ⌊(y + 1) / 2⌋
  have hf : ⌊(-y + 1) / 2⌋ = -k := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hgt, hm.2]
  rw [hf]
  push_cast
  ring

lemma triShift_neg_of_eq {y : ℝ} (h : triShift y = -1) : triShift (-y) = -1 := by
  unfold triShift at h ⊢
  set k : ℤ := ⌊(y + 1) / 2⌋
  have hy : y = 2 * (k : ℝ) - 1 := by linarith
  have hf : ⌊(-y + 1) / 2⌋ = 1 - k := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hf]
  push_cast
  linarith

lemma triDist_neg (y : ℝ) : triDist (-y) = triDist y := by
  by_cases h : triShift y = -1
  · unfold triDist; rw [triShift_neg_of_eq h, h]
  · unfold triDist; rw [triShift_neg_of_ne h, abs_neg]

lemma triDist_le_abs_sub_two_mul (y : ℝ) (k : ℤ) : triDist y ≤ |y - 2 * (k : ℝ)| := by
  set m : ℤ := ⌊(y + 1) / 2⌋
  have hm := triShift_mem y
  by_cases hkm : k = m
  · subst hkm; rfl
  · have hge : (1 : ℤ) ≤ |k - m| := by
      rcases lt_or_gt_of_ne hkm with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hgeR : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by exact_mod_cast hge
    have h2 : 2 ≤ |2 * ((k : ℝ) - (m : ℝ))| := by
      rw [abs_mul, abs_two]; linarith
    have htri : |2 * ((k : ℝ) - (m : ℝ))| - |y - 2 * (m : ℝ)| ≤ |y - 2 * (k : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (2 * ((k : ℝ) - (m : ℝ))) (y - 2 * (m : ℝ))
      have e : 2 * ((k : ℝ) - (m : ℝ)) - (y - 2 * (m : ℝ)) = -(y - 2 * (k : ℝ)) := by ring
      rw [e, abs_neg] at this
      linarith
    have h1 : |y - 2 * (m : ℝ)| ≤ 1 := triDist_le_one y
    calc triDist y ≤ 1 := h1
      _ ≤ |2 * ((k : ℝ) - (m : ℝ))| - |y - 2 * (m : ℝ)| := by linarith
      _ ≤ |y - 2 * (k : ℝ)| := htri

/-- `triDist` is 1-Lipschitz on `ℝ`. -/
lemma abs_triDist_sub_le (y z : ℝ) : |triDist y - triDist z| ≤ |y - z| := by
  have h1 : ∀ a b : ℝ, triDist a - triDist b ≤ |a - b| := by
    intro a b
    set k : ℤ := ⌊(b + 1) / 2⌋
    have ha : triDist a ≤ |a - 2 * (k : ℝ)| := triDist_le_abs_sub_two_mul a k
    have hb : triDist b = |b - 2 * (k : ℝ)| := rfl
    have htri : |a - 2 * (k : ℝ)| ≤ |a - b| + |b - 2 * (k : ℝ)| := by
      have := abs_add_le (a - b) (b - 2 * (k : ℝ))
      rwa [show a - b + (b - 2 * (k : ℝ)) = a - 2 * (k : ℝ) by ring] at this
    linarith
  rw [abs_le]
  exact ⟨by have := h1 z y; rw [abs_sub_comm] at this; linarith, h1 y z⟩

lemma continuous_triDist : Continuous triDist := by
  rw [Metric.continuous_iff]
  intro y ε hε
  exact ⟨ε, hε, fun z hz => lt_of_le_of_lt (abs_triDist_sub_le z y) hz⟩

lemma measurable_triShift : Measurable triShift := by
  unfold triShift
  have hfl : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
  have h1 : Measurable fun y : ℝ => (y + 1) / 2 := (measurable_id.add measurable_const).div_const 2
  have h2 : Measurable fun y : ℝ => (⌊(y + 1) / 2⌋ : ℝ) := measurable_from_top.comp (hfl.comp h1)
  exact measurable_id.sub (measurable_const.mul h2)

/-- Away from odd integers (`triShift y ≠ -1`), `triDist²` has derivative `2 * triShift y`. -/
lemma hasDerivAt_triDist_sq {y : ℝ} (h : triShift y ≠ -1) :
    HasDerivAt (fun z => triDist z ^ 2) (2 * triShift y) y := by
  set k : ℤ := ⌊(y + 1) / 2⌋
  have hm := triShift_mem y
  have hlo : 2 * (k : ℝ) - 1 < y := by
    have : -1 < triShift y := lt_of_le_of_ne hm.1 h.symm
    unfold triShift at this; linarith
  have hhi : y < 2 * (k : ℝ) + 1 := by
    have := hm.2; unfold triShift at this; linarith
  have hev : (fun z => triDist z ^ 2) =ᶠ[𝓝 y] fun z => (z - 2 * (k : ℝ)) ^ 2 := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with z hz
    have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    show |z - 2 * (⌊(z + 1) / 2⌋ : ℝ)| ^ 2 = (z - 2 * (k : ℝ)) ^ 2
    rw [hfk, sq_abs]
  have hd : HasDerivAt (fun z => (z - 2 * (k : ℝ)) ^ 2) (2 * (y - 2 * (k : ℝ))) y := by
    refine (((hasDerivAt_id' y).sub_const (2 * (k : ℝ))).fun_pow 2).congr_deriv ?_
    push_cast; ring
  exact hd.congr_of_eventuallyEq hev

/-- At every point `y`, `triShift y` is bounded by `1` in absolute value. -/
lemma abs_triShift_le_one (y : ℝ) : |triShift y| ≤ 1 := triDist_le_one y

/-! ### 2. Odd and even 2-periodic extensions -/

/-- The odd 2-periodic extension of `f` from `(0, 1)` to `ℝ`, vanishing at all integers. -/
noncomputable def oddExt (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < triShift y then f (triShift y)
  else if triShift y < 0 ∧ triShift y ≠ -1 then -f (-triShift y)
  else 0

/-- The even 2-periodic extension of `f` from `[0, 1]` to `ℝ`. -/
noncomputable def evenExt (f : ℝ → ℝ) (y : ℝ) : ℝ := f (triDist y)

lemma oddExt_add_two (f : ℝ → ℝ) (y : ℝ) : oddExt f (y + 2) = oddExt f y := by
  unfold oddExt; rw [triShift_add_two]

lemma oddExt_periodic (f : ℝ → ℝ) : Function.Periodic (oddExt f) 2 := oddExt_add_two f

lemma evenExt_add_two (f : ℝ → ℝ) (y : ℝ) : evenExt f (y + 2) = evenExt f y := by
  unfold evenExt; rw [triDist_add_two]

lemma evenExt_neg (f : ℝ → ℝ) (y : ℝ) : evenExt f (-y) = evenExt f y := by
  unfold evenExt; rw [triDist_neg]

lemma oddExt_neg (f : ℝ → ℝ) (y : ℝ) : oddExt f (-y) = -oddExt f y := by
  unfold oddExt
  by_cases h1 : triShift y = -1
  · rw [triShift_neg_of_eq h1, h1]
    norm_num
  · rw [triShift_neg_of_ne h1]
    rcases lt_trichotomy (triShift y) 0 with hlt | hzero | hgt
    · have hL : (if 0 < -triShift y then f (-triShift y) else
          if -triShift y < 0 ∧ -triShift y ≠ -1 then -f (- -triShift y) else 0) = f (-triShift y) := by
        split_ifs <;> linarith
      have hR : (if 0 < triShift y then f (triShift y) else
          if triShift y < 0 ∧ triShift y ≠ -1 then -f (-triShift y) else 0) = -f (-triShift y) := by
        split_ifs with ha hb
        · linarith
        · rfl
        · exact (hb ⟨hlt, h1⟩).elim
      rw [hL, hR, neg_neg]
    · rw [hzero]; simp
    · have hne : -triShift y ≠ -1 := by have := (triShift_mem y).2; linarith
      have hL : (if 0 < -triShift y then f (-triShift y) else
          if -triShift y < 0 ∧ -triShift y ≠ -1 then -f (- -triShift y) else 0) = -f (triShift y) := by
        split_ifs with ha hb
        · linarith
        · rw [neg_neg]
        · exact (hb ⟨by linarith, hne⟩).elim
      have hR : (if 0 < triShift y then f (triShift y) else
          if triShift y < 0 ∧ triShift y ≠ -1 then -f (-triShift y) else 0) = f (triShift y) := by
        split_ifs <;> linarith
      rw [hL, hR]

lemma oddExt_zero (f : ℝ → ℝ) : oddExt f 0 = 0 := by
  have h := oddExt_neg f 0
  rw [neg_zero] at h
  linarith

lemma oddExt_one (f : ℝ → ℝ) : oddExt f 1 = 0 := by
  unfold oddExt; rw [triShift_one]; norm_num

lemma oddExt_int (f : ℝ → ℝ) (n : ℤ) : oddExt f (n : ℝ) = 0 := by
  have h1 : oddExt f (-(n : ℝ)) = -oddExt f (n : ℝ) := oddExt_neg f n
  have h2 : oddExt f ((n : ℝ) - 2 * (n : ℝ)) = oddExt f (n : ℝ) := by
    have hper := (oddExt_periodic f).int_mul (-n) (n : ℝ)
    have e : (n : ℝ) + (-n : ℤ) * 2 = (n : ℝ) - 2 * (n : ℝ) := by push_cast; ring
    rwa [e] at hper
  have e2 : (n : ℝ) - 2 * (n : ℝ) = -(n : ℝ) := by ring
  rw [e2] at h2
  linarith

lemma oddExt_of_Ioo (f : ℝ → ℝ) {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : oddExt f y = f y := by
  unfold oddExt
  rw [triShift_eq_of_Ico (by linarith) h1]
  simp only [h0, ↓reduceIte]

lemma oddExt_of_Icc {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 0) {y : ℝ}
    (h0 : 0 ≤ y) (h1 : y ≤ 1) : oddExt f y = f y := by
  rcases h0.eq_or_lt with rfl | h0'
  · rw [oddExt_zero, hf0]
  · rcases h1.eq_or_lt with rfl | h1'
    · rw [oddExt_one, hf1]
    · exact oddExt_of_Ioo f h0' h1'

lemma abs_oddExt_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) (y : ℝ) : |oddExt f y| ≤ M := by
  unfold oddExt
  split_ifs with h1 h2
  · exact hf _ ⟨h1.le, (triShift_mem y).2.le⟩
  · rw [abs_neg]
    exact hf _ ⟨by linarith [h2.1], by linarith [(triShift_mem y).1]⟩
  · simpa using hM

lemma abs_oddExt_eq_of_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 0) (y : ℝ) :
    |oddExt f y| = |f (triDist y)| := by
  unfold oddExt triDist
  split_ifs with h1 h2
  · rw [abs_of_pos h1]
  · rw [abs_neg, abs_of_neg h2.1]
  · push Not at h1 h2
    rcases lt_or_eq_of_le h1 with hlt | heq
    · have hm1 := h2 hlt
      rw [hm1, abs_neg, abs_one, hf1, abs_zero]
    · rw [heq, abs_zero, hf0, abs_zero]

lemma abs_oddExt_le_evenExt_abs {f : ℝ → ℝ} (y : ℝ) : |oddExt f y| ≤ |f (triDist y)| := by
  unfold oddExt triDist
  split_ifs with h1 h2
  · rw [abs_of_pos h1]
  · rw [abs_neg, abs_of_neg h2.1]
  · simp

lemma measurable_oddExt {f : ℝ → ℝ} (hf : Measurable f) : Measurable (oddExt f) := by
  unfold oddExt
  have ht := measurable_triShift
  refine Measurable.ite (measurableSet_lt measurable_const ht) (hf.comp ht) ?_
  have hne : MeasurableSet {y : ℝ | triShift y ≠ -1} :=
    (measurableSet_eq_fun ht measurable_const).compl
  refine Measurable.ite
    ((measurableSet_lt ht measurable_const).inter hne)
    ((hf.comp ht.neg).neg) measurable_const

/-- Continuity of `oddExt f` when `f` is continuous on `[0, 1]` and vanishes at `0` and `1`. -/
lemma continuous_oddExt {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) : Continuous (oddExt f) := by
  rw [continuous_iff_continuousAt]
  intro y
  set r := triShift y
  set k : ℤ := ⌊(y + 1) / 2⌋
  have hm := triShift_mem y
  rcases eq_or_ne r (-1) with hr1 | hrne
  · -- At an odd integer `y = 2k - 1`, `oddExt f y = 0` and `|oddExt f z| = |f (triDist z)| → |f 1| = 0`
    have hy0 : oddExt f y = 0 := by unfold oddExt; rw [show triShift y = -1 from hr1]; norm_num
    rw [ContinuousAt, hy0]
    have htd : ContinuousAt (fun z => |f (triDist z)|) y := by
      have h1 : ContinuousWithinAt (fun x => |f x|) (Icc 0 1) (triDist y) :=
        (hfc.abs (triDist y) ⟨triDist_nonneg y, triDist_le_one y⟩)
      have h2 : Tendsto triDist (𝓝 y) (𝓝[Icc 0 1] (triDist y)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_triDist.continuousAt) (Eventually.of_forall fun z => ⟨triDist_nonneg z, triDist_le_one z⟩)
      exact h1.tendsto.comp h2
    have hlim : Tendsto (fun z => |f (triDist z)|) (𝓝 y) (𝓝 0) := by
      have hv : triDist y = 1 := by unfold triDist; rw [show triShift y = -1 from hr1]; norm_num
      simpa [hv, hf1] using htd.tendsto
    exact squeeze_zero_norm (fun z => by rw [Real.norm_eq_abs]; exact abs_oddExt_le_evenExt_abs z) hlim
  · -- Away from odd integers, `y ∈ (2k - 1, 2k + 1)` and `triShift z = z - 2k` near `y`
    have hlo : 2 * (k : ℝ) - 1 < y := by
      have : -1 < r := lt_of_le_of_ne hm.1 hrne.symm
      unfold r triShift at this; linarith
    have hhi : y < 2 * (k : ℝ) + 1 := by
      have := hm.2; unfold r triShift at this; linarith
    rcases lt_trichotomy r 0 with hneg | hzero | hpos
    · have hlt0 : y < 2 * (k : ℝ) := by unfold r triShift at hneg; linarith
      have hev : oddExt f =ᶠ[𝓝 y] fun z => -f (2 * (k : ℝ) - z) := by
        filter_upwards [Ioo_mem_nhds hlo hlt0] with z hz
        have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        unfold oddExt
        rw [htz]
        split_ifs with hA hB
        · exfalso; linarith [hz.2]
        · ring_nf
        · exfalso; exact hB ⟨by linarith [hz.2], by linarith [hz.1]⟩
      refine ContinuousAt.congr ?_ hev.symm
      have hmem : 2 * (k : ℝ) - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact (ContinuousAt.comp (g := f) (hfc.continuousAt (Icc_mem_nhds hmem.1 hmem.2))
        (by fun_prop : Continuous fun z : ℝ => 2 * (k : ℝ) - z).continuousAt).neg
    · -- `y = 2k`: `|oddExt f z| = |f (triDist z)| → |f 0| = 0`
      have hy0 : oddExt f y = 0 := by unfold oddExt; rw [show triShift y = 0 from hzero]; norm_num
      rw [ContinuousAt, hy0]
      have h1 : ContinuousWithinAt (fun x => |f x|) (Icc 0 1) (triDist y) :=
        hfc.abs (triDist y) ⟨triDist_nonneg y, triDist_le_one y⟩
      have h2 : Tendsto triDist (𝓝 y) (𝓝[Icc 0 1] (triDist y)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          continuous_triDist.continuousAt (Eventually.of_forall fun z => ⟨triDist_nonneg z, triDist_le_one z⟩)
      have hlim : Tendsto (fun z => |f (triDist z)|) (𝓝 y) (𝓝 0) := by
        have hv : triDist y = 0 := by unfold triDist; rw [show triShift y = 0 from hzero]; norm_num
        simpa [Function.comp_def, hv, hf0] using h1.tendsto.comp h2
      exact squeeze_zero_norm (fun z => by rw [Real.norm_eq_abs]; exact abs_oddExt_le_evenExt_abs z) hlim
    · have hgt0 : 2 * (k : ℝ) < y := by unfold r triShift at hpos; linarith
      have hev : oddExt f =ᶠ[𝓝 y] fun z => f (z - 2 * (k : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hgt0 hhi] with z hz
        have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        unfold oddExt
        have hposz : 0 < z - 2 * (k : ℝ) := by linarith [hz.1]
        rw [htz]; simp only [hposz, ↓reduceIte]
      refine ContinuousAt.congr ?_ hev.symm
      have hmem : y - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact ContinuousAt.comp (g := f) (hfc.continuousAt (Icc_mem_nhds hmem.1 hmem.2))
        (by fun_prop : Continuous fun z : ℝ => z - 2 * (k : ℝ)).continuousAt

/-- Differentiability of `oddExt f`: if `f` has derivative `f'` on `[0, 1]` with `f 0 = f 1 = 0`,
then `oddExt f` has derivative `evenExt f'` everywhere on `ℝ`. -/
lemma oddExt_hasDerivAt {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hfd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) (y : ℝ) :
    HasDerivAt (oddExt f) (evenExt f' y) y := by
  set r := triShift y
  set k : ℤ := ⌊(y + 1) / 2⌋
  have hm := triShift_mem y
  rcases eq_or_ne r (-1) with hr1 | hrne
  · -- At an odd integer `y = 2k - 1`, check left and right difference quotients
    have hy : y = 2 * (k : ℝ) - 1 := by unfold r triShift at hr1; linarith
    have htd : triDist y = 1 := by unfold triDist; rw [show triShift y = -1 from hr1]; norm_num
    have hy0 : oddExt f y = 0 := by unfold oddExt; rw [show triShift y = -1 from hr1]; norm_num
    unfold evenExt; rw [htd]
    rw [hasDerivAt_iff_tendsto_slope]
    have hleft : Tendsto (slope (oddExt f) y) (𝓝[<] y) (𝓝 (f' 1)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hfd 1 ⟨zero_le_one, le_rfl⟩)
      have hmap : Tendsto (fun z => z - 2 * ((k - 1 : ℤ) : ℝ)) (𝓝[<] y) (𝓝[Icc 0 1 \ {1}] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun z : ℝ => z - 2 * ((k - 1 : ℤ) : ℝ) := by fun_prop
          have := hc.tendsto y
          have ev : y - 2 * ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; linarith
          rw [ev] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (show y - 1 < y by linarith)] with z hz
          push_cast
          exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, by simp; linarith [hz.2]⟩
      refine (h1.comp hmap).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show y - 1 < y by linarith)] with z hz
      have hfk : ⌊(z + 1) / 2⌋ = k - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hz.1, hz.2]
      have htz : triShift z = z - 2 * ((k - 1 : ℤ) : ℝ) := by unfold triShift; rw [hfk]
      have hpos : 0 < triShift z := by rw [htz]; push_cast; linarith [hz.1]
      have hoz : oddExt f z = f (z - 2 * ((k - 1 : ℤ) : ℝ)) := by
        unfold oddExt; rw [htz] at hpos ⊢; simp only [hpos, ↓reduceIte]
      simp only [Function.comp_apply, slope_def_field, hoz, hy0, hf1, sub_zero]
      congr 1; push_cast; linarith
    have hright : Tendsto (slope (oddExt f) y) (𝓝[>] y) (𝓝 (f' 1)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hfd 1 ⟨zero_le_one, le_rfl⟩)
      have hmap : Tendsto (fun z => 2 * (k : ℝ) - z) (𝓝[>] y) (𝓝[Icc 0 1 \ {1}] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun z : ℝ => 2 * (k : ℝ) - z := by fun_prop
          have := hc.tendsto y
          have ev : 2 * (k : ℝ) - y = 1 := by linarith
          rw [ev] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (show y < y + 1 by linarith)] with z hz
          exact ⟨⟨by linarith [hz.2], by linarith [hz.1]⟩, by simp; linarith [hz.1]⟩
      refine (h1.comp hmap).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show y < y + 1 by linarith)] with z hz
      have hfk : ⌊(z + 1) / 2⌋ = k := by
        rw [Int.floor_eq_iff]; constructor <;> linarith [hz.1, hz.2]
      have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
      have hneg : triShift z < 0 := by rw [htz]; linarith [hz.2]
      have hne1 : triShift z ≠ -1 := by rw [htz]; linarith [hz.1]
      have hoz : oddExt f z = -f (2 * (k : ℝ) - z) := by
        unfold oddExt; rw [htz] at hneg hne1 ⊢
        split_ifs with hA hB
        · exfalso; linarith
        · ring_nf
        · exfalso; exact hB ⟨hneg, hne1⟩
      simp only [Function.comp_apply, slope_def_field, hoz, hy0, hf1, sub_zero]
      have hden : 2 * (k : ℝ) - z - 1 = -(z - y) := by linarith
      rw [hden, div_neg, neg_div]
    rw [show ({y}ᶜ : Set ℝ) = Iio y ∪ Ioi y from (Iio_union_Ioi).symm, nhdsWithin_union]
    exact hleft.sup hright
  · have hlo : 2 * (k : ℝ) - 1 < y := by
      have : -1 < r := lt_of_le_of_ne hm.1 hrne.symm
      unfold r triShift at this; linarith
    have hhi : y < 2 * (k : ℝ) + 1 := by
      have := hm.2; unfold r triShift at this; linarith
    rcases lt_trichotomy r 0 with hneg | hzero | hpos
    · have hlt0 : y < 2 * (k : ℝ) := by unfold r triShift at hneg; linarith
      have hev : oddExt f =ᶠ[𝓝 y] fun z => -f (2 * (k : ℝ) - z) := by
        filter_upwards [Ioo_mem_nhds hlo hlt0] with z hz
        have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        unfold oddExt
        rw [htz]
        split_ifs with hA hB
        · exfalso; linarith [hz.2]
        · ring_nf
        · exfalso; exact hB ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hmem : 2 * (k : ℝ) - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hd0 : HasDerivAt f (f' (2 * (k : ℝ) - y)) (2 * (k : ℝ) - y) :=
        (hfd _ (Ioo_subset_Icc_self hmem)).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
      have hd1 := (hd0.comp y ((hasDerivAt_id' y).const_sub (2 * (k : ℝ)))).neg
      have htd : triDist y = 2 * (k : ℝ) - y := by
        unfold triDist
        rw [show triShift y = y - 2 * (k : ℝ) from rfl, abs_of_neg (by linarith)]
        ring
      unfold evenExt; rw [htd]
      refine (hd1.congr_deriv (by ring)).congr_of_eventuallyEq hev
    · -- At an even integer `y = 2k`, check left and right difference quotients
      have hy : y = 2 * (k : ℝ) := by unfold r triShift at hzero; linarith
      have htd : triDist y = 0 := by unfold triDist; rw [show triShift y = 0 from hzero, abs_zero]
      have hy0 : oddExt f y = 0 := by unfold oddExt; rw [show triShift y = 0 from hzero]; norm_num
      unfold evenExt; rw [htd]
      rw [hasDerivAt_iff_tendsto_slope]
      have hleft : Tendsto (slope (oddExt f) y) (𝓝[<] y) (𝓝 (f' 0)) := by
        have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hfd 0 ⟨le_rfl, zero_le_one⟩)
        have hmap : Tendsto (fun z => 2 * (k : ℝ) - z) (𝓝[<] y) (𝓝[Icc 0 1 \ {0}] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous fun z : ℝ => 2 * (k : ℝ) - z := by fun_prop
            have := hc.tendsto y
            rw [show 2 * (k : ℝ) - y = 0 by linarith] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT (show y - 1 < y by linarith)] with z hz
            exact ⟨⟨by linarith [hz.2], by linarith [hz.1]⟩, by simp; linarith [hz.2]⟩
        refine (h1.comp hmap).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show y - 1 < y by linarith)] with z hz
        have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        have hneg : triShift z < 0 := by rw [htz]; linarith [hz.2]
        have hne1 : triShift z ≠ -1 := by rw [htz]; linarith [hz.1]
        have hoz : oddExt f z = -f (2 * (k : ℝ) - z) := by
          unfold oddExt; rw [htz] at hneg hne1 ⊢
          split_ifs with hA hB
          · exfalso; linarith
          · ring_nf
          · exfalso; exact hB ⟨hneg, hne1⟩
        simp only [Function.comp_apply, slope_def_field, hoz, hy0, hf0, sub_zero]
        have hden : 2 * (k : ℝ) - z = -(z - y) := by linarith
        rw [hden, div_neg, neg_div]
      have hright : Tendsto (slope (oddExt f) y) (𝓝[>] y) (𝓝 (f' 0)) := by
        have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hfd 0 ⟨le_rfl, zero_le_one⟩)
        have hmap : Tendsto (fun z => z - 2 * (k : ℝ)) (𝓝[>] y) (𝓝[Icc 0 1 \ {0}] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous fun z : ℝ => z - 2 * (k : ℝ) := by fun_prop
            have := hc.tendsto y
            rw [show y - 2 * (k : ℝ) = 0 by linarith] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (show y < y + 1 by linarith)] with z hz
            exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, by simp; linarith [hz.1]⟩
        refine (h1.comp hmap).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show y < y + 1 by linarith)] with z hz
        have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        have hpos : 0 < triShift z := by rw [htz]; linarith [hz.1]
        have hoz : oddExt f z = f (z - 2 * (k : ℝ)) := by
          unfold oddExt; rw [htz] at hpos ⊢; simp only [hpos, ↓reduceIte]
        simp only [Function.comp_apply, slope_def_field, hoz, hy0, hf0, sub_zero]
        congr 1; linarith
      rw [show ({y}ᶜ : Set ℝ) = Iio y ∪ Ioi y from (Iio_union_Ioi).symm, nhdsWithin_union]
      exact hleft.sup hright
    · have hgt0 : 2 * (k : ℝ) < y := by unfold r triShift at hpos; linarith
      have hev : oddExt f =ᶠ[𝓝 y] fun z => f (z - 2 * (k : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hgt0 hhi] with z hz
        have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htz : triShift z = z - 2 * (k : ℝ) := by unfold triShift; rw [hfk]
        unfold oddExt
        have hposz : 0 < z - 2 * (k : ℝ) := by linarith [hz.1]
        rw [htz]; simp only [hposz, ↓reduceIte]
      have hmem : y - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hd0 : HasDerivAt f (f' (y - 2 * (k : ℝ))) (y - 2 * (k : ℝ)) :=
        (hfd _ (Ioo_subset_Icc_self hmem)).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
      have hd1 := hd0.comp y ((hasDerivAt_id' y).sub_const (2 * (k : ℝ)))
      have htd : triDist y = y - 2 * (k : ℝ) := by
        unfold triDist
        rw [show triShift y = y - 2 * (k : ℝ) from rfl, abs_of_pos (by linarith)]
      unfold evenExt; rw [htd]
      refine (hd1.congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Symmetry of `heatSG`: preserves oddness and 2-periodicity. -/
lemma heatSG_neg {t : ℝ} {φ : ℝ → ℝ} (hodd : ∀ y, φ (-y) = -φ y) (x : ℝ) :
    heatSG t φ (-x) = -heatSG t φ x := by
  unfold heatSG
  rw [← integral_neg]
  have h := integral_neg_eq_self (fun y => heatKernel t (-x - y) * φ y) volume
  rw [← h]
  congr 1
  funext y
  rw [show -x - -y = -(x - y) by ring, heatKernel_neg, hodd y]
  ring

lemma heatSG_add_two {t : ℝ} {φ : ℝ → ℝ} (hper : ∀ y, φ (y + 2) = φ y) (x : ℝ) :
    heatSG t φ (x + 2) = heatSG t φ x := by
  unfold heatSG
  have h := integral_add_right_eq_self (fun y => heatKernel t (x + 2 - y) * φ y) (μ := volume) 2
  rw [← h]
  congr 1
  funext y
  rw [show x + 2 - (y + 2) = x - y by ring, hper y]

/-! ### 3. Weighted Gaussian derivative bounds for `heatSGx` -/

/-- The even 2-periodic Gaussian weight `W_B(y) = exp(B * triDist(y)²)`. -/
noncomputable def triWeight (B y : ℝ) : ℝ := Real.exp (B * triDist y ^ 2)

lemma triWeight_pos (B y : ℝ) : 0 < triWeight B y := Real.exp_pos _

lemma triWeight_continuous (B : ℝ) : Continuous (triWeight B) := by
  unfold triWeight; exact Real.continuous_exp.comp (continuous_const.mul (continuous_triDist.pow 2))

lemma triWeight_of_mem_Icc (B : ℝ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    triWeight B y = Real.exp (B * y ^ 2) := by
  unfold triWeight; rw [triDist_of_mem_Icc h0 h1]

lemma triWeight_ratio_le {B : ℝ} (hB : 0 ≤ B) (y ξ : ℝ) :
    triWeight B y / triWeight B ξ ≤ Real.exp (2 * B * |y - ξ|) := by
  unfold triWeight
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hdiff : triDist y ^ 2 - triDist ξ ^ 2 = (triDist y + triDist ξ) * (triDist y - triDist ξ) := by
    ring
  have hsum : triDist y + triDist ξ ≤ 2 := by linarith [triDist_le_one y, triDist_le_one ξ]
  have hsum0 : 0 ≤ triDist y + triDist ξ := add_nonneg (triDist_nonneg y) (triDist_nonneg ξ)
  have hlip : triDist y - triDist ξ ≤ |y - ξ| :=
    le_trans (le_abs_self _) (abs_triDist_sub_le y ξ)
  have hprod : (triDist y + triDist ξ) * (triDist y - triDist ξ) ≤ 2 * |y - ξ| := by
    rcases le_total 0 (triDist y - triDist ξ) with h | h
    · exact mul_le_mul hsum hlip h (by positivity)
    · have hle : (triDist y + triDist ξ) * (triDist y - triDist ξ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsum0 h
      have hge : 0 ≤ 2 * |y - ξ| := by positivity
      linarith
  have := mul_le_mul_of_nonneg_left hprod hB
  linarith

/-- Pointwise bound `|z|/(2t) G(t, z) exp(2B|z|) ≤ 2√2 exp(8B²t) * |z|/(4t) G(2t, z)`. -/
lemma weighted_heatKernelX_le {t B : ℝ} (ht : 0 < t) (z : ℝ) :
    |z| / (2 * t) * heatKernel t z * Real.exp (2 * B * |z|) ≤
      2 * √2 * Real.exp (8 * B ^ 2 * t) * (|z| / (2 * (2 * t)) * heatKernel (2 * t) z) := by
  have hyoung : 2 * B * |z| ≤ z ^ 2 / (8 * t) + 8 * B ^ 2 * t := by
    have hsq : 0 ≤ (|z| - 8 * B * t) ^ 2 := sq_nonneg _
    have habs : |z| ^ 2 = z ^ 2 := sq_abs z
    have h1 : 16 * B * t * |z| ≤ z ^ 2 + 64 * B ^ 2 * t ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * t)
    have e1 : 16 * B * t * |z| / (8 * t) = 2 * B * |z| := by field_simp; ring
    have e2 : (z ^ 2 + 64 * B ^ 2 * t ^ 2) / (8 * t) = z ^ 2 / (8 * t) + 8 * B ^ 2 * t := by
      field_simp; ring
    linarith
  have hexp : Real.exp (-z ^ 2 / (4 * t)) * Real.exp (2 * B * |z|) ≤
      Real.exp (8 * B ^ 2 * t) * Real.exp (-z ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : -z ^ 2 / (4 * t) + (z ^ 2 / (8 * t) + 8 * B ^ 2 * t) =
        8 * B ^ 2 * t + -z ^ 2 / (4 * (2 * t)) := by field_simp; ring
    linarith
  have hsq : √(4 * π * (2 * t)) = √2 * √(4 * π * t) := by
    rw [show 4 * π * (2 * t) = 2 * (4 * π * t) by ring, Real.sqrt_mul (by norm_num)]
  have hq0 : 0 < √(4 * π * t) := sqrt_four_pi_pos ht
  have h20 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  unfold heatKernel
  rw [hsq, mul_inv]
  have hrhs : 2 * √2 * Real.exp (8 * B ^ 2 * t) *
      (|z| / (2 * (2 * t)) * ((√2)⁻¹ * (√(4 * π * t))⁻¹ * Real.exp (-z ^ 2 / (4 * (2 * t))))) =
      |z| / (2 * t) * (√(4 * π * t))⁻¹ *
        (Real.exp (8 * B ^ 2 * t) * Real.exp (-z ^ 2 / (4 * (2 * t)))) := by
    field_simp
  rw [hrhs]
  have hlhs : |z| / (2 * t) * ((√(4 * π * t))⁻¹ * Real.exp (-z ^ 2 / (4 * t))) *
      Real.exp (2 * B * |z|) =
      |z| / (2 * t) * (√(4 * π * t))⁻¹ *
        (Real.exp (-z ^ 2 / (4 * t)) * Real.exp (2 * B * |z|)) := by ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))

lemma integrable_weighted_heatKernelX {t B : ℝ} (ht : 0 < t) :
    Integrable (fun z => |z| / (2 * t) * heatKernel t z * Real.exp (2 * B * |z|)) := by
  have hint := (integrable_abs_heatKernel_x (show 0 < 2 * t by linarith)).const_mul
    (2 * √2 * Real.exp (8 * B ^ 2 * t))
  refine hint.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((continuous_abs.div_const _).mul heatKernel_continuous |>.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _))
      (Real.exp_pos _).le)]
    exact weighted_heatKernelX_le ht z

/-- Weighted Gaussian derivative integral:
`∫ |z|/(2t) G(t, z) exp(2B|z|) dz ≤ 2 exp(8B²t) / √(π t)`. -/
theorem integral_weighted_heatKernelX_le {t B : ℝ} (ht : 0 < t) :
    (∫ z, |z| / (2 * t) * heatKernel t z * Real.exp (2 * B * |z|)) ≤
      2 * Real.exp (8 * B ^ 2 * t) / √(π * t) := by
  have h1 := integral_mono (integrable_weighted_heatKernelX (B := B) ht)
    ((integrable_abs_heatKernel_x (show 0 < 2 * t by linarith)).const_mul
      (2 * √2 * Real.exp (8 * B ^ 2 * t)))
    (fun z => weighted_heatKernelX_le ht z)
  rw [integral_const_mul, integral_abs_heatKernel_x (show 0 < 2 * t by linarith)] at h1
  have hsq : √(π * (2 * t)) = √2 * √(π * t) := by
    rw [show π * (2 * t) = 2 * (π * t) by ring, Real.sqrt_mul (by norm_num)]
  rw [hsq] at h1
  have h20 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hpt : 0 < √(π * t) := Real.sqrt_pos.mpr (by positivity)
  have e : 2 * √2 * Real.exp (8 * B ^ 2 * t) * (1 / (√2 * √(π * t))) =
      2 * Real.exp (8 * B ^ 2 * t) / √(π * t) := by field_simp
  linarith

/-- **Weighted `L^∞` bound for `heatSGx t g`** on odd 2-periodic functions `g`:
if `W_B(η) |g η| ≤ S` on `[0, 1]`, then `W_B(y) |heatSGx t g y| ≤ 2 exp(8B²t)/√(π t) * S`. -/
theorem weighted_heatSGx_sup {t B S : ℝ} (ht : 0 < t) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hodd : ∀ y, g (-y) = -g y) (hper : ∀ y, g (y + 2) = g y)
    (hS : ∀ η ∈ Icc (0 : ℝ) 1, triWeight B η * |g η| ≤ S) (y : ℝ) :
    triWeight B y * |heatSGx t g y| ≤ 2 * Real.exp (8 * B ^ 2 * t) / √(π * t) * S := by
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (triWeight_pos B 0).le (abs_nonneg _))
    (hS 0 ⟨le_rfl, zero_le_one⟩)
  have hall : ∀ ξ, triWeight B ξ * |g ξ| ≤ S := by
    intro ξ
    have hmem : triDist ξ ∈ Icc (0 : ℝ) 1 := ⟨triDist_nonneg ξ, triDist_le_one ξ⟩
    have htri : |g ξ| = |g (triDist ξ)| := by
      set k : ℤ := ⌊(ξ + 1) / 2⌋
      have h1 : g (ξ - 2 * (k : ℝ)) = g ξ := by
        have hp := (Function.Periodic.int_mul (show Function.Periodic g 2 from hper) (-k) ξ)
        have e : ξ + (-k : ℤ) * 2 = ξ - 2 * (k : ℝ) := by push_cast; ring
        rwa [e] at hp
      unfold triDist triShift
      rw [← h1]
      rcases le_total 0 (ξ - 2 * (k : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hodd, abs_neg]
    have hW : triWeight B ξ = triWeight B (triDist ξ) := by
      unfold triWeight; rw [triDist_of_mem_Icc hmem.1 hmem.2]
    rw [hW, htri]
    exact hS (triDist ξ) hmem
  have hint : Integrable (fun ξ =>
      (|y - ξ| / (2 * t) * heatKernel t (y - ξ) * Real.exp (2 * B * |y - ξ|)) * S) :=
    ((integrable_weighted_heatKernelX (B := B) ht).comp_sub_left y).mul_const S
  have hval : (∫ ξ, (|y - ξ| / (2 * t) * heatKernel t (y - ξ) * Real.exp (2 * B * |y - ξ|)) * S) =
      (∫ z, |z| / (2 * t) * heatKernel t z * Real.exp (2 * B * |z|)) * S := by
    rw [integral_mul_const, integral_sub_left_eq_self
      (fun z => |z| / (2 * t) * heatKernel t z * Real.exp (2 * B * |z|)) volume y]
  have hWpos := triWeight_pos B y
  have hbound : ‖∫ ξ, triWeight B y * (heatKernelX t (y - ξ) * g ξ)‖ ≤
      ∫ ξ, (|y - ξ| / (2 * t) * heatKernel t (y - ξ) * Real.exp (2 * B * |y - ξ|)) * S := by
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hWpos, abs_heatKernelX _ _ ht]
    have hWξ := triWeight_pos B ξ
    have hrat := triWeight_ratio_le hB y ξ
    have hξ := hall ξ
    have hsplit : triWeight B y * (|y - ξ| / (2 * t) * heatKernel t (y - ξ) * |g ξ|) =
        (|y - ξ| / (2 * t) * heatKernel t (y - ξ)) * (triWeight B y / triWeight B ξ) *
          (triWeight B ξ * |g ξ|) := by field_simp
    rw [hsplit]
    have hKnn : 0 ≤ |y - ξ| / (2 * t) * heatKernel t (y - ξ) :=
      mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _)
    calc (|y - ξ| / (2 * t) * heatKernel t (y - ξ)) * (triWeight B y / triWeight B ξ) *
          (triWeight B ξ * |g ξ|)
        ≤ (|y - ξ| / (2 * t) * heatKernel t (y - ξ)) * Real.exp (2 * B * |y - ξ|) * S := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hrat hKnn) hξ
            (mul_nonneg hWξ.le (abs_nonneg _)) (by positivity)
      _ = (|y - ξ| / (2 * t) * heatKernel t (y - ξ) * Real.exp (2 * B * |y - ξ|)) * S := by ring
  rw [integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hWpos, hval] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (integral_weighted_heatKernelX_le ht) hS0)

/-- For an even 2-periodic nonnegative integrable function `h` on `ℝ`,
`∫ y in 0..1, h (y - z) ≤ 2 * ∫ η in 0..1, h η`. -/
lemma intervalIntegral_shift_even_periodic_le {h : ℝ → ℝ} (heven : ∀ y, h (-y) = h y)
    (hper : Function.Periodic h 2) (hnn : ∀ y, 0 ≤ h y)
    (hint : ∀ a b, IntervalIntegrable h volume a b) (z : ℝ) :
    (∫ y in (0 : ℝ)..1, h (y - z)) ≤ 2 * ∫ η in (0 : ℝ)..1, h η := by
  have h1 : (∫ y in (0 : ℝ)..1, h (y - z)) = ∫ u in (-z)..(1 - z), h u := by
    simp [intervalIntegral.integral_comp_sub_right]
  have h2 : (∫ u in (-z)..(1 - z), h u) ≤ ∫ u in (-z)..(2 - z), h u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-z) (1 - z)) (hint (1 - z) (2 - z))]
    have hnonneg : 0 ≤ ∫ u in (1 - z)..(2 - z), h u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => hnn u
    linarith
  have h3 : (∫ u in (-z)..(2 - z), h u) = ∫ u in (0 : ℝ)..2, h u := by
    have := hper.intervalIntegral_add_eq (-z) 0
    have e1 : -z + 2 = 2 - z := by ring
    rw [e1, zero_add] at this
    exact this
  have h4 : (∫ u in (0 : ℝ)..2, h u) = 2 * ∫ η in (0 : ℝ)..1, h η := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2)]
    have hsym : (∫ u in (1 : ℝ)..2, h u) = ∫ η in (0 : ℝ)..1, h η := by
      have := intervalIntegral.integral_comp_sub_left h (2 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [show (2 : ℝ) - 1 = 1 by norm_num, sub_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun η _ => ?_
      have e : 2 - η = -η + 2 := by ring
      rw [e, hper (-η), heven η]
    linarith
  linarith

/-- **Weighted `L¹` bound for `heatSGx t g`** on odd 2-periodic bounded measurable functions `g`:
`∫_0^1 W_B(y) |heatSGx t g y| dy ≤ 4 exp(8B²t)/√(π t) * ∫_0^1 W_B(η) |g η| dη`. -/
theorem weighted_heatSGx_L1 {t B M : ℝ} (ht : 0 < t) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hgmeas : Measurable g) (hgbdd : ∀ y, |g y| ≤ M)
    (hodd : ∀ y, g (-y) = -g y) (hper : ∀ y, g (y + 2) = g y) :
    (∫ y in (0 : ℝ)..1, triWeight B y * |heatSGx t g y|) ≤
      4 * Real.exp (8 * B ^ 2 * t) / √(π * t) * ∫ η in (0 : ℝ)..1, triWeight B η * |g η| := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hgbdd 0)
  set Φ : ℝ → ℝ := fun z => |z| / (2 * t) * heatKernel t z * Real.exp (2 * B * |z|) with hΦ
  set h : ℝ → ℝ := fun u => triWeight B u * |g u| with hh
  have hΦnn : ∀ z, 0 ≤ Φ z := fun z =>
    mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _))
      (Real.exp_pos _).le
  have hΦint : Integrable Φ volume := integrable_weighted_heatKernelX ht
  have hΦmeas : Measurable Φ :=
    ((continuous_abs.div_const _).mul heatKernel_continuous |>.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).measurable
  have hmeas : Measurable h :=
    ((triWeight_continuous B).measurable).mul (continuous_abs.measurable.comp hgmeas)
  have hbdd : ∀ u, |h u| ≤ Real.exp B * M := by
    intro u
    rw [hh, abs_mul, abs_of_pos (triWeight_pos B u), abs_abs]
    have hW : triWeight B u ≤ Real.exp B := by
      unfold triWeight
      apply Real.exp_le_exp.mpr
      have h1 : triDist u ^ 2 ≤ 1 := by nlinarith [triDist_nonneg u, triDist_le_one u]
      nlinarith
    exact mul_le_mul hW (hgbdd u) (abs_nonneg _) (Real.exp_pos _).le
  have hnn : ∀ u, 0 ≤ h u := fun u => mul_nonneg (triWeight_pos B u).le (abs_nonneg _)
  have heven : ∀ u, h (-u) = h u := by
    intro u; simp only [hh, triWeight, triDist_neg, hodd, abs_neg]
  have hperh : Function.Periodic h 2 := by
    intro u; simp only [hh, triWeight, triDist_add_two, hper]
  have hint_h : ∀ a b, IntervalIntegrable h volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun' (g := fun _ => Real.exp B * M) intervalIntegrable_const
      hmeas.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    change ‖h u‖ ≤ Real.exp B * M
    rw [Real.norm_eq_abs]; exact hbdd u
  -- Step 1: pointwise bound `W_B(y) |heatSGx t g y| ≤ ∫ z, Φ z * h (y - z)`
  have hpt : ∀ y, triWeight B y * |heatSGx t g y| ≤ ∫ z, Φ z * h (y - z) := by
    intro y
    have hWpos := triWeight_pos B y
    have hint_rhs : Integrable (fun z => Φ z * h (y - z)) volume := by
      refine (hΦint.mul_const (Real.exp B * M)).mono'
        (hΦmeas.mul (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦnn z)]
      exact mul_le_mul_of_nonneg_left (hbdd (y - z)) (hΦnn z)
    have htrans : (∫ z, Φ z * h (y - z)) = ∫ ξ, Φ (y - ξ) * h ξ := by
      have := integral_sub_left_eq_self (fun z => Φ z * h (y - z)) volume y
      simpa only [sub_sub_cancel] using this.symm
    rw [htrans]
    have hnorm : ‖∫ ξ, triWeight B y * (heatKernelX t (y - ξ) * g ξ)‖ ≤ ∫ ξ, Φ (y - ξ) * h ξ := by
      have hint_ξ : Integrable (fun ξ => Φ (y - ξ) * h ξ) volume := by
        have := hint_rhs.comp_sub_left y
        simpa only [sub_sub_cancel] using this
      refine norm_integral_le_of_norm_le hint_ξ (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hWpos, abs_heatKernelX _ _ ht]
      have hWξ := triWeight_pos B ξ
      have hrat := triWeight_ratio_le hB y ξ
      have hKnn : 0 ≤ |y - ξ| / (2 * t) * heatKernel t (y - ξ) :=
        mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _)
      have e : triWeight B y * (|y - ξ| / (2 * t) * heatKernel t (y - ξ) * |g ξ|) =
          (|y - ξ| / (2 * t) * heatKernel t (y - ξ)) * (triWeight B y / triWeight B ξ) *
            (triWeight B ξ * |g ξ|) := by field_simp
      rw [e, hΦ, hh]
      calc (|y - ξ| / (2 * t) * heatKernel t (y - ξ)) * (triWeight B y / triWeight B ξ) *
            (triWeight B ξ * |g ξ|)
          ≤ (|y - ξ| / (2 * t) * heatKernel t (y - ξ)) * Real.exp (2 * B * |y - ξ|) *
              (triWeight B ξ * |g ξ|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hKnn)
              (mul_nonneg hWξ.le (abs_nonneg _))
        _ = |y - ξ| / (2 * t) * heatKernel t (y - ξ) * Real.exp (2 * B * |y - ξ|) *
              (triWeight B ξ * |g ξ|) := by ring
    rwa [integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hWpos] at hnorm
  -- Step 2: integrate over `y ∈ [0, 1]` and apply Fubini
  have hprod_int : Integrable (Function.uncurry fun y z => Φ z * h (y - z))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hdom : Integrable (Function.uncurry fun (_ : ℝ) (z : ℝ) => Φ z * (Real.exp B * M))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
      (integrable_const (1 : ℝ) (μ := volume.restrict (Ioc (0 : ℝ) 1))).mul_prod
        (hΦint.mul_const (Real.exp B * M)) |>.congr (Eventually.of_forall fun p => by
          simp [Function.uncurry])
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hΦmeas.comp measurable_snd).mul
        (hmeas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      show |Φ p.2 * h (p.1 - p.2)| ≤ Φ p.2 * (Real.exp B * M)
      rw [abs_mul, abs_of_nonneg (hΦnn p.2)]
      exact mul_le_mul_of_nonneg_left (hbdd (p.1 - p.2)) (hΦnn p.2)
  have hLHS_int : IntervalIntegrable (fun y => triWeight B y * |heatSGx t g y|) volume 0 1 := by
    have hcontX : Continuous (heatSGx t g) := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_heatSGx_x ht hgmeas.aestronglyMeasurable hgbdd x).continuousAt
    exact ((triWeight_continuous B).mul hcontX.abs).intervalIntegrable 0 1
  have hRHS_int : IntervalIntegrable (fun y => ∫ z, Φ z * h (y - z)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hprod_int.integral_prod_left
  have hstep1 : (∫ y in (0 : ℝ)..1, triWeight B y * |heatSGx t g y|) ≤
      ∫ y in (0 : ℝ)..1, ∫ z, Φ z * h (y - z) :=
    intervalIntegral.integral_mono_on zero_le_one hLHS_int hRHS_int fun y _ => hpt y
  have hswap : (∫ y in (0 : ℝ)..1, ∫ z, Φ z * h (y - z)) =
      ∫ z, Φ z * ∫ y in (0 : ℝ)..1, h (y - z) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (∫ x in Ioc (0 : ℝ) 1, Φ z * h (x - z)) = Φ z * ∫ y in (0 : ℝ)..1, h (y - z)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
  have hstep2 : (∫ z, Φ z * ∫ y in (0 : ℝ)..1, h (y - z)) ≤
      ∫ z, Φ z * (2 * ∫ η in (0 : ℝ)..1, h η) := by
    apply integral_mono
    · have := hprod_int.integral_prod_right
      refine this.congr (Eventually.of_forall fun z => ?_)
      change (∫ x in Ioc (0 : ℝ) 1, Φ z * h (x - z)) = Φ z * ∫ y in (0 : ℝ)..1, h (y - z)
      rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
    · exact hΦint.mul_const _
    · intro z
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral_shift_even_periodic_le heven hperh hnn hint_h z) (hΦnn z)
  rw [integral_mul_const] at hstep2
  have hint_nn : 0 ≤ ∫ η in (0 : ℝ)..1, h η :=
    intervalIntegral.integral_nonneg zero_le_one fun η _ => hnn η
  have hstep3 := integral_weighted_heatKernelX_le (B := B) ht
  calc (∫ y in (0 : ℝ)..1, triWeight B y * |heatSGx t g y|)
      ≤ (∫ z, Φ z) * (2 * ∫ η in (0 : ℝ)..1, h η) := hstep1.trans (hswap ▸ hstep2)
    _ ≤ (2 * Real.exp (8 * B ^ 2 * t) / √(π * t)) * (2 * ∫ η in (0 : ℝ)..1, h η) :=
        mul_le_mul_of_nonneg_right hstep3 (by positivity)
    _ = 4 * Real.exp (8 * B ^ 2 * t) / √(π * t) * ∫ η in (0 : ℝ)..1, h η := by ring

/-! ### 4. Global classical existence for `u_θ = u_yy + β(θ) y u_y` on `[0, T] × [0, 1]` -/

/-- The even 2-periodic potential `c̃(θ, y) = (β'/4 - β²/4) triDist(y)² - β/2` (clamped to `[0, T]`). -/
noncomputable def potC (β β' : ℝ → ℝ) (T : ℝ) (t y : ℝ) : ℝ :=
  ((1 / 4) * β' (clampT T t) - (1 / 4) * β (clampT T t) ^ 2) * triDist y ^ 2 -
    (1 / 2) * β (clampT T t)

/-- The spatial derivative of `potC` away from odd integers (`triShift y ≠ -1`). -/
noncomputable def potCy (β β' : ℝ → ℝ) (T : ℝ) (t y : ℝ) : ℝ :=
  ((1 / 4) * β' (clampT T t) - (1 / 4) * β (clampT T t) ^ 2) * (2 * triShift y)

lemma potC_continuous {β β' : ℝ → ℝ} {T : ℝ} (hβ : Continuous β) (hβ' : Continuous β') :
    Continuous (Function.uncurry (potC β β' T)) := by
  unfold Function.uncurry potC
  have h1 : Continuous fun p : ℝ × ℝ => clampT T p.1 := (clampT_continuous T).comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ => triDist p.2 := continuous_triDist.comp continuous_snd
  exact (((continuous_const.mul (hβ'.comp h1)).sub
    (continuous_const.mul ((hβ.comp h1).pow 2))).mul (h2.pow 2)).sub
    (continuous_const.mul (hβ.comp h1))

lemma potC_neg (β β' : ℝ → ℝ) (T t y : ℝ) : potC β β' T t (-y) = potC β β' T t y := by
  unfold potC; rw [triDist_neg]

lemma potC_add_two (β β' : ℝ → ℝ) (T t y : ℝ) : potC β β' T t (y + 2) = potC β β' T t y := by
  unfold potC; rw [triDist_add_two]

/-- The product `h(t, y) = potC(t, y) * v(t, y)` has continuous spatial derivative everywhere on `ℝ`
whenever `v` is `C¹` in space and vanishes at every odd integer. -/
lemma potC_mul_hasDerivAt {β β' : ℝ → ℝ} {T : ℝ} {v vx : ℝ → ℝ → ℝ}
    (hv : ∀ t y, HasDerivAt (v t) (vx t y) y)
    (hodd_int : ∀ t y, triShift y = -1 → v t y = 0) (t y : ℝ) :
    HasDerivAt (fun z => potC β β' T t z * v t z)
      (potCy β β' T t y * v t y + potC β β' T t y * vx t y) y := by
  by_cases h1 : triShift y = -1
  · have hvy : v t y = 0 := hodd_int t y h1
    rw [hvy, mul_zero, zero_add]
    have hc : ContinuousAt (potC β β' T t) y := by
      unfold potC
      exact ((continuous_const.mul (continuous_triDist.pow 2)).sub continuous_const).continuousAt
    have hmul := hasDerivAt_mul_of_eq_zero (hv t y) hvy hc
    refine (hmul.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z => mul_comm _ _)
  · have hc : HasDerivAt (potC β β' T t) (potCy β β' T t y) y := by
      unfold potC potCy
      exact ((hasDerivAt_triDist_sq h1).const_mul _).sub_const _
    exact hc.mul (hv t y)

/-- Continuity of `potCy * v` when `v` is continuous and vanishes at every odd integer. -/
lemma potCy_mul_continuous {β β' : ℝ → ℝ} {T : ℝ} (hβ : Continuous β) (hβ' : Continuous β')
    {v : ℝ → ℝ → ℝ} (hvc : Continuous (Function.uncurry v))
    (hodd_int : ∀ t y, triShift y = -1 → v t y = 0) :
    Continuous (fun p : ℝ × ℝ => potCy β β' T p.1 p.2 * v p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h1 : triShift p.2 = -1
  · have hv0 : v p.1 p.2 = 0 := hodd_int p.1 p.2 h1
    rw [ContinuousAt, hv0, mul_zero]
    have hcoef : Continuous fun q : ℝ × ℝ =>
        2 * |(1 / 4) * β' (clampT T q.1) - (1 / 4) * β (clampT T q.1) ^ 2| := by
      have hc : Continuous fun q : ℝ × ℝ => clampT T q.1 := (clampT_continuous T).comp continuous_fst
      exact continuous_const.mul (((continuous_const.mul (hβ'.comp hc)).sub
        (continuous_const.mul ((hβ.comp hc).pow 2))).abs)
    have hlim : Tendsto (fun q : ℝ × ℝ =>
        (2 * |(1 / 4) * β' (clampT T q.1) - (1 / 4) * β (clampT T q.1) ^ 2|) * |v q.1 q.2|)
        (𝓝 p) (𝓝 0) := by
      have hmul : Tendsto (fun q : ℝ × ℝ =>
          (2 * |(1 / 4) * β' (clampT T q.1) - (1 / 4) * β (clampT T q.1) ^ 2|) * |v q.1 q.2|)
          (𝓝 p) (𝓝 ((2 * |(1 / 4) * β' (clampT T p.1) - (1 / 4) * β (clampT T p.1) ^ 2|) * |v p.1 p.2|)) :=
        (hcoef.continuousAt).mul (hvc.abs.continuousAt)
      simpa [hv0] using hmul
    refine squeeze_zero_norm (fun q => ?_) hlim
    rw [Real.norm_eq_abs, abs_mul]
    unfold potCy
    rw [abs_mul, abs_mul, abs_two]
    have htr := abs_triShift_le_one q.2
    have hnn : 0 ≤ |(1 / 4) * β' (clampT T q.1) - (1 / 4) * β (clampT T q.1) ^ 2| := abs_nonneg _
    have hvnn : 0 ≤ |v q.1 q.2| := abs_nonneg _
    exact mul_le_mul_of_nonneg_right (by nlinarith) hvnn
  · set k : ℤ := ⌊(p.2 + 1) / 2⌋
    have hm := triShift_mem p.2
    have hlo : 2 * (k : ℝ) - 1 < p.2 := by
      have : -1 < triShift p.2 := lt_of_le_of_ne hm.1 (Ne.symm h1)
      unfold triShift at this; linarith
    have hhi : p.2 < 2 * (k : ℝ) + 1 := by
      have := hm.2; unfold triShift at this; linarith
    have hev : (fun q : ℝ × ℝ => potCy β β' T q.1 q.2 * v q.1 q.2) =ᶠ[𝓝 p]
        fun q => ((1 / 4) * β' (clampT T q.1) - (1 / 4) * β (clampT T q.1) ^ 2) *
          (2 * (q.2 - 2 * (k : ℝ))) * v q.1 q.2 := by
      filter_upwards [(continuous_snd.tendsto p).eventually (Ioo_mem_nhds hlo hhi)] with q hq
      have hfk : ⌊(q.2 + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
      unfold potCy triShift
      rw [hfk]
    refine ContinuousAt.congr ?_ hev.symm
    have hc : Continuous fun q : ℝ × ℝ => clampT T q.1 := (clampT_continuous T).comp continuous_fst
    have hcont : Continuous fun q : ℝ × ℝ =>
        ((1 / 4) * β' (clampT T q.1) - (1 / 4) * β (clampT T q.1) ^ 2) *
          (2 * (q.2 - 2 * (k : ℝ))) * v q.1 q.2 :=
      ((((continuous_const.mul (hβ'.comp hc)).sub
        (continuous_const.mul ((hβ.comp hc).pow 2))).mul
        (continuous_const.mul (continuous_snd.sub continuous_const))).mul hvc)
    exact hcont.continuousAt

/-- Top-level weighted source for the Bielecki contraction in `odd_zero_drift_exists`. -/
noncomputable def bieleckiSrc (β β' : ℝ → ℝ) (T Λ : ℝ) (w : ℝ × ℝ →ᵇ ℝ) (s y : ℝ) : ℝ :=
  Real.exp (Λ * clampT T s) * potC β β' T s y * w (clampT T s, y)

/-- Top-level clamped Bielecki map for `odd_zero_drift_exists`. -/
noncomputable def bieleckiRaw (β β' v₀ : ℝ → ℝ) (T Λ : ℝ) (w : ℝ × ℝ →ᵇ ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(Λ * clampT T p.1)) *
    (freeEvol 1 v₀ (clampT T p.1) p.2 + duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) p.2)

private lemma bielecki_fixed_point_exists {β β' v₀ v₀' : ℝ → ℝ} {T M₀ M₁ C₀ Λ : ℝ}
    (hT : 0 < T) (hpotC_cont : Continuous (Function.uncurry (potC β β' T)))
    (hC₀pos : 0 < C₀) (hpotC_bdd : ∀ t y, |potC β β' T t y| ≤ C₀)
    (hΛpos : 0 < Λ) (hΛge : 2 * C₀ ≤ Λ)
    (hv₀ : C1Data M₀ M₁ v₀ v₀')
    (hv₀_odd : ∀ y, v₀ (-y) = -v₀ y) (hv₀_per : ∀ y, v₀ (y + 2) = v₀ y) :
    ∃ w : ℝ × ℝ →ᵇ ℝ,
      (∀ p, bieleckiRaw β β' v₀ T Λ w p = w p) ∧
      (∀ p, w (p.1, -p.2) = -w p) ∧
      (∀ p, w (p.1, p.2 + 2) = w p) := by
  have hsrcOf_gs : ∀ w : ℝ × ℝ →ᵇ ℝ,
      GSource (Real.exp (Λ * T) * C₀ * ‖w‖) (bieleckiSrc β β' T Λ w) := by
    intro w
    refine ⟨?_, fun s y => ?_⟩
    · unfold Function.uncurry bieleckiSrc
      have hc : Continuous fun p : ℝ × ℝ => clampT T p.1 := (clampT_continuous T).comp continuous_fst
      exact ((Real.continuous_exp.comp (continuous_const.mul hc)).mul hpotC_cont).mul
        (w.continuous.comp (hc.prodMk continuous_snd))
    · unfold bieleckiSrc
      rw [abs_mul, abs_mul, Real.abs_exp]
      have h1 : Real.exp (Λ * clampT T s) ≤ Real.exp (Λ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clampT_mem hT.le s).2 hΛpos.le)
      have h2 := hpotC_bdd s y
      have h3 : |w (clampT T s, y)| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (clampT T s, y)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le) h3
        (abs_nonneg _) (by positivity)
  have hM₀nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (hv₀.bdd 0)
  have hmap_cont : ∀ w : ℝ × ℝ →ᵇ ℝ, Continuous (bieleckiRaw β β' v₀ T Λ w) := by
    intro w
    unfold bieleckiRaw
    have hc : Continuous fun p : ℝ × ℝ => clampT T p.1 := (clampT_continuous T).comp continuous_fst
    have hmap : Continuous fun p : ℝ × ℝ => ((clampT T p.1, p.2) : ℝ × ℝ) :=
      hc.prodMk continuous_snd
    have h1 : Continuous fun p : ℝ × ℝ => Real.exp (-(Λ * clampT T p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul hc).neg
    have h2 : Continuous fun p : ℝ × ℝ => freeEvol 1 v₀ (clampT T p.1) p.2 :=
      Continuous.comp (f := fun p : ℝ × ℝ => (clampT T p.1, p.2))
        (g := fun p : ℝ × ℝ => freeEvol 1 v₀ p.1 p.2) (freeEvol_continuous one_pos hv₀.toCB) hmap
    have h3 : Continuous fun p : ℝ × ℝ => duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) p.2 :=
      Continuous.comp (f := fun p : ℝ × ℝ => (clampT T p.1, p.2))
        (g := fun p : ℝ × ℝ => duhOp 1 (bieleckiSrc β β' T Λ w) p.1 p.2)
        (duhOp_continuous one_pos (hsrcOf_gs w)) hmap
    exact h1.mul (h2.add h3)
  let Φ : (ℝ × ℝ →ᵇ ℝ) → (ℝ × ℝ →ᵇ ℝ) := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup (bieleckiRaw β β' v₀ T Λ w) (hmap_cont w)
      (M₀ + Real.exp (Λ * T) * C₀ * ‖w‖ * T) fun p => by
        rw [Real.norm_eq_abs]
        show |bieleckiRaw β β' v₀ T Λ w p| ≤ M₀ + Real.exp (Λ * T) * C₀ * ‖w‖ * T
        unfold bieleckiRaw
        rw [abs_mul, Real.abs_exp]
        have he1 : Real.exp (-(Λ * clampT T p.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := (clampT_mem hT.le p.1).1; nlinarith)
        have h1 : |freeEvol 1 v₀ (clampT T p.1) p.2| ≤ M₀ := abs_freeEvol_le zero_le_one hv₀ _ _
        have h2 : |duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) p.2| ≤
            Real.exp (Λ * T) * C₀ * ‖w‖ * T := by
          have hcm := clampT_mem hT.le p.1
          calc |duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) p.2|
              ≤ Real.exp (Λ * T) * C₀ * ‖w‖ * clampT T p.1 :=
                abs_duhOp_le ((hsrcOf_gs w).toSource T) zero_le_one hcm.1 hcm.2 p.2
            _ ≤ Real.exp (Λ * T) * C₀ * ‖w‖ * T :=
                mul_le_mul_of_nonneg_left hcm.2 (by positivity)
        have hsum : |freeEvol 1 v₀ (clampT T p.1) p.2 +
            duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) p.2| ≤
            M₀ + Real.exp (Λ * T) * C₀ * ‖w‖ * T := (abs_add_le _ _).trans (add_le_add h1 h2)
        calc Real.exp (-(Λ * clampT T p.1)) *
              |freeEvol 1 v₀ (clampT T p.1) p.2 +
                duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) p.2|
            ≤ 1 * (M₀ + Real.exp (Λ * T) * C₀ * ‖w‖ * T) :=
              mul_le_mul he1 hsum (abs_nonneg _) zero_le_one
          _ = M₀ + Real.exp (Λ * T) * C₀ * ‖w‖ * T := one_mul _
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro p
    rw [Real.dist_eq]
    show |bieleckiRaw β β' v₀ T Λ w₁ p - bieleckiRaw β β' v₀ T Λ w₂ p| ≤ (1 / 2 : ℝ≥0) * dist w₁ w₂
    have hcm := clampT_mem hT.le p.1
    set t := clampT T p.1
    have hdiff : bieleckiRaw β β' v₀ T Λ w₁ p - bieleckiRaw β β' v₀ T Λ w₂ p =
        Real.exp (-(Λ * t)) * duhOp 1 (fun s y => bieleckiSrc β β' T Λ w₁ s y -
          bieleckiSrc β β' T Λ w₂ s y) t p.2 := by
      unfold bieleckiRaw
      rw [← mul_sub, add_sub_add_left_eq_sub, duhOp_sub one_pos (hsrcOf_gs w₁) (hsrcOf_gs w₂) hcm.1 p.2]
    rw [hdiff, abs_mul, Real.abs_exp]
    have hduh : |duhOp 1 (fun s y => bieleckiSrc β β' T Λ w₁ s y -
        bieleckiSrc β β' T Λ w₂ s y) t p.2| ≤
        ∫ s in (0 : ℝ)..t, C₀ * dist w₁ w₂ * Real.exp (Λ * s) := by
      unfold duhOp
      have hbound : IntervalIntegrable (fun s => C₀ * dist w₁ w₂ * Real.exp (Λ * s)) volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ => C₀ * dist w₁ w₂ * Real.exp (Λ * s)).intervalIntegrable 0 t
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hcm.1 ?_ hbound
      refine Eventually.of_forall fun s hs => ?_
      rw [Real.norm_eq_abs]
      have hsI : s ∈ Icc 0 T := ⟨hs.1.le, le_trans hs.2 hcm.2⟩
      have hsc : clampT T s = s := clampT_of_mem hsI
      exact abs_heatSG_le (T := 1 * (t - s)) (M := C₀ * dist w₁ w₂ * Real.exp (Λ * s))
        (φ := fun y => bieleckiSrc β β' T Λ w₁ s y - bieleckiSrc β β' T Λ w₂ s y)
        (((hsrcOf_gs w₁).slice s).sub ((hsrcOf_gs w₂).slice s)).aestronglyMeasurable
        (fun y => by
          unfold bieleckiSrc
          rw [hsc, ← mul_sub, abs_mul, abs_mul, Real.abs_exp]
          have hd : |w₁ (s, y) - w₂ (s, y)| ≤ dist w₁ w₂ := by
            rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist (s, y)
          calc Real.exp (Λ * s) * |potC β β' T s y| * |w₁ (s, y) - w₂ (s, y)|
              ≤ Real.exp (Λ * s) * C₀ * dist w₁ w₂ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hpotC_bdd s y) (Real.exp_pos _).le) hd
                  (abs_nonneg _) (by positivity)
            _ = C₀ * dist w₁ w₂ * Real.exp (Λ * s) := by ring)
        (mul_nonneg zero_le_one (by linarith [hs.2])) p.2
    have hint_val : (∫ s in (0 : ℝ)..t, C₀ * dist w₁ w₂ * Real.exp (Λ * s)) =
        C₀ * dist w₁ w₂ * ((Real.exp (Λ * t) - 1) / Λ) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hF : ∀ s, HasDerivAt (fun r => Real.exp (Λ * r) / Λ) (Real.exp (Λ * s)) s := fun s => by
        have h := (((hasDerivAt_id' s).const_mul Λ).exp).div_const Λ
        refine h.congr_deriv ?_; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
        ((by fun_prop : Continuous fun s : ℝ => Real.exp (Λ * s)).intervalIntegrable 0 t)]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [hint_val] at hduh
    have hmul := mul_le_mul_of_nonneg_left hduh (Real.exp_pos (-(Λ * t))).le
    have hexp_cancel : Real.exp (-(Λ * t)) * (Real.exp (Λ * t) - 1) = 1 - Real.exp (-(Λ * t)) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hle1 : 1 - Real.exp (-(Λ * t)) ≤ 1 := by linarith [Real.exp_pos (-(Λ * t))]
    have hratio : C₀ / Λ ≤ 1 / 2 := by rw [div_le_div_iff₀ hΛpos two_pos]; linarith
    have hdnn : 0 ≤ dist w₁ w₂ := dist_nonneg
    calc Real.exp (-(Λ * t)) * |duhOp 1 (fun s y => bieleckiSrc β β' T Λ w₁ s y -
            bieleckiSrc β β' T Λ w₂ s y) t p.2|
        ≤ Real.exp (-(Λ * t)) * (C₀ * dist w₁ w₂ * ((Real.exp (Λ * t) - 1) / Λ)) := hmul
      _ = (C₀ / Λ) * dist w₁ w₂ * (Real.exp (-(Λ * t)) * (Real.exp (Λ * t) - 1)) := by ring
      _ = (C₀ / Λ) * dist w₁ w₂ * (1 - Real.exp (-(Λ * t))) := by rw [hexp_cancel]
      _ ≤ (C₀ / Λ) * dist w₁ w₂ * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (C₀ / Λ) * dist w₁ w₂ := mul_one _
      _ ≤ (1 / 2 : ℝ) * dist w₁ w₂ := mul_le_mul_of_nonneg_right hratio hdnn
      _ = (1 / 2 : ℝ≥0) * dist w₁ w₂ := by norm_num
  let w : ℝ × ℝ →ᵇ ℝ := ContractingWith.fixedPoint Φ hcontr
  have hw_fix : Φ w = w := ContractingWith.fixedPoint_isFixedPt (f := Φ) hcontr
  have hw_odd : ∀ p, w (p.1, -p.2) = -w p := by
    let wOdd : ℝ × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => -w (p.1, -p.2))
      (w.continuous.comp (continuous_fst.prodMk continuous_snd.neg)).neg
      ‖w‖ fun p => by
        rw [Real.norm_eq_abs, abs_neg]
        simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (p.1, -p.2)
    have hfixOdd : Φ wOdd = wOdd := by
      ext p
      show bieleckiRaw β β' v₀ T Λ wOdd p = -w (p.1, -p.2)
      have hwp : w (p.1, -p.2) = bieleckiRaw β β' v₀ T Λ w (p.1, -p.2) :=
        (congr_arg (fun f : ℝ × ℝ →ᵇ ℝ => f (p.1, -p.2)) hw_fix).symm
      rw [hwp]
      unfold bieleckiRaw
      have hfodd : freeEvol 1 v₀ (clampT T p.1) (-p.2) = -freeEvol 1 v₀ (clampT T p.1) p.2 := by
        unfold freeEvol; split_ifs
        · exact hv₀_odd p.2
        · exact heatSG_neg hv₀_odd p.2
      have hdodd : duhOp 1 (bieleckiSrc β β' T Λ wOdd) (clampT T p.1) p.2 =
          -duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) (-p.2) := by
        unfold duhOp
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hsrc : ∀ y, bieleckiSrc β β' T Λ wOdd s y = -bieleckiSrc β β' T Λ w s (-y) := fun y => by
          simp only [bieleckiSrc, wOdd, BoundedContinuousFunction.coe_ofNormedAddCommGroup, potC_neg]; ring
        have e : bieleckiSrc β β' T Λ wOdd s = fun y => -bieleckiSrc β β' T Λ w s (-y) := funext hsrc
        rw [e]; unfold heatSG; rw [← integral_neg]
        have hneg := integral_neg_eq_self
          (fun y => heatKernel (1 * (clampT T p.1 - s)) (p.2 - y) * -bieleckiSrc β β' T Λ w s (-y)) volume
        rw [← hneg]; congr 1; funext y
        rw [show p.2 - -y = -(-p.2 - y) by ring, heatKernel_neg, neg_neg]; ring
      rw [hfodd, hdodd]; ring
    have heq : wOdd = w := hcontr.fixedPoint_unique hfixOdd
    intro p
    have h1 := congr_arg (fun f : ℝ × ℝ →ᵇ ℝ => f p) heq
    change -w (p.1, -p.2) = w p at h1
    linarith
  have hw_per : ∀ p, w (p.1, p.2 + 2) = w p := by
    let wPer : ℝ × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => w (p.1, p.2 + 2))
      (w.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      ‖w‖ fun p => by
        simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (p.1, p.2 + 2)
    have hfixPer : Φ wPer = wPer := by
      ext p
      show bieleckiRaw β β' v₀ T Λ wPer p = w (p.1, p.2 + 2)
      have hwp : w (p.1, p.2 + 2) = bieleckiRaw β β' v₀ T Λ w (p.1, p.2 + 2) :=
        (congr_arg (fun f : ℝ × ℝ →ᵇ ℝ => f (p.1, p.2 + 2)) hw_fix).symm
      rw [hwp]
      unfold bieleckiRaw
      have hfper : freeEvol 1 v₀ (clampT T p.1) (p.2 + 2) = freeEvol 1 v₀ (clampT T p.1) p.2 := by
        unfold freeEvol; split_ifs
        · exact hv₀_per p.2
        · exact heatSG_add_two hv₀_per p.2
      have hdper : duhOp 1 (bieleckiSrc β β' T Λ wPer) (clampT T p.1) p.2 =
          duhOp 1 (bieleckiSrc β β' T Λ w) (clampT T p.1) (p.2 + 2) := by
        unfold duhOp
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hsrc : ∀ y, bieleckiSrc β β' T Λ wPer s y = bieleckiSrc β β' T Λ w s (y + 2) := fun y => by
          simp only [bieleckiSrc, wPer, BoundedContinuousFunction.coe_ofNormedAddCommGroup, potC_add_two]
        have e : bieleckiSrc β β' T Λ wPer s = fun y => bieleckiSrc β β' T Λ w s (y + 2) := funext hsrc
        rw [e]; unfold heatSG
        have htr := integral_add_right_eq_self
          (fun y => heatKernel (1 * (clampT T p.1 - s)) (p.2 + 2 - y) * bieleckiSrc β β' T Λ w s y)
          (μ := volume) 2
        rw [← htr]; congr 1; funext y
        rw [show p.2 + 2 - (y + 2) = p.2 - y by ring]
      rw [hfper, hdper]
    have heq : wPer = w := hcontr.fixedPoint_unique hfixPer
    intro p
    exact congr_arg (fun f : ℝ × ℝ →ᵇ ℝ => f p) heq
  exact ⟨w, fun p => congr_arg (fun f : ℝ × ℝ →ᵇ ℝ => f p) hw_fix, hw_odd, hw_per⟩

/-- **Global classical existence for the zero-drift linear equation** `v_t = v_yy + potC * v`
on `[0, T] × ℝ` for odd 2-periodic `C¹` initial data `v₀`. -/
theorem odd_zero_drift_exists {β β' v₀ v₀' : ℝ → ℝ} {T M₀ M₁ : ℝ}
    (hT : 0 < T) (hβ : Continuous β) (hβ' : Continuous β')
    (hv₀ : C1Data M₀ M₁ v₀ v₀')
    (hv₀_odd : ∀ y, v₀ (-y) = -v₀ y) (hv₀_per : ∀ y, v₀ (y + 2) = v₀ y) :
    ∃ v vx vxx : ℝ → ℝ → ℝ,
      Continuous (Function.uncurry v) ∧
      Continuous (Function.uncurry vx) ∧
      ContinuousOn (Function.uncurry vxx) (Ioi 0 ×ˢ univ) ∧
      (∀ t y, v t (-y) = -v t y) ∧
      (∀ t y, v t (y + 2) = v t y) ∧
      (∀ y, v 0 y = v₀ y) ∧
      (∀ t ∈ Icc 0 T, ∀ y, HasDerivAt (v t) (vx t y) y) ∧
      (∀ t ∈ Ioc 0 T, ∀ y, HasDerivAt (vx t) (vxx t y) y) ∧
      (∀ t ∈ Ioc 0 T, ∀ y, HasDerivAt (fun r => v r y) (vxx t y + potC β β' T t y * v t y) t) := by
  -- Step 1: uniform bound `C₀` on `|potC|`
  have hpotC_cont := potC_continuous (T := T) hβ hβ'
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hβ.continuousOn)
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hβ'.continuousOn)
  set C₀ : ℝ := (1 / 4) * max C2 0 + (1 / 4) * (max C1 0) ^ 2 + (1 / 2) * max C1 0 + 1 with hC₀def
  have hC₀pos : 0 < C₀ := by positivity
  have hpotC_bdd : ∀ t y, |potC β β' T t y| ≤ C₀ := by
    intro t y
    have hcm : clampT T t ∈ Icc 0 T := clampT_mem hT.le t
    have hb1 : |β (clampT T t)| ≤ max C1 0 := le_trans (hC1 _ hcm) (le_max_left _ _)
    have hb2 : |β' (clampT T t)| ≤ max C2 0 := le_trans (hC2 _ hcm) (le_max_left _ _)
    have htd : triDist y ^ 2 ≤ 1 := by nlinarith [triDist_nonneg y, triDist_le_one y]
    have htd0 : 0 ≤ triDist y ^ 2 := sq_nonneg _
    unfold potC
    have htri1 := abs_sub (((1 / 4) * β' (clampT T t) - (1 / 4) * β (clampT T t) ^ 2) * triDist y ^ 2)
      ((1 / 2) * β (clampT T t))
    have htri2 := abs_sub ((1 / 4) * β' (clampT T t)) ((1 / 4) * β (clampT T t) ^ 2)
    rw [abs_mul, abs_of_nonneg htd0] at htri1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_pow] at htri2
    have hsq : |β (clampT T t)| ^ 2 ≤ (max C1 0) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have hle1 : |(1 / 4) * β' (clampT T t) - (1 / 4) * β (clampT T t) ^ 2| * triDist y ^ 2 ≤
        (1 / 4) * max C2 0 + (1 / 4) * (max C1 0) ^ 2 := by
      have hmid : |(1 / 4) * β' (clampT T t) - (1 / 4) * β (clampT T t) ^ 2| ≤
          (1 / 4) * max C2 0 + (1 / 4) * (max C1 0) ^ 2 := by linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) htd).trans hmid
    linarith
  set Λ : ℝ := 2 * C₀ + 1 with hΛdef
  have hΛpos : 0 < Λ := by positivity
  obtain ⟨w, hw_fix, hw_odd, hw_per⟩ :=
    bielecki_fixed_point_exists hT hpotC_cont hC₀pos hpotC_bdd hΛpos (by linarith) hv₀ hv₀_odd hv₀_per
  have hH : GSource (Real.exp (Λ * T) * C₀ * ‖w‖) (bieleckiSrc β β' T Λ w) := by
    refine ⟨?_, fun s y => ?_⟩
    · unfold Function.uncurry bieleckiSrc
      have hc : Continuous fun p : ℝ × ℝ => clampT T p.1 := (clampT_continuous T).comp continuous_fst
      exact ((Real.continuous_exp.comp (continuous_const.mul hc)).mul hpotC_cont).mul
        (w.continuous.comp (hc.prodMk continuous_snd))
    · unfold bieleckiSrc
      rw [abs_mul, abs_mul, Real.abs_exp]
      have h1 : Real.exp (Λ * clampT T s) ≤ Real.exp (Λ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clampT_mem hT.le s).2 hΛpos.le)
      have h2 := hpotC_bdd s y
      have h3 : |w (clampT T s, y)| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (clampT T s, y)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le) h3
        (abs_nonneg _) (by positivity)
  set h : ℝ → ℝ → ℝ := bieleckiSrc β β' T Λ w with hh_def
  set v : ℝ → ℝ → ℝ := fun t y => freeEvol 1 v₀ t y + duhOp 1 h t y with hv_def
  set vx : ℝ → ℝ → ℝ := fun t y => freeEvol 1 v₀' t y + duhOpX 1 h t y with hvx_def
  have hv_eq_w : ∀ t ∈ Icc 0 T, ∀ y, v t y = Real.exp (Λ * t) * w (t, y) := by
    intro t ht y
    have hfix := hw_fix (t, y)
    unfold bieleckiRaw at hfix
    dsimp only at hfix
    rw [clampT_of_mem ht] at hfix
    have hinv : Real.exp (Λ * t) * Real.exp (-(Λ * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← hfix, hv_def, hh_def, ← mul_assoc, hinv, one_mul]
  have h_eq : ∀ s y, h s y = potC β β' T s y * v (clampT T s) y := by
    intro s y
    rw [hv_eq_w (clampT T s) (clampT_mem hT.le s) y, hh_def]
    unfold bieleckiSrc; ring
  have hv_cont : Continuous (Function.uncurry v) :=
    (freeEvol_continuous one_pos hv₀.toCB).add (duhOp_continuous one_pos hH)
  have hvx_cont : Continuous (Function.uncurry vx) :=
    (freeEvol_continuous one_pos hv₀.derivCB).add (duhOpX_continuous one_pos hH)
  have hv_odd : ∀ t y, v t (-y) = -v t y := by
    intro t y
    have hf : freeEvol 1 v₀ t (-y) = -freeEvol 1 v₀ t y := by
      unfold freeEvol; split_ifs
      · exact hv₀_odd y
      · exact heatSG_neg hv₀_odd y
    have hh_odd : ∀ s z, h s (-z) = -h s z := fun s z => by
      simp only [h, bieleckiSrc, potC_neg]
      rw [hw_odd (clampT T s, z)]; ring
    have hd : duhOp 1 h t (-y) = -duhOp 1 h t y := by
      unfold duhOp
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact heatSG_neg (hh_odd s) y
    simp only [hv_def, hf, hd]; ring
  have hv_per : ∀ t y, v t (y + 2) = v t y := by
    intro t y
    have hf : freeEvol 1 v₀ t (y + 2) = freeEvol 1 v₀ t y := by
      unfold freeEvol; split_ifs
      · exact hv₀_per y
      · exact heatSG_add_two hv₀_per y
    have hh_per : ∀ s z, h s (z + 2) = h s z := fun s z => by
      simp only [h, bieleckiSrc, potC_add_two]
      rw [hw_per (clampT T s, z)]
    have hd : duhOp 1 h t (y + 2) = duhOp 1 h t y := by
      unfold duhOp
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact heatSG_add_two (hh_per s) y
    simp only [hv_def, hf, hd]
  have hv_odd_int : ∀ t y, triShift y = -1 → v t y = 0 := by
    intro t y hy
    set k : ℤ := ⌊(y + 1) / 2⌋
    have hyk : y = 2 * (k : ℝ) - 1 := by unfold triShift at hy; linarith
    have hper_v : Function.Periodic (v t) 2 := hv_per t
    have h1 : v t (-y) = -v t y := hv_odd t y
    have h2 : v t (-y) = v t y := by
      have hp := hper_v.int_mul (2 * k - 1) (-y)
      have e : -y + ((2 * k - 1 : ℤ) : ℝ) * 2 = y := by push_cast; linarith
      rw [e] at hp
      exact hp.symm
    linarith
  have hv_deriv_x : ∀ t y, HasDerivAt (v t) (vx t y) y := by
    intro t y
    rcases le_or_gt t 0 with hle | hpos
    · have h1 := freeEvol_hasDerivAt_x_nonpos (d := 1) hv₀ hle y
      have h2 : HasDerivAt (duhOp 1 h t) (duhOpX 1 h t y) y := by
        have e1 : duhOp 1 h t = fun _ => 0 := funext fun z => duhOp_nonpos zero_le_one hle h z
        have e2 : duhOpX 1 h t y = 0 := duhOpX_nonpos zero_le_one hle h y
        rw [e1, e2]; exact hasDerivAt_const y 0
      exact h1.add h2
    · exact (freeEvol_hasDerivAt_x one_pos hv₀ hpos y).add
        (hasDerivAt_duhOp_x one_pos (hH.toSource t) hpos.le le_rfl y)
  -- Step 6: `h(s, y) = potC(s, y) * v(clampT T s, y)` is globally `C¹` in `y` with `GSource` derivative `h'`
  set h' : ℝ → ℝ → ℝ := fun s y =>
    potCy β β' T s y * v (clampT T s) y + potC β β' T s y * vx (clampT T s) y with hh'_def
  have hC1_h : ∀ s y, HasDerivAt (h s) (h' s y) y := by
    intro s y
    have e : h s = fun z => potC β β' T s z * v (clampT T s) z := funext fun z => h_eq s z
    rw [e]
    exact potC_mul_hasDerivAt (v := fun r z => v (clampT T r) z)
      (vx := fun r z => vx (clampT T r) z)
      (fun r z => hv_deriv_x (clampT T r) z)
      (fun r z hz => hv_odd_int (clampT T r) z hz) s y
  have hH' : ∃ M', GSource M' h' := by
    have hc_clamp : Continuous fun p : ℝ × ℝ => ((clampT T p.1, p.2) : ℝ × ℝ) :=
      ((clampT_continuous T).comp continuous_fst).prodMk continuous_snd
    have hv_cl_cont : Continuous (Function.uncurry fun r z => v (clampT T r) z) :=
      Continuous.comp (f := fun p : ℝ × ℝ => (clampT T p.1, p.2))
        (g := Function.uncurry v) hv_cont hc_clamp
    have hvx_cl_cont : Continuous (Function.uncurry fun r z => vx (clampT T r) z) :=
      Continuous.comp (f := fun p : ℝ × ℝ => (clampT T p.1, p.2))
        (g := Function.uncurry vx) hvx_cont hc_clamp
    have hcont1 := potCy_mul_continuous (T := T) hβ hβ' hv_cl_cont
      (fun r z hz => hv_odd_int (clampT T r) z hz)
    have hcont2 := hpotC_cont.mul hvx_cl_cont
    have hcont : Continuous (Function.uncurry h') := hcont1.add hcont2
    -- uniform bound on `|v (clampT T s) y|` and `|vx (clampT T s) y|`
    set Mv : ℝ := Real.exp (Λ * T) * ‖w‖
    have hvbdd : ∀ s y, |v (clampT T s) y| ≤ Mv := by
      intro s y
      have hcm := clampT_mem hT.le s
      rw [hv_eq_w _ hcm y, abs_mul, Real.abs_exp]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcm.2 hΛpos.le))
        (by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm (clampT T s, y))
        (abs_nonneg _) (Real.exp_pos _).le
    have hM₁nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hv₀.bdd' 0)
    set Mvx : ℝ := M₁ + (Real.exp (Λ * T) * C₀ * ‖w‖) * (2 * √T / √(π * 1))
    have hvxbdd : ∀ s y, |vx (clampT T s) y| ≤ Mvx := by
      intro s y
      have hcm := clampT_mem hT.le s
      unfold vx
      have h1 : |freeEvol 1 v₀' (clampT T s) y| ≤ M₁ :=
        abs_freeEvol_le_cb zero_le_one hv₀.derivCB _ _
      have h2 : |duhOpX 1 h (clampT T s) y| ≤
          (Real.exp (Λ * T) * C₀ * ‖w‖) * (2 * √T / √(π * 1)) := by
        calc |duhOpX 1 h (clampT T s) y|
            ≤ (Real.exp (Λ * T) * C₀ * ‖w‖) * (2 * √(clampT T s) / √(π * 1)) :=
              abs_duhOpX_le one_pos (hH.toSource T) hcm.1 hcm.2 y
          _ ≤ (Real.exp (Λ * T) * C₀ * ‖w‖) * (2 * √T / √(π * 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcm.2) zero_le_two
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hpotCy_bdd : ∀ s y, |potCy β β' T s y| ≤ 2 * C₀ := by
      intro s y
      have hcm := clampT_mem hT.le s
      have hb1 : |β (clampT T s)| ≤ max C1 0 := le_trans (hC1 _ hcm) (le_max_left _ _)
      have hb2 : |β' (clampT T s)| ≤ max C2 0 := le_trans (hC2 _ hcm) (le_max_left _ _)
      unfold potCy
      rw [abs_mul, abs_mul, abs_two]
      have htri := abs_sub ((1 / 4) * β' (clampT T s)) ((1 / 4) * β (clampT T s) ^ 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_pow] at htri
      have hsq : |β (clampT T s)| ^ 2 ≤ (max C1 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have h1 : |(1 / 4) * β' (clampT T s) - (1 / 4) * β (clampT T s) ^ 2| ≤ C₀ := by
        rw [hC₀def]; linarith [le_max_right C1 0]
      have h2 := abs_triShift_le_one y
      nlinarith [abs_nonneg (triShift y)]
    refine ⟨2 * C₀ * Mv + C₀ * Mvx, hcont, fun s y => ?_⟩
    simp only [hh'_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hpotCy_bdd s y) (hvbdd s y) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (hpotC_bdd s y) (hvxbdd s y) (abs_nonneg _) hC₀pos.le
  obtain ⟨M', hH'gs⟩ := hH'
  -- Step 7: upgrade `v` to a classical `C^{1,2}` solution via `DuhamelOp.lean`
  set vxx : ℝ → ℝ → ℝ := fun t y => heatSGx (1 * t) v₀' y + duhOpX 1 h' t y with hvxx_def
  refine ⟨v, vx, vxx, hv_cont, hvx_cont, ?_, hv_odd, hv_per, ?_, fun t _ y => hv_deriv_x t y,
    ?_, ?_⟩
  · -- Joint continuity of `vxx` on `(0, ∞) × ℝ`
    have h1 : ContinuousOn (fun p : ℝ × ℝ => heatSGx (1 * p.1) v₀' p.2) (Ioi 0 ×ˢ univ) :=
      fun p hp => (heatSGx_continuousAt one_pos hv₀.derivCB hp.1).continuousWithinAt
    exact h1.add (duhOpX_continuous one_pos hH'gs).continuousOn
  · -- Initial condition `v 0 y = v₀ y`
    intro y
    simp only [hv_def, freeEvol_of_nonpos le_rfl, duhOp_nonpos zero_le_one le_rfl, add_zero]
  · -- Second spatial derivative `HasDerivAt (vx t) (vxx t y) y` for `t ∈ (0, T]`
    intro t ht y
    exact (freeEvol_hasDerivAt_xx one_pos hv₀ ht.1 y).add
      (hasDerivAt_duhOpX_x one_pos (hH.toSource t) (hH'gs.toSource t)
        ⟨fun s _ z => hC1_h s z⟩ ht.1.le le_rfl y)
  · -- Time derivative `HasDerivAt (fun r => v r y) (vxx t y + potC t y * v t y) t` for `t ∈ (0, T]`
    intro t ht y
    have h1 := freeEvol_hasDerivAt_t one_pos hv₀ ht.1 y
    have h2 := duhOp_hasDerivAt_time one_pos hH hH'gs hC1_h ht.1 y
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    have heq := h_eq t y
    rw [clampT_of_mem (Ioc_subset_Icc_self ht)] at heq
    simp only [hvxx_def, one_mul, heq]
    ring

/-- **Global classical existence for `u_θ = u_yy + β(θ) y u_y` on `[0, T] × [0, 1]`** with zero
Dirichlet boundary conditions and `C¹` drift coefficient `β`. -/
theorem dirichlet_drift_exists {β β' u₀ u₀' : ℝ → ℝ} {T M₀ M₁ : ℝ}
    (hT : 0 < T) (hβc : Continuous β) (hβ'c : Continuous β')
    (hβd : ∀ θ ∈ Icc 0 T, HasDerivAt β (β' θ) θ)
    (hu₀ : C1Data M₀ M₁ u₀ u₀')
    (hu₀_odd : ∀ y, u₀ (-y) = -u₀ y) (hu₀_per : ∀ y, u₀ (y + 2) = u₀ y)
    (hu₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ u₀ y) :
    ∃ u uy uyy uθ : ℝ → ℝ → ℝ,
      Continuous (Function.uncurry u) ∧
      Continuous (Function.uncurry uy) ∧
      ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1) ∧
      (∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, u 0 y = u₀ y) ∧
      (∀ θ ∈ Icc 0 T, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ u θ y) ∧
      (∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y) ∧
      (∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y) ∧
      (∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun r => u r y) (uθ θ y) θ ∧
        uθ θ y = uyy θ y + β θ * y * uy θ y) := by
  -- Construct `v₀(y) = exp(β(0) * triDist(y)² / 4) * u₀(y)` and verify `C1Data`
  set v₀ : ℝ → ℝ := fun y => Real.exp ((1 / 4) * β 0 * triDist y ^ 2) * u₀ y with hv₀def
  set v₀' : ℝ → ℝ := fun y =>
    (1 / 4) * β 0 * (2 * triShift y) * Real.exp ((1 / 4) * β 0 * triDist y ^ 2) * u₀ y +
      Real.exp ((1 / 4) * β 0 * triDist y ^ 2) * u₀' y with hv₀'def
  have hu₀_odd_int : ∀ y, triShift y = -1 → u₀ y = 0 := by
    intro y hy
    set k : ℤ := ⌊(y + 1) / 2⌋
    have hyk : y = 2 * (k : ℝ) - 1 := by unfold triShift at hy; linarith
    have hper : Function.Periodic u₀ 2 := hu₀_per
    have h1 := hu₀_odd y
    have h2 : u₀ (-y) = u₀ y := by
      have hp := hper.int_mul (2 * k - 1) (-y)
      have e : -y + ((2 * k - 1 : ℤ) : ℝ) * 2 = y := by push_cast; linarith
      rw [e] at hp; exact hp.symm
    linarith
  have hv₀_cont : Continuous v₀ :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_triDist.pow 2))).mul hu₀.cont
  have hv₀_deriv : ∀ y, HasDerivAt v₀ (v₀' y) y := by
    intro y
    by_cases h1 : triShift y = -1
    · have hu0 : u₀ y = 0 := hu₀_odd_int y h1
      simp only [hv₀'def, hu0, mul_zero, zero_add]
      have hc : ContinuousAt (fun z => Real.exp ((1 / 4) * β 0 * triDist z ^ 2)) y :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_triDist.pow 2))).continuousAt
      have hm := hasDerivAt_mul_of_eq_zero (hu₀.deriv y) hu0 hc
      refine (hm.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => mul_comm _ _)
    · have hE : HasDerivAt (fun z => Real.exp ((1 / 4) * β 0 * triDist z ^ 2))
          (Real.exp ((1 / 4) * β 0 * triDist y ^ 2) * ((1 / 4) * β 0 * (2 * triShift y))) y :=
        ((hasDerivAt_triDist_sq h1).const_mul ((1 / 4) * β 0)).exp
      refine (hE.mul (hu₀.deriv y)).congr_deriv ?_
      simp only [hv₀'def]; ring
  have hv₀'_cont : Continuous v₀' := by
    have hterm1 : Continuous fun y =>
        (1 / 4) * β 0 * (2 * triShift y) * Real.exp ((1 / 4) * β 0 * triDist y ^ 2) * u₀ y := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases h1 : triShift y = -1
      · have hu0 : u₀ y = 0 := hu₀_odd_int y h1
        rw [ContinuousAt, hu0, mul_zero]
        have hlim : Tendsto (fun z =>
            (1 / 2) * |β 0| * Real.exp ((1 / 4) * |β 0|) * |u₀ z|) (𝓝 y) (𝓝 0) := by
          have hmul : Tendsto (fun z =>
              (1 / 2) * |β 0| * Real.exp ((1 / 4) * |β 0|) * |u₀ z|) (𝓝 y)
              (𝓝 ((1 / 2) * |β 0| * Real.exp ((1 / 4) * |β 0|) * |u₀ y|)) :=
            tendsto_const_nhds.mul hu₀.cont.abs.continuousAt.tendsto
          simpa [hu0] using hmul
        refine squeeze_zero_norm (fun z => ?_) hlim
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_two, Real.abs_exp]
        have he : Real.exp ((1 / 4) * β 0 * triDist z ^ 2) ≤ Real.exp ((1 / 4) * |β 0|) := by
          apply Real.exp_le_exp.mpr
          have hsq : triDist z ^ 2 ≤ 1 := by nlinarith [triDist_nonneg z, triDist_le_one z]
          have hle : β 0 * triDist z ^ 2 ≤ |β 0| * 1 :=
            mul_le_mul (le_abs_self _) hsq (sq_nonneg _) (abs_nonneg _)
          linarith
        have htr := abs_triShift_le_one z
        have hb0 := abs_nonneg (β 0)
        have hu := abs_nonneg (u₀ z)
        have hep := (Real.exp_pos ((1 / 4) * β 0 * triDist z ^ 2)).le
        have hA : (1 / 4) * |β 0| * (2 * |triShift z|) ≤ (1 / 2) * |β 0| := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul hA he hep (by positivity)) hu
      · set k : ℤ := ⌊(y + 1) / 2⌋
        have hm := triShift_mem y
        have hlo : 2 * (k : ℝ) - 1 < y := by
          have : -1 < triShift y := lt_of_le_of_ne hm.1 (Ne.symm h1)
          unfold triShift at this; linarith
        have hhi : y < 2 * (k : ℝ) + 1 := by
          have := hm.2; unfold triShift at this; linarith
        have hev : (fun z => (1 / 4) * β 0 * (2 * triShift z) *
            Real.exp ((1 / 4) * β 0 * triDist z ^ 2) * u₀ z) =ᶠ[𝓝 y]
            fun z => (1 / 4) * β 0 * (2 * (z - 2 * (k : ℝ))) *
              Real.exp ((1 / 4) * β 0 * triDist z ^ 2) * u₀ z := by
          filter_upwards [Ioo_mem_nhds hlo hhi] with z hz
          have hfk : ⌊(z + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
          unfold triShift; rw [hfk]
        refine ContinuousAt.congr ?_ hev.symm
        have hc : Continuous fun z : ℝ => (1 / 4) * β 0 * (2 * (z - 2 * (k : ℝ))) *
            Real.exp ((1 / 4) * β 0 * triDist z ^ 2) * u₀ z :=
          ((continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const))).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_triDist.pow 2)))).mul hu₀.cont
        exact hc.continuousAt
    exact hterm1.add ((Real.continuous_exp.comp (continuous_const.mul (continuous_triDist.pow 2))).mul hu₀.cont')
  have hM₀nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (hu₀.bdd 0)
  have hM₁nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hu₀.bdd' 0)
  have hv₀_c1 : C1Data (Real.exp ((1 / 4) * |β 0|) * M₀)
      ((1 / 2) * |β 0| * Real.exp ((1 / 4) * |β 0|) * M₀ + Real.exp ((1 / 4) * |β 0|) * M₁)
      v₀ v₀' := by
    have hexp_le : ∀ y, Real.exp ((1 / 4) * β 0 * triDist y ^ 2) ≤ Real.exp ((1 / 4) * |β 0|) := by
      intro y
      apply Real.exp_le_exp.mpr
      have hsq : triDist y ^ 2 ≤ 1 := by nlinarith [triDist_nonneg y, triDist_le_one y]
      have hle : β 0 * triDist y ^ 2 ≤ |β 0| * 1 :=
        mul_le_mul (le_abs_self _) hsq (sq_nonneg _) (abs_nonneg _)
      linarith
    refine ⟨hv₀_cont, hv₀_deriv, hv₀'_cont, fun y => ?_, fun y => ?_⟩
    · simp only [hv₀def, abs_mul, Real.abs_exp]
      exact mul_le_mul (hexp_le y) (hu₀.bdd y) (abs_nonneg _) (Real.exp_pos _).le
    · simp only [hv₀'def]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_two, Real.abs_exp]
        have hA : (1 / 4) * |β 0| * (2 * |triShift y|) ≤ (1 / 2) * |β 0| := by
          nlinarith [abs_triShift_le_one y, abs_nonneg (β 0)]
        exact mul_le_mul (mul_le_mul hA (hexp_le y) (Real.exp_pos _).le (by positivity))
          (hu₀.bdd y) (abs_nonneg _) (by positivity)
      · rw [abs_mul, Real.abs_exp]
        exact mul_le_mul (hexp_le y) (hu₀.bdd' y) (abs_nonneg _) (Real.exp_pos _).le
  have hv₀_odd : ∀ y, v₀ (-y) = -v₀ y := fun y => by
    simp only [hv₀def, triDist_neg, hu₀_odd]; ring
  have hv₀_per : ∀ y, v₀ (y + 2) = v₀ y := fun y => by
    simp only [hv₀def, triDist_add_two, hu₀_per]
  -- Apply `odd_zero_drift_exists` to obtain `v, vx, vxx`
  obtain ⟨v, vx, vxx, hvc, hvxc, hvxxc, hv_odd, hv_per, hv0, hv_dx, hv_dxx, hv_dt⟩ :=
    odd_zero_drift_exists hT hβc hβ'c hv₀_c1 hv₀_odd hv₀_per
  -- Transform back: `u(θ, y) = exp(-(1/4) * β θ * y²) * v θ y`
  set E : ℝ → ℝ → ℝ := fun θ y => Real.exp (-(1 / 4) * β θ * y ^ 2) with hEdef
  set u : ℝ → ℝ → ℝ := fun θ y => E θ y * v θ y with hudef
  set uy : ℝ → ℝ → ℝ := fun θ y => E θ y * (vx θ y - (1 / 2) * β θ * y * v θ y) with huydef
  set uyy : ℝ → ℝ → ℝ := fun θ y => E θ y *
    (vxx θ y - β θ * y * vx θ y + ((1 / 4) * β θ ^ 2 * y ^ 2 - (1 / 2) * β θ) * v θ y) with huyydef
  set uθ : ℝ → ℝ → ℝ := fun θ y => E θ y *
    ((vxx θ y + potC β β' T θ y * v θ y) - (1 / 4) * β' θ * y ^ 2 * v θ y) with huθdef
  have hEc : Continuous (Function.uncurry E) := by
    unfold Function.uncurry E
    exact Real.continuous_exp.comp ((continuous_const.mul (hβc.comp continuous_fst)).mul
      (continuous_snd.pow 2))
  have huc : Continuous (Function.uncurry u) := hEc.mul hvc
  have huyc : Continuous (Function.uncurry uy) :=
    hEc.mul (hvxc.sub (((continuous_const.mul (hβc.comp continuous_fst)).mul continuous_snd).mul hvc))
  have huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (Function.uncurry vxx) (Ioi 0 ×ˢ Icc 0 1) :=
      hvxxc.mono (prod_mono subset_rfl (subset_univ _))
    have h2 : Continuous fun p : ℝ × ℝ =>
        -(β p.1 * p.2 * vx p.1 p.2) + ((1 / 4) * β p.1 ^ 2 * p.2 ^ 2 - (1 / 2) * β p.1) * v p.1 p.2 := by
      have hβ1 : Continuous fun p : ℝ × ℝ => β p.1 := hβc.comp continuous_fst
      exact (((hβ1.mul continuous_snd).mul hvxc).neg).add
        ((((continuous_const.mul (hβ1.pow 2)).mul (continuous_snd.pow 2)).sub
          (continuous_const.mul hβ1)).mul hvc)
    refine hEc.continuousOn.mul ?_
    have heq : EqOn (fun p : ℝ × ℝ => vxx p.1 p.2 - β p.1 * p.2 * vx p.1 p.2 +
        ((1 / 4) * β p.1 ^ 2 * p.2 ^ 2 - (1 / 2) * β p.1) * v p.1 p.2)
        (fun p : ℝ × ℝ => vxx p.1 p.2 + (-(β p.1 * p.2 * vx p.1 p.2) +
        ((1 / 4) * β p.1 ^ 2 * p.2 ^ 2 - (1 / 2) * β p.1) * v p.1 p.2)) (Ioi 0 ×ˢ Icc 0 1) := by
      intro p _; ring
    exact (h1.add h2.continuousOn).congr heq
  have huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (Function.uncurry vxx) (Ioi 0 ×ˢ Icc 0 1) :=
      hvxxc.mono (prod_mono subset_rfl (subset_univ _))
    have h2 : Continuous fun p : ℝ × ℝ =>
        potC β β' T p.1 p.2 * v p.1 p.2 - (1 / 4) * β' p.1 * p.2 ^ 2 * v p.1 p.2 :=
      ((potC_continuous (T := T) hβc hβ'c).mul hvc).sub
        (((continuous_const.mul (hβ'c.comp continuous_fst)).mul (continuous_snd.pow 2)).mul hvc)
    refine hEc.continuousOn.mul ?_
    have heq : EqOn (fun p : ℝ × ℝ => (vxx p.1 p.2 + potC β β' T p.1 p.2 * v p.1 p.2) -
        (1 / 4) * β' p.1 * p.2 ^ 2 * v p.1 p.2)
        (fun p : ℝ × ℝ => vxx p.1 p.2 + (potC β β' T p.1 p.2 * v p.1 p.2 -
        (1 / 4) * β' p.1 * p.2 ^ 2 * v p.1 p.2)) (Ioi 0 ×ˢ Icc 0 1) := by
      intro p _; ring
    exact (h1.add h2.continuousOn).congr heq
  have hv0_end : ∀ θ, v θ 0 = 0 ∧ v θ 1 = 0 := by
    intro θ
    constructor
    · have := hv_odd θ 0; rw [neg_zero] at this; linarith
    · have h1 := hv_odd θ 1
      have h2 := hv_per θ (-1)
      rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h2
      linarith
  have hu_bdry : ∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0 := fun θ _ => by
    simp only [hudef, (hv0_end θ).1, (hv0_end θ).2, mul_zero, and_self]
  have hu_init : ∀ y ∈ Icc (0 : ℝ) 1, u 0 y = u₀ y := by
    intro y hy
    simp only [hudef, hEdef, hv0 y, hv₀def, triDist_of_mem_Icc hy.1 hy.2]
    rw [← mul_assoc, ← Real.exp_add]
    have e : -(1 / 4) * β 0 * y ^ 2 + 1 / 4 * β 0 * y ^ 2 = 0 := by ring
    rw [e, Real.exp_zero, one_mul]
  have hu_dx : ∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y := by
    intro θ hθ y
    have hE1 : HasDerivAt (E θ) (E θ y * (-(1 / 2) * β θ * y)) y := by
      have h := ((hasDerivAt_pow 2 y).const_mul (-(1 / 4) * β θ)).exp
      refine h.congr_deriv ?_
      simp only [hEdef]; ring
    refine (hE1.mul (hv_dx θ hθ y)).congr_deriv ?_
    simp only [huydef]; ring
  have hu_dxx : ∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y := by
    intro θ hθ y
    have hE1 : HasDerivAt (E θ) (E θ y * (-(1 / 2) * β θ * y)) y := by
      have h := ((hasDerivAt_pow 2 y).const_mul (-(1 / 4) * β θ)).exp
      refine h.congr_deriv ?_
      simp only [hEdef]; ring
    have hinner : HasDerivAt (fun z => vx θ z - (1 / 2) * β θ * z * v θ z)
        (vxx θ y - (1 / 2) * β θ * v θ y - (1 / 2) * β θ * y * vx θ y) y := by
      have h1 := hv_dxx θ hθ y
      have h2 := ((hasDerivAt_id' y).const_mul ((1 / 2) * β θ)).mul (hv_dx θ (Ioc_subset_Icc_self hθ) y)
      refine (h1.sub h2).congr_deriv ?_; ring
    refine (hE1.mul hinner).congr_deriv ?_
    simp only [huyydef]; ring
  have hu_dt : ∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => u r y) (uθ θ y) θ ∧ uθ θ y = uyy θ y + β θ * y * uy θ y := by
    intro θ hθ y hy
    have hθI := Ioc_subset_Icc_self hθ
    have hE1 : HasDerivAt (fun r => E r y) (E θ y * (-(1 / 4) * β' θ * y ^ 2)) θ := by
      have h := (((hβd θ hθI).const_mul (-(1 / 4))).mul_const (y ^ 2)).exp
      refine h.congr_deriv ?_
      simp only [hEdef]
    refine ⟨(hE1.mul (hv_dt θ hθ y)).congr_deriv (by simp only [huθdef]; ring), ?_⟩
    simp only [huθdef, huyydef, huydef, potC, clampT_of_mem hθI, triDist_of_mem_Icc hy.1 hy.2]
    ring
  -- Nonnegativity of `u` via `comparison_interval` applied to `-u`
  have hu_nonneg : ∀ θ ∈ Icc 0 T, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ u θ y := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hβc.continuousOn
    set B' := max B 0
    have hcmp := comparison_interval (t₀ := 0) (t₁ := T) (L := 0) (D := 1) (B := B')
      (ℓ := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ)) continuous_const continuous_const
      (u := fun θ y => -u θ y) (d := fun _ _ => 1) (b := fun θ y => -(β θ * y))
      huc.neg.continuousOn
      (fun θ hθ y hy0 hy1 => (hu_dt θ hθ y ⟨hy0.le, hy1.le⟩).1.neg.differentiableAt)
      (fun θ hθ y _ _ => (hu_dx θ (Ioc_subset_Icc_self hθ) y).neg.differentiableAt)
      (fun θ hθ y _ _ => by
        have e : deriv (fun z => -u θ z) = fun z => -uy θ z := funext fun z =>
          (hu_dx θ (Ioc_subset_Icc_self hθ) z).neg.deriv
        rw [e]; exact (hu_dxx θ hθ y).neg.differentiableAt)
      (fun _ _ _ _ _ => ⟨zero_le_one, le_rfl⟩)
      (fun θ hθ y hy0 hy1 => by
        rw [abs_neg, abs_mul, abs_of_pos hy0]
        have h1 : |β θ| ≤ B' := le_trans (hB θ (Ioc_subset_Icc_self hθ)) (le_max_left _ _)
        calc |β θ| * y ≤ B' * 1 := mul_le_mul h1 hy1.le hy0.le (le_max_right _ _)
          _ = B' := mul_one _)
      (fun θ hθ y hy0 hy1 _ => by
        have hdt := (hu_dt θ hθ y ⟨hy0.le, hy1.le⟩)
        have ed1 : deriv (fun z => -u θ z) = fun z => -uy θ z := funext fun z =>
          (hu_dx θ (Ioc_subset_Icc_self hθ) z).fun_neg.deriv
        rw [hdt.1.fun_neg.deriv, ed1, (hu_dxx θ hθ y).fun_neg.deriv]
        linarith [hdt.2])
      (fun y hy0 hy1 => by rw [hu_init y ⟨hy0, hy1⟩]; linarith [hu₀_nonneg y ⟨hy0, hy1⟩])
      (fun θ hθ _ => by rw [(hu_bdry θ hθ).1]; simp)
      (fun θ hθ _ => by rw [(hu_bdry θ hθ).2]; simp)
    intro θ hθ y hy
    linarith [hcmp θ hθ y hy.1 hy.2]
  exact ⟨u, uy, uyy, uθ, huc, huyc, huyyc, huθc, hu_bdry, hu_init, hu_nonneg, hu_dx, hu_dxx, hu_dt⟩

end ThermoBlowup.GradTransport
