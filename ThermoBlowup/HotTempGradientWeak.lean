/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `hottempgradv5:theorem` under pointwise regularity

`region_local_gradient_weak`: the local gradient estimate on a moving region for
`v_t = d v_yy − A(t)yv_y + H`, `d ∈ [1/2, 1]`, assuming only joint continuity of `v`,
differentiability in `y`, and the equation pointwise at interior times (by the doubling of
variables estimate `Coupling.local_gradient_estimate`).  `SlowChartO`: the slow chart bounds with
derivative data at interior times only (`SlowChartO.compare`, `SlowChartO.cut_motion`).
`hot_temp_gradient_weak`, `hot_temp_gradient_full_weak`, `hot_temp_gradient_raw_weak`: Theorem
`hottempgradv5:theorem` with these hypotheses, uniformly on the closed time interval down to the
initial time.
-/
import ThermoBlowup.LocalCoupling
import ThermoBlowup.HotTempGradient

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### The local gradient estimate on a moving region, with pointwise regularity only -/

set_option maxHeartbeats 3200000 in
/-- **The local gradient estimate on a moving region under pointwise regularity.**  The
conclusion of `region_local_gradient` (`|v_y(s, x)| ≤ C(M/r + rH_m + L₀)`, diffusion
`d ∈ [1/2, 1]`) for a solution of `v_t = d v_yy − A(t)yv_y + H` that is only assumed to be
jointly continuous on the closed region, differentiable in `y` on `(s₀, s₁]`, and to have a
second `y`-derivative and a time derivative satisfying the equation pointwise at interior times.
Neither continuity of the derivatives nor of `A`, `H` is required; in particular `v_y` need not
be continuous up to the initial time.  (Doubling of variables: `Coupling.local_gradient_estimate`
on the cylinder of radius `r/2` and height `r²/4`, cut at `s₀`.) -/
theorem region_local_gradient_weak : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {d s₀ s₁ s x r M Hm L₀ : ℝ} {lo hi A : ℝ → ℝ} {v H : ℝ → ℝ → ℝ}, 1 / 2 ≤ d → d ≤ 1 →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t), DifferentiableAt ℝ (v t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t),
        ∃ vxx vt : ℝ, HasDerivAt (deriv (v t)) vxx y ∧ HasDerivAt (fun t' => v t' y) vt t ∧
          vt = d * vxx - A t * y * deriv (v t) y + H t y) →
      s ∈ Icc s₀ s₁ → 0 < r →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → lo t < x - 4 * r ∧ x + 4 * r < hi t) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → r * |A t * x| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → ∀ y ∈ Icc (x - 4 * r) (x + 4 * r), |v t y| ≤ M) →
      0 ≤ Hm →
      (∀ t, s₀ < t → s - r ^ 2 / 2 < t → t < s → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        |H t y| ≤ Hm) →
      0 ≤ L₀ →
      (s - s₀ < r ^ 2 / 2 → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧ |deriv (v s₀) y| ≤ L₀) →
      HasDerivAt (v s) (deriv (v s) x) x →
      |deriv (v s) x| ≤ C * (M / r + r * Hm + L₀) := by
  refine ⟨82, by norm_num, ?_⟩
  intro d s₀ s₁ s x r M Hm L₀ lo hi A v H hd1 hd2 hvc hdx hreg hs hr hcont hdrift hM hHm0 hHm
    hL₀ hinit hfin
  have hd0 : 0 < d := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _)
    (hM s ⟨hs.1, le_rfl⟩ (by linarith) x ⟨by linarith, by linarith⟩)
  -- the cylinder
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ^ 2 = r ^ 2 / 4 := by rw [hρ]; ring
  obtain ⟨sb, hsb⟩ : ∃ sb : ℝ, sb = max s₀ (s - ρ ^ 2) := ⟨_, rfl⟩
  have hsb0 : s₀ ≤ sb := by rw [hsb]; exact le_max_left _ _
  have hsb1 : s - ρ ^ 2 ≤ sb := by rw [hsb]; exact le_max_right _ _
  have hsbs : sb ≤ s := by rw [hsb]; exact max_le hs.1 (by linarith)
  have hsbr : s - r ^ 2 / 2 ≤ sb := by linarith
  have hcyl : ∀ t ∈ Icc sb s, t ∈ Icc s₀ s ∧ s - r ^ 2 / 2 ≤ t := fun t ht =>
    ⟨⟨hsb0.trans ht.1, ht.2⟩, hsbr.trans ht.1⟩
  have hsub : Icc (x - ρ) (x + ρ) ⊆ Icc (x - 4 * r) (x + 4 * r) := by
    intro y hy; rw [hρ] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsubo : Ioo (x - ρ) (x + ρ) ⊆ Ioo (x - 4 * r) (x + 4 * r) := by
    intro y hy; rw [hρ] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinreg : ∀ t ∈ Icc sb s, ∀ y ∈ Icc (x - ρ) (x + ρ), lo t < y ∧ y < hi t := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hcyl t ht
    obtain ⟨h3, h4⟩ := hcont t h1 h2
    have := hsub hy
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hint : ∀ t ∈ Ioo sb s, t ∈ Ioo s₀ s₁ := fun t ht =>
    ⟨lt_of_le_of_lt hsb0 ht.1, lt_of_lt_of_le ht.2 hs.2⟩
  -- the bounds of the coefficients
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = 1 / (40 * r ^ 2) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 / (20 * r) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hAb0 : ∀ t ∈ Ioo sb s, |A t| ≤ A₀ := by
    intro t ht
    obtain ⟨h1, h2⟩ := hcyl t (Ioo_subset_Icc_self ht)
    obtain ⟨-, h3⟩ := hdrift t h1 h2
    rw [hA₀, le_div_iff₀ (by positivity)]
    linarith
  have hAb1 : ∀ t ∈ Ioo sb s, ∀ y ∈ Icc (x - ρ) (x + ρ), |A t * y| ≤ A₁ := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hcyl t (Ioo_subset_Icc_self ht)
    obtain ⟨h3, h4⟩ := hdrift t h1 h2
    have h5 : |A t * y| ≤ |A t * x| + |A t| * |y - x| := by
      have e : A t * y = A t * x + A t * (y - x) := by ring
      rw [e]
      calc |A t * x + A t * (y - x)| ≤ |A t * x| + |A t * (y - x)| := abs_add_le _ _
        _ = |A t * x| + |A t| * |y - x| := by rw [abs_mul (A t) (y - x)]
    have h6 : |y - x| ≤ r / 2 := by
      rw [abs_le]; rw [hρ] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h7 : |A t| * |y - x| ≤ |A t| * (r / 2) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    -- multiply by `r`
    have h8 : r * |A t * y| ≤ 1 / 20 := by
      have h9 : r * (|A t| * (r / 2)) = r ^ 2 * |A t| / 2 := by ring
      have h10 : r * |A t * y| ≤ r * |A t * x| + r * (|A t| * (r / 2)) := by
        have := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right h7 _)) hr.le
        linarith
      linarith
    rw [hA₁, le_div_iff₀ (by positivity)]
    linarith
  -- continuity on the cylinder
  have hzc : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc sb s ×ˢ Icc (x - ρ) (x + ρ)) := by
    refine hvc.mono fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨h1, h2⟩ := hinreg p.1 hp1 p.2 hp2
    exact ⟨⟨hsb0.trans hp1.1, hp1.2.trans hs.2⟩, h1.le, h2.le⟩
  -- the derivatives
  have hzs : ∀ t ∈ Ioo sb s, ∀ y ∈ Ioo (x - ρ) (x + ρ),
      HasDerivAt (fun t' => v t' y) (deriv (fun t' => v t' y) t) t := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hinreg t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    obtain ⟨vxx, vt, -, h4, -⟩ := hreg t (hint t ht) y ⟨h1, h2⟩
    rw [h4.deriv]; exact h4
  have hzx : ∀ t ∈ Ioo sb s, ∀ y ∈ Ioo (x - ρ) (x + ρ), HasDerivAt (v t) (deriv (v t) y) y := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hinreg t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    exact (hdx t ⟨(hint t ht).1, (hint t ht).2.le⟩ y ⟨h1, h2⟩).hasDerivAt
  have hzxx : ∀ t ∈ Ioo sb s, ∀ y ∈ Ioo (x - ρ) (x + ρ),
      HasDerivAt (deriv (v t)) (deriv (deriv (v t)) y) y := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hinreg t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    obtain ⟨vxx, vt, h3, -, -⟩ := hreg t (hint t ht) y ⟨h1, h2⟩
    rw [h3.deriv]; exact h3
  have hG : ∀ t ∈ Ioo sb s, ∀ y ∈ Ioo (x - ρ) (x + ρ),
      |deriv (fun t' => v t' y) t - d * deriv (deriv (v t)) y + A t * (y * deriv (v t) y)
        - (fun _ : ℝ => (0 : ℝ)) t * v t y| ≤ Hm := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hinreg t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    obtain ⟨vxx, vt, h3, h4, h5⟩ := hreg t (hint t ht) y ⟨h1, h2⟩
    rw [h3.deriv, h4.deriv, h5]
    have e : d * vxx - A t * y * deriv (v t) y + H t y - d * vxx + A t * (y * deriv (v t) y)
        - (fun _ : ℝ => (0 : ℝ)) t * v t y = H t y := by
      show d * vxx - A t * y * deriv (v t) y + H t y - d * vxx + A t * (y * deriv (v t) y)
        - 0 * v t y = H t y
      ring
    rw [e]
    exact hHm t (lt_of_le_of_lt hsb0 ht.1) (lt_of_le_of_lt hsbr ht.1) ht.2 y (hsubo hy)
  have hzM : ∀ t ∈ Icc sb s, ∀ y ∈ Icc (x - ρ) (x + ρ), |v t y| ≤ M := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hcyl t ht
    exact hM t h1 h2 y (hsub hy)
  have hsmall : 4 * ρ ^ 2 * (A₀ + 0) ≤ d := by
    rw [hρ2, hA₀]
    have e : 4 * (r ^ 2 / 4) * (1 / (40 * r ^ 2) + 0) = 1 / 40 := by
      rw [add_zero]; field_simp
    rw [e]; linarith
  have hcase : s - sb = ρ ^ 2 ∨ ∀ y z, x - ρ ≤ z → z ≤ y → y ≤ x + ρ →
      |v sb y - v sb z| ≤ L₀ * (y - z) := by
    rcases le_or_gt s₀ (s - ρ ^ 2) with h | h
    · left
      rw [hsb, max_eq_right h]; ring
    · right
      have hsbe : sb = s₀ := by rw [hsb, max_eq_left h.le]
      rw [hsbe]
      have hin := hinit (by linarith)
      intro y z hz hzy hy
      have hconv : Convex ℝ (Icc (x - ρ) (x + ρ)) := convex_Icc _ _
      have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := v s₀)
        (f' := fun y => deriv (v s₀) y) (C := L₀)
        (fun w hw => ((hin w (by
          have := hsub hw
          rw [hρ] at hw
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)).1).hasDerivWithinAt)
        (fun w hw => by
          rw [Real.norm_eq_abs]
          exact (hin w (by
            rw [hρ] at hw
            exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)).2)
        (show z ∈ Icc (x - ρ) (x + ρ) from ⟨hz, hzy.trans hy⟩)
        (show y ∈ Icc (x - ρ) (x + ρ) from ⟨hz.trans hzy, hy⟩)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - z)] at h1
      exact h1
  have hmain := Coupling.local_gradient_estimate (d := d) (r := ρ) (sb := sb) (se := s) (xc := x)
    (M := M) (Γ := Hm) (S := L₀) (A₀ := A₀) (A₁ := A₁) (ε₀ := 0) hd0 hρ0 hM0 hHm0 hL₀ hA₁0 le_rfl
    (A := A) (ε := fun _ => 0) (z := v) (zs := fun t y => deriv (fun t' => v t' y) t)
    (zx := fun t y => deriv (v t) y) (zxx := fun t y => deriv (deriv (v t)) y)
    hAb0 hAb1 (fun t _ => by simp) hzc hzs hzx hzxx hG hzM hsmall hcase hsbs hfin
  -- the arithmetic
  refine hmain.trans ?_
  have e1 : 2 * M / ρ ^ 2 = 8 * M / r ^ 2 := by rw [hρ2]; field_simp; ring
  have e2 : 8 * d * M / ρ ^ 2 = 32 * d * M / r ^ 2 := by rw [hρ2]; field_simp; ring
  have e3 : 8 * M * A₁ / ρ = 4 * M / (5 * r ^ 2) := by rw [hA₁, hρ]; field_simp; ring
  have hMr : 0 ≤ M / r := div_nonneg hM0 hr.le
  have hrH : 0 ≤ r * Hm := mul_nonneg hr.le hHm0
  have hMr2 : 0 ≤ M / r ^ 2 := div_nonneg hM0 hr2.le
  have h1 : 2 * ρ / d ≤ 2 * r := by
    rw [hρ, div_le_iff₀ hd0]
    nlinarith
  have hW0 : 0 ≤ 2 * M / ρ ^ 2 + 8 * d * M / ρ ^ 2 + 8 * M * A₁ / ρ + 6 * M * 0 + 2 * Hm := by
    rw [e1, e2, e3]
    have : 0 ≤ 8 * M / r ^ 2 := by positivity
    have : 0 ≤ 32 * d * M / r ^ 2 := by positivity
    have : 0 ≤ 4 * M / (5 * r ^ 2) := by positivity
    linarith
  have h2 : 2 * ρ / d * (2 * M / ρ ^ 2 + 8 * d * M / ρ ^ 2 + 8 * M * A₁ / ρ + 6 * M * 0 + 2 * Hm)
      ≤ 2 * r * (2 * M / ρ ^ 2 + 8 * d * M / ρ ^ 2 + 8 * M * A₁ / ρ + 6 * M * 0 + 2 * Hm) :=
    mul_le_mul_of_nonneg_right h1 hW0
  have h3 : 2 * r * (2 * M / ρ ^ 2 + 8 * d * M / ρ ^ 2 + 8 * M * A₁ / ρ + 6 * M * 0 + 2 * Hm)
      ≤ 82 * (M / r) + 4 * (r * Hm) := by
    rw [e1, e2, e3]
    have e4 : 2 * r * (8 * M / r ^ 2 + 32 * d * M / r ^ 2 + 4 * M / (5 * r ^ 2) + 6 * M * 0
        + 2 * Hm) = (16 + 64 * d + 8 / 5) * (M / r) + 4 * (r * Hm) := by
      field_simp; ring
    rw [e4]
    have : (16 + 64 * d + 8 / 5) * (M / r) ≤ 82 * (M / r) :=
      mul_le_mul_of_nonneg_right (by linarith) hMr
    linarith
  linarith

/-- The case `d = 1` of `region_local_gradient_weak`, in the form used for the temperature. -/
theorem region_local_gradient_weak_one : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s₀ s₁ s x r M Hm L₀ : ℝ} {lo hi A : ℝ → ℝ} {v H : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t), DifferentiableAt ℝ (v t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t),
        ∃ vxx vt : ℝ, HasDerivAt (deriv (v t)) vxx y ∧ HasDerivAt (fun t' => v t' y) vt t ∧
          vt = vxx - A t * y * deriv (v t) y + H t y) →
      s ∈ Icc s₀ s₁ → 0 < r →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → lo t < x - 4 * r ∧ x + 4 * r < hi t) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → r * |A t * x| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → ∀ y ∈ Icc (x - 4 * r) (x + 4 * r), |v t y| ≤ M) →
      0 ≤ Hm →
      (∀ t, s₀ < t → s - r ^ 2 / 2 < t → t < s → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        |H t y| ≤ Hm) →
      0 ≤ L₀ →
      (s - s₀ < r ^ 2 / 2 → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧ |deriv (v s₀) y| ≤ L₀) →
      HasDerivAt (v s) (deriv (v s) x) x →
      |deriv (v s) x| ≤ C * (M / r + r * Hm + L₀) := by
  obtain ⟨C, hC, h⟩ := region_local_gradient_weak
  refine ⟨C, hC, ?_⟩
  intro s₀ s₁ s x r M Hm L₀ lo hi A v H hvc hdx hreg
  exact h (d := 1) (by norm_num) le_rfl hvc hdx (fun t ht y hy => by
    obtain ⟨vxx, vt, h1, h2, h3⟩ := hreg t ht y hy
    exact ⟨vxx, vt, h1, h2, by rw [h3]; ring⟩)

/-! ### Theorem `hottempgradv5:theorem` under pointwise regularity

The three theorems below are `hot_temp_gradient`, `hot_temp_gradient_full` and
`hot_temp_gradient_raw` of `HotTempGradient.lean` with the regularity hypotheses weakened to:
joint continuity of `v` on the closed region, differentiability in `x` on `(s₀, s₁]`, and at
interior times a second `x`-derivative and a time derivative satisfying the equation pointwise.
The proofs are the same, with `region_local_gradient_weak_one` in place of
`region_local_gradient`.  This is the form that applies to the raw perturbation of a classical
solution all the way down to the initial time `τ = 0`, where the derivatives of the solution are
not assumed to be continuous. -/

/-! ### The slow chart with derivative data at interior times only -/

/-- **The slow chart bounds** (`SlowChart`) with the derivative data required only at interior
times `t ∈ (s₀, s₁)`: `|(log P)_s| ≤ C_le`, `|a_s| ≤ C_le`, `|δ_s| ≤ C_leδ`, `Ξ_s = a_effΞ`
there; continuity and the positivity bounds on `[s₀, s₁]`.  This is the form satisfied by a
chart trajectory, whose chart equations hold in the open time interval. -/
structure SlowChartO (s₀ s₁ Cl : ℝ) (a P δ Ξ aeff e : ℝ → ℝ) : Prop where
  Pc : ContinuousOn P (Icc s₀ s₁)
  Pd : ∀ t ∈ Ioo s₀ s₁, ∃ p, HasDerivAt P p t ∧ |p / P t| ≤ Cl * e t
  ac : ContinuousOn a (Icc s₀ s₁)
  ad : ∀ t ∈ Ioo s₀ s₁, ∃ p, HasDerivAt a p t ∧ |p| ≤ Cl * e t
  δc : ContinuousOn δ (Icc s₀ s₁)
  δd : ∀ t ∈ Ioo s₀ s₁, ∃ p, HasDerivAt δ p t ∧ |p| ≤ Cl * e t * δ t
  Ξc : ContinuousOn Ξ (Icc s₀ s₁)
  Ξd : ∀ t ∈ Ioo s₀ s₁, HasDerivAt Ξ (aeff t * Ξ t) t
  pos : ∀ t ∈ Icc s₀ s₁, 1 ≤ a t ∧ 1 ≤ P t ∧ 0 < δ t ∧ 0 < Ξ t ∧ 0 ≤ e t ∧ e t ≤ 1 ∧
    |aeff t| ≤ 2 * a t

/-- A `SlowChart` is a `SlowChartO`. -/
lemma SlowChart.toO {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (h : SlowChart s₀ s₁ Cl a P δ Ξ aeff e) : SlowChartO s₀ s₁ Cl a P δ Ξ aeff e :=
  ⟨h.Pc, fun t ht => h.Pd t (Ioo_subset_Ioc_self ht), h.ac,
    fun t ht => h.ad t (Ioo_subset_Ioc_self ht), h.δc,
    fun t ht => h.δd t (Ioo_subset_Ioc_self ht), h.Ξc,
    fun t ht => h.Ξd t (Ioo_subset_Ioc_self ht), h.pos⟩

/-- **Parameter comparability over short times**: if `C_l(s - t) ≤ 1/4` and `12a(s)(s - t) ≤ 1`,
then `P`, `δ` change by at most a factor `2`, `a` by at most `1/4`, and `Ξ(s) ≤ (4/3)Ξ(t)`. -/
lemma SlowChartO.compare {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChartO s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) {t s : ℝ} (ht : s₀ ≤ t)
    (hts : t ≤ s) (hs : s ≤ s₁) (h1 : Cl * (s - t) ≤ 1 / 4) (h2 : 12 * a s * (s - t) ≤ 1) :
    P t ≤ 2 * P s ∧ P s ≤ 2 * P t ∧ |a t - a s| ≤ 1 / 4 ∧ δ t ≤ 2 * δ s ∧ δ s ≤ 2 * δ t ∧
      Ξ s ≤ 4 / 3 * Ξ t := by
  have hsub : ∀ {u : ℝ}, t ≤ u → Icc u s ⊆ Icc s₀ s₁ := fun hu x hx =>
    ⟨ht.trans (hu.trans hx.1), hx.2.trans hs⟩
  have hsub' : ∀ {u : ℝ}, t ≤ u → ∀ τ ∈ Ioo u s, τ ∈ Ioo s₀ s₁ := fun hu τ hτ =>
    ⟨lt_of_le_of_lt (ht.trans hu) hτ.1, lt_of_lt_of_le hτ.2 hs⟩
  have hpos : ∀ τ ∈ Icc t s, 1 ≤ a τ ∧ 1 ≤ P τ ∧ 0 < δ τ ∧ 0 < Ξ τ ∧ 0 ≤ e τ ∧ e τ ≤ 1 ∧
      |aeff τ| ≤ 2 * a τ := fun τ hτ => hS.pos τ (hsub le_rfl hτ)
  have hCe : ∀ τ ∈ Ioo t s, Cl * e τ ≤ Cl := fun τ hτ =>
    mul_le_of_le_one_right hCl (hpos τ (Ioo_subset_Icc_self hτ)).2.2.2.2.2.1
  -- `a`
  have ha : ∀ u, t ≤ u → u ≤ s → |a s - a u| ≤ Cl * (s - u) := by
    intro u hu hus
    refine abs_sub_le_of_deriv_le hus (hS.ac.mono (hsub hu)) fun τ hτ => ?_
    obtain ⟨p, hp, hpb⟩ := hS.ad τ (hsub' hu τ hτ)
    exact ⟨p, hp, hpb.trans (hCe τ ⟨lt_of_le_of_lt hu hτ.1, hτ.2⟩)⟩
  have haT : |a t - a s| ≤ 1 / 4 := by
    rw [abs_sub_comm]; exact (ha t le_rfl hts).trans h1
  -- `log P`
  have hlP : |log (P s) - log (P t)| ≤ Cl * (s - t) := by
    refine abs_sub_le_of_deriv_le hts
      (hS.Pc.mono (hsub le_rfl) |>.log fun τ hτ => (by linarith [(hpos τ hτ).2.1] : P τ ≠ 0))
      fun τ hτ => ?_
    obtain ⟨p, hp, hpb⟩ := hS.Pd τ (hsub' le_rfl τ hτ)
    exact ⟨p / P τ, hp.log (by linarith [(hpos τ (Ioo_subset_Icc_self hτ)).2.1]),
      hpb.trans (hCe τ hτ)⟩
  -- `log δ`
  have hlδ : |log (δ s) - log (δ t)| ≤ Cl * (s - t) := by
    refine abs_sub_le_of_deriv_le hts
      (hS.δc.mono (hsub le_rfl) |>.log fun τ hτ => (hpos τ hτ).2.2.1.ne') fun τ hτ => ?_
    obtain ⟨p, hp, hpb⟩ := hS.δd τ (hsub' le_rfl τ hτ)
    have hδ := (hpos τ (Ioo_subset_Icc_self hτ)).2.2.1
    refine ⟨p / δ τ, hp.log hδ.ne', ?_⟩
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    exact hpb.trans (mul_le_mul_of_nonneg_right (hCe τ hτ) hδ.le)
  -- `log Ξ`
  have hlΞ : |log (Ξ s) - log (Ξ t)| ≤ 3 * a s * (s - t) := by
    refine abs_sub_le_of_deriv_le hts
      (hS.Ξc.mono (hsub le_rfl) |>.log fun τ hτ => (hpos τ hτ).2.2.2.1.ne') fun τ hτ => ?_
    have hΞ := (hpos τ (Ioo_subset_Icc_self hτ)).2.2.2.1
    refine ⟨aeff τ * Ξ τ / Ξ τ, (hS.Ξd τ (hsub' le_rfl τ hτ)).log hΞ.ne', ?_⟩
    rw [mul_div_assoc, div_self hΞ.ne', mul_one]
    have hat : |a s - a τ| ≤ 1 / 4 := (ha τ hτ.1.le hτ.2.le).trans
      (le_trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hCl) h1)
    have := (hpos τ (Ioo_subset_Icc_self hτ)).2.2.2.2.2.2
    have has := (hpos s ⟨hts, le_rfl⟩).1
    linarith [(abs_le.mp hat).1]
  have hP0 := (hpos t ⟨le_rfl, hts⟩).2.1
  have hPs := (hpos s ⟨hts, le_rfl⟩).2.1
  have hδ0 := (hpos t ⟨le_rfl, hts⟩).2.2.1
  have hδs := (hpos s ⟨hts, le_rfl⟩).2.2.1
  have hΞ0 := (hpos t ⟨le_rfl, hts⟩).2.2.2.1
  have hΞs := (hpos s ⟨hts, le_rfl⟩).2.2.2.1
  have hl2 : (1 / 4 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have he2 : exp (1 / 4 : ℝ) ≤ 2 := by linarith [exp_quarter_le_four_thirds]
  have hle : ∀ {p q : ℝ}, 0 < p → 0 < q → log p - log q ≤ 1 / 4 → p ≤ 2 * q := fun hp hq h =>
    (le_exp_mul_of_log_sub_le hp hq h).trans (mul_le_mul_of_nonneg_right he2 hq.le)
  have hl1 := abs_le.mp (hlP.trans h1)
  have hl3 := abs_le.mp (hlδ.trans h1)
  have hl4 := abs_le.mp (hlΞ.trans (by linarith : 3 * a s * (s - t) ≤ 1 / 4))
  refine ⟨hle (by linarith) (by linarith) (by linarith), hle (by linarith) (by linarith)
    (by linarith), haT, hle hδ0 hδs (by linarith), hle hδs hδ0 (by linarith), ?_⟩
  exact (le_exp_mul_of_log_sub_le hΞs hΞ0 (by linarith : log (Ξ s) - log (Ξ t) ≤ 1 / 4)).trans
    (mul_le_mul_of_nonneg_right exp_quarter_le_four_thirds hΞ0.le)

/-- **The motion of the cuts**: `|x_K(P(s)) - x_K(P(t))| ≤ 2C_l(K(2 + log P(s)) + |c₀|)(s - t)/P(s)`
over short times. -/
lemma SlowChartO.cut_motion {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChartO s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) {K c₀ : ℝ} (hK : 0 ≤ K) {t s : ℝ}
    (ht : s₀ ≤ t) (hts : t ≤ s) (hs : s ≤ s₁) (h1 : Cl * (s - t) ≤ 1 / 4)
    (h2 : 12 * a s * (s - t) ≤ 1) :
    |stripCut K c₀ (P s) - stripCut K c₀ (P t)| ≤
      2 * Cl * (K * (2 + log (P s)) + |c₀|) / P s * (s - t) := by
  have hsub : Icc t s ⊆ Icc s₀ s₁ := fun x hx => ⟨ht.trans hx.1, hx.2.trans hs⟩
  have hPpos : ∀ τ ∈ Icc t s, 0 < P τ := fun τ hτ => by linarith [(hS.pos τ (hsub hτ)).2.1]
  have hc : ContinuousOn (fun τ => stripCut K c₀ (P τ)) (Icc t s) := by
    have hPc := hS.Pc.mono hsub
    exact continuousOn_const.add (((continuousOn_const.mul (hPc.log fun τ hτ => (hPpos τ hτ).ne')).sub
      continuousOn_const).div hPc fun τ hτ => (hPpos τ hτ).ne')
  refine abs_sub_le_of_deriv_le hts hc fun τ hτ => ?_
  have hτI : τ ∈ Icc t s := Ioo_subset_Icc_self hτ
  obtain ⟨p, hp, hpb⟩ := hS.Pd τ ⟨lt_of_le_of_lt ht hτ.1, lt_of_lt_of_le hτ.2 hs⟩
  have hPτ := hPpos τ hτI
  have hd := (hasDerivAt_stripCut (K := K) (c₀ := c₀) hPτ).comp τ hp
  refine ⟨(K - K * log (P τ) + c₀) / P τ ^ 2 * p, hd, ?_⟩
  -- comparability of `P(τ)` and `P(s)`
  obtain ⟨hc1, hc2, -, -, -, -⟩ := hS.compare hCl (ht.trans hτ.1.le) hτ.2.le hs
    (le_trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hCl) h1)
    (le_trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1])
      (by linarith [(hS.pos s ⟨ht.trans hts, hs⟩).1])) h2)
  have hP1 : 1 ≤ P τ := (hS.pos τ (hsub hτI)).2.1
  have hPs : 0 < P s := hPpos s ⟨hts, le_rfl⟩
  have hlog0 : 0 ≤ log (P τ) := Real.log_nonneg hP1
  have hlog1 : log (P τ) ≤ 1 + log (P s) := by
    have := Real.log_le_log hPτ hc1
    rw [Real.log_mul (by norm_num) hPs.ne'] at this
    linarith [Real.log_two_lt_d9]
  have hCe : Cl * e τ ≤ Cl :=
    mul_le_of_le_one_right hCl (hS.pos τ (hsub hτI)).2.2.2.2.2.1
  have e1 : (K - K * log (P τ) + c₀) / P τ ^ 2 * p = p / P τ * ((K - K * log (P τ) + c₀) / P τ) := by
    field_simp
  rw [e1, abs_mul]
  have hA : |(K - K * log (P τ) + c₀) / P τ| ≤ (K * (2 + log (P s)) + |c₀|) * (2 / P s) := by
    rw [abs_div, abs_of_pos hPτ, div_le_iff₀ hPτ]
    have hn : |K - K * log (P τ) + c₀| ≤ K * (2 + log (P s)) + |c₀| := by
      have h3 := abs_add_le (K - K * log (P τ)) c₀
      have h4 : |K - K * log (P τ)| ≤ K + K * log (P τ) := by
        rw [abs_le]; constructor <;> nlinarith
      have h5 : K * log (P τ) ≤ K * (1 + log (P s)) := mul_le_mul_of_nonneg_left hlog1 hK
      linarith
    have hB : 0 ≤ K * (2 + log (P s)) + |c₀| := by
      have : 0 ≤ log (P s) := Real.log_nonneg (hS.pos s ⟨ht.trans hts, hs⟩).2.1
      positivity
    have h6 : 1 ≤ 2 / P s * P τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hPs]; linarith
    calc |K - K * log (P τ) + c₀| ≤ K * (2 + log (P s)) + |c₀| := hn
      _ ≤ (K * (2 + log (P s)) + |c₀|) * (2 / P s * P τ) := le_mul_of_one_le_right hB h6
      _ = (K * (2 + log (P s)) + |c₀|) * (2 / P s) * P τ := by ring
  calc |p / P τ| * |(K - K * log (P τ) + c₀) / P τ|
      ≤ Cl * ((K * (2 + log (P s)) + |c₀|) * (2 / P s)) :=
        mul_le_mul (hpb.trans hCe) hA (abs_nonneg _) hCl
    _ = 2 * Cl * (K * (2 + log (P s)) + |c₀|) / P s := by ring

set_option maxHeartbeats 8000000 in
/-- **Theorem `hottempgradv5:theorem`, the near and far dilation-gradient bounds.** Assume, on
`[s₀, s₁]`, the slow chart bounds (`SlowChart`, the explicit forms of `(hottempv5:slow)` used in
the proof), a classical solution `v` of the raw equation `v_s - v_xx + a_eff x v_x = H` on the
moving region `b_h(s) ≤ x ≤ 4Ξ(s)`, `b_h = 1 + (K_h log P - c₀)/P`, with the value conclusions
`(hottempv5:bounds)` of Theorem `hottempv5:theorem`, the forcing bound `(hottempgradv5:Hbound)`
`|H| ≤ K_H a^{m_H} δ (1 + x)^{1/2}`, and the initial Lipschitz bounds
`(hottempgradv5:initialnear)`, `(hottempgradv5:initialfar)` with `N_in(a) = K_in a^m`. Then, for
`P ≥ P₀a²` (sufficiently large initial parameter, since `P ≍ √a e^{a/2}`), uniformly down to
`s = s₀`, with `b_g = 1 + (K_g log P - c₀)/P`, `K_g > K_h`, and `μ = max(1, m, m_H)`:
`(hottempgradv5:near)` `|Dv| ≤ N a^μ P δ` on `b_g ≤ x ≤ b_h + 2/a`, and
`(hottempgradv5:far)` `|Dv| ≤ N a^μ δ(1 + x)^{5/2}` on `b_h + 2/a ≤ x ≤ 2Ξ` (`D = -x∂_x`).
The local radius is `r = 1/(N₁P)` in the near collar and `r = 1/(N₁ax)` in the far region, and
the backward cylinders (truncated at `s₀`) are checked to lie above the moving inner cut and below
`4Ξ(t)` (`region_local_gradient`). -/
theorem hot_temp_gradient_weak {Kh Kg c₀ Cl Cm KH mH Kin m : ℝ} (hKh : 0 < Kh) (hKg : Kh < Kg)
    (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKH : 0 ≤ KH) (hmH : 0 ≤ mH) (hKin : 0 ≤ Kin) (hm : 0 ≤ m) :
    ∃ P₀ N : ℝ, 0 ≤ N ∧ ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e : ℝ → ℝ} {v H : ℝ → ℝ → ℝ},
      SlowChartO s₀ s₁ Cl a P δ Ξ aeff e →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        DifferentiableAt ℝ (v t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        ∃ vxx vt : ℝ, HasDerivAt (deriv (v t)) vxx y ∧ HasDerivAt (fun t' => v t' y) vt t ∧
          vt = vxx - aeff t * y * deriv (v t) y + H t y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut Kh c₀ (P t) ≤ y → y ≤ 4 * Ξ t →
        -(Cm * δ t * √(y / stripCut Kh c₀ (P t))) ≤ v t y ∧
          v t y ≤ δ t * (2 - √(stripCut Kh c₀ (P t) / y))) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        |H t y| ≤ KH * a t ^ mH * δ t * √(1 + y)) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀)) (stripCut Kh c₀ (P s₀) + 3 / a s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * P s₀ * δ s₀) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀) + 1 / a s₀) (4 * Ξ s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * δ s₀ * (1 + y) ^ (3 / 2 : ℝ)) →
      (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kg c₀ (P s)) (stripCut Kh c₀ (P s) + 2 / a s),
          |x * deriv (v s) x| ≤ N * a s ^ max 1 (max m mH) * P s * δ s) ∧
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kh c₀ (P s) + 2 / a s) (2 * Ξ s),
          |x * deriv (v s) x| ≤ N * a s ^ max 1 (max m mH) * δ s * (1 + x) ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, hC1, hloc⟩ := region_local_gradient_weak_one
  obtain ⟨N₁, hN₁def⟩ : ∃ N₁ : ℝ, N₁ = 160 + Cl := ⟨_, rfl⟩
  have hN₁160 : 160 ≤ N₁ := by rw [hN₁def]; linarith
  have hN₁Cl : Cl ≤ N₁ := by rw [hN₁def]; linarith
  have hN₁0 : 0 ≤ N₁ := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 3 * Kh + |c₀| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; have := abs_nonneg c₀; linarith
  obtain ⟨Lm, hLmdef⟩ : ∃ Lm : ℝ, Lm = 1 + |c₀| / Kh + 8 / (Kg - Kh) := ⟨_, rfl⟩
  have hcK : 0 ≤ |c₀| / Kh := div_nonneg (abs_nonneg _) hKh.le
  have h8K : 0 ≤ 8 / (Kg - Kh) := div_nonneg (by norm_num) (by linarith)
  have hLm1 : 1 ≤ Lm := by rw [hLmdef]; linarith
  have hLmc : |c₀| / Kh ≤ Lm := by rw [hLmdef]; linarith
  have hLm8 : 8 / (Kg - Kh) ≤ Lm := by rw [hLmdef]; linarith
  have hC0 : 0 ≤ C := by linarith
  have hNn : 0 ≤ 4 * C * (2 * √10 * (Cm + 2) * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) := by
    have h1 : 0 ≤ 2 * √10 * (Cm + 2) * N₁ :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hN₁0
    have h2 : 0 ≤ 2 * √10 * KH * 2 ^ mH := mul_nonneg (mul_nonneg (by positivity) hKH) (by positivity)
    have h3 : 0 ≤ 6 * Kin * 2 ^ m := mul_nonneg (mul_nonneg (by norm_num) hKin) (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num) hC0) (by linarith)
  refine ⟨exp Lm + (2 * Kh + |c₀| + 1) ^ 2 + 480 + (D + 1) ^ 2,
    4 * C * (2 * √10 * (Cm + 2) * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m), hNn, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e v H hS hbig hvc hdx hreg hval hHb hin1 hin2
  -- global consequences of `P ≥ P₀a²`
  have hglob : ∀ t ∈ Icc s₀ s₁, 1 ≤ a t ∧ 1 ≤ P t ∧ Lm ≤ log (P t) ∧ 480 * a t ≤ P t ∧
      (D + 1) * a t ≤ √(P t) ∧ log (P t) ≤ 2 * √(P t) ∧ 1 ≤ √(P t) ∧ √(P t) ≤ P t ∧
      1 ≤ stripCut Kh c₀ (P t) ∧ stripCut Kh c₀ (P t) ≤ 2 ∧ 4 ≤ Ξ t := by
    intro t ht
    obtain ⟨ha1, hP1, -, -, -, -, -⟩ := hS.pos t ht
    obtain ⟨hPb, hΞ⟩ := hbig t ht
    have ha2 : 1 ≤ a t ^ 2 := by nlinarith
    have hs1 := sq_nonneg (2 * Kh + |c₀| + 1)
    have hs2 := sq_nonneg (D + 1)
    have he := exp_pos Lm
    have hP0 : 0 ≤ exp Lm + (2 * Kh + |c₀| + 1) ^ 2 + 480 + (D + 1) ^ 2 := by positivity
    have hPa : (exp Lm + (2 * Kh + |c₀| + 1) ^ 2 + 480 + (D + 1) ^ 2) * a t ^ 2 ≤ P t := hPb
    have hPP : exp Lm + (2 * Kh + |c₀| + 1) ^ 2 + 480 + (D + 1) ^ 2 ≤ P t :=
      le_trans (le_mul_of_one_le_right hP0 ha2) hPa
    have hP0' : 0 < P t := by linarith
    have hsq0 : 0 ≤ √(P t) := Real.sqrt_nonneg _
    have hsqsq : √(P t) * √(P t) = P t := Real.mul_self_sqrt hP0'.le
    have hsq1 : 1 ≤ √(P t) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP1
    have hsqK : 2 * Kh + |c₀| + 1 ≤ √(P t) := by
      calc 2 * Kh + |c₀| + 1 = √((2 * Kh + |c₀| + 1) ^ 2) :=
            (Real.sqrt_sq (by have := abs_nonneg c₀; linarith)).symm
        _ ≤ √(P t) := Real.sqrt_le_sqrt (by linarith)
    have hlogsq : log (P t) ≤ 2 * √(P t) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP0')
      rw [Real.log_sqrt hP0'.le] at h1
      linarith
    have hlogL : Lm ≤ log (P t) := by
      calc Lm = log (exp Lm) := (Real.log_exp Lm).symm
        _ ≤ log (P t) := Real.log_le_log (exp_pos _) (by linarith)
    refine ⟨ha1, hP1, hlogL, ?_, ?_, hlogsq, hsq1, ?_, ?_, ?_, hΞ⟩
    · have h1 : 480 * a t ^ 2 ≤ (exp Lm + (2 * Kh + |c₀| + 1) ^ 2 + 480 + (D + 1) ^ 2) * a t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    · have h1 : (D + 1) ^ 2 * a t ^ 2 ≤ (exp Lm + (2 * Kh + |c₀| + 1) ^ 2 + 480 + (D + 1) ^ 2) *
          a t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      calc (D + 1) * a t = √(((D + 1) * a t) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (by linarith) (by linarith))).symm
        _ ≤ √(P t) := Real.sqrt_le_sqrt (by nlinarith)
    · nlinarith
    · have h1 : |c₀| ≤ log (P t) * Kh := (div_le_iff₀ hKh).mp (hLmc.trans hlogL)
      unfold stripCut
      have : 0 ≤ (Kh * log (P t) - c₀) / P t :=
        div_nonneg (by linarith [le_abs_self c₀]) hP0'.le
      linarith
    · unfold stripCut
      have h1 : (Kh * log (P t) - c₀) / P t ≤ 1 := by
        rw [div_le_one hP0']
        have h2 : Kh * log (P t) ≤ Kh * (2 * √(P t)) := mul_le_mul_of_nonneg_left hlogsq hKh.le
        have h3 : |c₀| ≤ |c₀| * √(P t) := le_mul_of_one_le_right (abs_nonneg _) hsq1
        have h4 : (2 * Kh + |c₀|) * √(P t) ≤ (√(P t) - 1) * √(P t) :=
          mul_le_mul_of_nonneg_right (by linarith) hsq0
        nlinarith [neg_abs_le c₀]
      linarith
  -- the values and the forcing on a cylinder
  have cyl : ∀ s ∈ Icc s₀ s₁, ∀ x r : ℝ, 1 ≤ x → 0 < r → 4 * r ≤ 1 → Cl * r ^ 2 ≤ 1 / 2 →
      6 * a s * r ^ 2 ≤ 1 →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        stripCut Kh c₀ (P t) < x - 4 * r ∧ x + 4 * r < 4 * Ξ t) →
      (∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → ∀ y ∈ Icc (x - 4 * r) (x + 4 * r),
          |v t y| ≤ 2 * √2 * (Cm + 2) * δ s * √(1 + x)) ∧
      (∀ t, s₀ < t → s - r ^ 2 / 2 < t → t < s → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
          |H t y| ≤ KH * 2 ^ mH * a s ^ mH * (2 * δ s) * (√2 * √(1 + x))) := by
    intro s hs x r hx1 hr hr4 hClr har hcont
    have hcmp : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → δ t ≤ 2 * δ s ∧ a t ≤ 2 * a s := by
      intro t ht htr
      have hst : s - t ≤ r ^ 2 / 2 := by linarith
      have h1 : Cl * (s - t) ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hst hCl]
      have h2 : 12 * a s * (s - t) ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hst (by linarith [(hS.pos s hs).1] : (0 : ℝ) ≤ 12 * a s)]
      obtain ⟨-, -, hat, hδ1, -, -⟩ := hS.compare hCl ht.1 ht.2 hs.2 h1 h2
      have ha1 := (hS.pos s hs).1
      exact ⟨hδ1, by linarith [(abs_le.mp hat).2]⟩
    have hsq2 : ∀ y, y ≤ x + 4 * r → 0 ≤ y → √(1 + y) ≤ √2 * √(1 + x) := by
      intro y hy hy0
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hδs := (hS.pos s hs).2.2.1
    refine ⟨fun t ht htr y hy => ?_, fun t ht0 htr hts y hy => ?_⟩
    · obtain ⟨hc1, hc2⟩ := hcont t ht htr
      have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      obtain ⟨-, -, -, -, -, -, -, -, hbh1, -, -⟩ := hglob t htI
      have hy1 : stripCut Kh c₀ (P t) ≤ y := by linarith [hy.1]
      have hy2 : y ≤ 4 * Ξ t := by linarith [hy.2]
      obtain ⟨hlo, hhi⟩ := hval t htI y hy1 hy2
      have hy0 : 1 ≤ y := le_trans hbh1 hy1
      have hδt := (hS.pos t htI).2.2.1
      have hs1 : 1 ≤ √(1 + y) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + y by linarith)
        rwa [Real.sqrt_one] at this
      have hs2 : √(y / stripCut Kh c₀ (P t)) ≤ √(1 + y) := Real.sqrt_le_sqrt (by
        rw [div_le_iff₀ (by linarith)]; nlinarith)
      have hs3 : 0 ≤ √(stripCut Kh c₀ (P t) / y) := Real.sqrt_nonneg _
      have hv : |v t y| ≤ (Cm + 2) * δ t * √(1 + y) := by
        have e1 : Cm * δ t * √(y / stripCut Kh c₀ (P t)) ≤ Cm * δ t * √(1 + y) :=
          mul_le_mul_of_nonneg_left hs2 (mul_nonneg hCm hδt.le)
        have e2 : 0 ≤ Cm * δ t * √(1 + y) := mul_nonneg (mul_nonneg hCm hδt.le) (by linarith)
        have e3 : δ t * 1 ≤ δ t * √(1 + y) := mul_le_mul_of_nonneg_left hs1 hδt.le
        have e4 : 0 ≤ δ t * √(stripCut Kh c₀ (P t) / y) := mul_nonneg hδt.le hs3
        rw [abs_le]; constructor <;> nlinarith
      calc |v t y| ≤ (Cm + 2) * δ t * √(1 + y) := hv
        _ ≤ (Cm + 2) * (2 * δ s) * (√2 * √(1 + x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hcmp t ht htr).1 (by linarith))
              (hsq2 y hy.2 (by linarith)) (Real.sqrt_nonneg _)
              (mul_nonneg (by linarith) (by linarith))
        _ = 2 * √2 * (Cm + 2) * δ s * √(1 + x) := by ring
    · have htI : t ∈ Icc s₀ s₁ := ⟨ht0.le, hts.le.trans hs.2⟩
      have htI' : t ∈ Icc s₀ s := ⟨ht0.le, hts.le⟩
      obtain ⟨hc1, hc2⟩ := hcont t htI' htr.le
      have hb := hHb t ⟨ht0, lt_of_lt_of_le hts hs.2⟩ y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨hδ2, ha2⟩ := hcmp t htI' htr.le
      obtain ⟨-, -, -, -, -, -, -, -, hbh1, -, -⟩ := hglob t htI
      have hat0 : 0 ≤ a t := by linarith [(hS.pos t htI).1]
      have has0 : 0 ≤ a s := by linarith [(hS.pos s hs).1]
      have hδt := (hS.pos t htI).2.2.1
      have hpow : a t ^ mH ≤ 2 ^ mH * a s ^ mH := by
        rw [← Real.mul_rpow (by norm_num) has0]
        exact Real.rpow_le_rpow hat0 ha2 hmH
      have hsq := hsq2 y hy.2.le (by linarith [hy.1])
      calc |H t y| ≤ KH * a t ^ mH * δ t * √(1 + y) := hb
        _ ≤ KH * (2 ^ mH * a s ^ mH) * (2 * δ s) * (√2 * √(1 + x)) := by
            apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hKH) hδ2 hδt.le
              (mul_nonneg hKH (by positivity))) hsq (Real.sqrt_nonneg _)
              (mul_nonneg (mul_nonneg hKH (by positivity)) (by linarith))
        _ = KH * 2 ^ mH * a s ^ mH * (2 * δ s) * (√2 * √(1 + x)) := by ring
  -- the final-time derivative
  have hfinal : ∀ s ∈ Icc s₀ s₁, ∀ x, stripCut Kh c₀ (P s) < x → x < 4 * Ξ s →
      (s = s₀ → HasDerivAt (v s₀) (deriv (v s₀) x) x) → HasDerivAt (v s) (deriv (v s) x) x := by
    intro s hs x hx1 hx2 h0
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; exact h0 rfl
    · exact (hdx s ⟨h, hs.2⟩ x ⟨hx1, hx2⟩).hasDerivAt
  refine ⟨fun s hs x hx => ?_, fun s hs x hx => ?_⟩
  · -- the near collar `b_g ≤ x ≤ b_h + 2/a`, radius `r = 1/(N₁P)`
    obtain ⟨hA1, hP1, hLs, hP480, hPD, hlogP, hsq1, hsqP, hbh1, hbh2, hΞ4⟩ := hglob s hs
    have hPpos : 0 < P s := by linarith
    have hA0 : 0 < a s := by linarith
    have hδs := (hS.pos s hs).2.2.1
    have hinvP : 0 < 1 / P s := one_div_pos.mpr hPpos
    have hinvA : 0 < 1 / a s := one_div_pos.mpr hA0
    have e2a : 2 / a s = 2 * (1 / a s) := div_eq_mul_one_div 2 (a s)
    have hgap : stripCut Kg c₀ (P s) = stripCut Kh c₀ (P s) + (Kg - Kh) * log (P s) / P s := by
      unfold stripCut; ring
    have h8 : 8 ≤ (Kg - Kh) * log (P s) := by
      have := hLm8.trans hLs
      rw [div_le_iff₀ (by linarith)] at this; linarith
    have hgap8 : 8 * (1 / P s) ≤ (Kg - Kh) * log (P s) / P s := by
      rw [← div_eq_mul_one_div]; exact div_le_div_of_nonneg_right h8 hPpos.le
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hx4 : x ≤ 4 := by
      have : 2 / a s ≤ 2 := (div_le_iff₀ hA0).mpr (by linarith)
      linarith [hx.2]
    have hxin : stripCut Kh c₀ (P s) < x := by linarith [hx.1]
    -- the radius
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 1 / (N₁ * P s) := ⟨_, rfl⟩
    have hNP : 0 < N₁ * P s := mul_pos (by linarith) hPpos
    have hr : 0 < r := by rw [hrdef]; exact div_pos one_pos hNP
    have hrP : r * (N₁ * P s) = 1 := by rw [hrdef]; exact div_mul_cancel₀ 1 hNP.ne'
    have hrPs : r * P s ≤ 1 / 160 := by
      have := mul_le_mul_of_nonneg_left hN₁160 (mul_nonneg hr.le hPpos.le)
      nlinarith
    have hr160 : r ≤ 1 / 160 := by nlinarith
    have hN₁r : N₁ * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hP1 (mul_nonneg hN₁0 hr.le)
      nlinarith
    have hClr : Cl * r ^ 2 ≤ 1 / 160 := by
      have h1 : Cl * r ^ 2 ≤ N₁ * r * r := by nlinarith [mul_le_mul_of_nonneg_right hN₁Cl (sq_nonneg r)]
      have h2 : N₁ * r * r ≤ 1 * r := mul_le_mul_of_nonneg_right hN₁r hr.le
      linarith
    have hra : r * a s ≤ 1 / 76800 := by
      have := mul_le_mul_of_nonneg_left hP480 hr.le
      nlinarith
    have har : 6 * a s * r ^ 2 ≤ 1 := by nlinarith [mul_le_mul hra hr160 hr.le (by norm_num)]
    have h4r : 4 * r ≤ 1 / 40 * (1 / P s) := by
      rw [one_div_mul_one_div, le_div_iff₀ (mul_pos (by norm_num) hPpos)]; linarith
    -- comparisons on the cylinder and the motion of the cut
    have hmotN : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        |stripCut Kh c₀ (P s) - stripCut Kh c₀ (P t)| ≤ 1 / P s ∧ Ξ s ≤ 4 / 3 * Ξ t ∧
          P t ≤ 2 * P s ∧ |a t - a s| ≤ 1 / 4 ∧ δ t ≤ 2 * δ s := by
      intro t ht htr
      have hst : s - t ≤ r ^ 2 / 2 := by linarith
      have hst0 : 0 ≤ s - t := by linarith [ht.2]
      have hCst := mul_le_mul_of_nonneg_left hst hCl
      have h1 : Cl * (s - t) ≤ 1 / 4 := by nlinarith
      have h2 : 12 * a s * (s - t) ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hst (by linarith : (0 : ℝ) ≤ 12 * a s)]
      obtain ⟨hPt, -, hat, hδt, -, hΞt⟩ := hS.compare hCl ht.1 ht.2 hs.2 h1 h2
      have hmot := hS.cut_motion hCl hKh.le (c₀ := c₀) ht.1 ht.2 hs.2 h1 h2
      refine ⟨hmot.trans ?_, hΞt, hPt, hat, hδt⟩
      have hL1 : 1 ≤ log (P s) := hLm1.trans hLs
      have hK₁ : Kh * (2 + log (P s)) + |c₀| ≤ 2 * D * P s := by
        have e1 : Kh * (2 + log (P s)) + |c₀| ≤ D * log (P s) := by
          rw [hDdef]; nlinarith [abs_nonneg c₀]
        have e2 : log (P s) ≤ 2 * P s := by linarith
        calc Kh * (2 + log (P s)) + |c₀| ≤ D * log (P s) := e1
          _ ≤ D * (2 * P s) := mul_le_mul_of_nonneg_left e2 hD0
          _ = 2 * D * P s := by ring
      have hClrP : Cl * r ^ 2 * P s ≤ r := by
        calc Cl * r ^ 2 * P s ≤ N₁ * r ^ 2 * P s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN₁Cl (sq_nonneg r)) hPpos.le
          _ = r * (r * (N₁ * P s)) := by ring
          _ = r := by rw [hrP, mul_one]
      have hD1 : D + 1 ≤ √(P s) := le_trans (le_mul_of_one_le_right (by linarith) hA1) hPD
      have hPD2 : (D + 1) ^ 2 ≤ P s := by
        have := pow_le_pow_left₀ (by linarith) hD1 2
        rwa [Real.sq_sqrt hPpos.le] at this
      have h2D : 2 * D ≤ N₁ * P s := by
        have e1 : 160 * P s ≤ N₁ * P s := mul_le_mul_of_nonneg_right hN₁160 hPpos.le
        nlinarith
      have h2Dr : 2 * D * r ≤ 1 := by
        calc 2 * D * r ≤ N₁ * P s * r := mul_le_mul_of_nonneg_right h2D hr.le
          _ = 1 := by linarith [hrP]
      have hK0 : 0 ≤ Kh * (2 + log (P s)) + |c₀| :=
        add_nonneg (mul_nonneg hKh.le (by linarith)) (abs_nonneg _)
      have hX : 2 * Cl * (Kh * (2 + log (P s)) + |c₀|) * (s - t) ≤ 1 := by
        calc 2 * Cl * (Kh * (2 + log (P s)) + |c₀|) * (s - t)
            = (Kh * (2 + log (P s)) + |c₀|) * (2 * Cl * (s - t)) := by ring
          _ ≤ (2 * D * P s) * (Cl * r ^ 2) :=
              mul_le_mul hK₁ (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hCl) hst0)
                (mul_nonneg (mul_nonneg (by norm_num) hD0) hPpos.le)
          _ = 2 * D * (Cl * r ^ 2 * P s) := by ring
          _ ≤ 2 * D * r := mul_le_mul_of_nonneg_left hClrP (by linarith)
          _ ≤ 1 := h2Dr
      calc 2 * Cl * (Kh * (2 + log (P s)) + |c₀|) / P s * (s - t)
          = (2 * Cl * (Kh * (2 + log (P s)) + |c₀|) * (s - t)) / P s := by ring
        _ ≤ 1 / P s := div_le_div_of_nonneg_right hX hPpos.le
    -- the cylinder lies in the region
    have hc1 : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        stripCut Kh c₀ (P t) < x - 4 * r ∧ x + 4 * r < 4 * Ξ t := by
      intro t ht htr
      obtain ⟨hm, hΞt, -, -, -⟩ := hmotN t ht htr
      constructor
      · linarith [hx.1, (abs_le.mp hm).1, (abs_le.mp hm).2]
      · linarith
    -- the drift is small
    have hc2 : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        r * |aeff t * x| ≤ 1 / 40 ∧ r ^ 2 * |aeff t| ≤ 1 / 40 := by
      intro t ht htr
      obtain ⟨-, -, -, hat, -⟩ := hmotN t ht htr
      have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      have hae := (hS.pos t htI).2.2.2.2.2.2
      have hae' : |aeff t| ≤ 3 * a s := by linarith [(abs_le.mp hat).2]
      constructor
      · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x)]
        calc r * (|aeff t| * x) ≤ r * (3 * a s * 4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hae' hx4 (by linarith) (by linarith)) hr.le
          _ = 12 * (r * a s) := by ring
          _ ≤ 1 / 40 := by linarith
      · calc r ^ 2 * |aeff t| ≤ r ^ 2 * (3 * a s) := mul_le_mul_of_nonneg_left hae' (sq_nonneg r)
          _ = 3 * r * (r * a s) := by ring
          _ ≤ 1 / 40 := by nlinarith
    obtain ⟨hc3, hc4⟩ := cyl s hs x r hx1 hr (by linarith) (by linarith) har hc1
    -- the initial section
    have hc5 : s - s₀ < r ^ 2 / 2 → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * (2 ^ m * a s ^ m) * (2 * P s) * (2 * δ s) := by
      intro htr y hy
      have hs₀I : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
      have htr' : s - r ^ 2 / 2 ≤ s₀ := by linarith
      obtain ⟨hlo, -⟩ := hc1 s₀ hs₀I htr'
      obtain ⟨hmo, -, hP0s, ha0s, hδ0s⟩ := hmotN s₀ hs₀I htr'
      have hs₀I' : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
      have ha01 : 1 ≤ a s₀ := (hS.pos s₀ hs₀I').1
      have ha0 : a s₀ ≤ 5 / 4 * a s := by linarith [(abs_le.mp ha0s).2]
      have hmem : y ∈ Ioo (stripCut Kh c₀ (P s₀)) (stripCut Kh c₀ (P s₀) + 3 / a s₀) := by
        refine ⟨by linarith [hy.1], ?_⟩
        have e1 : 4 / 5 * (1 / a s) ≤ 1 / a s₀ := by
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < a s₀)]
          calc 4 / 5 * (1 / a s) * a s₀ ≤ 4 / 5 * (1 / a s) * (5 / 4 * a s) :=
                mul_le_mul_of_nonneg_left ha0 (mul_nonneg (by norm_num) hinvA.le)
            _ = 1 / a s * a s := by ring
            _ = 1 := one_div_mul_cancel hA0.ne'
        have e3 : 3 / a s₀ = 3 * (1 / a s₀) := div_eq_mul_one_div 3 (a s₀)
        have e4 : 1 / P s ≤ 1 / 480 * (1 / a s) := by
          rw [one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos (by norm_num) hA0) hP480
        linarith [hy.2, hx.2, (abs_le.mp hmo).1, (abs_le.mp hmo).2]
      obtain ⟨hd, hb⟩ := hin1 y hmem
      refine ⟨hd, hb.trans ?_⟩
      have ha02 : a s₀ ≤ 2 * a s := by linarith
      have hpow : a s₀ ^ m ≤ 2 ^ m * a s ^ m := by
        rw [← Real.mul_rpow (by norm_num) hA0.le]
        exact Real.rpow_le_rpow (by linarith) ha02 hm
      have hP0pos : 0 ≤ P s₀ := by linarith [(hS.pos s₀ hs₀I').2.1]
      have hδ0pos : 0 ≤ δ s₀ := (hS.pos s₀ hs₀I').2.2.1.le
      have hpm : 0 ≤ 2 ^ m * a s ^ m := mul_nonneg (by positivity) (Real.rpow_nonneg hA0.le _)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hKin) hP0s hP0pos
        (mul_nonneg hKin hpm)) hδ0s hδ0pos (mul_nonneg (mul_nonneg hKin hpm) (by linarith))
    have hfin := hfinal s hs x hxin (by linarith) (fun h0 => by
      subst h0
      have : 3 / a s - 2 / a s = 1 / a s := by ring
      exact (hin1 x ⟨hxin, by linarith [hx.2]⟩).1)
    have hHm0 : 0 ≤ KH * 2 ^ mH * a s ^ mH * (2 * δ s) * (√2 * √(1 + x)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKH (by positivity))
        (Real.rpow_nonneg hA0.le _)) (by linarith)) (by positivity)
    have hL₀0 : 0 ≤ Kin * (2 ^ m * a s ^ m) * (2 * P s) * (2 * δ s) :=
      mul_nonneg (mul_nonneg (mul_nonneg hKin (mul_nonneg (by positivity)
        (Real.rpow_nonneg hA0.le _))) (by linarith)) (by linarith)
    have hb := hloc (lo := fun t => stripCut Kh c₀ (P t)) (hi := fun t => 4 * Ξ t)
      (M := 2 * √2 * (Cm + 2) * δ s * √(1 + x))
      (Hm := KH * 2 ^ mH * a s ^ mH * (2 * δ s) * (√2 * √(1 + x)))
      (L₀ := Kin * (2 ^ m * a s ^ m) * (2 * P s) * (2 * δ s))
      hvc hdx hreg hs hr hc1 hc2 hc3 hHm0 hc4 hL₀0 hc5 hfin
    exact near_collar_arith hC0 (by linarith) hN₁0 hKH hKin hA1 hP1 hδs.le hx1 hx4 hr
      (by linarith) hrP hb
  · -- the far region `b_h + 2/a ≤ x ≤ 2Ξ`, radius `r = 1/(N₁ax)`
    obtain ⟨hA1, hP1, hLs, hP480, hPD, hlogP, hsq1, hsqP, hbh1, hbh2, hΞ4⟩ := hglob s hs
    have hPpos : 0 < P s := by linarith
    have hA0 : 0 < a s := by linarith
    have hδs := (hS.pos s hs).2.2.1
    have hinvA : 0 < 1 / a s := one_div_pos.mpr hA0
    have e2a : 2 / a s = 2 * (1 / a s) := div_eq_mul_one_div 2 (a s)
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hxin : stripCut Kh c₀ (P s) < x := by linarith [hx.1]
    have hxlt : x < 4 * Ξ s := by linarith [hx.2]
    -- the radius
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 1 / (N₁ * a s * x) := ⟨_, rfl⟩
    have hNAx : 0 < N₁ * a s * x := mul_pos (mul_pos (by linarith) hA0) (by linarith)
    have hr : 0 < r := by rw [hrdef]; exact div_pos one_pos hNAx
    have hrA : r * (N₁ * a s * x) = 1 := by rw [hrdef]; exact div_mul_cancel₀ 1 hNAx.ne'
    have hrax : r * (a s * x) ≤ 1 / 160 := by
      have := mul_le_mul_of_nonneg_left hN₁160 (mul_nonneg hr.le (mul_nonneg hA0.le (by linarith)))
      nlinarith
    have hra : r * a s ≤ 1 / 160 := by
      have := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hr.le hA0.le)
      nlinarith
    have hr160 : r ≤ 1 / 160 := by
      have := mul_le_mul_of_nonneg_left hA1 hr.le
      nlinarith
    have hN₁r : N₁ * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA1 hx1)
        (mul_nonneg hN₁0 hr.le)
      nlinarith
    have hClr : Cl * r ^ 2 ≤ 1 / 160 := by
      have h1 : Cl * r ^ 2 ≤ N₁ * r * r := by nlinarith [mul_le_mul_of_nonneg_right hN₁Cl (sq_nonneg r)]
      have h2 : N₁ * r * r ≤ 1 * r := mul_le_mul_of_nonneg_right hN₁r hr.le
      linarith
    have har : 6 * a s * r ^ 2 ≤ 1 := by nlinarith [mul_le_mul hra hr160 hr.le (by norm_num)]
    have h4r : 4 * r ≤ 1 / 40 * (1 / a s) := by
      rw [one_div_mul_one_div, le_div_iff₀ (mul_pos (by norm_num) hA0)]; linarith
    -- comparisons on the cylinder and the motion of the cut
    have hmotF : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        |stripCut Kh c₀ (P s) - stripCut Kh c₀ (P t)| ≤ 1 / 80 * (1 / a s) ∧
          Ξ s ≤ 4 / 3 * Ξ t ∧ |a t - a s| ≤ 1 / 4 ∧ δ t ≤ 2 * δ s := by
      intro t ht htr
      have hst : s - t ≤ r ^ 2 / 2 := by linarith
      have hst0 : 0 ≤ s - t := by linarith [ht.2]
      have hCst := mul_le_mul_of_nonneg_left hst hCl
      have h1 : Cl * (s - t) ≤ 1 / 4 := by nlinarith
      have h2 : 12 * a s * (s - t) ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hst (by linarith : (0 : ℝ) ≤ 12 * a s)]
      obtain ⟨-, -, hat, hδt, -, hΞt⟩ := hS.compare hCl ht.1 ht.2 hs.2 h1 h2
      have hmot := hS.cut_motion hCl hKh.le (c₀ := c₀) ht.1 ht.2 hs.2 h1 h2
      refine ⟨hmot.trans ?_, hΞt, hat, hδt⟩
      have hL1 : 1 ≤ log (P s) := hLm1.trans hLs
      have hK₁ : (Kh * (2 + log (P s)) + |c₀|) * a s ≤ 2 * P s := by
        have e1 : Kh * (2 + log (P s)) + |c₀| ≤ D * log (P s) := by
          rw [hDdef]; nlinarith [abs_nonneg c₀]
        have e2 : D * a s ≤ √(P s) := le_trans (by nlinarith) hPD
        calc (Kh * (2 + log (P s)) + |c₀|) * a s ≤ D * log (P s) * a s :=
              mul_le_mul_of_nonneg_right e1 hA0.le
          _ = log (P s) * (D * a s) := by ring
          _ ≤ (2 * √(P s)) * √(P s) :=
              mul_le_mul hlogP e2 (mul_nonneg hD0 hA0.le) (by linarith)
          _ = 2 * P s := by rw [mul_assoc, Real.mul_self_sqrt hPpos.le]
      have hX : 2 * Cl * (Kh * (2 + log (P s)) + |c₀|) * (s - t) * a s ≤ 1 / 80 * P s := by
        calc 2 * Cl * (Kh * (2 + log (P s)) + |c₀|) * (s - t) * a s
            = ((Kh * (2 + log (P s)) + |c₀|) * a s) * (2 * Cl * (s - t)) := by ring
          _ ≤ (2 * P s) * (1 / 160) :=
              mul_le_mul hK₁ (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hCl) hst0)
                (by linarith)
          _ = 1 / 80 * P s := by ring
      rw [one_div_mul_one_div,
        show 2 * Cl * (Kh * (2 + log (P s)) + |c₀|) / P s * (s - t) =
          (2 * Cl * (Kh * (2 + log (P s)) + |c₀|) * (s - t)) / P s by ring,
        div_le_div_iff₀ hPpos (mul_pos (by norm_num) hA0)]
      linarith
    -- the cylinder lies in the region
    have hc1 : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        stripCut Kh c₀ (P t) < x - 4 * r ∧ x + 4 * r < 4 * Ξ t := by
      intro t ht htr
      obtain ⟨hm, hΞt, -, -⟩ := hmotF t ht htr
      constructor
      · linarith [hx.1, (abs_le.mp hm).1, (abs_le.mp hm).2]
      · linarith [hx.2]
    -- the drift is small
    have hc2 : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
        r * |aeff t * x| ≤ 1 / 40 ∧ r ^ 2 * |aeff t| ≤ 1 / 40 := by
      intro t ht htr
      obtain ⟨-, -, hat, -⟩ := hmotF t ht htr
      have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      have hae := (hS.pos t htI).2.2.2.2.2.2
      have hae' : |aeff t| ≤ 5 / 2 * a s := by linarith [(abs_le.mp hat).2]
      constructor
      · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x)]
        calc r * (|aeff t| * x) ≤ r * (5 / 2 * a s * x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hae' (by linarith)) hr.le
          _ = 5 / 2 * (r * (a s * x)) := by ring
          _ ≤ 1 / 40 := by linarith
      · calc r ^ 2 * |aeff t| ≤ r ^ 2 * (5 / 2 * a s) := mul_le_mul_of_nonneg_left hae' (sq_nonneg r)
          _ = 5 / 2 * r * (r * a s) := by ring
          _ ≤ 1 / 40 := by nlinarith
    obtain ⟨hc3, hc4⟩ := cyl s hs x r hx1 hr (by linarith) (by linarith) har hc1
    -- the initial section
    have hc5 : s - s₀ < r ^ 2 / 2 → ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * (2 ^ m * a s ^ m) * (2 * δ s) *
            (2 * √2 * ((1 + x) * √(1 + x))) := by
      intro htr y hy
      have hs₀I : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
      have htr' : s - r ^ 2 / 2 ≤ s₀ := by linarith
      obtain ⟨hlo, hhi⟩ := hc1 s₀ hs₀I htr'
      obtain ⟨hmo, -, ha0s, hδ0s⟩ := hmotF s₀ hs₀I htr'
      have hs₀I' : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
      have ha01 : 1 ≤ a s₀ := (hS.pos s₀ hs₀I').1
      have ha0 : 3 / 4 * a s ≤ a s₀ := by linarith [(abs_le.mp ha0s).1]
      have hmem : y ∈ Ioo (stripCut Kh c₀ (P s₀) + 1 / a s₀) (4 * Ξ s₀) := by
        refine ⟨?_, by linarith [hy.2]⟩
        have e1 : 1 / a s₀ ≤ 4 / 3 * (1 / a s) := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < a s₀)]
          calc (1 : ℝ) = 1 / a s * a s := (one_div_mul_cancel hA0.ne').symm
            _ = 4 / 3 * (1 / a s) * (3 / 4 * a s) := by ring
            _ ≤ 4 / 3 * (1 / a s) * a s₀ :=
                mul_le_mul_of_nonneg_left ha0 (mul_nonneg (by norm_num) hinvA.le)
        linarith [hy.1, hx.1, (abs_le.mp hmo).1, (abs_le.mp hmo).2]
      obtain ⟨hd, hb⟩ := hin2 y hmem
      refine ⟨hd, hb.trans ?_⟩
      have hy0 : 0 < 1 + y := by linarith [hy.1]
      have hy1 : 1 + y ≤ 2 * (1 + x) := by linarith [hy.2]
      have hpow32 : (1 + y) ^ (3 / 2 : ℝ) ≤ 2 * √2 * ((1 + x) * √(1 + x)) := by
        rw [rpow_three_halves_eq hy0.le]
        have hsy : √(1 + y) ≤ √2 * √(1 + x) := by
          rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hy1
        calc (1 + y) * √(1 + y) ≤ (2 * (1 + x)) * (√2 * √(1 + x)) :=
              mul_le_mul hy1 hsy (Real.sqrt_nonneg _) (by linarith)
          _ = 2 * √2 * ((1 + x) * √(1 + x)) := by ring
      have ha02 : a s₀ ≤ 2 * a s := by linarith [(abs_le.mp ha0s).2]
      have hpow : a s₀ ^ m ≤ 2 ^ m * a s ^ m := by
        rw [← Real.mul_rpow (by norm_num) hA0.le]
        exact Real.rpow_le_rpow (by linarith) ha02 hm
      have hδ0pos : 0 ≤ δ s₀ := (hS.pos s₀ hs₀I').2.2.1.le
      have hpm : 0 ≤ 2 ^ m * a s ^ m := mul_nonneg (by positivity) (Real.rpow_nonneg hA0.le _)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hKin) hδ0s hδ0pos
        (mul_nonneg hKin hpm)) hpow32 (Real.rpow_nonneg hy0.le _)
        (mul_nonneg (mul_nonneg hKin hpm) (by linarith))
    have hfin := hfinal s hs x hxin hxlt (fun h0 => by
      subst h0
      exact (hin2 x ⟨by linarith [hx.1], hxlt⟩).1)
    have hHm0 : 0 ≤ KH * 2 ^ mH * a s ^ mH * (2 * δ s) * (√2 * √(1 + x)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKH (by positivity))
        (Real.rpow_nonneg hA0.le _)) (by linarith)) (by positivity)
    have hL₀0 : 0 ≤ Kin * (2 ^ m * a s ^ m) * (2 * δ s) * (2 * √2 * ((1 + x) * √(1 + x))) :=
      mul_nonneg (mul_nonneg (mul_nonneg hKin (mul_nonneg (by positivity)
        (Real.rpow_nonneg hA0.le _))) (by linarith))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))
    have hb := hloc (lo := fun t => stripCut Kh c₀ (P t)) (hi := fun t => 4 * Ξ t)
      (M := 2 * √2 * (Cm + 2) * δ s * √(1 + x))
      (Hm := KH * 2 ^ mH * a s ^ mH * (2 * δ s) * (√2 * √(1 + x)))
      (L₀ := Kin * (2 ^ m * a s ^ m) * (2 * δ s) * (2 * √2 * ((1 + x) * √(1 + x))))
      hvc hdx hreg hs hr hc1 hc2 hc3 hHm0 hc4 hL₀0 hc5 hfin
    exact far_region_arith hC0 (by linarith) hN₁0 hKH hKin hA1 hδs.le hx1 hr (by linarith) hrA hb


/-- **Theorem `hottempgradv5:theorem`** (all three conclusions): under the hypotheses of
`hot_temp_gradient` and the chart scale `P ≤ c_P√a e^{a/2}`, for every fixed `q ≥ 0`, besides the
near and far bounds, `(hottempgradv5:gaussian)`
`‖1_{[b_g, 2Ξ]}(1 + x)^q Dv‖_{X_s} ≤ N_q a^μ(1 + a)^{1/4}√P δ`, `X_s = L²(e^{-a(s)x²/2}dx)`. -/
theorem hot_temp_gradient_full_weak {Kh Kg c₀ Cl Cm KH mH Kin m cP q : ℝ} (hKh : 0 < Kh) (hKg : Kh < Kg)
    (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKH : 0 ≤ KH) (hmH : 0 ≤ mH) (hKin : 0 ≤ Kin) (hm : 0 ≤ m)
    (hcP : 0 < cP) (hq : 0 ≤ q) :
    ∃ P₀ N Nq : ℝ, 0 ≤ N ∧ 0 ≤ Nq ∧ ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e : ℝ → ℝ} {v H : ℝ → ℝ → ℝ},
      SlowChartO s₀ s₁ Cl a P δ Ξ aeff e →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        DifferentiableAt ℝ (v t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        ∃ vxx vt : ℝ, HasDerivAt (deriv (v t)) vxx y ∧ HasDerivAt (fun t' => v t' y) vt t ∧
          vt = vxx - aeff t * y * deriv (v t) y + H t y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut Kh c₀ (P t) ≤ y → y ≤ 4 * Ξ t →
        -(Cm * δ t * √(y / stripCut Kh c₀ (P t))) ≤ v t y ∧
          v t y ≤ δ t * (2 - √(stripCut Kh c₀ (P t) / y))) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        |H t y| ≤ KH * a t ^ mH * δ t * √(1 + y)) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀)) (stripCut Kh c₀ (P s₀) + 3 / a s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * P s₀ * δ s₀) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀) + 1 / a s₀) (4 * Ξ s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * δ s₀ * (1 + y) ^ (3 / 2 : ℝ)) →
      (∀ t ∈ Icc s₀ s₁, P t ≤ cP * √(a t) * exp (a t / 2)) →
      (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kg c₀ (P s)) (stripCut Kh c₀ (P s) + 2 / a s),
          |x * deriv (v s) x| ≤ N * a s ^ max 1 (max m mH) * P s * δ s) ∧
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kh c₀ (P s) + 2 / a s) (2 * Ξ s),
          |x * deriv (v s) x| ≤ N * a s ^ max 1 (max m mH) * δ s * (1 + x) ^ (5 / 2 : ℝ)) ∧
        (∀ s ∈ Icc s₀ s₁, √(∫ x in Icc (stripCut Kg c₀ (P s)) (2 * Ξ s),
            ((1 + x) ^ q * (x * deriv (v s) x)) ^ 2 * gw (a s) x) ≤
          Nq * a s ^ max 1 (max m mH) * (1 + a s) ^ (1 / 4 : ℝ) * √(P s) * δ s) := by
  obtain ⟨P₀, N, hN, hmain⟩ := hot_temp_gradient_weak (c₀ := c₀) hKh hKg hCl hCm hKH hmH hKin hm
  obtain ⟨Cq, hCq, hG⟩ := dilation_gaussian_bound hq hcP
  refine ⟨max P₀ (exp (|c₀| / Kh)), N, Cq * N, hN, mul_nonneg hCq hN, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e v H hS hbig hvc hdx hreg hval hHb hin1 hin2
    hscale
  have hbig' : ∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hbig t ht
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h1, h2⟩
  obtain ⟨hnear, hfar⟩ := hmain hS hbig' hvc hdx hreg hval hHb hin1 hin2
  refine ⟨hnear, hfar, fun s hs => ?_⟩
  obtain ⟨ha1, hP1, hδ, -, -, -, -⟩ := hS.pos s hs
  have hPpos : 0 < P s := by linarith
  have hbg : 1 ≤ stripCut Kg c₀ (P s) := by
    obtain ⟨h1, -⟩ := hbig s hs
    have ha2 : 1 ≤ a s ^ 2 := by nlinarith
    have hM0 : 0 ≤ max P₀ (exp (|c₀| / Kh)) := le_trans (exp_pos _).le (le_max_right _ _)
    have h2 : exp (|c₀| / Kh) ≤ P s :=
      le_trans (le_max_right _ _) (le_trans (le_mul_of_one_le_right hM0 ha2) h1)
    have h3 : |c₀| / Kh ≤ log (P s) := by
      rw [← Real.log_exp (|c₀| / Kh)]; exact Real.log_le_log (exp_pos _) h2
    have h4 : |c₀| ≤ log (P s) * Kh := (div_le_iff₀ hKh).mp h3
    have h5 : 0 ≤ log (P s) := Real.log_nonneg hP1
    have h6 : Kh * log (P s) ≤ Kg * log (P s) := mul_le_mul_of_nonneg_right hKg.le h5
    unfold stripCut
    have : 0 ≤ (Kg * log (P s) - c₀) / P s :=
      div_nonneg (by linarith [le_abs_self c₀]) hPpos.le
    linarith
  have h := hG (K := N * a s ^ max 1 (max m mH)) (bh := stripCut Kh c₀ (P s)) (R := 2 * Ξ s)
    ha1 hP1 (hscale s hs) hbg hδ.le (mul_nonneg hN (Real.rpow_nonneg (by linarith) _))
    (measurable_deriv (v s)) (hnear s hs) (hfar s hs)
  calc _ ≤ Cq * (N * a s ^ max 1 (max m mH)) * (1 + a s) ^ (1 / 4 : ℝ) * √(P s) * δ s := h
    _ = Cq * N * a s ^ max 1 (max m mH) * (1 + a s) ^ (1 / 4 : ℝ) * √(P s) * δ s := by ring


set_option maxHeartbeats 1600000 in
/-- **Theorem `hottempgradv5:theorem`, as stated.** The hypotheses are the assumptions of the
section in explicit forms: the slow chart bounds (`SlowChart`, `P ≍ √a e^{a/2}` as
`P₀a² ≤ P ≤ c_P√a e^{a/2}`, `Ξ ≥ 4`), the exact raw equation `v_s - v_xx + a_effxv_x = H` with
classical regularity on `b_h ≤ x ≤ 4Ξ`, the raw forcing `H = εv + LE₀G(v)𝓕 + g` of
Lemma `hottempgradv5:forcing` with the hypotheses of Theorem `hottempv5:theorem` used there (fuel
input, reference scalar range, physical nonnegativity, the bounds of Lemma `hottempv5:forcing`,
the limits of `(hottempv5:slow)` in explicit forms), the value conclusions `(hottempv5:bounds)`,
and the initial Lipschitz bounds. The forcing bound `(hottempgradv5:Hbound)` is derived
(`hot_forcing_raw`); the conclusions are `(hottempgradv5:near)`, `(hottempgradv5:far)` and
`(hottempgradv5:gaussian)` with `N(a) = Na^{max(1, m)}`. -/
theorem hot_temp_gradient_raw_weak {Kh Kg c₀ Cl Cm Kin m cP q ρ C₀ CF L Nc A J : ℝ} (hKh : 0 < Kh)
    (hKg : Kh < Kg) (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKin : 0 ≤ Kin) (hm : 0 ≤ m) (hcP : 0 < cP)
    (hq : 0 ≤ q) (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hCF : 0 ≤ CF) (hL : 0 ≤ L) (hNc : 0 ≤ Nc)
    (hJ : 0 ≤ J) :
    ∃ P₀ N Nq : ℝ, 0 ≤ N ∧ 0 ≤ Nq ∧ ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e ε c B : ℝ → ℝ}
      {v H E₀ yh w0dot r Fav F : ℝ → ℝ → ℝ},
      SlowChartO s₀ s₁ Cl a P δ Ξ aeff e →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        DifferentiableAt ℝ (v t) y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        ∃ vxx vt : ℝ, HasDerivAt (deriv (v t)) vxx y ∧ HasDerivAt (fun t' => v t' y) vt t ∧
          vt = vxx - aeff t * y * deriv (v t) y + H t y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut Kh c₀ (P t) ≤ y → y ≤ 4 * Ξ t →
        -(Cm * δ t * √(y / stripCut Kh c₀ (P t))) ≤ v t y ∧
          v t y ≤ δ t * (2 - √(stripCut Kh c₀ (P t) / y))) →
      (∀ t ∈ Ioo s₀ s₁, e t ≤ ε t ∧ ε t ≤ a t * δ t ∧ δ t ≤ 1 ∧ |c t| ≤ Nc * δ t ∧
        P t ^ (-A) ≤ a t * δ t ∧ C₀ + 2 ≤ B t) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        0 < E₀ t y ∧ |yh t y + 2 * log y| ≤ C₀ ∧ |w0dot t y| ≤ C₀ ∧ 0 ≤ r t y ∧
        r t y ≤ P t ^ (-A) * y ^ (-(7 / 4 : ℝ)) ∧
        |Fav t y| ≤ C₀ / (a t * y ^ 2) + P t ^ (-A) * y ^ (-(7 / 4 : ℝ)) ∧
        -B t ≤ yh t y ∧ 0 ≤ 1 + (yh t y + v t y) / (ρ * B t) ∧ 0 ≤ F t y ∧
        F t y ≤ CF * a t * δ t ^ 2 * P t ^ (-J) / E₀ t y * √(stripCut Kh c₀ (P t) / y) ∧
        H t y = ε t * v t y + L * E₀ t y *
          exp (v t y + QBf ρ (B t) (yh t y + v t y) - QBf ρ (B t) (yh t y)) * F t y +
          (-r t y - e t * w0dot t y + ε t * yh t y + c t * Fav t y)) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀)) (stripCut Kh c₀ (P s₀) + 3 / a s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * P s₀ * δ s₀) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀) + 1 / a s₀) (4 * Ξ s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * δ s₀ * (1 + y) ^ (3 / 2 : ℝ)) →
      (∀ t ∈ Icc s₀ s₁, P t ≤ cP * √(a t) * exp (a t / 2)) →
      (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kg c₀ (P s)) (stripCut Kh c₀ (P s) + 2 / a s),
          |x * deriv (v s) x| ≤ N * a s ^ max 1 m * P s * δ s) ∧
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (stripCut Kh c₀ (P s) + 2 / a s) (2 * Ξ s),
          |x * deriv (v s) x| ≤ N * a s ^ max 1 m * δ s * (1 + x) ^ (5 / 2 : ℝ)) ∧
        (∀ s ∈ Icc s₀ s₁, √(∫ x in Icc (stripCut Kg c₀ (P s)) (2 * Ξ s),
            ((1 + x) ^ q * (x * deriv (v s) x)) ^ 2 * gw (a s) x) ≤
          Nq * a s ^ max 1 m * (1 + a s) ^ (1 / 4 : ℝ) * √(P s) * δ s) := by
  obtain ⟨K, hK, hforce⟩ := hot_forcing_raw (A := A) hρ hC₀ hCF hL hCm hNc hJ
  obtain ⟨P₀, N, Nq, hN, hNq, hmain⟩ := hot_temp_gradient_full_weak (c₀ := c₀) (KH := K) (mH := 1)
    (q := q) hKh hKg hCl hCm hK zero_le_one hKin hm hcP hq
  have hμ : max 1 (max m (1 : ℝ)) = max 1 m := by rw [max_comm m 1, ← max_assoc, max_self]
  refine ⟨max P₀ (exp (|c₀| / Kh)), N, Nq, hN, hNq, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e ε c B v H E₀ yh w0dot r Fav F hS hbig hvc hdx hreg
    hval hslow hraw hin1 hin2 hscale
  have hbig' : ∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hbig t ht
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h1, h2⟩
  -- the inner cut is at least one
  have hbh1 : ∀ t ∈ Icc s₀ s₁, 1 ≤ stripCut Kh c₀ (P t) := by
    intro t ht
    obtain ⟨ha1, hP1, -, -, -, -, -⟩ := hS.pos t ht
    obtain ⟨h1, -⟩ := hbig t ht
    have hPpos : 0 < P t := by linarith
    have ha2 : 1 ≤ a t ^ 2 := by nlinarith
    have hM0 : 0 ≤ max P₀ (exp (|c₀| / Kh)) := le_trans (exp_pos _).le (le_max_right _ _)
    have h2 : exp (|c₀| / Kh) ≤ P t :=
      le_trans (le_max_right _ _) (le_trans (le_mul_of_one_le_right hM0 ha2) h1)
    have h3 : |c₀| / Kh ≤ log (P t) := by
      rw [← Real.log_exp (|c₀| / Kh)]; exact Real.log_le_log (exp_pos _) h2
    have h4 : |c₀| ≤ log (P t) * Kh := (div_le_iff₀ hKh).mp h3
    unfold stripCut
    have : 0 ≤ (Kh * log (P t) - c₀) / P t :=
      div_nonneg (by linarith [le_abs_self c₀]) hPpos.le
    linarith
  -- the forcing bound `(hottempgradv5:Hbound)`
  have hHb : ∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
      |H t y| ≤ K * a t ^ (1 : ℝ) * δ t * √(1 + y) := by
    intro t ht y hy
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    obtain ⟨ha1, hP1, hδ0, -, he0, -, -⟩ := hS.pos t htI
    obtain ⟨heε, hεa, hδ1, hc, hPA, hB⟩ := hslow t ht
    obtain ⟨hE₀, hyh, hw, hr0, hr1, hFav, hyB, hT, hF0, hF1, hH⟩ := hraw t ht y hy
    obtain ⟨hvlo, hvhi⟩ := hval t htI y hy.1.le hy.2.le
    rw [Real.rpow_one]
    exact hforce (hbh1 t htI) hy.1.le ha1 hP1 he0 heε hεa hδ0.le hδ1 hc hPA hB hE₀ hyh hw hr0 hr1
      hFav hyB hT hvlo hvhi hF0 hF1 hH
  have h := hmain hS hbig' hvc hdx hreg hval hHb hin1 hin2 hscale
  rw [hμ] at h
  exact h


end ThermoBlowup
