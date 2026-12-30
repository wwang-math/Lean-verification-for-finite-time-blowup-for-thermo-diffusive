/-
Copyright (c) 2026. All rights reserved.

# Hot dilation gradients (Theorem `hottempgradv5:theorem`)

The local gradient estimate of Lemma `hottempgradv5:localheat` (interior cylinders,
`drift_local_gradient`, and cylinders meeting the initial time, `drift_local_gradient_trunc`) is
first transferred to a solution of `v_t = v_yy - A(t)yv_y + H` on a moving region
`lo(t) ≤ y ≤ hi(t)`: if the backward cylinder of spatial radius `4r` and length `r²/2`, truncated
at `s₀`, lies inside the region, then `|v_y(s, x)| ≤ C(M/r + rH_m + L₀)`, where `L₀` bounds the
initial derivative on the initial section when the cylinder meets `s₀` (`region_local_gradient`).
-/
import ThermoBlowup.HeatGradient
import ThermoBlowup.HotGaussianNorms
import ThermoBlowup.HotStripComparison
import ThermoBlowup.HotForcingBound
import ThermoBlowup.BurnDensity

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section HotTempGradient

set_option maxHeartbeats 1600000 in
/-- **The local gradient estimate on a moving region.** There is a universal `C ≥ 1` such that
for a classical solution of `v_t = v_yy - A(t)yv_y + H` on the region
`{(t, y) : s₀ ≤ t ≤ s₁, lo(t) ≤ y ≤ hi(t)}` (with `v_y` continuous up to the initial time), every
target `(s, x)` and radius `r > 0` such that the backward cylinder `[s - r²/2, s] × [x - 4r, x + 4r]`,
truncated at `s₀`, lies in the region (with `r|A(t)x|, r²|A(t)| ≤ 1/40`, `|v| ≤ M`, `|H| ≤ H_m`
there), and such that the initial derivative is bounded by `L₀` on the initial section when the
cylinder meets `s₀`, satisfy `|v_y(s, x)| ≤ C(M/r + rH_m + L₀)`. -/
theorem region_local_gradient : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s₀ s₁ s x r M Hm L₀ : ℝ} {lo hi A : ℝ → ℝ} {v H : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo (lo t) (hi t))) →
      ContinuousOn (Function.uncurry (dSpace v))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t),
        HasDerivAt (fun t' => v t' y) (dTime v t y) t) →
      ContinuousOn (Function.uncurry (dTime v))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} →
      ContinuousOn (Function.uncurry H)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (lo t) (hi t),
        dTime v t y = dSpace2 v t y - A t * y * dSpace v t y + H t y) →
      Continuous A →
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
  obtain ⟨C₁, hC₁, h₁⟩ := drift_local_gradient
  obtain ⟨C₂, hC₂, h₂⟩ := drift_local_gradient_trunc
  refine ⟨C₁ + C₂ + 1, by linarith, ?_⟩
  intro s₀ s₁ s x r M Hm L₀ lo hi A v H hvc hsp hdxc htime hdtc hHc hpde hA hs hr hcont hdrift
    hM hHm0 hHm hL₀ hinit hfin
  have hr2 : 0 < r ^ 2 := by positivity
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _)
    (hM s ⟨hs.1, le_rfl⟩ (by linarith) x ⟨by linarith, by linarith⟩)
  have hMr : 0 ≤ M / r := div_nonneg hM0 hr.le
  have hrH : 0 ≤ r * Hm := mul_nonneg hr.le hHm0
  have hC0 : 0 ≤ C₁ + C₂ + 1 := by linarith
  rcases eq_or_lt_of_le hs.1 with hss | hss
  · -- the target lies on the initial section
    subst hss
    have h := (hinit (by simp; positivity) x ⟨by linarith, by linarith⟩).2
    calc |deriv (v s₀) x| ≤ L₀ := h
      _ ≤ 1 * (M / r + r * Hm + L₀) := by linarith
      _ ≤ (C₁ + C₂ + 1) * (M / r + r * Hm + L₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_cases hcase : s₀ ≤ s - r ^ 2 / 2
  · -- an interior cylinder
    have hIcc : ∀ t ∈ Icc (s - r ^ 2 / 2) s, t ∈ Icc s₀ s := fun t ht => ⟨hcase.trans ht.1, ht.2⟩
    have hK : Icc (s - r ^ 2 / 2) s ×ˢ Icc (x - 7 / 2 * r) (x + 7 / 2 * r) ⊆
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      obtain ⟨h1, h2⟩ := hcont t (hIcc t ht) ht.1
      exact ⟨⟨hcase.trans ht.1, ht.2.trans hs.2⟩, (by linarith [hy.1] : lo t < y),
        (by linarith [hy.2] : y < hi t)⟩
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hdxc.mono hK)
    have hDC : DriftCyl s x r M M₁ Hm A v H := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine hvc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (hIcc t ht) ht.1
        exact ⟨⟨hcase.trans ht.1, ht.2.trans hs.2⟩, (by linarith [hy.1] : lo t ≤ y),
          (by linarith [hy.2] : y ≤ hi t)⟩
      · intro t ht y hy; exact hM t (hIcc t ht) ht.1 y hy
      · intro t ht
        obtain ⟨h1, h2⟩ := hcont t (hIcc t (Ioo_subset_Icc_self ht)) ht.1.le
        exact (hsp t ⟨lt_of_le_of_lt hcase ht.1, ht.2.le.trans hs.2⟩).mono
          (Ioo_subset_Ioo h1.le h2.le)
      · refine hdxc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (hIcc t (Ioo_subset_Icc_self ht)) ht.1.le
        exact ⟨⟨hcase.trans ht.1.le, ht.2.le.trans hs.2⟩, (by linarith [hy.1] : lo t < y),
          (by linarith [hy.2] : y < hi t)⟩
      · intro t ht y hy
        simpa [Real.norm_eq_abs] using hM₁ (t, y) ⟨Ioo_subset_Icc_self ht, hy⟩
      · intro t ht y hy
        obtain ⟨h1, h2⟩ := hcont t (hIcc t (Ioo_subset_Icc_self ht)) ht.1.le
        exact htime t ⟨lt_of_le_of_lt hcase ht.1, lt_of_lt_of_le ht.2 hs.2⟩ y
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · refine hdtc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (hIcc t (Ioo_subset_Icc_self ht)) ht.1.le
        exact ⟨⟨lt_of_le_of_lt hcase ht.1, lt_of_lt_of_le ht.2 hs.2⟩,
          (by linarith [hy.1] : lo t < y), (by linarith [hy.2] : y < hi t)⟩
      · refine hHc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (hIcc t (Ioo_subset_Icc_self ht)) ht.1.le
        exact ⟨⟨lt_of_le_of_lt hcase ht.1, lt_of_lt_of_le ht.2 hs.2⟩,
          (by linarith [hy.1] : lo t < y), (by linarith [hy.2] : y < hi t)⟩
      · intro t ht y hy
        exact hHm t (lt_of_le_of_lt hcase ht.1) ht.1 ht.2 y hy
      · intro t ht y hy
        obtain ⟨h1, h2⟩ := hcont t (hIcc t (Ioo_subset_Icc_self ht)) ht.1.le
        exact hpde t ⟨lt_of_le_of_lt hcase ht.1, lt_of_lt_of_le ht.2 hs.2⟩ y
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := h₁ hDC hA hr (fun t ht => hdrift t (hIcc t ht) ht.1) hfin
    calc |deriv (v s) x| ≤ C₁ * (M / r + r * Hm) := hb
      _ ≤ (C₁ + C₂ + 1) * (M / r + r * Hm + L₀) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) hC0
  · -- a cylinder meeting the initial time
    push Not at hcase
    have htr : s - s₀ < r ^ 2 / 2 := by linarith
    set T' := (s - s₀) / r ^ 2 with hT'
    have hT'0 : 0 < T' := div_pos (by linarith) hr2
    have hT'1 : T' ≤ 1 / 2 := by
      rw [hT', div_le_iff₀ hr2]; linarith
    have hsT : s - r ^ 2 * T' = s₀ := by
      rw [hT', mul_comm, div_mul_cancel₀ (s - s₀) hr2.ne']; ring
    have hIcc : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t := fun t ht => by linarith [ht.1]
    have hK : Icc s₀ s ×ˢ Icc (x - 7 / 2 * r) (x + 7 / 2 * r) ⊆
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      obtain ⟨h1, h2⟩ := hcont t ht (hIcc t ht)
      exact ⟨⟨ht.1, ht.2.trans hs.2⟩, (by linarith [hy.1] : lo t < y),
        (by linarith [hy.2] : y < hi t)⟩
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hdxc.mono hK)
    have hDC : DriftCylT s x r T' M M₁ Hm A v H := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsT]
      · refine hvc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t ht (hIcc t ht)
        exact ⟨⟨ht.1, ht.2.trans hs.2⟩, (by linarith [hy.1] : lo t ≤ y),
          (by linarith [hy.2] : y ≤ hi t)⟩
      · intro t ht y hy; exact hM t ht (hIcc t ht) y hy
      · intro t ht
        obtain ⟨h1, h2⟩ := hcont t (Ioo_subset_Icc_self ht) (hIcc t (Ioo_subset_Icc_self ht))
        exact (hsp t ⟨ht.1, ht.2.le.trans hs.2⟩).mono (Ioo_subset_Ioo h1.le h2.le)
      · refine hdxc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (Ioo_subset_Icc_self ht) (hIcc t (Ioo_subset_Icc_self ht))
        exact ⟨⟨ht.1.le, ht.2.le.trans hs.2⟩, (by linarith [hy.1] : lo t < y),
          (by linarith [hy.2] : y < hi t)⟩
      · intro t ht y hy
        simpa [Real.norm_eq_abs] using hM₁ (t, y) ⟨Ioo_subset_Icc_self ht, hy⟩
      · intro t ht y hy
        obtain ⟨h1, h2⟩ := hcont t (Ioo_subset_Icc_self ht) (hIcc t (Ioo_subset_Icc_self ht))
        exact htime t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · refine hdtc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (Ioo_subset_Icc_self ht) (hIcc t (Ioo_subset_Icc_self ht))
        exact ⟨⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩, (by linarith [hy.1] : lo t < y),
          (by linarith [hy.2] : y < hi t)⟩
      · refine hHc.mono ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain ⟨h1, h2⟩ := hcont t (Ioo_subset_Icc_self ht) (hIcc t (Ioo_subset_Icc_self ht))
        exact ⟨⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩, (by linarith [hy.1] : lo t < y),
          (by linarith [hy.2] : y < hi t)⟩
      · intro t ht y hy
        exact hHm t ht.1 (by linarith [ht.1]) ht.2 y hy
      · intro t ht y hy
        obtain ⟨h1, h2⟩ := hcont t (Ioo_subset_Icc_self ht) (hIcc t (Ioo_subset_Icc_self ht))
        exact hpde t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdr : ∀ t ∈ Icc (s - r ^ 2 * T') s, r * |A t * x| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40 := by
      rw [hsT]; exact fun t ht => hdrift t ht (hIcc t ht)
    have hz₀ : ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (v (s - r ^ 2 * T')) (deriv (v s₀) y) y ∧ |deriv (v s₀) y| ≤ L₀ := by
      rw [hsT]; exact hinit htr
    exact h₂ (z₀' := deriv (v s₀)) hDC hA hr hT'0 hT'1 hdr hL₀ hz₀ hfin |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The mean value bound on an interval, with derivatives on the open interval. -/
lemma abs_sub_le_of_deriv_le {f : ℝ → ℝ} {t s K : ℝ} (hts : t ≤ s)
    (hc : ContinuousOn f (Icc t s)) (hd : ∀ τ ∈ Ioo t s, ∃ p, HasDerivAt f p τ ∧ |p| ≤ K) :
    |f s - f t| ≤ K * (s - t) := by
  rcases eq_or_lt_of_le hts with h | h
  · subst h; simp
  · choose! f' hf' using hd
    obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope f f' h hc fun τ hτ => (hf' τ hτ).1
    have h1 := (hf' c hc').2
    rw [hcd, abs_div, abs_of_pos (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)] at h1
    exact h1

/-- `p ≤ e^c q` from `log p - log q ≤ c`. -/
lemma le_exp_mul_of_log_sub_le {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (h : log p - log q ≤ c) :
    p ≤ exp c * q := by
  have : log p ≤ log (exp c * q) := by
    rw [Real.log_mul (exp_pos c).ne' hq.ne', Real.log_exp]; linarith
  exact (Real.log_le_log_iff hp (by positivity)).mp this

/-- `e^{1/4} ≤ 4/3`. -/
lemma exp_quarter_le_four_thirds : exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : 3 / 4 ≤ exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h2 : exp (1 / 4 : ℝ) * exp (-(1 / 4 : ℝ)) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (1 / 4 : ℝ) := exp_pos _
  nlinarith

/-- **The slow chart bounds** of Section `hottempgradv5:section` on `[s₀, s₁]`, in explicit
forms: `|(log P)_s| ≤ C_le`, `|a_s| ≤ C_le`, `|δ_s| ≤ C_leδ`, `Ξ_s = a_effΞ`, `0 ≤ e ≤ 1`,
`|a_eff| ≤ 2a` (`a_eff/a → 1`), `a ≥ 1`, `P ≥ 1`, `δ > 0`, `Ξ > 0`. -/
structure SlowChart (s₀ s₁ Cl : ℝ) (a P δ Ξ aeff e : ℝ → ℝ) : Prop where
  Pc : ContinuousOn P (Icc s₀ s₁)
  Pd : ∀ t ∈ Ioc s₀ s₁, ∃ p, HasDerivAt P p t ∧ |p / P t| ≤ Cl * e t
  ac : ContinuousOn a (Icc s₀ s₁)
  ad : ∀ t ∈ Ioc s₀ s₁, ∃ p, HasDerivAt a p t ∧ |p| ≤ Cl * e t
  δc : ContinuousOn δ (Icc s₀ s₁)
  δd : ∀ t ∈ Ioc s₀ s₁, ∃ p, HasDerivAt δ p t ∧ |p| ≤ Cl * e t * δ t
  Ξc : ContinuousOn Ξ (Icc s₀ s₁)
  Ξd : ∀ t ∈ Ioc s₀ s₁, HasDerivAt Ξ (aeff t * Ξ t) t
  pos : ∀ t ∈ Icc s₀ s₁, 1 ≤ a t ∧ 1 ≤ P t ∧ 0 < δ t ∧ 0 < Ξ t ∧ 0 ≤ e t ∧ e t ≤ 1 ∧
    |aeff t| ≤ 2 * a t

/-- **Parameter comparability over short times**: if `C_l(s - t) ≤ 1/4` and `12a(s)(s - t) ≤ 1`,
then `P`, `δ` change by at most a factor `2`, `a` by at most `1/4`, and `Ξ(s) ≤ (4/3)Ξ(t)`. -/
lemma SlowChart.compare {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChart s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) {t s : ℝ} (ht : s₀ ≤ t)
    (hts : t ≤ s) (hs : s ≤ s₁) (h1 : Cl * (s - t) ≤ 1 / 4) (h2 : 12 * a s * (s - t) ≤ 1) :
    P t ≤ 2 * P s ∧ P s ≤ 2 * P t ∧ |a t - a s| ≤ 1 / 4 ∧ δ t ≤ 2 * δ s ∧ δ s ≤ 2 * δ t ∧
      Ξ s ≤ 4 / 3 * Ξ t := by
  have hsub : ∀ {u : ℝ}, t ≤ u → Icc u s ⊆ Icc s₀ s₁ := fun hu x hx =>
    ⟨ht.trans (hu.trans hx.1), hx.2.trans hs⟩
  have hsub' : ∀ {u : ℝ}, t ≤ u → ∀ τ ∈ Ioo u s, τ ∈ Ioc s₀ s₁ := fun hu τ hτ =>
    ⟨lt_of_le_of_lt (ht.trans hu) hτ.1, hτ.2.le.trans hs⟩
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

/-- The derivative of the cut `x_K(P) = 1 + (K log P - c₀)/P`. -/
lemma hasDerivAt_stripCut {K c₀ y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => stripCut K c₀ y) ((K - K * log y + c₀) / y ^ 2) y := by
  have h1 : HasDerivAt (fun y => K * log y - c₀) (K * y⁻¹) y :=
    ((hasDerivAt_log hy.ne').const_mul K).sub_const c₀
  have h2 : HasDerivAt (fun y => (K * log y - c₀) / y)
      ((K * y⁻¹ * y - (K * log y - c₀) * 1) / y ^ 2) y := h1.div (hasDerivAt_id y) hy.ne'
  have h3 := h2.const_add 1
  have e : K * y⁻¹ * y = K := by field_simp
  rw [e] at h3
  show HasDerivAt (fun y => 1 + (K * log y - c₀) / y) _ y
  convert h3 using 1
  ring

/-- **The motion of the cuts**: `|x_K(P(s)) - x_K(P(t))| ≤ 2C_l(K(2 + log P(s)) + |c₀|)(s - t)/P(s)`
over short times. -/
lemma SlowChart.cut_motion {s₀ s₁ Cl : ℝ} {a P δ Ξ aeff e : ℝ → ℝ}
    (hS : SlowChart s₀ s₁ Cl a P δ Ξ aeff e) (hCl : 0 ≤ Cl) {K c₀ : ℝ} (hK : 0 ≤ K) {t s : ℝ}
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
  obtain ⟨p, hp, hpb⟩ := hS.Pd τ ⟨lt_of_le_of_lt ht hτ.1, hτ.2.le.trans hs⟩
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

/-- `z^{5/2} = z²√z`. -/
lemma rpow_five_halves_eq {z : ℝ} (hz : 0 < z) : z ^ (5 / 2 : ℝ) = z ^ 2 * √z := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_two,
    Real.sqrt_eq_rpow]

/-- The arithmetic of the near collar: with `r = 1/(N₁P)`, `x ≤ 4`,
`|x·v_x| ≤ 4C(2√10C_vN₁ + 2√10K_H2^{m_H} + 6K_in2^m)a^μPδ`. -/
lemma near_collar_arith {C Cv N₁ KH Kin mH m A Ps δs x r g : ℝ} (hC : 0 ≤ C) (hCv : 0 ≤ Cv)
    (hN₁ : 0 ≤ N₁) (hKH : 0 ≤ KH) (hKin : 0 ≤ Kin) (hA : 1 ≤ A) (hPs : 1 ≤ Ps)
    (hδ : 0 ≤ δs) (hx1 : 1 ≤ x) (hx4 : x ≤ 4) (hr : 0 < r) (hr1 : r ≤ 1) (hrP : r * (N₁ * Ps) = 1)
    (hg : |g| ≤ C * (2 * √2 * Cv * δs * √(1 + x) / r +
        r * (KH * 2 ^ mH * A ^ mH * (2 * δs) * (√2 * √(1 + x))) +
        Kin * (2 ^ m * A ^ m) * (2 * Ps) * (2 * δs))) :
    |x * g| ≤ 4 * C * (2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
      A ^ max 1 (max m mH) * Ps * δs := by
  have hμ0 : (0 : ℝ) ≤ max 1 (max m mH) := le_trans zero_le_one (le_max_left _ _)
  have hμ1 : 1 ≤ A ^ max 1 (max m mH) := Real.one_le_rpow hA hμ0
  have hμm : A ^ m ≤ A ^ max 1 (max m mH) :=
    Real.rpow_le_rpow_of_exponent_le hA (le_trans (le_max_left _ _) (le_max_right _ _))
  have hμmH : A ^ mH ≤ A ^ max 1 (max m mH) :=
    Real.rpow_le_rpow_of_exponent_le hA (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsx : √2 * √(1 + x) ≤ √10 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have hinv : 1 / r = N₁ * Ps := by
    field_simp; linarith [hrP]
  have h2m : 0 ≤ (2 : ℝ) ^ m := by positivity
  have h2mH : 0 ≤ (2 : ℝ) ^ mH := by positivity
  have hAm : 0 ≤ A ^ m := by positivity
  have hAmH : 0 ≤ A ^ mH := by positivity
  set Aμ := A ^ max 1 (max m mH) with hAμ
  have t1 : 2 * √2 * Cv * δs * √(1 + x) / r ≤ 2 * √10 * Cv * N₁ * Aμ * Ps * δs := by
    have hQ : 0 ≤ Cv * δs * (N₁ * Ps) := by positivity
    calc 2 * √2 * Cv * δs * √(1 + x) / r
        = 2 * (Cv * δs * (N₁ * Ps)) * (√2 * √(1 + x)) := by
          rw [div_eq_mul_one_div, hinv]; ring
      _ ≤ 2 * (Cv * δs * (N₁ * Ps)) * (√10 * Aμ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc √2 * √(1 + x) ≤ √10 := hsx
            _ = √10 * 1 := (mul_one _).symm
            _ ≤ √10 * Aμ := mul_le_mul_of_nonneg_left hμ1 (Real.sqrt_nonneg _)
      _ = 2 * √10 * Cv * N₁ * Aμ * Ps * δs := by ring
  have t2 : r * (KH * 2 ^ mH * A ^ mH * (2 * δs) * (√2 * √(1 + x))) ≤
      2 * √10 * KH * 2 ^ mH * Aμ * Ps * δs := by
    have hQ : 0 ≤ KH * 2 ^ mH * (2 * δs) := by positivity
    calc r * (KH * 2 ^ mH * A ^ mH * (2 * δs) * (√2 * √(1 + x)))
        = r * (KH * 2 ^ mH * (2 * δs)) * (A ^ mH * (√2 * √(1 + x))) := by ring
      _ ≤ Ps * (KH * 2 ^ mH * (2 * δs)) * (Aμ * √10) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (hr1.trans hPs) hQ)
            (mul_le_mul hμmH hsx (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 2 * √10 * KH * 2 ^ mH * Aμ * Ps * δs := by ring
  have t3 : Kin * (2 ^ m * A ^ m) * (2 * Ps) * (2 * δs) ≤ 6 * Kin * 2 ^ m * Aμ * Ps * δs := by
    have hQ : 0 ≤ Kin * 2 ^ m * Ps * δs := by positivity
    calc Kin * (2 ^ m * A ^ m) * (2 * Ps) * (2 * δs) = 4 * (Kin * 2 ^ m * Ps * δs) * A ^ m := by ring
      _ ≤ 6 * (Kin * 2 ^ m * Ps * δs) * Aμ :=
          mul_le_mul (by linarith) hμm hAm (by positivity)
      _ = 6 * Kin * 2 ^ m * Aμ * Ps * δs := by ring
  have hgg : |g| ≤ C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
      Aμ * Ps * δs) := by
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := add_le_add (add_le_add t1 t2) t3
    linarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x)]
  have hR : 0 ≤ C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
      Aμ * Ps * δs) := by positivity
  calc x * |g| ≤ 4 * (C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
        Aμ * Ps * δs)) := mul_le_mul hx4 hgg (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The arithmetic of the far region: with `r = 1/(N₁ax)`,
`|x·v_x| ≤ 4C(2√10C_vN₁ + 2√10K_H2^{m_H} + 6K_in2^m)a^μδ(1 + x)^{5/2}`. -/
lemma far_region_arith {C Cv N₁ KH Kin mH m A δs x r g : ℝ} (hC : 0 ≤ C) (hCv : 0 ≤ Cv)
    (hN₁ : 0 ≤ N₁) (hKH : 0 ≤ KH) (hKin : 0 ≤ Kin) (hA : 1 ≤ A)
    (hδ : 0 ≤ δs) (hx1 : 1 ≤ x) (hr : 0 < r) (hr1 : r ≤ 1) (hrA : r * (N₁ * A * x) = 1)
    (hg : |g| ≤ C * (2 * √2 * Cv * δs * √(1 + x) / r +
        r * (KH * 2 ^ mH * A ^ mH * (2 * δs) * (√2 * √(1 + x))) +
        Kin * (2 ^ m * A ^ m) * (2 * δs) * (2 * √2 * ((1 + x) * √(1 + x))))) :
    |x * g| ≤ 4 * C * (2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
      A ^ max 1 (max m mH) * δs * (1 + x) ^ (5 / 2 : ℝ) := by
  have hμ0 : (0 : ℝ) ≤ max 1 (max m mH) := le_trans zero_le_one (le_max_left _ _)
  have hμA : A ≤ A ^ max 1 (max m mH) := by
    calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
      _ ≤ A ^ max 1 (max m mH) := Real.rpow_le_rpow_of_exponent_le hA (le_max_left _ _)
  have hμm : A ^ m ≤ A ^ max 1 (max m mH) :=
    Real.rpow_le_rpow_of_exponent_le hA (le_trans (le_max_left _ _) (le_max_right _ _))
  have hμmH : A ^ mH ≤ A ^ max 1 (max m mH) :=
    Real.rpow_le_rpow_of_exponent_le hA (le_trans (le_max_right _ _) (le_max_right _ _))
  have hinv : 1 / r = N₁ * A * x := by
    field_simp; linarith [hrA]
  have h2m : 0 ≤ (2 : ℝ) ^ m := by positivity
  have h2mH : 0 ≤ (2 : ℝ) ^ mH := by positivity
  have hAm : 0 ≤ A ^ m := by positivity
  have hAmH : 0 ≤ A ^ mH := by positivity
  have hs2 : √2 ≤ √10 := Real.sqrt_le_sqrt (by norm_num)
  have hs20 : 0 ≤ √2 := Real.sqrt_nonneg _
  set Aμ := A ^ max 1 (max m mH) with hAμ
  set W := (1 + x) * √(1 + x) with hW
  have hsq0 : 0 ≤ √(1 + x) := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := by positivity
  have hsqW : √(1 + x) ≤ W := by
    rw [hW]; exact le_mul_of_one_le_left hsq0 (by linarith)
  have t1 : 2 * √2 * Cv * δs * √(1 + x) / r ≤ 2 * √10 * Cv * N₁ * Aμ * δs * W := by
    calc 2 * √2 * Cv * δs * √(1 + x) / r
        = 2 * √2 * (Cv * δs * N₁) * (A * (x * √(1 + x))) := by
          rw [div_eq_mul_one_div, hinv]; ring
      _ ≤ 2 * √10 * (Cv * δs * N₁) * (Aμ * W) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (mul_le_mul hμA (mul_le_mul_of_nonneg_right (by linarith) hsq0) (by positivity)
              (by linarith)) (by positivity) (by positivity)
      _ = 2 * √10 * Cv * N₁ * Aμ * δs * W := by ring
  have t2 : r * (KH * 2 ^ mH * A ^ mH * (2 * δs) * (√2 * √(1 + x))) ≤
      2 * √10 * KH * 2 ^ mH * Aμ * δs * W := by
    calc r * (KH * 2 ^ mH * A ^ mH * (2 * δs) * (√2 * √(1 + x)))
        = r * (2 * KH * 2 ^ mH * δs) * (A ^ mH * (√2 * √(1 + x))) := by ring
      _ ≤ 1 * (2 * KH * 2 ^ mH * δs) * (Aμ * (√10 * W)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hr1 (by positivity))
            (mul_le_mul hμmH (mul_le_mul hs2 hsqW hsq0 (Real.sqrt_nonneg _)) (by positivity)
              (by linarith)) (by positivity) (by positivity)
      _ = 2 * √10 * KH * 2 ^ mH * Aμ * δs * W := by ring
  have t3 : Kin * (2 ^ m * A ^ m) * (2 * δs) * (2 * √2 * W) ≤ 6 * Kin * 2 ^ m * Aμ * δs * W := by
    have hs2' : √2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = √(9 / 4) by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hQ : 0 ≤ Kin * 2 ^ m * δs * W := by positivity
    calc Kin * (2 ^ m * A ^ m) * (2 * δs) * (2 * √2 * W) = 4 * √2 * (Kin * 2 ^ m * δs * W) * A ^ m := by
          ring
      _ ≤ 6 * (Kin * 2 ^ m * δs * W) * Aμ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hQ) hμm hAm (by positivity)
      _ = 6 * Kin * 2 ^ m * Aμ * δs * W := by ring
  have hgg : |g| ≤ C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
      Aμ * δs * W) := by
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := add_le_add (add_le_add t1 t2) t3
    linarith
  have h5 : (1 + x) ^ (5 / 2 : ℝ) = (1 + x) * W := by
    rw [rpow_five_halves_eq (by linarith), hW]; ring
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x), h5]
  have hR : 0 ≤ C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
      Aμ * δs * W) := by positivity
  calc x * |g| ≤ (1 + x) * (C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
        Aμ * δs * W)) := mul_le_mul (by linarith) hgg (abs_nonneg _) (by linarith)
    _ ≤ 4 * (1 + x) * (C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH + 6 * Kin * 2 ^ m) *
        Aμ * δs * W)) := by
          have : 0 ≤ (1 + x) * (C * ((2 * √10 * Cv * N₁ + 2 * √10 * KH * 2 ^ mH +
            6 * Kin * 2 ^ m) * Aμ * δs * W)) := by positivity
          nlinarith
    _ = _ := by ring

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
theorem hot_temp_gradient {Kh Kg c₀ Cl Cm KH mH Kin m : ℝ} (hKh : 0 < Kh) (hKg : Kh < Kg)
    (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKH : 0 ≤ KH) (hmH : 0 ≤ mH) (hKin : 0 ≤ Kin) (hm : 0 ≤ m) :
    ∃ P₀ N : ℝ, 0 ≤ N ∧ ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e : ℝ → ℝ} {v H : ℝ → ℝ → ℝ},
      SlowChart s₀ s₁ Cl a P δ Ξ aeff e → Continuous aeff →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t))) →
      ContinuousOn (Function.uncurry (dSpace v))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        HasDerivAt (fun t' => v t' y) (dTime v t y) t) →
      ContinuousOn (Function.uncurry (dTime v))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      ContinuousOn (Function.uncurry H)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        dTime v t y = dSpace2 v t y - aeff t * y * dSpace v t y + H t y) →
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
  obtain ⟨C, hC1, hloc⟩ := region_local_gradient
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
  intro s₀ s₁ a P δ Ξ aeff e v H hS hAc hbig hvc hsp hdxc htime hdtc hHc hpde hval hHb hin1 hin2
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
    · exact (((hsp s ⟨h, hs.2⟩).differentiableOn (by norm_num)) x ⟨hx1, hx2⟩).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩) |>.hasDerivAt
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
      hvc hsp hdxc htime hdtc hHc hpde hAc hs hr hc1 hc2 hc3 hHm0 hc4 hL₀0 hc5 hfin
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
      hvc hsp hdxc htime hdtc hHc hpde hAc hs hr hc1 hc2 hc3 hHm0 hc4 hL₀0 hc5 hfin
    exact far_region_arith hC0 (by linarith) hN₁0 hKH hKin hA1 hδs.le hx1 hr (by linarith) hrA hb

/-- **The Gaussian norm of the dilation gradient** (`(hottempgradv5:gaussian)` from the pointwise
bounds): if `|x g| ≤ KPδ` on `[b_g, b_h + 2/a]` and `|x g| ≤ Kδ(1 + x)^{5/2}` on `[b_h + 2/a, R]`,
`b_g ≥ 1`, `a ≥ 1` and `P ≤ c_P√a e^{a/2}`, then
`‖1_{[b_g, R]}(1 + x)^q x g‖_{L²(e^{-ax²/2})} ≤ C_qK(1 + a)^{1/4}√P δ`. -/
theorem dilation_gaussian_bound {q cP : ℝ} (hq : 0 ≤ q) (hcP : 0 < cP) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ {a P δ K bg bh R : ℝ} {g : ℝ → ℝ}, 1 ≤ a → 1 ≤ P →
      P ≤ cP * √a * exp (a / 2) → 1 ≤ bg → 0 ≤ δ → 0 ≤ K → Measurable g →
      (∀ x ∈ Icc bg (bh + 2 / a), |x * g x| ≤ K * P * δ) →
      (∀ x ∈ Icc (bh + 2 / a) R, |x * g x| ≤ K * δ * (1 + x) ^ (5 / 2 : ℝ)) →
      √(∫ x in Icc bg R, ((1 + x) ^ q * (x * g x)) ^ 2 * gw a x) ≤
        Cq * K * (1 + a) ^ (1 / 4 : ℝ) * √P * δ := by
  obtain ⟨C, hC, hW⟩ := window_gauss_bound (d := 2 * q + 5) (γ := 1) (by linarith) one_pos hcP
  refine ⟨√C, Real.sqrt_nonneg _, ?_⟩
  intro a P δ K bg bh R g ha hP hscale hbg hδ hK hg hnear hfar
  have hP0 : 0 < P := by linarith
  have henv : ∀ x ∈ Icc bg R, |((1 + x) ^ q * (x * g x)) ^ 2| ≤
      (K * P * δ) ^ 2 * (1 + x) ^ (2 * q + 5) := by
    intro x hx
    have hx1 : 1 ≤ x := hbg.trans hx.1
    have hx0 : 0 < 1 + x := by linarith
    have h52 : 1 ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hKPδ : 0 ≤ K * P * δ := mul_nonneg (mul_nonneg hK hP0.le) hδ
    have hb : |x * g x| ≤ K * P * δ * (1 + x) ^ (5 / 2 : ℝ) := by
      by_cases hxb : x ≤ bh + 2 / a
      · calc |x * g x| ≤ K * P * δ := hnear x ⟨hx.1, hxb⟩
          _ ≤ K * P * δ * (1 + x) ^ (5 / 2 : ℝ) := le_mul_of_one_le_right hKPδ h52
      · push Not at hxb
        calc |x * g x| ≤ K * δ * (1 + x) ^ (5 / 2 : ℝ) := hfar x ⟨hxb.le, hx.2⟩
          _ ≤ K * P * δ * (1 + x) ^ (5 / 2 : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
              have := mul_le_mul_of_nonneg_left hP (mul_nonneg hK hδ)
              nlinarith
    rw [abs_of_nonneg (sq_nonneg _)]
    have hq0 : 0 ≤ (1 + x) ^ q := Real.rpow_nonneg hx0.le _
    calc ((1 + x) ^ q * (x * g x)) ^ 2 = ((1 + x) ^ q) ^ 2 * |x * g x| ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ ((1 + x) ^ q) ^ 2 * (K * P * δ * (1 + x) ^ (5 / 2 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
      _ = (K * P * δ) ^ 2 * (1 + x) ^ (2 * q + 5) := by
          rw [show (2 * q + 5 : ℝ) = q + q + (5 / 2 + 5 / 2) by ring, Real.rpow_add hx0,
            Real.rpow_add hx0, Real.rpow_add hx0]
          ring
  have hfm : Measurable fun x => ((1 + x) ^ q * (x * g x)) ^ 2 := by
    have h1 : Measurable fun x : ℝ => (1 + x) ^ q :=
      (measurable_const.add measurable_id).pow_const q
    exact (h1.mul (measurable_id.mul hg)).pow_const 2
  obtain ⟨-, hI⟩ := hW ha hP0 hscale hbg hfm (sq_nonneg (K * P * δ)) henv
  have e1 : ∫ x in Icc bg R, |((1 + x) ^ q * (x * g x)) ^ 2| * gw (1 * a) x =
      ∫ x in Icc bg R, ((1 + x) ^ q * (x * g x)) ^ 2 * gw a x := by
    congr 1; funext x; rw [abs_of_nonneg (sq_nonneg _), one_mul]
  rw [e1] at hI
  have hA : 0 < 1 + a := by linarith
  have h14 : ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 = (1 + a) ^ (1 / 2 : ℝ) := by
    rw [sq, ← Real.rpow_add hA]; norm_num
  have hsP : √P ^ 2 = P := Real.sq_sqrt hP0.le
  have hsC : √C ^ 2 = C := Real.sq_sqrt hC
  have hPP : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
  have key : C * (K * P * δ) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-(1 : ℝ)) =
      (√C * K * (1 + a) ^ (1 / 4 : ℝ) * √P * δ) ^ 2 := by
    have e : (√C * K * (1 + a) ^ (1 / 4 : ℝ) * √P * δ) ^ 2 =
        √C ^ 2 * K ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 * √P ^ 2 * δ ^ 2 := by ring
    rw [e, hsC, h14, hsP, Real.rpow_neg_one]
    calc C * (K * P * δ) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P⁻¹
        = C * K ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P * δ ^ 2 * (P * P⁻¹) := by ring
      _ = C * K ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P * δ ^ 2 := by rw [hPP, mul_one]
  have hI' : ∫ x in Icc bg R, ((1 + x) ^ q * (x * g x)) ^ 2 * gw a x ≤
      C * (K * P * δ) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-(1 : ℝ)) := by
    have : (1 : ℝ) / 2 = 1 / 2 := rfl
    simpa using hI
  calc √(∫ x in Icc bg R, ((1 + x) ^ q * (x * g x)) ^ 2 * gw a x)
      ≤ √(C * (K * P * δ) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-(1 : ℝ))) := Real.sqrt_le_sqrt hI'
    _ = √C * K * (1 + a) ^ (1 / 4 : ℝ) * √P * δ := by
        rw [key, Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (Real.sqrt_nonneg _) hK) (Real.rpow_nonneg hA.le _)) (Real.sqrt_nonneg _)) hδ)]

set_option maxHeartbeats 1600000 in
/-- **Theorem `hottempgradv5:theorem`** (all three conclusions): under the hypotheses of
`hot_temp_gradient` and the chart scale `P ≤ c_P√a e^{a/2}`, for every fixed `q ≥ 0`, besides the
near and far bounds, `(hottempgradv5:gaussian)`
`‖1_{[b_g, 2Ξ]}(1 + x)^q Dv‖_{X_s} ≤ N_q a^μ(1 + a)^{1/4}√P δ`, `X_s = L²(e^{-a(s)x²/2}dx)`. -/
theorem hot_temp_gradient_full {Kh Kg c₀ Cl Cm KH mH Kin m cP q : ℝ} (hKh : 0 < Kh) (hKg : Kh < Kg)
    (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKH : 0 ≤ KH) (hmH : 0 ≤ mH) (hKin : 0 ≤ Kin) (hm : 0 ≤ m)
    (hcP : 0 < cP) (hq : 0 ≤ q) :
    ∃ P₀ N Nq : ℝ, 0 ≤ N ∧ 0 ≤ Nq ∧ ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e : ℝ → ℝ} {v H : ℝ → ℝ → ℝ},
      SlowChart s₀ s₁ Cl a P δ Ξ aeff e → Continuous aeff →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t))) →
      ContinuousOn (Function.uncurry (dSpace v))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        HasDerivAt (fun t' => v t' y) (dTime v t y) t) →
      ContinuousOn (Function.uncurry (dTime v))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      ContinuousOn (Function.uncurry H)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        dTime v t y = dSpace2 v t y - aeff t * y * dSpace v t y + H t y) →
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
  obtain ⟨P₀, N, hN, hmain⟩ := hot_temp_gradient (c₀ := c₀) hKh hKg hCl hCm hKH hmH hKin hm
  obtain ⟨Cq, hCq, hG⟩ := dilation_gaussian_bound hq hcP
  refine ⟨max P₀ (exp (|c₀| / Kh)), N, Cq * N, hN, mul_nonneg hCq hN, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e v H hS hAc hbig hvc hsp hdxc htime hdtc hHc hpde hval hHb hin1 hin2
    hscale
  have hbig' : ∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hbig t ht
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h1, h2⟩
  obtain ⟨hnear, hfar⟩ := hmain hS hAc hbig' hvc hsp hdxc htime hdtc hHc hpde hval hHb hin1 hin2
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

/-- **Lemma `hottempv5:forcing`, pointwise with the explicit constant `C₁ = 2C₀`.** -/
lemma hot_g_bounds {C₀ ε e c a Q yh w r F x : ℝ} (hx : 0 < x) (ha : 0 < a) (he0 : 0 ≤ e)
    (heε : e ≤ ε) (hyh : |yh + 2 * log x| ≤ C₀) (hw : |w| ≤ C₀) (hr0 : 0 ≤ r) (hr1 : r ≤ Q)
    (hF : |F| ≤ C₀ / (a * x ^ 2) + Q) :
    -r - e * w + ε * yh + c * F ≤ ε * (2 * C₀ - 2 * log x) + |c| * (2 * C₀ / (a * x ^ 2) + Q) ∧
      -Q - ε * (2 * C₀ + 2 * log x) - |c| * (2 * C₀ / (a * x ^ 2) + Q) ≤
        -r - e * w + ε * yh + c * F := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans hw
  have hε : 0 ≤ ε := he0.trans heε
  have hy := abs_le.mp hyh
  have hax : 0 < a * x ^ 2 := by positivity
  have hC : C₀ / (a * x ^ 2) ≤ 2 * C₀ / (a * x ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) hax.le
  have hew : |e * w| ≤ ε * C₀ := by
    rw [abs_mul, abs_of_nonneg he0]
    exact mul_le_mul heε hw (abs_nonneg _) hε
  have hew' := abs_le.mp hew
  have hcF : |c * F| ≤ |c| * (2 * C₀ / (a * x ^ 2) + Q) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF.trans (by linarith)) (abs_nonneg _)
  have hcF' := abs_le.mp hcF
  have hyu : ε * yh ≤ ε * (C₀ - 2 * log x) := mul_le_mul_of_nonneg_left (by linarith) hε
  have hyl : ε * (-C₀ - 2 * log x) ≤ ε * yh := mul_le_mul_of_nonneg_left (by linarith) hε
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 1600000 in
/-- **Lemma `hottempgradv5:forcing`, as stated, pointwise with a uniform constant.** Under the
hypotheses of Theorem `hottempv5:theorem` used by the proof — the fuel input
`(hottempv5:fuelinput)` `0 ≤ 𝓕 ≤ C_F'aδ²P^{-J}E₀^{-1}(b_h/x)^{1/2}`, the reference scalar range
`y_h ≥ -B`, the physical nonnegativity `1 + (y_h + v)/(ρB) ≥ 0`, the value conclusions
`(hottempv5:bounds)` `-C₋δ(x/b_h)^{1/2} ≤ v ≤ δ(2 - (b_h/x)^{1/2})`, the hot shape and tail bounds
of Lemma `hottempv5:forcing` at `x ≥ b_h`, and the limits of `(hottempv5:slow)` in the explicit
forms `0 ≤ e ≤ ε ≤ aδ`, `|c| ≤ N_cδ`, `P^{-A} ≤ aδ`, `δ ≤ 1`, `B ≥ C₀ + 2` — the raw forcing
`H = εv + LE₀G(v)𝓕 + g`, `G(v) = e^{v + Q_B(y_h + v) - Q_B(y_h)}`, `g = -r - eẇ₀ + εy_h + cF_{a,v}`,
satisfies `(hottempgradv5:Hbound)` `|H| ≤ Kaδ(1 + x)^{1/2}` with `K` depending only on the fixed
constants. The reaction factor is bounded through `G(v) ≤ e^{2^ρδ}` (`QBf_diff_hot`). -/
theorem hot_forcing_raw {ρ C₀ CF L Cm Nc A J : ℝ} (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hCF : 0 ≤ CF)
    (hL : 0 ≤ L) (hCm : 0 ≤ Cm) (hNc : 0 ≤ Nc) (hJ : 0 ≤ J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε e c a P δ B bh E₀ x yh w0dot r Fav v F H : ℝ},
      1 ≤ bh → bh ≤ x → 1 ≤ a → 1 ≤ P → 0 ≤ e → e ≤ ε → ε ≤ a * δ → 0 ≤ δ → δ ≤ 1 →
      |c| ≤ Nc * δ → P ^ (-A) ≤ a * δ → C₀ + 2 ≤ B → 0 < E₀ →
      |yh + 2 * log x| ≤ C₀ → |w0dot| ≤ C₀ → 0 ≤ r → r ≤ P ^ (-A) * x ^ (-(7 / 4 : ℝ)) →
      |Fav| ≤ C₀ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ)) →
      -B ≤ yh → 0 ≤ 1 + (yh + v) / (ρ * B) →
      -(Cm * δ * √(x / bh)) ≤ v → v ≤ δ * (2 - √(bh / x)) →
      0 ≤ F → F ≤ CF * a * δ ^ 2 * P ^ (-J) / E₀ * √(bh / x) →
      H = ε * v + L * E₀ * exp (v + QBf ρ B (yh + v) - QBf ρ B yh) * F +
        (-r - e * w0dot + ε * yh + c * Fav) →
      |H| ≤ K * a * δ * √(1 + x) := by
  refine ⟨(Cm + 2) + L * exp (2 ^ ρ) * CF + 1 + 6 * (2 * C₀ + 1) + Nc * (2 * C₀ + 1),
    by positivity, ?_⟩
  intro ε e c a P δ B bh E₀ x yh w0dot r Fav v F H hbh hx ha hP he0 heε hεa hδ hδ1 hc hPA hB
    hE₀ hyh hw hr0 hr1 hFav hyB hT hvlo hvhi hF0 hF1 hH
  have hx1 : 1 ≤ x := hbh.trans hx
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρB : 0 < ρ * B := mul_pos hρ0 hB0
  -- the value bound
  have hs1 : 1 ≤ √(1 + x) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x by linarith)
    rwa [Real.sqrt_one] at this
  have hs2 : √(x / bh) ≤ √(1 + x) := Real.sqrt_le_sqrt (by
    rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hs3 : 0 ≤ √(bh / x) := Real.sqrt_nonneg _
  have hv : |v| ≤ (Cm + 2) * δ * √(1 + x) := by
    have e1 : Cm * δ * √(x / bh) ≤ Cm * δ * √(1 + x) :=
      mul_le_mul_of_nonneg_left hs2 (mul_nonneg hCm hδ)
    have e2 : 0 ≤ Cm * δ * √(1 + x) := mul_nonneg (mul_nonneg hCm hδ) (by linarith)
    have e3 : δ * 1 ≤ δ * √(1 + x) := mul_le_mul_of_nonneg_left hs1 hδ
    have e4 : 0 ≤ δ * √(bh / x) := mul_nonneg hδ hs3
    rw [abs_le]; constructor <;> linarith
  -- the reaction factor
  have hv2 : v ≤ 2 * δ := by
    have := mul_nonneg hδ hs3
    linarith
  have hyC : yh ≤ C₀ := by
    have := (abs_le.mp hyh).2
    have := Real.log_nonneg hx1
    linarith
  have hcap0 : -(ρ * B) ≤ yh + v := by
    have : -1 ≤ (yh + v) / (ρ * B) := by linarith
    rwa [le_div_iff₀ hρB, neg_one_mul] at this
  have hcap1 : yh + v ≤ ρ * B := by nlinarith
  have hG := QBf_diff_hot hρ hB0 hδ hyB hcap0 hcap1 hv2
  have hGe : exp (v + QBf ρ B (yh + v) - QBf ρ B yh) ≤ exp (2 ^ ρ) := by
    apply exp_le_exp.mpr
    have : (2 : ℝ) ^ ρ * δ ≤ 2 ^ ρ * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
    linarith
  have hPJ : P ^ (-J) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hPJ0 : 0 ≤ P ^ (-J) := Real.rpow_nonneg (by linarith) _
  have hθ1 : √(bh / x) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt ((div_le_one hx0).mpr hx)
  have hR0 : 0 ≤ L * E₀ * exp (v + QBf ρ B (yh + v) - QBf ρ B yh) * F :=
    mul_nonneg (mul_nonneg (mul_nonneg hL hE₀.le) (exp_pos _).le) hF0
  have hR : L * E₀ * exp (v + QBf ρ B (yh + v) - QBf ρ B yh) * F ≤
      L * exp (2 ^ ρ) * CF * a * δ := by
    have hFb : E₀ * F ≤ CF * a * δ := by
      have h1 : E₀ * F ≤ E₀ * (CF * a * δ ^ 2 * P ^ (-J) / E₀ * √(bh / x)) :=
        mul_le_mul_of_nonneg_left hF1 hE₀.le
      have h2 : E₀ * (CF * a * δ ^ 2 * P ^ (-J) / E₀ * √(bh / x)) =
          CF * a * δ ^ 2 * P ^ (-J) * √(bh / x) := by field_simp
      have h3 : CF * a * δ ^ 2 * P ^ (-J) * √(bh / x) ≤ CF * a * δ := by
        have hCa : 0 ≤ CF * a := mul_nonneg hCF (by linarith)
        have e1 : δ ^ 2 * P ^ (-J) * √(bh / x) ≤ δ := by
          have : δ ^ 2 ≤ δ := by nlinarith
          calc δ ^ 2 * P ^ (-J) * √(bh / x) ≤ δ * 1 * 1 :=
                mul_le_mul (mul_le_mul this hPJ hPJ0 hδ) hθ1 hs3 (by positivity)
            _ = δ := by ring
        calc CF * a * δ ^ 2 * P ^ (-J) * √(bh / x) = CF * a * (δ ^ 2 * P ^ (-J) * √(bh / x)) := by
              ring
          _ ≤ CF * a * δ := mul_le_mul_of_nonneg_left e1 hCa
      linarith
    calc L * E₀ * exp (v + QBf ρ B (yh + v) - QBf ρ B yh) * F
        = L * exp (v + QBf ρ B (yh + v) - QBf ρ B yh) * (E₀ * F) := by ring
      _ ≤ L * exp (2 ^ ρ) * (CF * a * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGe hL) hFb (mul_nonneg hE₀.le hF0)
            (mul_nonneg hL (exp_pos _).le)
      _ = L * exp (2 ^ ρ) * CF * a * δ := by ring
  -- the forcing `g`
  have hQ0 : 0 ≤ P ^ (-A) * x ^ (-(7 / 4 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hx0.le _)
  have hx74 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hQa : P ^ (-A) * x ^ (-(7 / 4 : ℝ)) ≤ a * δ :=
    le_trans (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) hx74) hPA
  obtain ⟨hgu, hgl⟩ := hot_g_bounds (c := c) hx0 (by linarith) he0 heε hyh hw hr0 hr1 hFav
  have hε0 : 0 ≤ ε := he0.trans heε
  have hb := hot_H_bound (C₁ := 2 * C₀) (CR := L * exp (2 ^ ρ) * CF) hx1 ha (by linarith) hNc hδ
    hδ1 hε0 hεa hc (by linarith) hQ0 hQa hH hv hR0 (by linarith [hR]) hgu hgl
  exact hb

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
theorem hot_temp_gradient_raw {Kh Kg c₀ Cl Cm Kin m cP q ρ C₀ CF L Nc A J : ℝ} (hKh : 0 < Kh)
    (hKg : Kh < Kg) (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKin : 0 ≤ Kin) (hm : 0 ≤ m) (hcP : 0 < cP)
    (hq : 0 ≤ q) (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hCF : 0 ≤ CF) (hL : 0 ≤ L) (hNc : 0 ≤ Nc)
    (hJ : 0 ≤ J) :
    ∃ P₀ N Nq : ℝ, 0 ≤ N ∧ 0 ≤ Nq ∧ ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e ε c B : ℝ → ℝ}
      {v H E₀ yh w0dot r Fav F : ℝ → ℝ → ℝ},
      SlowChart s₀ s₁ Cl a P δ Ξ aeff e → Continuous aeff →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t))) →
      ContinuousOn (Function.uncurry (dSpace v))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        HasDerivAt (fun t' => v t' y) (dTime v t y) t) →
      ContinuousOn (Function.uncurry (dTime v))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      ContinuousOn (Function.uncurry H)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        dTime v t y = dSpace2 v t y - aeff t * y * dSpace v t y + H t y) →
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
  obtain ⟨P₀, N, Nq, hN, hNq, hmain⟩ := hot_temp_gradient_full (c₀ := c₀) (KH := K) (mH := 1)
    (q := q) hKh hKg hCl hCm hK zero_le_one hKin hm hcP hq
  have hμ : max 1 (max m (1 : ℝ)) = max 1 m := by rw [max_comm m 1, ← max_assoc, max_self]
  refine ⟨max P₀ (exp (|c₀| / Kh)), N, Nq, hN, hNq, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e ε c B v H E₀ yh w0dot r Fav F hS hAc hbig hvc hsp hdxc htime hdtc
    hHc hpde hval hslow hraw hin1 hin2 hscale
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
  have h := hmain hS hAc hbig' hvc hsp hdxc htime hdtc hHc hpde hval hHb hin1 hin2 hscale
  rw [hμ] at h
  exact h

end HotTempGradient


end ThermoBlowup
