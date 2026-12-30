/-
Copyright (c) 2026. All rights reserved.

# The weighted energy estimate on the domain of `𝓛`

* `cutC`: a smooth cutoff with bounded derivatives;
* **`energy_dom_real`**: the estimate `(uc8:Dbound)` of Lemma `uc8:energy` for classical solutions of
  `(λ − 𝓛)Y = g` with `Y, xY, Y', xY', (1 + x)g ∈ L²(m)`, without the assumption that `Y, Y'` grow polynomially.
  (Hypothesis (Q′) of the paper is not needed: the estimate is applied to `χ(x/R)Y`, and `R → ∞`.)
* **`dom_dbound_at`**: the estimate for `w ∈ D(𝓛)` with `(λ − 𝓛)w = g` continuous and `(1 + x)g ∈ X²`;
* `uc8_energy_pinned`: Lemma `uc8:energy` for the constructed family with the maximum scale made explicit.
-/
import ThermoBlowup.EnergyFamily
import ThermoBlowup.ExactFastGraph
import ThermoBlowup.FastColReal
import ThermoBlowup.FastColOp

open Set Filter Topology MeasureTheory Metric Real

namespace ThermoBlowup.EnergyDom

open ThermoBlowup.FastCol

/-! ### A smooth cutoff -/

/-- The cutoff `c(t) = 1` for `t ≤ 1`, `c(t) = 0` for `t ≥ 2`. -/
noncomputable def cutC (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

lemma cutC_contDiff {n : ℕ} : ContDiff ℝ n cutC := by
  unfold cutC
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma cutC_one {t : ℝ} (ht : t ≤ 1) : cutC t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma cutC_zero {t : ℝ} (ht : 2 ≤ t) : cutC t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutC_mem (t : ℝ) : 0 ≤ cutC t ∧ cutC t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cutC_deriv (t : ℝ) : HasDerivAt cutC (deriv cutC t) t :=
  ((cutC_contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt

lemma cutC_deriv_contDiff : ContDiff ℝ 1 (deriv cutC) := by
  have h := (contDiff_succ_iff_deriv (n := 1) (f := cutC)).mp (by exact_mod_cast cutC_contDiff (n := 2))
  exact h.2.2

lemma cutC_deriv2 (t : ℝ) : HasDerivAt (deriv cutC) (deriv (deriv cutC) t) t :=
  (cutC_deriv_contDiff.differentiable one_ne_zero t).hasDerivAt

lemma cutC_deriv_cont : Continuous (deriv cutC) := cutC_deriv_contDiff.continuous

lemma cutC_deriv2_cont : Continuous (deriv (deriv cutC)) := cutC_deriv_contDiff.continuous_deriv le_rfl

/-- The derivatives of the cutoff vanish outside `(1, 2)`. -/
lemma cutC_deriv_zero {t : ℝ} (ht : t ≤ 1 ∨ 2 ≤ t) : deriv cutC t = 0 ∧ deriv (deriv cutC) t = 0 := by
  have o1 : ∀ s, (s < 1 ∨ 2 < s) → deriv cutC s = 0 := by
    intro s hs
    rcases hs with hs | hs
    · have h : cutC =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [eventually_lt_nhds hs] with x hx using cutC_one (le_of_lt hx)
      rw [h.deriv_eq, deriv_const]
    · have h : cutC =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hs] with x hx using cutC_zero (le_of_lt hx)
      rw [h.deriv_eq, deriv_const]
  have o2 : ∀ s, (s < 1 ∨ 2 < s) → deriv (deriv cutC) s = 0 := by
    intro s hs
    rcases hs with hs | hs
    · have h : deriv cutC =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds hs] with x hx using o1 x (Or.inl hx)
      rw [h.deriv_eq, deriv_const]
    · have h : deriv cutC =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hs] with x hx using o1 x (Or.inr hx)
      rw [h.deriv_eq, deriv_const]
  have cl : ∀ {F : ℝ → ℝ}, Continuous F → (∀ s, (s < 1 ∨ 2 < s) → F s = 0) → ∀ s, (s ≤ 1 ∨ 2 ≤ s) → F s = 0 := by
    intro F hF h0 s hs
    have hcl : IsClosed {x | F x = 0} := isClosed_eq hF continuous_const
    rcases hs with hs | hs
    · have h1 : closure (Iio (1 : ℝ)) ⊆ {x | F x = 0} := hcl.closure_subset_iff.mpr fun x hx => h0 x (Or.inl hx)
      rw [closure_Iio] at h1; exact h1 hs
    · have h1 : closure (Ioi (2 : ℝ)) ⊆ {x | F x = 0} := hcl.closure_subset_iff.mpr fun x hx => h0 x (Or.inr hx)
      rw [closure_Ioi] at h1; exact h1 hs
  exact ⟨cl cutC_deriv_cont o1 t ht, cl cutC_deriv2_cont o2 t ht⟩

/-- The derivatives of the cutoff are bounded. -/
lemma cutC_bdd : ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |deriv cutC t| ≤ A ∧ |deriv (deriv cutC) t| ≤ A := by
  obtain ⟨A₁, h1⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn cutC_deriv_cont.continuousOn
  obtain ⟨A₂, h2⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    cutC_deriv2_cont.continuousOn
  have hA0 : 0 ≤ max (max A₁ A₂) 0 := le_max_right _ _
  refine ⟨max (max A₁ A₂) 0, hA0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · have k1 := h1 t ht
    have k2 := h2 t ht
    rw [Real.norm_eq_abs] at k1 k2
    exact ⟨k1.trans ((le_max_left _ _).trans (le_max_left _ _)), k2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · have ht' : t ≤ 1 ∨ 2 ≤ t := by
      by_contra hcon
      push Not at hcon
      exact ht ⟨hcon.1.le, hcon.2.le⟩
    obtain ⟨k1, k2⟩ := cutC_deriv_zero ht'
    rw [k1, k2, abs_zero]
    exact ⟨hA0, hA0⟩

/-! ### Dominated convergence for the cut integrals -/

lemma tendsto_cut {F : ℕ → ℝ → ℝ} {G B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0))
    (hm : ∀ n, ContinuousOn (F n) (Ici 0)) (hb : ∀ n x, 0 < x → |F n x| ≤ B x)
    (hl : ∀ x, 0 < x → ∀ᶠ n in atTop, F n x = G x) :
    Tendsto (fun n => ∫ x in Ioi (0 : ℝ), F n x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), G x)) := by
  refine tendsto_integral_of_dominated_convergence B
    (fun n => ((hm n).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hB (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]; exact hb n x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact tendsto_const_nhds.congr' ((hl x hx).mono fun n hn => hn.symm)

/-- Monotonicity of set integrals with a nonnegative smaller function (no measurability needed). -/
lemma setIntegral_mono_of_nonneg_of_le' {F G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0))
    (h0 : ∀ x, 0 < x → 0 ≤ G x) (h : ∀ x, 0 < x → F x ≤ G x) :
    ∫ x in Ioi (0 : ℝ), F x ≤ ∫ x in Ioi (0 : ℝ), G x := by
  by_cases hF : IntegrableOn F (Ioi 0)
  · exact setIntegral_mono_on hF hG measurableSet_Ioi h
  · rw [integral_undef hF]
    exact setIntegral_nonneg measurableSet_Ioi h0

/-- A continuous function on `[0, ∞)` which vanishes for large `x` grows polynomially. -/
lemma polyGrowth_of_support {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) {B : ℝ} (h0 : ∀ x, B ≤ x → h x = 0) :
    PolyGrowth h := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  refine ⟨max C 0, 0, fun x hx => ?_⟩
  rw [pow_zero, mul_one]
  by_cases hxB : x ≤ B
  · have := hC x ⟨hx, hxB⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [h0 x (by linarith), abs_zero]; exact le_max_right _ _

/-! ### The estimate for classical solutions in the Gaussian spaces -/

/-- The commutator terms of the cutoff. -/
lemma cut_comm_bound {a ν A R x k1 k2 y y1 : ℝ} (ha : 1 ≤ a) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hx : 0 < x) (h1 : |k1| ≤ A / R) (h2 : |k2| ≤ A / R ^ 2) (h3 : 2 * R ≤ x → k1 = 0) :
    |-(ν * (2 * k1 * y1 + k2 * y)) + a * x * k1 * y| ≤ 3 * a * A * (|y1| + |y|) := by
  have hR0 : 0 < R := by linarith
  have h1' : |k1| ≤ A := h1.trans (div_le_self hA hR)
  have h2' : |k2| ≤ A := h2.trans (div_le_self hA (one_le_pow₀ hR))
  have h4 : x * |k1| ≤ 2 * A := by
    by_cases hxR : 2 * R ≤ x
    · rw [h3 hxR, abs_zero, mul_zero]; positivity
    · push Not at hxR
      calc x * |k1| ≤ 2 * R * (A / R) := mul_le_mul hxR.le h1 (abs_nonneg _) (by positivity)
        _ = 2 * A := by field_simp
  have hy := abs_nonneg y
  have hy1 := abs_nonneg y1
  have t1 : |ν * (2 * k1 * y1 + k2 * y)| ≤ 2 * A * |y1| + A * |y| := by
    rw [abs_mul, abs_of_pos hν0]
    have s1 : |2 * k1 * y1 + k2 * y| ≤ 2 * A * |y1| + A * |y| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' zero_le_two) hy1
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2' hy
    calc ν * |2 * k1 * y1 + k2 * y| ≤ 1 * |2 * k1 * y1 + k2 * y| :=
          mul_le_mul_of_nonneg_right hν1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact s1
  have t2 : |a * x * k1 * y| ≤ a * (2 * A) * |y| := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a * x), mul_assoc a x]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by linarith)) hy
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have t3 : 2 * A * |y1| ≤ 3 * a * A * |y1| := by
    refine mul_le_mul_of_nonneg_right ?_ hy1
    nlinarith
  have t4 : A * |y| + a * (2 * A) * |y| ≤ 3 * a * A * |y| := by
    have : A * |y| ≤ a * A * |y| := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA ha) hy
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **The estimate `(uc8:Dbound)` without growth assumptions.** -/
theorem energy_dom_real {M a ν μ P : ℝ} {E f : ℝ → ℝ} (hU : UC8Energy M a ν μ P E f) (ha : 1 ≤ a) (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) {KE : ℝ} (hEb : ∀ x, 0 < x → 0 ≤ E x ∧ E x ≤ KE) (hEc : ContinuousOn E (Ici 0))
    {lam : ℝ} (hlam : 9 / 10 * a ≤ lam) {u u1 u2 v v1 v2 gu gv : ℝ → ℝ}
    (du : ∀ x, 0 < x → HasDerivAt u (u1 x) x) (du1 : ∀ x, 0 < x → HasDerivAt u1 (u2 x) x)
    (dv : ∀ x, 0 < x → HasDerivAt v (v1 x) x) (dv1 : ∀ x, 0 < x → HasDerivAt v1 (v2 x) x)
    (cu : ContinuousOn u (Ici 0)) (cu1 : ContinuousOn u1 (Ici 0)) (cu2 : ContinuousOn u2 (Ici 0))
    (cv : ContinuousOn v (Ici 0)) (cv1 : ContinuousOn v1 (Ici 0)) (cv2 : ContinuousOn v2 (Ici 0))
    (cgu : ContinuousOn gu (Ici 0)) (cgv : ContinuousOn gv (Ici 0)) (u10 : u1 0 = 0) (v10 : v1 0 = 0)
    (eu : ∀ x, 0 < x → lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = gu x)
    (ev : ∀ x, 0 < x → lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = gv x)
    (i0 : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0))
    (i1 : IntegrableOn (fun x => x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0))
    (i2 : IntegrableOn (fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0))
    (i3 : IntegrableOn (fun x => x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0))
    (i4 : IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0)) {Ys Ye : ℝ}
    (hYs : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ M * log P → |u x| + |v x| ≤ Ys)
    (hYe : √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye) :
    √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      8 * (1 + (energyN0 M a + 12 * a ^ (1 / 4 : ℝ))) *
        (√(∫ x in Ioi 0, (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * (Ys + Ye)) := by
  obtain ⟨A, hA0, hA⟩ := cutC_bdd
  -- the cut functions
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℝ, R = fun n : ℕ => (n : ℝ) + 1 := ⟨_, rfl⟩
  have hR1 : ∀ n, 1 ≤ R n := fun n => by rw [hRdef]; simp
  have hR0 : ∀ n, 0 < R n := fun n => by linarith [hR1 n]
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun n x => cutC (x / R n) := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun n x => deriv cutC (x / R n) / R n := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun n x => deriv (deriv cutC) (x / R n) / R n ^ 2 := ⟨_, rfl⟩
  have dk0 : ∀ n x, HasDerivAt (k0 n) (k1 n x) x := fun n x => by
    rw [hk0, hk1]
    have h := (cutC_deriv (x / R n)).comp x ((hasDerivAt_id x).div_const (R n))
    exact h.congr_deriv (by simp [div_eq_mul_inv])
  have dk1 : ∀ n x, HasDerivAt (k1 n) (k2 n x) x := fun n x => by
    rw [hk1, hk2]
    have h := ((cutC_deriv2 (x / R n)).comp x ((hasDerivAt_id x).div_const (R n))).div_const (R n)
    refine h.congr_deriv ?_
    have := (hR0 n).ne'
    field_simp
  have ck0 : ∀ n, Continuous (k0 n) := fun n => continuous_iff_continuousAt.mpr fun x => (dk0 n x).continuousAt
  have ck1 : ∀ n, Continuous (k1 n) := fun n => continuous_iff_continuousAt.mpr fun x => (dk1 n x).continuousAt
  have ck2 : ∀ n, Continuous (k2 n) := fun n => by
    rw [hk2]; exact (cutC_deriv2_cont.comp (continuous_id.div_const _)).div_const _
  have bk0 : ∀ n x, 0 ≤ k0 n x ∧ k0 n x ≤ 1 := fun n x => by rw [hk0]; exact cutC_mem _
  have bk1 : ∀ n x, |k1 n x| ≤ A / R n := fun n x => by
    rw [hk1]; show |deriv cutC (x / R n) / R n| ≤ _
    rw [abs_div, abs_of_pos (hR0 n)]; exact div_le_div_of_nonneg_right (hA _).1 (hR0 n).le
  have bk2 : ∀ n x, |k2 n x| ≤ A / R n ^ 2 := fun n x => by
    rw [hk2]; show |deriv (deriv cutC) (x / R n) / R n ^ 2| ≤ _
    rw [abs_div, abs_of_pos (pow_pos (hR0 n) 2)]
    exact div_le_div_of_nonneg_right (hA _).2 (pow_pos (hR0 n) 2).le
  have in1 : ∀ n x, x ≤ R n → k0 n x = 1 ∧ k1 n x = 0 ∧ k2 n x = 0 := fun n x hx => by
    have h : x / R n ≤ 1 := (div_le_one (hR0 n)).mpr hx
    obtain ⟨h1, h2⟩ := cutC_deriv_zero (Or.inl h)
    rw [hk0, hk1, hk2]
    exact ⟨cutC_one h, by show deriv cutC (x / R n) / R n = 0; rw [h1, zero_div],
      by show deriv (deriv cutC) (x / R n) / R n ^ 2 = 0; rw [h2, zero_div]⟩
  have out1 : ∀ n x, 2 * R n ≤ x → k0 n x = 0 ∧ k1 n x = 0 ∧ k2 n x = 0 := fun n x hx => by
    have h : 2 ≤ x / R n := (le_div_iff₀ (hR0 n)).mpr hx
    obtain ⟨h1, h2⟩ := cutC_deriv_zero (Or.inr h)
    rw [hk0, hk1, hk2]
    exact ⟨cutC_zero h, by show deriv cutC (x / R n) / R n = 0; rw [h1, zero_div],
      by show deriv (deriv cutC) (x / R n) / R n ^ 2 = 0; rw [h2, zero_div]⟩
  have hevR : ∀ x : ℝ, ∀ᶠ n in atTop, x ≤ R n := fun x => by
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [hRdef]
    have : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hn)
    show x ≤ (n : ℝ) + 1; linarith
  -- a scalar component with its cut version
  obtain ⟨cY, hcY⟩ : ∃ c : ℕ → (ℝ → ℝ) → ℝ → ℝ, c = fun n y x => k0 n x * y x := ⟨_, rfl⟩
  obtain ⟨cY1, hcY1⟩ : ∃ c : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ,
    c = fun n y y1 x => k1 n x * y x + k0 n x * y1 x := ⟨_, rfl⟩
  obtain ⟨cY2, hcY2⟩ : ∃ c : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ,
    c = fun n y y1 y2 x => k2 n x * y x + k1 n x * y1 x + (k1 n x * y1 x + k0 n x * y2 x) := ⟨_, rfl⟩
  obtain ⟨cR, hcR⟩ : ∃ c : ℝ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ,
    c = fun d n y y1 x => -(d * (2 * k1 n x * y1 x + k2 n x * y x)) + a * x * k1 n x * y x := ⟨_, rfl⟩
  have comp : ∀ {y y1 y2 : ℝ → ℝ}, (∀ x, 0 < x → HasDerivAt y (y1 x) x) → (∀ x, 0 < x → HasDerivAt y1 (y2 x) x) →
      ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) → ContinuousOn y2 (Ici 0) → y1 0 = 0 → ∀ n,
      (∀ x ∈ Ici (0 : ℝ), HasDerivAt (evenExt (cY n y)) (oddExt (cY1 n y y1) x) x) ∧
      (∀ x ∈ Ici (0 : ℝ), HasDerivAt (oddExt (cY1 n y y1)) (evenExt (cY2 n y y1 y2) x) x) ∧
      ContinuousOn (evenExt (cY2 n y y1 y2)) (Ici 0) ∧ PolyGrowth (evenExt (cY n y)) ∧
      PolyGrowth (oddExt (cY1 n y y1)) ∧ oddExt (cY1 n y y1) 0 = 0 ∧
      ContinuousOn (cY n y) (Ici 0) ∧ ContinuousOn (cY1 n y y1) (Ici 0) := by
    intro y y1 y2 d1 d2 c0 c1 c2 y10 n
    have e0 : ContinuousOn (cY n y) (Ici 0) := by rw [hcY]; exact (ck0 n).continuousOn.mul c0
    have e1 : ContinuousOn (cY1 n y y1) (Ici 0) := by
      rw [hcY1]; exact ((ck1 n).continuousOn.mul c0).add ((ck0 n).continuousOn.mul c1)
    have e2 : ContinuousOn (cY2 n y y1 y2) (Ici 0) := by
      rw [hcY2]
      exact (((ck2 n).continuousOn.mul c0).add ((ck1 n).continuousOn.mul c1)).add
        (((ck1 n).continuousOn.mul c1).add ((ck0 n).continuousOn.mul c2))
    have g1 : ∀ x, 0 < x → HasDerivAt (cY n y) (cY1 n y y1 x) x := fun x hx => by
      rw [hcY, hcY1]; exact (dk0 n x).mul (d1 x hx)
    have g2 : ∀ x, 0 < x → HasDerivAt (cY1 n y y1) (cY2 n y y1 y2 x) x := fun x hx => by
      rw [hcY1, hcY2]; exact ((dk1 n x).mul (d1 x hx)).add ((dk0 n x).mul (d2 x hx))
    have z1 : cY1 n y y1 0 = 0 := by
      rw [hcY1]; show k1 n 0 * y 0 + k0 n 0 * y1 0 = 0
      rw [(in1 n 0 (hR0 n).le).2.1, y10]; ring
    have m0 : ContinuousOn (evenExt (cY2 n y y1 y2)) (Ici 0) :=
      e2.congr fun x hx => evenExt_of_nonneg hx
    refine ⟨fun x _ => evenExt_hasDerivAt' g1 e0 e1 z1 x, fun x hx => ?_, m0, ?_, ?_, ?_, e0, e1⟩
    · have h := oddExt_hasDerivAt' g2 e1 e2 z1 x
      exact h
    · refine polyGrowth_of_support (e0.congr fun x hx => evenExt_of_nonneg hx) (B := 2 * R n) fun x hx => ?_
      have hx0 : 0 ≤ x := by linarith [hR0 n]
      rw [evenExt_of_nonneg hx0, hcY]
      show k0 n x * y x = 0
      rw [(out1 n x hx).1, zero_mul]
    · refine polyGrowth_of_support (e1.congr fun x hx => oddExt_of_nonneg hx) (B := 2 * R n) fun x hx => ?_
      have hx0 : 0 ≤ x := by linarith [hR0 n]
      rw [oddExt_of_nonneg hx0, hcY1]
      show k1 n x * y x + k0 n x * y1 x = 0
      rw [(out1 n x hx).1, (out1 n x hx).2.1]; ring
    · rw [oddExt_of_nonneg le_rfl]; exact z1
  -- the values on the half-line
  have vE : ∀ {g : ℝ → ℝ} {x : ℝ}, 0 < x → evenExt g x = g x := fun hx => evenExt_of_nonneg hx.le
  have vO : ∀ {g : ℝ → ℝ} {x : ℝ}, 0 < x → oddExt g x = g x := fun hx => oddExt_of_nonneg hx.le
  have hgw : ∀ x, 0 < gw a x := fun x => gw_pos a x
  -- the cut sources
  obtain ⟨GU, hGU⟩ : ∃ G : ℕ → ℝ → ℝ, G = fun n x => k0 n x * gu x + cR ν n u u1 x := ⟨_, rfl⟩
  obtain ⟨GV, hGV⟩ : ∃ G : ℕ → ℝ → ℝ, G = fun n x => k0 n x * gv x + cR 1 n v v1 x := ⟨_, rfl⟩
  have cRc : ∀ {d : ℝ} {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) → ∀ n,
      ContinuousOn (cR d n y y1) (Ici 0) := by
    intro d y y1 c0 c1 n
    rw [hcR]
    exact ((continuousOn_const.mul (((continuousOn_const.mul (ck1 n).continuousOn).mul c1).add
      ((ck2 n).continuousOn.mul c0))).neg).add
        (((continuousOn_const.mul continuousOn_id).mul (ck1 n).continuousOn).mul c0)
  have cGU : ∀ n, ContinuousOn (GU n) (Ici 0) := fun n => by
    rw [hGU]; exact ((ck0 n).continuousOn.mul cgu).add (cRc cu cu1 n)
  have cGV : ∀ n, ContinuousOn (GV n) (Ici 0) := fun n => by
    rw [hGV]; exact ((ck0 n).continuousOn.mul cgv).add (cRc cv cv1 n)
  -- the integrable majorants
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun x => (1 + x) ^ 2 * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) * gw a x :=
    ⟨_, rfl⟩
  have cgwc : ContinuousOn (gw a) (Ici 0) := (continuous_gw a).continuousOn
  have iW : IntegrableOn W (Ioi 0) := by
    have hsum := ((i0.add i1).add (i2.add i3)).const_mul 2
    refine Integrable.mono' hsum ?_ ?_
    · rw [hW]
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mono ?_ Ioi_subset_Ici_self) measurableSet_Ioi
      exact (((continuousOn_const.add continuousOn_id).pow 2).mul (((cu.pow 2).add (cv.pow 2)).add
        ((cu1.pow 2).add (cv1.pow 2)))).mul cgwc
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have q : 0 ≤ u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2) := by positivity
      rw [hW, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) q) (hgw x).le)]
      simp only [Pi.add_apply]
      have h1 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 q) (hgw x).le
      refine h2.trans (le_of_eq (by ring))
  have rbd : ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ (y y1 : ℝ → ℝ) n x, 0 < x →
      cR d n y y1 x ^ 2 ≤ 2 * (3 * a * A) ^ 2 * (y x ^ 2 + y1 x ^ 2) := by
    intro d hd0 hd1 y y1 n x hx
    have h1 := cut_comm_bound (y := y x) (y1 := y1 x) ha hd0 hd1 hA0 (hR1 n) hx (bk1 n x) (bk2 n x)
      (fun h => (out1 n x h).2.1)
    have h2 : cR d n y y1 x = -(d * (2 * k1 n x * y1 x + k2 n x * y x)) + a * x * k1 n x * y x := by rw [hcR]
    rw [h2, ← sq_abs]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h3.trans ?_
    have h4 : (|y1 x| + |y x|) ^ 2 ≤ 2 * (y x ^ 2 + y1 x ^ 2) := by
      nlinarith [sq_nonneg (|y1 x| - |y x|), sq_abs (y1 x), sq_abs (y x)]
    calc (3 * a * A * (|y1 x| + |y x|)) ^ 2 = (3 * a * A) ^ 2 * (|y1 x| + |y x|) ^ 2 := by ring
      _ ≤ (3 * a * A) ^ 2 * (2 * (y x ^ 2 + y1 x ^ 2)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = _ := by ring
  have k0sq : ∀ n x (t : ℝ), (k0 n x * t) ^ 2 ≤ t ^ 2 := fun n x t => by
    obtain ⟨h1, h2⟩ := bk0 n x
    rw [mul_pow]
    have h3 : k0 n x ^ 2 ≤ 1 := pow_le_one₀ h1 h2
    calc k0 n x ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = t ^ 2 := one_mul _
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 4 * (3 * a * A) ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have Gbd : ∀ n x, 0 < x → (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x ≤
      2 * ((1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) + K₂ * W x := by
    intro n x hx
    have h1 := rbd hν0 hν1 u u1 n x hx
    have h2 := rbd one_pos le_rfl v v1 n x hx
    have h3 : GU n x ^ 2 ≤ 2 * gu x ^ 2 + 2 * cR ν n u u1 x ^ 2 := by
      rw [hGU]
      show (k0 n x * gu x + cR ν n u u1 x) ^ 2 ≤ _
      nlinarith [sq_nonneg (k0 n x * gu x - cR ν n u u1 x), k0sq n x (gu x)]
    have h4 : GV n x ^ 2 ≤ 2 * gv x ^ 2 + 2 * cR 1 n v v1 x ^ 2 := by
      rw [hGV]
      show (k0 n x * gv x + cR 1 n v v1 x) ^ 2 ≤ _
      nlinarith [sq_nonneg (k0 n x * gv x - cR 1 n v v1 x), k0sq n x (gv x)]
    have h5 : GU n x ^ 2 + GV n x ^ 2 ≤ 2 * (gu x ^ 2 + gv x ^ 2) +
        K₂ * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) := by rw [hK₂]; linarith
    have h6 : 0 ≤ (1 + x) ^ 2 * gw a x := mul_nonneg (sq_nonneg _) (hgw x).le
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    rw [hW]
    calc (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x = (1 + x) ^ 2 * gw a x * (GU n x ^ 2 + GV n x ^ 2) := by
          ring
      _ ≤ _ := h7
      _ = _ := by ring
  have iB : IntegrableOn (fun x => 2 * ((1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) + K₂ * W x) (Ioi 0) :=
    (i4.const_mul 2).add (iW.const_mul K₂)
  have cG : ∀ n, ContinuousOn (fun x => (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ici 0) := fun n =>
    (((continuousOn_const.add continuousOn_id).pow 2).mul (((cGU n).pow 2).add ((cGV n).pow 2))).mul cgwc
  have Gnn : ∀ n x, 0 ≤ (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x := fun n x =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le
  have iG : ∀ n, IntegrableOn (fun x => (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ioi 0) := fun n => by
    refine Integrable.mono' iB (((cG n).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Gnn n x)]; exact Gbd n x hx
  -- the estimate for the cut solution
  have key : ∀ n, √(∫ x in Ioi 0, x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * cY1 n u u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * cY1 n v v1 x ^ 2 * gw a x) ≤
      8 * (1 + (energyN0 M a + 12 * a ^ (1 / 4 : ℝ))) *
        (√(∫ x in Ioi 0, (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) +
          √(∫ x in Ioi 0, (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) + P * (Ys + Ye)) := by
    intro n
    obtain ⟨p1, p2, p3, p4, p5, p6, -, -⟩ := comp du du1 cu cu1 cu2 u10 n
    obtain ⟨q1, q2, q3, q4, q5, q6, -, -⟩ := comp dv dv1 cv cv1 cv2 v10 n
    have r1 : ∀ x ∈ Ioi (0 : ℝ), lam * evenExt (cY n u) x - (ν * evenExt (cY2 n u u1 u2) x -
        a * x * oddExt (cY1 n u u1) x) - μ * evenExt (cY n u) x +
        E x * (evenExt (cY n u) x + f x * evenExt (cY n v) x) = GU n x := by
      intro x hx
      have hx0 : 0 < x := hx
      rw [vE hx0, vE hx0, vE hx0, vO hx0, hcY, hcY1, hcY2, hGU, hcR]
      show lam * (k0 n x * u x) - (ν * (k2 n x * u x + k1 n x * u1 x + (k1 n x * u1 x + k0 n x * u2 x)) -
        a * x * (k1 n x * u x + k0 n x * u1 x)) - μ * (k0 n x * u x) +
        E x * (k0 n x * u x + f x * (k0 n x * v x)) =
        k0 n x * gu x + (-(ν * (2 * k1 n x * u1 x + k2 n x * u x)) + a * x * k1 n x * u x)
      linear_combination (k0 n x) * eu x hx0
    have r2 : ∀ x ∈ Ioi (0 : ℝ), lam * evenExt (cY n v) x - (evenExt (cY2 n v v1 v2) x -
        a * x * oddExt (cY1 n v v1) x) - ν⁻¹ * E x * (evenExt (cY n u) x + f x * evenExt (cY n v) x) =
        GV n x := by
      intro x hx
      have hx0 : 0 < x := hx
      rw [vE hx0, vE hx0, vE hx0, vO hx0, hcY, hcY1, hcY2, hGV, hcR]
      show lam * (k0 n x * v x) - (k2 n x * v x + k1 n x * v1 x + (k1 n x * v1 x + k0 n x * v2 x) -
        a * x * (k1 n x * v x + k0 n x * v1 x)) - ν⁻¹ * E x * (k0 n x * u x + f x * (k0 n x * v x)) =
        k0 n x * gv x + (-(1 * (2 * k1 n x * v1 x + k2 n x * v x)) + a * x * k1 n x * v x)
      linear_combination (k0 n x) * ev x hx0
    have r3 : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ M * log P →
        |evenExt (cY n u) x| + |evenExt (cY n v) x| ≤ Ys := by
      intro x hx0 hx
      rw [evenExt_of_nonneg hx0, evenExt_of_nonneg hx0, hcY]
      show |k0 n x * u x| + |k0 n x * v x| ≤ Ys
      obtain ⟨b1, b2⟩ := bk0 n x
      rw [abs_mul, abs_mul, abs_of_nonneg b1]
      have h1 := hYs x hx0 hx
      have h2 := mul_le_mul_of_nonneg_right b2 (abs_nonneg (u x))
      have h3 := mul_le_mul_of_nonneg_right b2 (abs_nonneg (v x))
      linarith
    have iE : IntegrableOn (fun x => E x * u x ^ 2 * gw a x) (Ioi 0) := by
      refine Integrable.mono' (i0.const_mul KE) ?_ ?_
      · exact ((((hEc.mul (cu.pow 2)).mul cgwc).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        obtain ⟨e1, e2⟩ := hEb x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg e1 (sq_nonneg _)) (hgw x).le)]
        have h1 : E x * u x ^ 2 ≤ KE * (u x ^ 2 + v x ^ 2) :=
          mul_le_mul e2 (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (e1.trans e2)
        calc _ ≤ KE * (u x ^ 2 + v x ^ 2) * gw a x := mul_le_mul_of_nonneg_right h1 (hgw x).le
          _ = _ := by ring
    have r4 : √(∫ x in Ioi 0, E x * evenExt (cY n u) x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye := by
      refine le_trans (Real.sqrt_le_sqrt ?_) hYe
      refine setIntegral_mono_of_nonneg_of_le' iE (fun x hx => ?_) fun x hx => ?_
      · exact mul_nonneg (mul_nonneg (hEb x hx).1 (sq_nonneg _)) (hgw x).le
      · rw [vE hx, hcY]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k0sq n x (u x)) (hEb x hx).1) (hgw x).le
    have hres := hU lam hlam _ _ _ _ _ _ (GU n) (GV n) p1 p2 q1 q2 p3 q3 p4 p5 q4 q5 p6 q6 r1 r2 Ys Ye r3 r4
    have j1 : IntegrableOn (fun x => (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ioi 0) := by
      refine Integrable.mono' (iG n) ?_ ?_
      · exact ((((((cGU n).pow 2).add ((cGV n).pow 2)).mul cgwc).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have h0 : 0 ≤ GU n x ^ 2 + GV n x ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hgw x).le)]
        refine mul_le_mul_of_nonneg_right ?_ (hgw x).le
        exact le_mul_of_one_le_left h0 (one_le_pow₀ (by linarith))
    have j2 : IntegrableOn (fun x => x ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ioi 0) := by
      refine Integrable.mono' (iG n) ?_ ?_
      · exact ((((((continuousOn_id.pow 2)).mul (((cGU n).pow 2).add ((cGV n).pow 2))).mul cgwc).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have h0 : 0 ≤ GU n x ^ 2 + GV n x ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h0) (hgw x).le)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h0) (hgw x).le
        exact pow_le_pow_left₀ hx0.le (by linarith) 2
    have hD := hres.2.2.2.2.1 j1 j2
    have c1 : ∫ x in Ioi 0, x ^ 2 * (evenExt (cY n u) x ^ 2 + evenExt (cY n v) x ^ 2) * gw a x =
        ∫ x in Ioi 0, x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vE hx, vE hx]
    have c2 : ∫ x in Ioi 0, x ^ 2 * oddExt (cY1 n u u1) x ^ 2 * gw a x =
        ∫ x in Ioi 0, x ^ 2 * cY1 n u u1 x ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vO hx]
    have c3 : ∫ x in Ioi 0, x ^ 2 * oddExt (cY1 n v v1) x ^ 2 * gw a x =
        ∫ x in Ioi 0, x ^ 2 * cY1 n v v1 x ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vO hx]
    have c4 : ∫ x in Ioi 0, (evenExt (cY n u) x ^ 2 + evenExt (cY n v) x ^ 2) * gw a x =
        ∫ x in Ioi 0, (cY n u x ^ 2 + cY n v x ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vE hx, vE hx]
    rw [c1, c2, c3, c4] at hD
    exact hD
  -- the limits
  have ccY : ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → ∀ n, ContinuousOn (cY n y) (Ici 0) := fun hy n => by
    rw [hcY]; exact (ck0 n).continuousOn.mul hy
  have ccY1 : ∀ {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) → ∀ n,
      ContinuousOn (cY1 n y y1) (Ici 0) := fun hy hy1 n => by
    rw [hcY1]; exact ((ck1 n).continuousOn.mul hy).add ((ck0 n).continuousOn.mul hy1)
  have ecY : ∀ (y : ℝ → ℝ) n x, x ≤ R n → cY n y x = y x := fun y n x hx => by
    rw [hcY]; show k0 n x * y x = y x; rw [(in1 n x hx).1, one_mul]
  have ecY1 : ∀ (y y1 : ℝ → ℝ) n x, x ≤ R n → cY1 n y y1 x = y1 x := fun y y1 n x hx => by
    rw [hcY1]; show k1 n x * y x + k0 n x * y1 x = y1 x
    rw [(in1 n x hx).1, (in1 n x hx).2.1]; ring
  have scY : ∀ (y : ℝ → ℝ) n x, cY n y x ^ 2 ≤ y x ^ 2 := fun y n x => by rw [hcY]; exact k0sq n x (y x)
  have scY1 : ∀ (y y1 : ℝ → ℝ) n x, cY1 n y y1 x ^ 2 ≤ 2 * A ^ 2 * y x ^ 2 + 2 * y1 x ^ 2 := fun y y1 n x => by
    rw [hcY1]
    show (k1 n x * y x + k0 n x * y1 x) ^ 2 ≤ _
    have h1 : k1 n x ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((bk1 n x).trans (div_le_self hA0 (hR1 n))) 2
    have h2 : (k1 n x * y x) ^ 2 ≤ A ^ 2 * y x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    nlinarith [sq_nonneg (k1 n x * y x - k0 n x * y1 x), k0sq n x (y1 x)]
  have t1 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x)) := by
    refine tendsto_cut i1 (fun n => ((continuousOn_id.pow 2).mul (((ccY cu n).pow 2).add
      ((ccY cv n).pow 2))).mul cgwc) (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (scY u n x) (scY v n x))
        (sq_nonneg _)) (hgw x).le
    · filter_upwards [hevR x] with n hn
      rw [ecY u n x hn, ecY v n x hn]
  have iW2 : IntegrableOn (fun x => (2 * A ^ 2 + 2) * W x) (Ioi 0) := iW.const_mul _
  have t2 : ∀ {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) →
      (∀ x, y x ^ 2 + y1 x ^ 2 ≤ u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) →
      Tendsto (fun n => ∫ x in Ioi (0 : ℝ), x ^ 2 * cY1 n y y1 x ^ 2 * gw a x) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * y1 x ^ 2 * gw a x)) := by
    intro y y1 hy hy1 hle
    refine tendsto_cut iW2 (fun n => ((continuousOn_id.pow 2).mul ((ccY1 hy hy1 n).pow 2)).mul cgwc)
      (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le), hW]
      have h1 := scY1 y y1 n x
      have h2 : 2 * A ^ 2 * y x ^ 2 + 2 * y1 x ^ 2 ≤ (2 * A ^ 2 + 2) * (y x ^ 2 + y1 x ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (y1 x)), sq_nonneg (y x)]
      have h3 : cY1 n y y1 x ^ 2 ≤ (2 * A ^ 2 + 2) * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hle x) (by positivity)))
      have h4 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
      have h5 := mul_le_mul h4 h3 (sq_nonneg _) (sq_nonneg _)
      calc _ ≤ (1 + x) ^ 2 * ((2 * A ^ 2 + 2) * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2))) * gw a x :=
            mul_le_mul_of_nonneg_right h5 (hgw x).le
        _ = _ := by ring
    · filter_upwards [hevR x] with n hn
      rw [ecY1 y y1 n x hn]
  have t2u := t2 cu cu1 fun x => by nlinarith [sq_nonneg (v x), sq_nonneg (v1 x)]
  have t2v := t2 cv cv1 fun x => by nlinarith [sq_nonneg (u x), sq_nonneg (u1 x)]
  have t3 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x)) := by
    refine tendsto_cut iB cG (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (Gnn n x)]; exact Gbd n x hx
    · filter_upwards [hevR x] with n hn
      obtain ⟨z0, z1, z2⟩ := in1 n x hn
      have e1 : GU n x = gu x := by
        rw [hGU, hcR]
        show k0 n x * gu x + (-(ν * (2 * k1 n x * u1 x + k2 n x * u x)) + a * x * k1 n x * u x) = gu x
        rw [z0, z1, z2]; ring
      have e2 : GV n x = gv x := by
        rw [hGV, hcR]
        show k0 n x * gv x + (-(1 * (2 * k1 n x * v1 x + k2 n x * v x)) + a * x * k1 n x * v x) = gv x
        rw [z0, z1, z2]; ring
      rw [e1, e2]
  have t4 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)) := by
    refine tendsto_cut i0 (fun n => (((ccY cu n).pow 2).add ((ccY cv n).pow 2)).mul cgwc) (fun n x hx => ?_)
      fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (hgw x).le)]
      exact mul_le_mul_of_nonneg_right (add_le_add (scY u n x) (scY v n x)) (hgw x).le
    · filter_upwards [hevR x] with n hn
      rw [ecY u n x hn, ecY v n x hn]
  refine le_of_tendsto_of_tendsto' (t1.sqrt.add (t2u.add t2v).sqrt)
    (((t3.sqrt.add t4.sqrt).add_const _).const_mul _) key

/-! ### The estimate on the domain of the realized operator -/

section Dom

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2

variable {ν β a : ℝ}

/-- The weighted norm squares as integrals. -/
lemma norm_sq_int {g : ℝ → ℂ} (hg : MemLp g 2 (ouMeasure a)) :
    IntegrableOn (fun x => ‖g x‖ ^ 2 * gw a x) (Ioi 0) ∧
      ‖R10.toLpOU a g‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖g x‖ ^ 2 * gw a x := by
  have hi : Integrable (fun x => ‖g x‖ ^ 2) (ouMeasure a) := hg.integrable_norm_pow (by norm_num)
  constructor
  · have h1 : IntegrableOn (fun x => ouW a x * ‖g x‖ ^ 2) (Ioi 0) := by
      unfold ouMeasure at hi
      rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
      refine hi.congr (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]; ring
    exact h1.congr_fun (fun x _ => by dsimp only; rw [ouW_eq_gw]; ring) measurableSet_Ioi
  · rw [FastCol.norm_toLpOU_sq hg, integral_ouMeasure_real]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring

/-- `√(∫F²) ≤ B` from a pointwise bound by an integrable function with integral `≤ B²`. -/
lemma sqrt_int_le {F G : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hG : IntegrableOn G (Ioi 0)) (h0 : ∀ x, 0 < x → 0 ≤ G x)
    (h : ∀ x, 0 < x → F x ≤ G x) (hI : ∫ x in Ioi (0 : ℝ), G x ≤ B ^ 2) :
    √(∫ x in Ioi (0 : ℝ), F x) ≤ B := by
  rw [Real.sqrt_le_left hB]
  exact (setIntegral_mono_of_nonneg_of_le' hG h0 h).trans hI

/-- Integrability from a pointwise bound for functions continuous on `[0, ∞)`. -/
lemma int_dom {F G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) (hF : ContinuousOn F (Ici 0))
    (h : ∀ x, 0 < x → 0 ≤ F x ∧ F x ≤ G x) : IntegrableOn F (Ioi 0) := by
  refine Integrable.mono' hG ((hF.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨h1, h2⟩ := h x hx
  rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2

/-- The norm of `x·h` in terms of the real and imaginary parts of `h`. -/
lemma norm_mul_split {h : ℝ → ℂ} (hc : ContinuousOn h (Ici 0))
    (hm : MemLp (fun x : ℝ => (x : ℂ) * h x) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * h x)‖ ^ 2 = (∫ x in Ioi (0 : ℝ), x ^ 2 * (h x).re ^ 2 * gw a x) +
      ∫ x in Ioi (0 : ℝ), x ^ 2 * (h x).im ^ 2 * gw a x := by
  obtain ⟨hi, hq⟩ := norm_sq_int hm
  have hgw : ∀ x, 0 < gw a x := fun x => gw_pos a x
  have hsq : ∀ x : ℝ, ‖(x : ℂ) * h x‖ ^ 2 * gw a x = x ^ 2 * (h x).re ^ 2 * gw a x + x ^ 2 * (h x).im ^ 2 * gw a x := by
    intro x
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have hcg : ContinuousOn (gw a) (Ici 0) := (continuous_gw a).continuousOn
  have i1 : IntegrableOn (fun x => x ^ 2 * (h x).re ^ 2 * gw a x) (Ioi 0) :=
    int_dom hi (((continuousOn_id.pow 2).mul ((Complex.continuous_re.comp_continuousOn hc).pow 2)).mul hcg)
      fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le, by
        rw [hsq]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le)⟩
  have i2 : IntegrableOn (fun x => x ^ 2 * (h x).im ^ 2 * gw a x) (Ioi 0) :=
    int_dom hi (((continuousOn_id.pow 2).mul ((Complex.continuous_im.comp_continuousOn hc).pow 2)).mul hcg)
      fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le, by
        rw [hsq]; exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le)⟩
  rw [hq, ← integral_add i1 i2]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => hsq x

set_option maxHeartbeats 4000000 in
/-- **The estimate `(uc8:Dbound)` on the domain of `𝓛`**: for `w = (u, v) ∈ D(𝓛)` with `(λ − 𝓛)w = g`, `λ ≥ 0.9a`,
`g` continuous with `(1 + x)g ∈ X²`: `‖x∂_xw‖_{X²}` and `‖xw‖_{X²}` are at most
`N(a)(‖(1 + x)g‖_{X²} + ‖w‖_{X²} + P(Y_s + Y_e))`. -/
theorem dom_dbound_at (D : ProfileCoupledData ν β a) (hν2 : ν < 1) (hEc : Continuous D.prof.E)
    (hFc : Continuous D.prof.F) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → D.prof.F x = D.prof.E x * f x) {K P : ℝ}
    (hU : UC8Energy K a ν D.prof.μ P D.prof.E f) (ha1 : 1 ≤ a) (hK : 0 ≤ K) {lam : ℝ} (hlam : 9 / 10 * a ≤ lam)
    (w : (ouDomain D.ha).prod (ouDomain D.ha)) {g : H2Space a}
    (hw : (lam : ℂ) • (w : H2Space a) - D.linOp w = g) {gu gv : ℝ → ℂ} (cgu : ContinuousOn gu (Ici 0))
    (cgv : ContinuousOn gv (Ici 0)) (hgu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu)
    (hgv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv) (mgu : MemLp (fun x => ((1 + x : ℝ) : ℂ) * gu x) 2 (ouMeasure a))
    (mgv : MemLp (fun x => ((1 + x : ℝ) : ℂ) * gv x) 2 (ouMeasure a)) {Ys Ye : ℝ}
    (hYs : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ K * log P →
      ‖ouRep D.ha (w : H2Space a).1 x‖ + ‖ouRep D.ha (w : H2Space a).2 x‖ ≤ Ys)
    (hYe : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (w : H2Space a).1‖ ≤ a ^ (1 / 4 : ℝ) * Ye)
    {B : ℝ} (hB : B = 16 * (1 + (energyN0 K a + 12 * a ^ (1 / 4 : ℝ))) *
      (‖R10.toLpOU a (fun x => ((1 + x : ℝ) : ℂ) * gu x)‖ + ‖R10.toLpOU a (fun x => ((1 + x : ℝ) : ℂ) * gv x)‖ +
        2 * ‖(w : H2Space a)‖ + P * (Ys + Ye))) :
    ‖dilProd D.ha w‖ ≤ B ∧ MemLp (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space a).1 x) 2 (ouMeasure a) ∧
      MemLp (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space a).2 x) 2 (ouMeasure a) ∧
      ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space a).1 x)‖ ≤ B ∧
      ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space a).2 x)‖ ≤ B := by
  have ha := D.ha
  have hν1 := D.hν1
  have hν0 : 0 < ν := by linarith
  obtain ⟨c1, c2, c3, c4⟩ := BurnRows.coupled_res_classical D.prof ha hν1 hν2 hν0 hEc hFc w (z := (lam : ℂ)) hw
    cgu cgv hgu hgv
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp w.2
  obtain ⟨U1, hU1⟩ : ∃ U1 : ouDomain ha, U1 = ⟨(w : H2Space a).1, p1⟩ := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : ouDomain ha, U2 = ⟨(w : H2Space a).2, p2⟩ := ⟨_, rfl⟩
  have e1 : (U1 : HSpace a) = (w : H2Space a).1 := by rw [hU1]
  have e2 : (U2 : HSpace a) = (w : H2Space a).2 := by rw [hU2]
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep ha (w : H2Space a).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u, u = ouRepD ha (w : H2Space a).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ u, u = ouRep ha (w : H2Space a).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ u, u = ouRepD ha (w : H2Space a).2 := ⟨_, rfl⟩
  simp only [← hu, ← hu', ← hv, ← hv'] at c1 c2 c3 c4
  have o1 := ouRep_domain ha U1
  have o2 := ouRep_domain ha U2
  have s1 := ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)
  have s2 := ouRep_spec ha (mem_formDomain_of_ouDomain ha U2)
  have m1 := (ouRepD_L2 ha U1).1
  have m2 := (ouRepD_L2 ha U2).1
  have x1 := (ouRep_moment_L2 ha U1).1
  have x2 := (ouRep_moment_L2 ha U2).1
  have d1 := dilOp_ae ha U1
  have d2 := dilOp_ae ha U2
  rw [e1, ← hu] at s1 x1
  rw [e2, ← hv] at s2 x2
  rw [e1, ← hu'] at o1 m1 d1
  rw [e2, ← hv'] at o2 m2 d2
  have mu : MemLp u 2 (ouMeasure a) := (memLp_congr_ae s1.2.1).mp (Lp.memLp _)
  have mv : MemLp v 2 (ouMeasure a) := (memLp_congr_ae s2.2.1).mp (Lp.memLp _)
  have dm1 : MemLp (fun x : ℝ => (x : ℂ) * u' x) 2 (ouMeasure a) := (memLp_congr_ae d1).mp (Lp.memLp _)
  have dm2 : MemLp (fun x : ℝ => (x : ℂ) * v' x) 2 (ouMeasure a) := (memLp_congr_ae d2).mp (Lp.memLp _)
  have hgw : ∀ x, 0 < gw a x := fun x => gw_pos a x
  -- the norms
  have nu : ‖R10.toLpOU a u‖ = ‖(w : H2Space a).1‖ := by
    rw [R10.toLpOU_eq_of_memLp mu]; congr 1
    exact Lp.ext (mu.coeFn_toLp.trans s1.2.1.symm)
  have nv : ‖R10.toLpOU a v‖ = ‖(w : H2Space a).2‖ := by
    rw [R10.toLpOU_eq_of_memLp mv]; congr 1
    exact Lp.ext (mv.coeFn_toLp.trans s2.2.1.symm)
  have nd1 : R10.toLpOU a (fun x : ℝ => (x : ℂ) * u' x) = dilOp ha U1 := by
    rw [R10.toLpOU_eq_of_memLp dm1]; exact Lp.ext (dm1.coeFn_toLp.trans d1.symm)
  have nd2 : R10.toLpOU a (fun x : ℝ => (x : ℂ) * v' x) = dilOp ha U2 := by
    rw [R10.toLpOU_eq_of_memLp dm2]; exact Lp.ext (dm2.coeFn_toLp.trans d2.symm)
  obtain ⟨iu, qu⟩ := norm_sq_int mu
  obtain ⟨iv, qv⟩ := norm_sq_int mv
  obtain ⟨iu', -⟩ := norm_sq_int m1
  obtain ⟨iv', -⟩ := norm_sq_int m2
  obtain ⟨ixu, qxu⟩ := norm_sq_int x1
  obtain ⟨ixv, qxv⟩ := norm_sq_int x2
  obtain ⟨idu, qdu⟩ := norm_sq_int dm1
  obtain ⟨idv, qdv⟩ := norm_sq_int dm2
  obtain ⟨igu, qgu⟩ := norm_sq_int mgu
  obtain ⟨igv, qgv⟩ := norm_sq_int mgv
  rw [nu] at qu
  rw [nv] at qv
  -- the fuel norm
  obtain ⟨SE, hSE⟩ : ∃ S : HSpace a, S = (D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (w : H2Space a).1 := ⟨_, rfl⟩
  have hSEae : (SE : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((Real.sqrt (D.prof.E x) : ℝ) : ℂ) * u x := by
    rw [hSE]
    filter_upwards [D.prof.SE.op_ae (w : H2Space a).1, s1.2.1] with x h1 h2
    rw [h1, h2]; rfl
  have mSE : MemLp (fun x => ((Real.sqrt (D.prof.E x) : ℝ) : ℂ) * u x) 2 (ouMeasure a) :=
    (memLp_congr_ae hSEae).mp (Lp.memLp _)
  have nSE : ‖R10.toLpOU a (fun x => ((Real.sqrt (D.prof.E x) : ℝ) : ℂ) * u x)‖ = ‖SE‖ := by
    rw [R10.toLpOU_eq_of_memLp mSE]; congr 1
    exact Lp.ext (mSE.coeFn_toLp.trans hSEae.symm)
  obtain ⟨iSE, qSE⟩ := norm_sq_int mSE
  rw [nSE] at qSE
  rw [← hSE] at hYe
  -- the estimate for the real and the imaginary part
  have hEb : ∀ x, 0 < x → 0 ≤ D.prof.E x ∧ D.prof.E x ≤ D.prof.KE := fun x _ => ⟨D.prof.hE0 x, D.prof.hEb x⟩
  have cgw : ContinuousOn (gw a) (Ici 0) := (continuous_gw a).continuousOn
  have cu := s1.1
  have cv := s2.1
  have cu' := o1.1
  have cv' := o2.1
  have hB2 : 0 ≤ B / 2 ∧ ∀ L : ℂ →L[ℝ] ℝ, (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) → (∀ z, |L z| ≤ ‖z‖) →
      √(∫ x in Ioi 0, x ^ 2 * (L (u x) ^ 2 + L (v x) ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * L (u' x) ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * L (v' x) ^ 2 * gw a x) ≤ B / 2 := by
    have main : ∀ L : ℂ →L[ℝ] ℝ, (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) → (∀ z, |L z| ≤ ‖z‖) →
      √(∫ x in Ioi 0, x ^ 2 * (L (u x) ^ 2 + L (v x) ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * L (u' x) ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * L (v' x) ^ 2 * gw a x) ≤ B / 2 := by
      intro L hL hL1
      have hLs : ∀ z, L z ^ 2 ≤ ‖z‖ ^ 2 := fun z => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL1 z) 2
      have cL : ∀ {h : ℝ → ℂ}, ContinuousOn h (Ici 0) → ContinuousOn (fun x => L (h x)) (Ici 0) := fun hh =>
        L.continuous.comp_continuousOn hh
      obtain ⟨u2, hu2⟩ : ∃ u2 : ℝ → ℝ, u2 = fun x => ν⁻¹ * (a * x * L (u' x) +
        (lam - D.prof.μ + D.prof.E x) * L (u x) + D.prof.F x * L (v x) - L (gu x)) := ⟨_, rfl⟩
      obtain ⟨v2, hv2⟩ : ∃ v2 : ℝ → ℝ, v2 = fun x => a * x * L (v' x) + lam * L (v x) -
        ν⁻¹ * D.prof.E x * L (u x) - ν⁻¹ * D.prof.F x * L (v x) - L (gv x) := ⟨_, rfl⟩
      have cu2 : ContinuousOn u2 (Ici 0) := by
        rw [hu2]
        exact continuousOn_const.mul ((((((continuousOn_const.mul continuousOn_id).mul (cL cu')).add
          ((continuousOn_const.add hEc.continuousOn).mul (cL cu))).add (hFc.continuousOn.mul (cL cv)))).sub
            (cL cgu))
      have cv2 : ContinuousOn v2 (Ici 0) := by
        rw [hv2]
        exact ((((((continuousOn_const.mul continuousOn_id).mul (cL cv')).add (continuousOn_const.mul (cL cv))).sub
          ((continuousOn_const.mul hEc.continuousOn).mul (cL cu))).sub
            ((continuousOn_const.mul hFc.continuousOn).mul (cL cv)))).sub (cL cgv)
      have h := energy_dom_real hU ha1 hν0 hν2.le hEb hEc.continuousOn hlam (u := fun x => L (u x))
        (u1 := fun x => L (u' x)) (u2 := u2) (v := fun x => L (v x)) (v1 := fun x => L (v' x)) (v2 := v2)
        (gu := fun x => L (gu x)) (gv := fun x => L (gv x)) (Ys := Ys) (Ye := Ye)
        (fun x hx => comp_hasDerivAt L (c1 x hx))
        (fun x hx => (comp_hasDerivAt L (c3 x hx)).congr_deriv (by
          have e : (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x + ((lam : ℂ) - (D.prof.μ : ℂ) + (D.prof.E x : ℂ)) * u x +
              (D.prof.F x : ℂ) * v x - gu x) = ((ν⁻¹ : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) * u' x +
              ((lam - D.prof.μ + D.prof.E x : ℝ) : ℂ) * u x + (D.prof.F x : ℂ) * v x - gu x) := by
            push_cast; ring
          rw [e, hL, map_sub, map_add, map_add, hL, hL, hL, hu2]))
        (fun x hx => comp_hasDerivAt L (c2 x hx))
        (fun x hx => (comp_hasDerivAt L (c4 x hx)).congr_deriv (by
          rw [map_sub, map_sub, map_sub, map_add, hL, hL, hL, hL, hv2]))
        (cL cu) (cL cu') cu2 (cL cv) (cL cv') cv2 (cL cgu) (cL cgv)
        (by show L (u' 0) = 0; rw [o1.2.1, map_zero]) (by show L (v' 0) = 0; rw [o2.2.1, map_zero])
        (fun x hx => by
          rw [hu2]; dsimp only
          have h5 : D.prof.F x = D.prof.E x * f x := hf x hx.le
          rw [h5]; field_simp; ring)
        (fun x hx => by
          rw [hv2]; dsimp only
          have h5 : D.prof.F x = D.prof.E x * f x := hf x hx.le
          rw [h5]; ring)
        (int_dom (iu.add iv) ((((cL cu).pow 2).add ((cL cv).pow 2)).mul cgw) fun x _ =>
          ⟨mul_nonneg (by positivity) (hgw x).le, by
            simp only [Pi.add_apply]; rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (add_le_add (hLs _) (hLs _)) (hgw x).le⟩)
        (int_dom (ixu.add ixv) (((continuousOn_id.pow 2).mul (((cL cu).pow 2).add ((cL cv).pow 2))).mul cgw)
          fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le, by
            simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, ← mul_add]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
              (sq_nonneg _)) (hgw x).le⟩)
        (int_dom (iu'.add iv') ((((cL cu').pow 2).add ((cL cv').pow 2)).mul cgw) fun x _ =>
          ⟨mul_nonneg (by positivity) (hgw x).le, by
            simp only [Pi.add_apply]; rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (add_le_add (hLs _) (hLs _)) (hgw x).le⟩)
        (int_dom (idu.add idv) (((continuousOn_id.pow 2).mul (((cL cu').pow 2).add ((cL cv').pow 2))).mul cgw)
          fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le, by
            simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, ← mul_add]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
              (sq_nonneg _)) (hgw x).le⟩)
        (int_dom (igu.add igv) ((((continuousOn_const.add continuousOn_id).pow 2).mul (((cL cgu).pow 2).add
          ((cL cgv).pow 2))).mul cgw)
          fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le, by
            simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, ← mul_add]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
              (sq_nonneg _)) (hgw x).le⟩)
        (fun x hx hx' => (add_le_add (hL1 _) (hL1 _)).trans (by rw [hu, hv]; exact hYs x hx hx'))
        (by
          refine (sqrt_int_le (norm_nonneg SE) iSE (fun x _ => mul_nonneg (sq_nonneg _) (hgw x).le)
            (fun x hx => ?_) (le_of_eq qSE.symm)).trans hYe
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (D.prof.hE0 x)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLs _) (D.prof.hE0 x)) (hgw x).le)
      refine h.trans ?_
      rw [hB]
      have b1 : √(∫ x in Ioi 0, (1 + x) ^ 2 * (L (gu x) ^ 2 + L (gv x) ^ 2) * gw a x) ≤
          ‖R10.toLpOU a (fun x => ((1 + x : ℝ) : ℂ) * gu x)‖ + ‖R10.toLpOU a (fun x => ((1 + x : ℝ) : ℂ) * gv x)‖ := by
        refine sqrt_int_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) (igu.add igv) (fun x _ => ?_)
          (fun x _ => ?_) ?_
        · simp only [Pi.add_apply]
          exact add_nonneg (mul_nonneg (sq_nonneg _) (hgw x).le) (mul_nonneg (sq_nonneg _) (hgw x).le)
        · simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, ← mul_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
              (sq_nonneg _)) (hgw x).le
        · have e : ∫ x in Ioi (0 : ℝ), ((fun x => ‖((1 + x : ℝ) : ℂ) * gu x‖ ^ 2 * gw a x) +
              fun x => ‖((1 + x : ℝ) : ℂ) * gv x‖ ^ 2 * gw a x) x = _ := integral_add igu igv
          rw [e, ← qgu, ← qgv]
          nlinarith [norm_nonneg (R10.toLpOU a (fun x => ((1 + x : ℝ) : ℂ) * gu x)),
            norm_nonneg (R10.toLpOU a (fun x => ((1 + x : ℝ) : ℂ) * gv x))]
      have b2 : √(∫ x in Ioi 0, (L (u x) ^ 2 + L (v x) ^ 2) * gw a x) ≤ 2 * ‖(w : H2Space a)‖ := by
        refine sqrt_int_le (by positivity) (iu.add iv) (fun x _ => ?_) (fun x _ => ?_) ?_
        · simp only [Pi.add_apply]
          exact add_nonneg (mul_nonneg (sq_nonneg _) (hgw x).le) (mul_nonneg (sq_nonneg _) (hgw x).le)
        · simp only [Pi.add_apply]; rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (add_le_add (hLs _) (hLs _)) (hgw x).le
        · have e : ∫ x in Ioi (0 : ℝ), ((fun x => ‖u x‖ ^ 2 * gw a x) + fun x => ‖v x‖ ^ 2 * gw a x) x = _ :=
            integral_add iu iv
          rw [e, ← qu, ← qv]
          have n1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (w : H2Space a)) 2
          have n2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (w : H2Space a)) 2
          nlinarith [sq_nonneg ‖(w : H2Space a)‖]
      have hK0 : 0 ≤ 8 * (1 + (energyN0 K a + 12 * a ^ (1 / 4 : ℝ))) := by
        unfold energyN0
        have : 0 ≤ a ^ (1 / 4 : ℝ) := Real.rpow_nonneg ha.le _
        positivity
      have b3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add b1 b2) (le_refl (P * (Ys + Ye)))) hK0
      refine b3.trans (le_of_eq (by ring))
    exact ⟨(add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (main Complex.reCLM
      (fun r z => Complex.re_ofReal_mul r z) Complex.abs_re_le_norm), main⟩
  obtain ⟨hB0, hm⟩ := hB2
  have hr := hm Complex.reCLM (fun r z => Complex.re_ofReal_mul r z) Complex.abs_re_le_norm
  have hi := hm Complex.imCLM (fun r z => Complex.im_ofReal_mul r z) Complex.abs_im_le_norm
  simp only [Complex.reCLM_apply] at hr
  simp only [Complex.imCLM_apply] at hi
  have inn : ∀ {F : ℝ → ℝ}, 0 ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * F x ^ 2 * gw a x := fun {F} =>
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le
  -- the two square roots
  have hr1 := (Real.sqrt_le_left hB0).mp ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hr)
  have hr2 := (Real.sqrt_le_left hB0).mp ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hr)
  have hi1 := (Real.sqrt_le_left hB0).mp ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hi)
  have hi2 := (Real.sqrt_le_left hB0).mp ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hi)
  -- splitting `∫x²(y² + z²)`
  have spl : ∀ {y z : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn z (Ici 0) →
      (∀ x, y x ^ 2 ≤ ‖u x‖ ^ 2) → (∀ x, z x ^ 2 ≤ ‖v x‖ ^ 2) →
      ∫ x in Ioi (0 : ℝ), x ^ 2 * (y x ^ 2 + z x ^ 2) * gw a x =
        (∫ x in Ioi (0 : ℝ), x ^ 2 * y x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), x ^ 2 * z x ^ 2 * gw a x := by
    intro y z hy hz hyu hzv
    have k1 : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
      int_dom ixu (((continuousOn_id.pow 2).mul (hy.pow 2)).mul cgw) fun x _ =>
        ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le, by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hyu x) (sq_nonneg _)) (hgw x).le⟩
    have k2 : IntegrableOn (fun x => x ^ 2 * z x ^ 2 * gw a x) (Ioi 0) :=
      int_dom ixv (((continuousOn_id.pow 2).mul (hz.pow 2)).mul cgw) fun x _ =>
        ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le, by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hzv x) (sq_nonneg _)) (hgw x).le⟩
    rw [← integral_add k1 k2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have qre : ∀ z : ℂ, z.re ^ 2 ≤ ‖z‖ ^ 2 := fun z => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  have qim : ∀ z : ℂ, z.im ^ 2 ≤ ‖z‖ ^ 2 := fun z => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
  have cre : ∀ {h : ℝ → ℂ}, ContinuousOn h (Ici 0) → ContinuousOn (fun x => (h x).re) (Ici 0) := fun hh =>
    Complex.continuous_re.comp_continuousOn hh
  have cim : ∀ {h : ℝ → ℂ}, ContinuousOn h (Ici 0) → ContinuousOn (fun x => (h x).im) (Ici 0) := fun hh =>
    Complex.continuous_im.comp_continuousOn hh
  rw [spl (cre cu) (cre cv) (fun x => qre _) (fun x => qre _)] at hr1
  rw [spl (cim cu) (cim cv) (fun x => qim _) (fun x => qim _)] at hi1
  have hB' : 0 ≤ B := by linarith
  have fin : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 ≤ (B / 2) ^ 2 + (B / 2) ^ 2 → t ≤ B := fun ht h =>
    le_of_sq_le_sq (by nlinarith [sq_nonneg B]) hB'
  have g1 : ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * u' x)‖ ≤ B := by
    refine fin (norm_nonneg _) ?_
    rw [norm_mul_split cu' dm1]
    exact add_le_add ((le_add_of_nonneg_right (inn (F := fun x => (v' x).re))).trans hr2)
      ((le_add_of_nonneg_right (inn (F := fun x => (v' x).im))).trans hi2)
  have g2 : ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * v' x)‖ ≤ B := by
    refine fin (norm_nonneg _) ?_
    rw [norm_mul_split cv' dm2]
    exact add_le_add ((le_add_of_nonneg_left (inn (F := fun x => (u' x).re))).trans hr2)
      ((le_add_of_nonneg_left (inn (F := fun x => (u' x).im))).trans hi2)
  have g3 : ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * u x)‖ ≤ B := by
    refine fin (norm_nonneg _) ?_
    rw [norm_mul_split cu x1]
    exact add_le_add ((le_add_of_nonneg_right (inn (F := fun x => (v x).re))).trans hr1)
      ((le_add_of_nonneg_right (inn (F := fun x => (v x).im))).trans hi1)
  have g4 : ‖R10.toLpOU a (fun x : ℝ => (x : ℂ) * v x)‖ ≤ B := by
    refine fin (norm_nonneg _) ?_
    rw [norm_mul_split cv x2]
    exact add_le_add ((le_add_of_nonneg_left (inn (F := fun x => (u x).re))).trans hr1)
      ((le_add_of_nonneg_left (inn (F := fun x => (u x).im))).trans hi1)
  refine ⟨?_, by rw [← hu]; exact x1, by rw [← hv]; exact x2, by rw [← hu]; exact g3, by rw [← hv]; exact g4⟩
  have e : dilProd D.ha w = (dilOp ha U1, dilOp ha U2) := by rw [hU1, hU2]; rfl
  rw [e, Prod.norm_def, ← nd1, ← nd2]
  exact max_le g1 g2

end Dom

/-! ### The constructed family -/

section Family

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.FastCol
open ThermoBlowup.CentralCol

set_option maxHeartbeats 2000000 in
/-- **Lemma `uc8:energy` for the constructed family with the maximum scale made explicit.** -/
theorem uc8_energy_pinned {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {M : ℝ} (hM : 150 ≤ M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 2 / 3 ≤ ν → ν < 1 →
      ∃ ξm : ℝ, 0 ≤ ξm ∧ (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) ∧
        UC8Energy M (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) (asmP K K' β ν (mZero K K' β ν) ξm)
          (profE K K' β ν (mZero K K' β ν)) (asmF K K' β ν (mZero K K' β ν)) := by
  obtain ⟨Cq, hCq, β₁, hD⟩ := directHypM_family hF (by linarith : (10 : ℝ) ≤ M)
  obtain ⟨D, hDdef⟩ : ∃ D, D = Cq + 10 ^ 5 + M + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hDdef]; positivity
  have hev : ∀ᶠ x : ℝ in atTop, ‖x ^ 6‖ ≤ (1 / D) * ‖Real.exp (1 / 3 * x)‖ :=
    (isLittleO_pow_exp_pos_mul_atTop 6 (by norm_num : (0 : ℝ) < 1 / 3)).bound (by positivity)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max β₁ (2 * Real.exp A₀ + 2), fun β hβ ν hν1 hν2 => ?_⟩
  have hββ₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβA : 2 * Real.exp A₀ + 2 ≤ β := le_trans (le_max_right _ _) hβ
  have hν0 : 0 < ν := by linarith
  obtain ⟨P, H, ⟨ξm, hξm, hEm⟩, hβP⟩ := hD β hββ₁ ν (by linarith) hν2
  obtain ⟨a, hadef⟩ : ∃ a, a = (mZero K K' β ν).2.2.2.1 := ⟨_, rfl⟩
  rw [← hadef] at H ⊢
  have hP0 : 0 < P := by linarith [P_large H.ha H.hPa.1]
  -- the scale is the maximum scale
  have hEval : ∀ x, 0 ≤ x → profE K K' β ν (mZero K K' β ν) x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) := by
    intro x hx; unfold profE; rw [max_eq_left hx]
  have hmax : ∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm := by
    intro ξ hξ
    have h1 := (H.hE ξ hξ).2
    rw [← hEm, hEval ξ hξ, hEval ξm hξm] at h1
    exact Real.exp_le_exp.mp h1
  have hPm : asmP K K' β ν (mZero K K' β ν) ξm = P := by
    unfold asmP
    have h1 : 2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν = P ^ 2 := by
      rw [← hEval ξm hξm, hEm]; field_simp
    rw [h1, Real.sqrt_sq hP0.le]
  refine ⟨ξm, hξm, hmax, ?_⟩
  rw [hPm]
  -- `a ≥ A₀`
  have hlogPa : Real.log P ≤ a := by
    have := Real.log_le_log hP0 H.hPa.2
    rwa [Real.log_exp] at this
  have haA : A₀ ≤ a := by
    have h1 : Real.exp A₀ ≤ β * ν := by nlinarith [Real.exp_pos A₀]
    have h2 : Real.exp A₀ ≤ P := h1.trans hβP
    have h3 := Real.log_le_log (Real.exp_pos A₀) h2
    rw [Real.log_exp] at h3
    linarith
  obtain ⟨hA, ha1⟩ := hA₀ a haA
  have ha0 : 0 ≤ a := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at hA
  have hDa : D * a ^ 6 ≤ Real.exp (a / 3) := by
    have h := mul_le_mul_of_nonneg_left hA hD0.le
    have e : D * (1 / D * Real.exp (1 / 3 * a)) = Real.exp (1 / 3 * a) := by field_simp
    rw [e] at h
    rw [show a / 3 = 1 / 3 * a by ring]
    exact h
  have hPe := H.hPa.1
  have ha6 : 0 ≤ a ^ 6 := by positivity
  have hCqP : Cq * a ^ 6 ≤ P := by
    have : Cq * a ^ 6 ≤ D * a ^ 6 := mul_le_mul_of_nonneg_right (by rw [hDdef]; linarith) ha6
    linarith
  have hPbig : 10 ^ 5 * a ^ 6 ≤ P := by
    have : 10 ^ 5 * a ^ 6 ≤ D * a ^ 6 := mul_le_mul_of_nonneg_right (by rw [hDdef]; linarith) ha6
    linarith
  have hPa2 : a * (M * Real.log P + 1) ≤ P := by
    have h1 : a * (M * Real.log P + 1) ≤ a * (M * a + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha0
    have h2 : a * (M * a + 1) ≤ (M + 1) * a ^ 6 := by
      have h3 : a ≤ a ^ 2 := by nlinarith
      have h4 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
      nlinarith
    have h5 : (M + 1) * a ^ 6 ≤ D * a ^ 6 := mul_le_mul_of_nonneg_right (by rw [hDdef]; linarith) ha6
    linarith
  exact uc8Energy_of_hyp H hM hν1 hCqP hPa2 hPbig

end Family

end ThermoBlowup.EnergyDom
