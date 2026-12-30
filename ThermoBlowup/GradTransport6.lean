/-
Copyright (c) 2026. All rights reserved.

# Track G, File 6: Polynomial approximation, `C¹` interval extensions, and Theorem `coldgradv5:theorem`

This file completes Track G by lifting the smooth-coefficient bounds of `GradTransport5.lean`
to the full hypotheses of Theorem `coldgradv5:theorem` (paper lines 21285–21470), where `A, ε`
are only continuous, `a, ζ, H, F` are only `C¹` on `[s₀, s₁]` (no derivatives of `A, ε, G`, no
corner compatibility), and `s₀ ≤ s₁`:

1. **`poly_contDiff` & `linearExt_contDiff`**:
   Every real polynomial is `C²` (and its antiderivative is `C²`), and any `ContDiffOn ℝ 1`
   function on `[s₀, s₁]` (`s₀ < s₁`) extends to a global `ContDiff ℝ 1` function agreeing
   with the function and its `derivWithin _ (Icc s₀ s₁)` on `[s₀, s₁]`.
2. **`exists_gradTransport_threshold` & `threshold_slow_bounds`**:
   Universal threshold `a₀(d, k, γ, M) ≥ 2` chosen before any interval, coefficients, or field,
   implying all concrete slow-parameter inequalities of `GradTransport5.lean` with a factor-of-2
   headroom for polynomial approximation.
3. **`coldgradv5_sup_core` & `coldgradv5_L1_core`**:
   Weierstrass polynomial approximation of `A, ε` and `derivWithin ζ (Icc s₀ s₁)` with strictly
   interior `1/4 ≤ ζ_n < ζ ≤ 2`, shifting `H, F` by `ε_1 ↓ 0`, and applying
   `coldgradv5_sup_smooth` / `coldgradv5_L1_smooth`.
4. **Headline deliverables**:
   * `coldgradv5_sup`: weighted `L^∞` gradient transport (`TRACK_G_gradient_transport.md`).
   * `coldgradv5_L1`: weighted `L¹` gradient transport (`TRACK_G_gradient_transport.md`).
   * `coldgradv5_theorem_proved : ThermoBlowup.Dyn.coldgradv5_theorem_statement'`: exact match to
     Track ES's repaired headline statement in `ThermoBlowup/DynStmtR2.lean`.
-/
import ThermoBlowup.GradTransport5
import ThermoBlowup.DynStmtR2
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.GradTransport

/-! ### 1. Polynomial regularity and `C¹` linear extension from `Icc s₀ s₁` -/

/-- Every real polynomial evaluation `x ↦ Polynomial.eval x p` is `C²`. -/
lemma poly_contDiff (p : Polynomial ℝ) : ContDiff ℝ 2 (fun x => Polynomial.eval x p) := by
  have heq : (fun x => Polynomial.eval x p) = fun x => ∑ i ∈ p.support, p.coeff i * x ^ i := by
    ext x; exact Polynomial.eval_eq_sum
  rw [heq]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

/-- The antiderivative `t ↦ c + ∫ r in s₀..t, Polynomial.eval r p` is `C²` with derivative `p.eval`. -/
lemma poly_antideriv_contDiff (p : Polynomial ℝ) (s₀ c : ℝ) :
    ContDiff ℝ 2 (fun t => c + ∫ r in s₀..t, Polynomial.eval r p) ∧
    ∀ t, deriv (fun u => c + ∫ r in s₀..u, Polynomial.eval r p) t = Polynomial.eval t p := by
  have hpc : Continuous (fun r => Polynomial.eval r p) := (poly_contDiff p).continuous
  have hd : ∀ t, HasDerivAt (fun u => c + ∫ r in s₀..u, Polynomial.eval r p) (Polynomial.eval t p) t :=
    fun t => by
      have h := (hpc.integral_hasStrictDerivAt s₀ t).hasDerivAt.const_add c
      simpa using h
  have hderiv : deriv (fun u => c + ∫ r in s₀..u, Polynomial.eval r p) = fun t => Polynomial.eval t p :=
    funext fun t => (hd t).deriv
  have hcd : ContDiff ℝ 2 (fun t => c + ∫ r in s₀..t, Polynomial.eval r p) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, fun h => by simp at h, ?_⟩
    rw [hderiv]
    exact (poly_contDiff p).of_le (by norm_num)
  exact ⟨hcd, fun t => congrFun hderiv t⟩

/-- Global `C¹` affine extension of a function `f` with derivative `f'` outside `[s₀, s₁]`. -/
noncomputable def linearExt (s₀ s₁ : ℝ) (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < s₀ then f s₀ + f' s₀ * (t - s₀)
  else if t ≤ s₁ then f t
  else f s₁ + f' s₁ * (t - s₁)

/-- `linearExt` agrees with `f` on `[s₀, s₁]`. -/
lemma linearExt_eq_on {s₀ s₁ : ℝ} {f f' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    linearExt s₀ s₁ f f' t = f t := by
  have hnot : ¬(t < s₀) := not_lt.mpr ht.1
  simp only [linearExt, hnot, ht.2, ↓reduceIte]

/-- A `ContDiffOn ℝ 1` function on `[s₀, s₁]` (`s₀ < s₁`) extends to a global `ContDiff ℝ 1`
function agreeing with `f` and `derivWithin f (Icc s₀ s₁)` on `[s₀, s₁]`. -/
lemma linearExt_contDiff {s₀ s₁ : ℝ} {f : ℝ → ℝ} (hs : s₀ < s₁)
    (hf : ContDiffOn ℝ 1 f (Icc s₀ s₁)) :
    let f' := derivWithin f (Icc s₀ s₁)
    let g := linearExt s₀ s₁ f f'
    ContDiff ℝ 1 g ∧
    (∀ t ∈ Icc s₀ s₁, g t = f t) ∧
    (∀ t ∈ Icc s₀ s₁, deriv g t = f' t) := by
  intro f' g
  have huniq : UniqueDiffOn ℝ (Icc s₀ s₁) := uniqueDiffOn_Icc hs
  have hf'c : ContinuousOn f' (Icc s₀ s₁) :=
    (hf.derivWithin huniq (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hfd : ∀ t ∈ Icc s₀ s₁, HasDerivWithinAt f (f' t) (Icc s₀ s₁) t := fun t ht =>
    (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hgd : ∀ t, HasDerivAt g (f' (clampIcc s₀ s₁ t)) t := by
    intro t
    rcases lt_trichotomy t s₀ with hlt0 | h0 | hgt0
    · have hcl : clampIcc s₀ s₁ t = s₀ := by
        unfold clampIcc; rw [min_eq_left (by linarith), max_eq_left hlt0.le]
      rw [hcl]
      have haff : HasDerivAt (fun r => f s₀ + f' s₀ * (r - s₀)) (f' s₀) t := by
        have h := (((hasDerivAt_id' t).sub_const s₀).const_mul (f' s₀)).const_add (f s₀)
        refine h.congr_deriv ?_; ring
      exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun r hr => by
        have hr' : r < s₀ := hr
        simp only [g, linearExt, hr', ↓reduceIte])
    · rw [h0]
      have hcl : clampIcc s₀ s₁ s₀ = s₀ := clampIcc_eq_self (left_mem_Icc.mpr hs.le)
      rw [hcl]
      have hleft : HasDerivWithinAt g (f' s₀) (Iic s₀) s₀ := by
        have haff : HasDerivWithinAt (fun r => f s₀ + f' s₀ * (r - s₀)) (f' s₀) (Iic s₀) s₀ := by
          have h := ((((hasDerivAt_id' s₀).sub_const s₀).const_mul (f' s₀)).const_add (f s₀)).hasDerivWithinAt
            (s := Iic s₀)
          refine h.congr_deriv ?_; ring
        refine haff.congr (fun r hr => ?_) (by simp [g, linearExt, hs.le])
        have hr' : r ≤ s₀ := hr
        rcases hr'.eq_or_lt with rfl | hlt
        · simp [g, linearExt, hs.le]
        · simp only [g, linearExt, hlt, ↓reduceIte]
      have hright : HasDerivWithinAt g (f' s₀) (Ici s₀) s₀ := by
        have h1 : HasDerivWithinAt f (f' s₀) (Ici s₀) s₀ :=
          (hfd s₀ (left_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs)
        refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhdsGE hs) fun r hr =>
          linearExt_eq_on hr) (linearExt_eq_on (left_mem_Icc.mpr hs.le))
      rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic s₀ ∪ Ici s₀ from Iic_union_Ici.symm]
      exact hleft.union hright
    · rcases lt_trichotomy t s₁ with hlt1 | h1 | hgt1
      · have hcl : clampIcc s₀ s₁ t = t := clampIcc_eq_self ⟨hgt0.le, hlt1.le⟩
        rw [hcl]
        have h1 : HasDerivAt f (f' t) t := (hfd t ⟨hgt0.le, hlt1.le⟩).hasDerivAt (Icc_mem_nhds hgt0 hlt1)
        exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun r hr =>
          linearExt_eq_on (Ioo_subset_Icc_self hr))
      · rw [h1]
        have hcl : clampIcc s₀ s₁ s₁ = s₁ := clampIcc_eq_self (right_mem_Icc.mpr hs.le)
        rw [hcl]
        have hleft : HasDerivWithinAt g (f' s₁) (Iic s₁) s₁ := by
          have h1 : HasDerivWithinAt f (f' s₁) (Iic s₁) s₁ :=
            (hfd s₁ (right_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hs)
          refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhdsLE hs) fun r hr =>
            linearExt_eq_on hr) (linearExt_eq_on (right_mem_Icc.mpr hs.le))
        have hright : HasDerivWithinAt g (f' s₁) (Ici s₁) s₁ := by
          have haff : HasDerivWithinAt (fun r => f s₁ + f' s₁ * (r - s₁)) (f' s₁) (Ici s₁) s₁ := by
            have h := ((((hasDerivAt_id' s₁).sub_const s₁).const_mul (f' s₁)).const_add (f s₁)).hasDerivWithinAt
              (s := Ici s₁)
            refine h.congr_deriv ?_; ring
          refine haff.congr (fun r hr => ?_) (by simp [g, linearExt, not_lt.mpr hs.le])
          have hr' : s₁ ≤ r := hr
          rcases hr'.eq_or_lt with rfl | hgt
          · simp [g, linearExt, not_lt.mpr hs.le]
          · have h1 : ¬(r < s₀) := by linarith
            have h2 : ¬(r ≤ s₁) := not_le.mpr hgt
            simp only [g, linearExt, h1, h2, ↓reduceIte]
        rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic s₁ ∪ Ici s₁ from Iic_union_Ici.symm]
        exact hleft.union hright
      · have hcl : clampIcc s₀ s₁ t = s₁ := by
          unfold clampIcc; rw [min_eq_right hgt1.le, max_eq_right hs.le]
        rw [hcl]
        have haff : HasDerivAt (fun r => f s₁ + f' s₁ * (r - s₁)) (f' s₁) t := by
          have h := (((hasDerivAt_id' t).sub_const s₁).const_mul (f' s₁)).const_add (f s₁)
          refine h.congr_deriv ?_; ring
        exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun r hr => by
          have hr' : s₁ < r := hr
          have h1 : ¬(r < s₀) := by linarith
          have h2 : ¬(r ≤ s₁) := not_le.mpr hr'
          simp only [g, linearExt, h1, h2, ↓reduceIte])
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hgd t).differentiableAt, ?_⟩
    rw [show deriv g = fun t => f' (clampIcc s₀ s₁ t) from funext fun t => (hgd t).deriv]
    exact hf'c.comp_continuous (clampIcc_continuous s₀ s₁) (clampIcc_mem hs.le)
  exact ⟨hg_cd, fun t ht => linearExt_eq_on ht, fun t ht => by rw [(hgd t).deriv, clampIcc_eq_self ht]⟩

/-- Fundamental theorem of calculus for `ContDiffOn ℝ 1 f (Icc s₀ s₁)` (`s₀ < s₁`). -/
lemma ftc_contDiffOn_Icc {s₀ s₁ t : ℝ} {f : ℝ → ℝ} (hs : s₀ < s₁)
    (hf : ContDiffOn ℝ 1 f (Icc s₀ s₁)) (ht : t ∈ Icc s₀ s₁) :
    (∫ r in s₀..t, derivWithin f (Icc s₀ s₁) r) = f t - f s₀ := by
  have hfc : ContinuousOn f (Icc s₀ t) := hf.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)
  have hf'c : ContinuousOn (derivWithin f (Icc s₀ s₁)) (Icc s₀ s₁) :=
    (hf.derivWithin (uniqueDiffOn_Icc hs) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hfc (fun r hr => ?_)
    ((hf'c.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
  have hrI : r ∈ Ioo s₀ s₁ := ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩
  exact ((hf.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hrI)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hrI.1 hrI.2)

/-! ### 2. Universal threshold `a₀(d, k, γ, M)` -/

/-- Universal threshold `a₀(d, k, γ, M) ≥ 2` giving factor-of-2 slowness margin for all
concrete hypotheses of `coldgradv5_sup_smooth` and `coldgradv5_L1_smooth`. -/
lemma exists_gradTransport_threshold {d k γ M : ℝ} (hd : 0 < d) (hdk : d ≤ k) (hγ : 0 < γ) :
    ∃ a₀ : ℝ, 2 ≤ a₀ ∧ ∀ a ≥ a₀,
      2 * max (6 / k + 1) (6 + 14 / d) * a ^ 2 * (a ^ M * Real.exp (-(γ * a))) ≤
        min (1 / 4) (min (d / (2 * k)) (1 / 2)) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hδ : 0 < min (1 / 4 : ℝ) (min (d / (2 * k)) (1 / 2)) :=
    lt_min (by norm_num) (lt_min (by positivity) (by norm_num))
  obtain ⟨a₀, ha₀, hbd⟩ := exists_rpow_shift_exp_le (γ := γ) (M := M) (p := 2)
    (K := 2 * max (6 / k + 1) (6 + 14 / d)) (δ := min (1 / 4) (min (d / (2 * k)) (1 / 2))) hγ hδ
  refine ⟨a₀, ha₀, fun a ha => ?_⟩
  have h1 := hbd a ha
  rwa [Real.rpow_two] at h1

/-- Concrete slow-parameter inequalities deduced from the factor-of-2 slowness bound above `a₀`. -/
lemma threshold_slow_bounds {d k γ M a A ε a' ζ' Hlog Flog : ℝ}
    (hd : 0 < d) (hdk : d ≤ k) (ha2 : 2 ≤ a)
    (hthresh : 2 * max (6 / k + 1) (6 + 14 / d) * a ^ 2 * (a ^ M * Real.exp (-(γ * a))) ≤
      min (1 / 4) (min (d / (2 * k)) (1 / 2)))
    (hslow1 : |A - a| + |ε| + |a'| + |ζ'| ≤ 2 * (a ^ M * Real.exp (-(γ * a))))
    (hslow2 : |Hlog| + |Flog| ≤ 2 * (a ^ M * Real.exp (-(γ * a)))) :
    |a'| ≤ 1 / 4 ∧ |ζ'| ≤ 1 / 4 ∧ |A - a| ≤ 1 / 2 ∧ |ε| ≤ 1 / 2 ∧
    (|A - a| + |ε| + |a'|) * (4 * a / k + 2 / k + 1) ≤ d * a / (2 * k) ∧
    |a' / a| ≤ (d / (2 * k)) * a ∧
    |Flog| ≤ (d / (4 * k)) * a ∧
    1 / (2 * a) ≤ A - (a - a⁻¹) ∧
    |Hlog| + |ε| + (12 / d) * |a'| + (2 * a / d + 4) * |ζ'| ≤ 1 / (2 * a) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hapos : 0 < a := by linarith
  set e : ℝ := a ^ M * Real.exp (-(γ * a))
  have he_nn : 0 ≤ e := mul_nonneg (Real.rpow_nonneg hapos.le M) (Real.exp_pos _).le
  set Kmax : ℝ := max (6 / k + 1) (6 + 14 / d)
  have hK1 : 6 / k + 1 ≤ Kmax := le_max_left _ _
  have hK2 : 6 + 14 / d ≤ Kmax := le_max_right _ _
  have hKge1 : 1 ≤ Kmax := le_trans (by linarith [div_pos (show (0 : ℝ) < 6 by norm_num) hk]) hK1
  have ha2_ge : 1 ≤ a ^ 2 := by
    rw [sq]; exact one_le_mul_of_one_le_of_one_le (by linarith [ha2]) (by linarith [ha2])
  have ha_le_sq : a ≤ a ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right hapos.le (by linarith [ha2])
  have h2e_le : 2 * e ≤ min (1 / 4) (min (d / (2 * k)) (1 / 2)) := by
    have h1 : 2 * e ≤ 2 * Kmax * a ^ 2 * e := by
      have hm : 1 ≤ Kmax * a ^ 2 := one_le_mul_of_one_le_of_one_le hKge1 ha2_ge
      have h2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * e)
      linarith only [h2]
    exact h1.trans hthresh
  have h2e_q : 2 * e ≤ 1 / 4 := h2e_le.trans (min_le_left _ _)
  have h2e_dk : 2 * e ≤ d / (2 * k) := h2e_le.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have h1a : |a'| ≤ 1 / 4 := by linarith only [hslow1, h2e_q, abs_nonneg (A - a), abs_nonneg ε, abs_nonneg ζ']
  have h1ζ : |ζ'| ≤ 1 / 4 := by linarith only [hslow1, h2e_q, abs_nonneg (A - a), abs_nonneg ε, abs_nonneg a']
  have h1A : |A - a| ≤ 1 / 2 := by linarith only [hslow1, h2e_q, abs_nonneg ε, abs_nonneg a', abs_nonneg ζ']
  have h1ε : |ε| ≤ 1 / 2 := by linarith only [hslow1, h2e_q, abs_nonneg (A - a), abs_nonneg a', abs_nonneg ζ']
  have hcoef : (|A - a| + |ε| + |a'|) * (4 * a / k + 2 / k + 1) ≤ d * a / (2 * k) := by
    have hsum : |A - a| + |ε| + |a'| ≤ 2 * e := by linarith only [hslow1, abs_nonneg ζ']
    have hfac : 4 * a / k + 2 / k + 1 ≤ (6 / k + 1) * a := by
      have h2k : 2 / k ≤ 2 / k * a := le_mul_of_one_le_right (by positivity) (by linarith [ha2])
      have h1_le : 1 ≤ a := by linarith [ha2]
      have heq : (6 / k + 1) * a = 4 * a / k + 2 / k * a + a := by ring
      linarith only [h2k, h1_le, heq]
    have hstep : 2 * e * (6 / k + 1) ≤ d / (2 * k) := by
      have hka : (6 / k + 1) ≤ Kmax * a ^ 2 := by
        simpa [mul_one] using mul_le_mul hK1 ha2_ge zero_le_one (by positivity)
      have hle : 2 * e * (6 / k + 1) ≤ 2 * Kmax * a ^ 2 * e := by
        have := mul_le_mul_of_nonneg_left hka (by positivity : 0 ≤ 2 * e)
        linarith only [this]
      exact hle.trans (hthresh.trans (le_trans (min_le_right _ _) (min_le_left _ _)))
    calc (|A - a| + |ε| + |a'|) * (4 * a / k + 2 / k + 1)
        ≤ (2 * e) * ((6 / k + 1) * a) := mul_le_mul hsum hfac (by positivity) (by positivity)
      _ = (2 * e * (6 / k + 1)) * a := by ring
      _ ≤ (d / (2 * k)) * a := mul_le_mul_of_nonneg_right hstep hapos.le
      _ = d * a / (2 * k) := by ring
  have halog : |a' / a| ≤ (d / (2 * k)) * a := by
    rw [abs_div, abs_of_pos hapos]
    have h1 : |a'| / a ≤ |a'| := div_le_self (abs_nonneg _) (by linarith [ha2])
    have h2 : |a'| ≤ d / (2 * k) := by linarith only [hslow1, h2e_dk, abs_nonneg (A - a), abs_nonneg ε, abs_nonneg ζ']
    have h3 : d / (2 * k) ≤ (d / (2 * k)) * a := le_mul_of_one_le_right (by positivity) (by linarith [ha2])
    linarith only [h1, h2, h3]
  have hFlog : |Flog| ≤ (d / (4 * k)) * a := by
    have h1 : |Flog| ≤ 2 * e := by linarith only [hslow2, abs_nonneg Hlog]
    have h2 : d / (2 * k) ≤ (d / (4 * k)) * a := by
      have hfrac : d / (2 * k) = (d / (4 * k)) * 2 := by ring
      rw [hfrac]
      exact mul_le_mul_of_nonneg_left ha2 (by positivity)
    linarith only [h1, h2e_dk, h2]
  have hAα : 1 / (2 * a) ≤ A - (a - a⁻¹) := by
    have h2ea : 2 * e * a ≤ 1 / 2 := by
      have hka : a ≤ Kmax * a ^ 2 := ha_le_sq.trans (le_mul_of_one_le_left (sq_nonneg a) hKge1)
      have h1 : 2 * e * a ≤ 2 * Kmax * a ^ 2 * e := by
        have := mul_le_mul_of_nonneg_left hka (by positivity : 0 ≤ 2 * e)
        linarith only [this]
      exact h1.trans (hthresh.trans (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h2e_inv : 2 * e ≤ 1 / (2 * a) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * a)]; linarith only [h2ea]
    have hAa_le : |A - a| ≤ 1 / (2 * a) := by linarith only [hslow1, h2e_inv, abs_nonneg ε, abs_nonneg a', abs_nonneg ζ']
    have h1 := (abs_le.mp hAa_le).1
    have hinv_eq : a⁻¹ - 1 / (2 * a) = 1 / (2 * a) := by field_simp; ring
    linarith only [h1, hinv_eq]
  have herr : |Hlog| + |ε| + (12 / d) * |a'| + (2 * a / d + 4) * |ζ'| ≤ 1 / (2 * a) := by
    have hH_le : |Hlog| ≤ 2 * e := by linarith only [hslow2, abs_nonneg Flog]
    have hεaζ : |ε| + |a'| + |ζ'| ≤ 2 * e := by linarith only [hslow1, abs_nonneg (A - a)]
    have hc1 : (1 : ℝ) ≤ (5 + 14 / d) * a := by
      have h5 : (1 : ℝ) ≤ 5 + 14 / d := by linarith [div_pos (show (0 : ℝ) < 14 by norm_num) hd]
      exact one_le_mul_of_one_le_of_one_le h5 (by linarith [ha2])
    have hc2 : 12 / d ≤ (5 + 14 / d) * a := by
      have h1 : 12 / d ≤ 5 + 14 / d := by
        have : 12 / d ≤ 14 / d := div_le_div_of_nonneg_right (by norm_num) hd.le
        linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [ha2]))
    have hc3 : 2 * a / d + 4 ≤ (5 + 14 / d) * a := by
      have h1 : 2 * a / d ≤ (14 / d) * a := by
        have heq : 2 * a / d = (2 / d) * a := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hd.le) hapos.le
      have h2 : (4 : ℝ) ≤ 5 * a := by linarith [ha2]
      have h3 : (5 + 14 / d) * a = 5 * a + (14 / d) * a := by ring
      linarith only [h1, h2, h3]
    have hsum1 : |ε| + (12 / d) * |a'| + (2 * a / d + 4) * |ζ'| ≤ (5 + 14 / d) * a * (2 * e) := by
      calc |ε| + (12 / d) * |a'| + (2 * a / d + 4) * |ζ'|
          ≤ (5 + 14 / d) * a * |ε| + (5 + 14 / d) * a * |a'| + (5 + 14 / d) * a * |ζ'| := by
            have h1 := mul_le_mul_of_nonneg_right hc1 (abs_nonneg ε)
            have h2 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg a')
            have h3 := mul_le_mul_of_nonneg_right hc3 (abs_nonneg ζ')
            linarith only [h1, h2, h3]
        _ = (5 + 14 / d) * a * (|ε| + |a'| + |ζ'|) := by ring
        _ ≤ (5 + 14 / d) * a * (2 * e) := mul_le_mul_of_nonneg_left hεaζ (by positivity)
    have hH2 : |Hlog| ≤ a * (2 * e) :=
      hH_le.trans (le_mul_of_one_le_left (by positivity) (by linarith [ha2]))
    have htot : |Hlog| + |ε| + (12 / d) * |a'| + (2 * a / d + 4) * |ζ'| ≤
        (6 + 14 / d) * a * (2 * e) := by
      have hring : a * (2 * e) + (5 + 14 / d) * a * (2 * e) = (6 + 14 / d) * a * (2 * e) := by ring
      linarith only [hH2, hsum1, hring]
    have hbd : (6 + 14 / d) * a * (2 * e) ≤ 1 / (2 * a) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * a)]
      have h1 : (6 + 14 / d) * a * (2 * e) * (2 * a) = 2 * (2 * (6 + 14 / d) * a ^ 2 * e) := by ring
      have h2 : 2 * (6 + 14 / d) * a ^ 2 * e ≤ 2 * Kmax * a ^ 2 * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK2 two_pos.le) (sq_nonneg a)) he_nn
      have h3 : 2 * Kmax * a ^ 2 * e ≤ 1 / 2 :=
        hthresh.trans (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith only [h1, h2, h3]
    exact htot.trans hbd
  exact ⟨h1a, h1ζ, h1A, h1ε, hcoef, halog, hFlog, hAα, herr⟩

/-! ### 3. Weierstrass polynomial approximation cores (`s₀ < s₁`, `ContDiffOn ℝ 1`) -/

/-- Compactness of the closed moving region `Ω = {(t, x) : t ∈ [s₀, s₁], x ∈ [0, ζ t]}`. -/
private lemma isCompact_moving_region {s₀ s₁ : ℝ} {ζ : ℝ → ℝ}
    (hζc : ContinuousOn ζ (Icc s₀ s₁)) (hζpos : ∀ t ∈ Icc s₀ s₁, 0 < ζ t) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} := by
  have heq : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} =
      (fun q : ℝ × ℝ => (q.1, ζ q.1 * q.2)) '' (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨t, x⟩
    simp only [mem_ofPred_eq, mem_image, mem_prod, Prod.mk.injEq]
    constructor
    · rintro ⟨ht, hx0, hxζ⟩
      refine ⟨(t, x / ζ t), ⟨ht, div_nonneg hx0 (hζpos t ht).le, (div_le_one (hζpos t ht)).mpr hxζ⟩,
        rfl, mul_div_cancel₀ x (hζpos t ht).ne'⟩
    · rintro ⟨⟨r, y⟩, ⟨hr, hy0, hy1⟩, rfl, rfl⟩
      exact ⟨hr, mul_nonneg (hζpos r hr).le hy0, by nlinarith [hζpos r hr]⟩
  rw [heq]
  have hfst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) := continuousOn_fst
  have hmap : ContinuousOn (fun q : ℝ × ℝ => (q.1, ζ q.1 * q.2)) (Icc s₀ s₁ ×ˢ Icc 0 1) :=
    hfst.prodMk ((hζc.comp hfst (fun _ hq => hq.1)).mul continuousOn_snd)
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hmap

/-- **Weierstrass approximation core for `r = ∞`** (`s₀ < s₁`, `ContDiffOn ℝ 1` on `Icc s₀ s₁`). -/
theorem coldgradv5_sup_core {d k γ M a₀ s₀ s₁ S₀ : ℝ} {a ζ A ε H F : ℝ → ℝ}
    {z G : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hd : 0 < d) (hdk : d ≤ k) (hs01 : s₀ < s₁)
    (ha₀2 : 2 ≤ a₀)
    (hthresh : ∀ r ≥ a₀,
      2 * max (6 / k + 1) (6 + 14 / d) * r ^ 2 * (r ^ M * Real.exp (-(γ * r))) ≤
        min (1 / 4) (min (d / (2 * k)) (1 / 2)))
    (hU : IsOpen U) (hsub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U)
    (hz : ContDiffOn ℝ 3 (Function.uncurry z) U)
    (ha : ContDiffOn ℝ 1 a (Icc s₀ s₁)) (hζ : ContDiffOn ℝ 1 ζ (Icc s₀ s₁))
    (hH : ContDiffOn ℝ 1 H (Icc s₀ s₁)) (hF : ContDiffOn ℝ 1 F (Icc s₀ s₁))
    (hA : ContinuousOn A (Icc s₀ s₁)) (hε : ContinuousOn ε (Icc s₀ s₁))
    (hdom : ∀ t ∈ Icc s₀ s₁, a₀ ≤ a t ∧ 1 / 2 ≤ ζ t ∧ ζ t ≤ 2 ∧ 0 < H t ∧ 0 < F t)
    (hslow1 : ∀ t ∈ Icc s₀ s₁,
      |A t - a t| + |ε t| + |derivWithin a (Icc s₀ s₁) t| + |derivWithin ζ (Icc s₀ s₁) t| ≤
        (a t) ^ M * Real.exp (-(γ * a t)))
    (hslow2 : ∀ t ∈ Icc s₀ s₁,
      |derivWithin H (Icc s₀ s₁) t / H t| + |derivWithin F (Icc s₀ s₁) t / F t| ≤
        (a t) ^ M * Real.exp (-(γ * a t)))
    (hG : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x)
    (hw0 : ∀ t ∈ Icc s₀ s₁, deriv (z t) 0 = 0)
    (hwζ : ∀ t ∈ Icc s₀ s₁, |deriv (z t) (ζ t)| ≤ H t)
    (hGbd : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t), coldWeight a k t x * |G t x| ≤ F t)
    (hS₀ : ∀ y ∈ Icc 0 (ζ s₀), coldWeight a k s₀ y * |deriv (z s₀) y| ≤ S₀) :
    ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
      coldWeight a k s x * |deriv (z s) x| ≤
        smoothSupConst d k * a s * (F s + H s * coldWeight a k s (ζ s)) +
        smoothSupConst d k * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  set C := smoothSupConst d k
  have hC1 : 1 ≤ C := smoothSupConst_ge_one d k
  have hζpos : ∀ t ∈ Icc s₀ s₁, 0 < ζ t := fun t ht => by linarith [(hdom t ht).2.1]
  have ha2_all : ∀ t ∈ Icc s₀ s₁, 2 ≤ a t := fun t ht => le_trans ha₀2 (hdom t ht).1
  have hS₀nn : 0 ≤ S₀ := by
    have h0 := hS₀ 0 ⟨le_rfl, (hζpos s₀ (left_mem_Icc.mpr hs01.le)).le⟩
    exact le_trans (mul_nonneg (coldWeight_pos a k s₀ 0).le (abs_nonneg _)) h0
  obtain ⟨_, hzx_c, _, _, _, _, _, _, _, _, _, _, _⟩ := smooth_pde_partials hU hz
  set w : ℝ → ℝ → ℝ := fun t x => deriv (z t) x
  -- Global `C¹` extensions of `a, H, F`
  obtain ⟨ha_cd, ha_eq, ha_d⟩ := linearExt_contDiff hs01 ha
  obtain ⟨hH_cd, hH_eq, hH_d⟩ := linearExt_contDiff hs01 hH
  obtain ⟨hF_cd, hF_eq, hF_d⟩ := linearExt_contDiff hs01 hF
  set a_ext := linearExt s₀ s₁ a (derivWithin a (Icc s₀ s₁))
  set H_ext := linearExt s₀ s₁ H (derivWithin H (Icc s₀ s₁))
  set F_ext := linearExt s₀ s₁ F (derivWithin F (Icc s₀ s₁))
  have hζ'c : ContinuousOn (derivWithin ζ (Icc s₀ s₁)) (Icc s₀ s₁) :=
    (hζ.derivWithin (uniqueDiffOn_Icc hs01) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  -- Compactness of `Ω`, positive lower bound `μ_min` on `a^M e^{-γa}`, and uniform bounds on `z, w`
  set Ω := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)}
  have hΩ_comp : IsCompact Ω := isCompact_moving_region hζ.continuousOn hζpos
  have hμ_cont : ContinuousOn (fun t => (a t) ^ M * Real.exp (-(γ * a t))) (Icc s₀ s₁) :=
    (ha.continuousOn.rpow_const fun t ht => Or.inl (by linarith [ha2_all t ht])).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ha.continuousOn).neg)
  obtain ⟨t_min, ht_min, hμ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs01.le) hμ_cont
  set μ_min : ℝ := (a t_min) ^ M * Real.exp (-(γ * a t_min))
  have hμ_pos : 0 < μ_min :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [ha2_all t_min ht_min]) M) (Real.exp_pos _)
  have hΩ_uc : UniformContinuousOn (Function.uncurry w) Ω :=
    hΩ_comp.uniformContinuousOn_of_continuous (hzx_c.mono hsub)
  have hzw_c : ContinuousOn (fun p : ℝ × ℝ => |p.2 * w p.1 p.2| + |z p.1 p.2|) Ω :=
    (continuousOn_snd.mul (hzx_c.mono hsub)).abs.add (hz.continuousOn.mono hsub).abs
  obtain ⟨M0, hM0⟩ := hΩ_comp.exists_bound_of_continuousOn hzw_c
  set Mzw : ℝ := max M0 1
  have hMzw_pos : 0 < Mzw := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hzw_le : ∀ p ∈ Ω, |p.2 * w p.1 p.2| + |z p.1 p.2| ≤ Mzw := fun p hp => by
    have hb := hM0 p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hb
    exact le_trans hb (le_max_left _ _)
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_lt
  · -- Degenerate case `s = s₀`
    intro x hx
    rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 : 1 ≤ C * a s₀ := one_le_mul_of_one_le_of_one_le hC1 (by linarith [ha2_all s₀ hs])
    have h2 : S₀ ≤ C * a s₀ * S₀ := le_mul_of_one_le_left hS₀nn h1
    have h3 : 0 ≤ C * a s₀ * (F s₀ + H s₀ * coldWeight a k s₀ (ζ s₀)) := by
      have := (hdom s₀ hs).2.2.2.1.le
      have := (hdom s₀ hs).2.2.2.2.le
      have := (coldWeight_pos a k s₀ (ζ s₀)).le
      have : 0 ≤ a s₀ := by linarith [ha2_all s₀ hs]
      positivity
    linarith [hS₀ x hx]
  · -- Main case `s₀ < s ≤ s₁`: prove for `x ∈ [0, ζ s)`, then extend to `x = ζ s` by continuity
    have hζs_pos : 0 < ζ s := hζpos s hs
    have hinterior : ∀ x ∈ Ico 0 (ζ s),
        coldWeight a k s x * |w s x| ≤
          C * a s * (F s + H s * coldWeight a k s (ζ s)) +
          C * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
      intro x hx
      refine le_of_forall_pos_le_add fun ε_tol hε_tol => ?_
      have hHs_pos : 0 < H s := (hdom s hs).2.2.2.1
      have has_pos : 0 < a s := by linarith [ha2_all s hs]
      set ε₁ : ℝ := ε_tol / (C * a s * (2 + H s + 1))
      have hε₁_pos : 0 < ε₁ := by positivity
      obtain ⟨δw, hδw, huc_w⟩ := Metric.uniformContinuousOn_iff.mp hΩ_uc ε₁ hε₁_pos
      obtain ⟨δW, hδW, hc_W⟩ := Metric.continuousAt_iff.mp
        ((coldWeight_continuous_x a k s).continuousAt (x := ζ s)) ε₁ hε₁_pos
      set δ₀ : ℝ := min (min δw δW) (min (1 / 4) ((ζ s - x) / 2))
      have hδ₀_pos : 0 < δ₀ :=
        lt_min (lt_min hδw hδW) (lt_min (by norm_num) (half_pos (sub_pos.mpr hx.2)))
      set η : ℝ := min (min (μ_min / 4) (ε₁ / (2 * Mzw))) (δ₀ / (4 * (s₁ - s₀ + 2)))
      have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
        (div_pos hδ₀_pos (by linarith))
      have hη_μ : η ≤ μ_min / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hη_M : η ≤ ε₁ / (2 * Mzw) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hη_δ : η ≤ δ₀ / (4 * (s₁ - s₀ + 2)) := min_le_right _ _
      obtain ⟨pA, hpA⟩ := exists_polynomial_near_of_continuousOn s₀ s₁ A hA η hη_pos
      obtain ⟨pε, hpε⟩ := exists_polynomial_near_of_continuousOn s₀ s₁ ε hε η hη_pos
      obtain ⟨pζ', hpζ'⟩ := exists_polynomial_near_of_continuousOn s₀ s₁ (derivWithin ζ (Icc s₀ s₁)) hζ'c η hη_pos
      set An : ℝ → ℝ := fun t => Polynomial.eval t pA
      set εn : ℝ → ℝ := fun t => Polynomial.eval t pε
      set ζn : ℝ → ℝ := fun t => ζ s₀ + (∫ r in s₀..t, Polynomial.eval r pζ') - η * (s₁ - s₀ + 2)
      set Hn : ℝ → ℝ := fun t => H_ext t + ε₁
      set Fn : ℝ → ℝ := fun t => F_ext t + ε₁
      set Gn : ℝ → ℝ → ℝ := fun t y =>
        deriv (fun r => z r y) t - d * deriv (deriv (z t)) y + An t * y * deriv (z t) y - εn t * z t y
      have hAn_cd : ContDiff ℝ 1 An := (poly_contDiff pA).of_le (by norm_num)
      have hεn_cd : ContDiff ℝ 1 εn := (poly_contDiff pε).of_le (by norm_num)
      have hζn_props := poly_antideriv_contDiff pζ' s₀ (ζ s₀ - η * (s₁ - s₀ + 2))
      have hζn_eq_f : ζn = fun t => (ζ s₀ - η * (s₁ - s₀ + 2)) + ∫ r in s₀..t, Polynomial.eval r pζ' := by
        ext t; simp only [ζn]; ring
      have hζn_cd : ContDiff ℝ 2 ζn := hζn_eq_f ▸ hζn_props.1
      have hζn_d : ∀ t, deriv ζn t = Polynomial.eval t pζ' := fun t => by
        rw [hζn_eq_f]; exact hζn_props.2 t
      have hHn_cd : ContDiff ℝ 1 Hn := hH_cd.add contDiff_const
      have hFn_cd : ContDiff ℝ 1 Fn := hF_cd.add contDiff_const
      have hHn_d : ∀ t ∈ Icc s₀ s₁, deriv Hn t = derivWithin H (Icc s₀ s₁) t := fun t ht => by
        have h := ((hH_cd.differentiable one_ne_zero t).hasDerivAt.add_const ε₁).deriv
        rw [h, hH_d t ht]
      have hFn_d : ∀ t ∈ Icc s₀ s₁, deriv Fn t = derivWithin F (Icc s₀ s₁) t := fun t ht => by
        have h := ((hF_cd.differentiable one_ne_zero t).hasDerivAt.add_const ε₁).deriv
        rw [h, hF_d t ht]
      -- Verify `ζ t - δ₀ < ζn t < ζ t` and `1/4 ≤ ζn t ≤ 2` on `Icc s₀ s₁`
      have hζn_band : ∀ t ∈ Icc s₀ s₁, ζ t - δ₀ < ζn t ∧ ζn t < ζ t ∧ 1 / 4 ≤ ζn t ∧ ζn t ≤ 2 := by
        intro t ht
        have hftc := ftc_contDiffOn_Icc hs01 hζ ht
        have hpc : Continuous fun r => Polynomial.eval r pζ' := (poly_contDiff pζ').continuous
        have hdiff_int : |(∫ r in s₀..t, Polynomial.eval r pζ') -
            ∫ r in s₀..t, derivWithin ζ (Icc s₀ s₁) r| ≤ η * (s₁ - s₀) := by
          rw [← intervalIntegral.integral_sub (hpc.intervalIntegrable (μ := volume) s₀ t)
            ((hζ'c.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1),
            ← Real.norm_eq_abs]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := t) (C := η)
            (f := fun r => Polynomial.eval r pζ' - derivWithin ζ (Icc s₀ s₁) r) fun r hr => by
              rw [uIoc_of_le ht.1] at hr
              rw [Real.norm_eq_abs]
              exact (hpζ' r ⟨hr.1.le, hr.2.trans ht.2⟩).le
          refine hb.trans ?_
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hη_pos.le
        have h1 : ζn t - ζ t = ((∫ r in s₀..t, Polynomial.eval r pζ') -
            ∫ r in s₀..t, derivWithin ζ (Icc s₀ s₁) r) - η * (s₁ - s₀ + 2) := by
          simp only [ζn]; linarith [hftc]
        have hltζ : ζn t < ζ t := by linarith [(abs_le.mp hdiff_int).2]
        have h2η_lt : 2 * η * (s₁ - s₀ + 2) < δ₀ := by
          have := mul_le_mul_of_nonneg_right hη_δ (by linarith : 0 ≤ 4 * (s₁ - s₀ + 2))
          rw [div_mul_cancel₀ _ (by linarith : 4 * (s₁ - s₀ + 2) ≠ 0)] at this
          linarith
        have hgt_lo : ζ t - δ₀ < ζn t := by linarith [(abs_le.mp hdiff_int).1]
        have hδ₀_q : δ₀ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        exact ⟨hgt_lo, hltζ, by linarith [(hdom t ht).2.1], by linarith [(hdom t ht).2.2.1]⟩
      -- Verify factor-of-2 slowness and concrete bounds on `Icc s₀ s`
      have hIsub : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hs.2
      have hsub_n : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζn p.1)} ⊆ U := fun p hp =>
        hsub ⟨hIsub hp.1, hp.2.1, le_trans hp.2.2 (hζn_band p.1 (hIsub hp.1)).2.1.le⟩
      have hconc : ∀ t ∈ Icc s₀ s,
          |deriv a_ext t| ≤ 1 / 4 ∧ |deriv ζn t| ≤ 1 / 4 ∧ |An t - a_ext t| ≤ 1 / 2 ∧ |εn t| ≤ 1 / 2 ∧
          (|An t - a_ext t| + |εn t| + |deriv a_ext t|) * (4 * a_ext t / k + 2 / k + 1) ≤ d * a_ext t / (2 * k) ∧
          |deriv a_ext t / a_ext t| ≤ (d / (2 * k)) * a_ext t ∧
          |deriv Fn t / Fn t| ≤ (d / (4 * k)) * a_ext t ∧
          1 / (2 * a_ext t) ≤ An t - barrierAlpha a_ext t ∧
          |deriv Hn t / Hn t| + |εn t| + (12 / d) * |deriv a_ext t| +
            (2 * a_ext t / d + 4) * |deriv ζn t| ≤ 1 / (2 * a_ext t) := by
        intro t ht
        have ht1 : t ∈ Icc s₀ s₁ := hIsub ht
        rw [ha_eq t ht1, ha_d t ht1, hζn_d t, hHn_d t ht1, hFn_d t ht1]
        have hμt : μ_min ≤ (a t) ^ M * Real.exp (-(γ * a t)) := hμ_min ht1
        have hslow1_n : |An t - a t| + |εn t| + |derivWithin a (Icc s₀ s₁) t| + |Polynomial.eval t pζ'| ≤
            2 * ((a t) ^ M * Real.exp (-(γ * a t))) := by
          have hA1 : |An t - a t| ≤ |An t - A t| + |A t - a t| := by
            have := abs_add_le (An t - A t) (A t - a t); simpa [sub_add_sub_cancel] using this
          have hε1 : |εn t| ≤ |εn t - ε t| + |ε t| := by
            have := abs_add_le (εn t - ε t) (ε t); simpa [sub_add_cancel] using this
          have hζ1 : |Polynomial.eval t pζ'| ≤ |Polynomial.eval t pζ' - derivWithin ζ (Icc s₀ s₁) t| +
              |derivWithin ζ (Icc s₀ s₁) t| := by
            have := abs_add_le (Polynomial.eval t pζ' - derivWithin ζ (Icc s₀ s₁) t) (derivWithin ζ (Icc s₀ s₁) t)
            simpa [sub_add_cancel] using this
          linarith [hpA t ht1, hpε t ht1, hpζ' t ht1, hslow1 t ht1]
        have hslow2_n : |derivWithin H (Icc s₀ s₁) t / Hn t| + |derivWithin F (Icc s₀ s₁) t / Fn t| ≤
            2 * ((a t) ^ M * Real.exp (-(γ * a t))) := by
          have hHt : 0 < H t := (hdom t ht1).2.2.2.1
          have hFt : 0 < F t := (hdom t ht1).2.2.2.2
          have hHne : Hn t = H t + ε₁ := by simp only [Hn, hH_eq t ht1]
          have hFne : Fn t = F t + ε₁ := by simp only [Fn, hF_eq t ht1]
          have hHrat : |derivWithin H (Icc s₀ s₁) t / Hn t| ≤ |derivWithin H (Icc s₀ s₁) t / H t| := by
            rw [abs_div, abs_div, hHne, abs_of_pos (show 0 < H t + ε₁ by linarith [hHt, hε₁_pos]), abs_of_pos hHt]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hHt (by linarith [hε₁_pos])
          have hFrat : |derivWithin F (Icc s₀ s₁) t / Fn t| ≤ |derivWithin F (Icc s₀ s₁) t / F t| := by
            rw [abs_div, abs_div, hFne, abs_of_pos (show 0 < F t + ε₁ by linarith [hFt, hε₁_pos]), abs_of_pos hFt]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hFt (by linarith [hε₁_pos])
          linarith [hslow2 t ht1]
        have htb := threshold_slow_bounds hd hdk (ha2_all t ht1) (hthresh (a t) (hdom t ht1).1) hslow1_n hslow2_n
        simpa only [barrierAlpha, ha_eq t ht1] using htb
      -- Boundary and forcing bounds for `(An, εn, ζn, Hn, Fn, Gn)`
      have hwζ_n : ∀ t ∈ Icc s₀ s, |deriv (z t) (ζn t)| ≤ Hn t := by
        intro t ht
        have ht1 : t ∈ Icc s₀ s₁ := hIsub ht
        have hb := hζn_band t ht1
        have hp1 : (t, ζn t) ∈ Ω := ⟨ht1, by linarith [hb.2.2.1], hb.2.1.le⟩
        have hp2 : (t, ζ t) ∈ Ω := ⟨ht1, (hζpos t ht1).le, le_rfl⟩
        have hdist : dist (t, ζn t) (t, ζ t) < δw := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            abs_of_nonpos (by linarith [hb.2.1])]
          exact lt_of_lt_of_le (by linarith [hb.1]) (le_trans (min_le_left _ _) (min_le_left _ _))
        have hdw := huc_w (t, ζn t) hp1 (t, ζ t) hp2 hdist
        rw [Real.dist_eq] at hdw
        simp only [Function.uncurry] at hdw
        have htri : |w t (ζn t)| ≤ |w t (ζ t)| + |w t (ζn t) - w t (ζ t)| := by
          have := abs_add_le (w t (ζ t)) (w t (ζn t) - w t (ζ t)); simpa [add_sub_cancel] using this
        have hwζ_t : |w t (ζ t)| ≤ H t := hwζ t ht1
        have hHn_eq : Hn t = H t + ε₁ := by simp only [Hn, hH_eq t ht1]
        change |w t (ζn t)| ≤ Hn t
        rw [hHn_eq]
        linarith only [htri, hwζ_t, hdw]
      have hGbd_n : ∀ t ∈ Icc s₀ s, ∀ y ∈ Icc 0 (ζn t), coldWeight a_ext k t y * |Gn t y| ≤ Fn t := by
        intro t ht y hy
        have ht1 : t ∈ Icc s₀ s₁ := hIsub ht
        have hyζ : y ∈ Icc 0 (ζ t) := ⟨hy.1, le_trans hy.2 (hζn_band t ht1).2.1.le⟩
        have hW_eq : coldWeight a_ext k t y = coldWeight a k t y := by
          unfold coldWeight; rw [ha_eq t ht1]
        have hWle1 : coldWeight a k t y ≤ 1 := by
          unfold coldWeight
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (div_nonneg (mul_nonneg (by linarith [ha2_all t ht1]) (sq_nonneg y)) (by positivity)))
        have hGdiff : Gn t y = G t y + (An t - A t) * (y * w t y) - (εn t - ε t) * z t y := by
          simp only [Gn, hG t ht1 y hyζ, w]; ring
        have hGabs : |Gn t y| ≤ |G t y| + η * Mzw := by
          rw [hGdiff]
          have h1 := abs_sub (G t y + (An t - A t) * (y * w t y)) ((εn t - ε t) * z t y)
          have h2 := abs_add_le (G t y) ((An t - A t) * (y * w t y))
          rw [abs_mul] at h1
          rw [abs_mul] at h2
          have hA_lt : |An t - A t| ≤ η := (hpA t ht1).le
          have hε_lt : |εn t - ε t| ≤ η := (hpε t ht1).le
          have h3 := mul_le_mul_of_nonneg_right hA_lt (abs_nonneg (y * w t y))
          have h4 := mul_le_mul_of_nonneg_right hε_lt (abs_nonneg (z t y))
          have h5 := hzw_le (t, y) ⟨ht1, hyζ⟩
          nlinarith [hη_pos]
        have hηM : η * Mzw ≤ ε₁ := by
          have := mul_le_mul_of_nonneg_right hη_M hMzw_pos.le
          have e : ε₁ / (2 * Mzw) * Mzw = ε₁ / 2 := by field_simp
          linarith
        have hFn_eq : Fn t = F t + ε₁ := by simp only [Fn, hF_eq t ht1]
        rw [hW_eq, hFn_eq]
        calc coldWeight a k t y * |Gn t y|
            ≤ coldWeight a k t y * (|G t y| + η * Mzw) :=
              mul_le_mul_of_nonneg_left hGabs (coldWeight_pos a k t y).le
          _ = coldWeight a k t y * |G t y| + coldWeight a k t y * (η * Mzw) := by ring
          _ ≤ F t + ε₁ := add_le_add (hGbd t ht1 y hyζ)
              ((mul_le_of_le_one_left (by positivity) hWle1).trans hηM)
      -- Apply `coldgradv5_sup_smooth` to `(a_ext, ζn, An, εn, Hn, Fn, z, Gn)` at `x ∈ Icc 0 (ζn s)`
      have hx_mem_n : x ∈ Icc 0 (ζn s) := by
        have hb := hζn_band s hs
        have hδ_half : δ₀ ≤ (ζ s - x) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨hx.1, by linarith [hb.1, hx.2]⟩
      have hsm := coldgradv5_sup_smooth (a := a_ext) (ζ := ζn) (A := An) (ε := εn) (H := Hn) (F := Fn)
        (z := z) (G := Gn) (S₀ := S₀) hd hdk hs_lt hU hsub_n hz ha_cd hζn_cd hAn_cd hεn_cd hHn_cd hFn_cd
        (fun t ht => by rw [ha_eq t (hIsub ht)]; exact ha2_all t (hIsub ht))
        (fun t ht => (hζn_band t (hIsub ht)).2.2.1)
        (fun t ht => (hζn_band t (hIsub ht)).2.2.2)
        (fun t ht => by simp only [Hn, hH_eq t (hIsub ht)]; linarith [(hdom t (hIsub ht)).2.2.2.1])
        (fun t ht => by simp only [Fn, hF_eq t (hIsub ht)]; linarith [(hdom t (hIsub ht)).2.2.2.2])
        (fun t ht => (hconc t ht).1) (fun t ht => (hconc t ht).2.1)
        (fun t ht => (hconc t ht).2.2.1) (fun t ht => (hconc t ht).2.2.2.1)
        (fun t ht => (hconc t ht).2.2.2.2.1) (fun t ht => (hconc t ht).2.2.2.2.2.1)
        (fun t ht => (hconc t ht).2.2.2.2.2.2.1) (fun t ht => (hconc t ht).2.2.2.2.2.2.2.1)
        (fun t ht => (hconc t ht).2.2.2.2.2.2.2.2)
        (fun _ _ _ _ => rfl) (fun t ht => hw0 t (hIsub ht)) hwζ_n hGbd_n
        (fun y hy => by
          have hW_eq : coldWeight a_ext k s₀ y = coldWeight a k s₀ y := by
            unfold coldWeight; rw [ha_eq s₀ (left_mem_Icc.mpr hs01.le)]
          rw [hW_eq]
          exact hS₀ y ⟨hy.1, le_trans hy.2 (hζn_band s₀ (left_mem_Icc.mpr hs01.le)).2.1.le⟩)
        x hx_mem_n
      -- Rewrite `a_ext = a`, `Hn s = H s + ε₁`, `Fn s = F s + ε₁`, and compare `coldWeight` at `ζn s` vs `ζ s`
      have hInt_eq : (∫ σ in s₀..s, a_ext σ) = ∫ σ in s₀..s, a σ :=
        intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le hs_lt.le] at hr; exact ha_eq r (hIsub hr)
      have hWx_eq : coldWeight a_ext k s x = coldWeight a k s x := by
        unfold coldWeight; rw [ha_eq s hs]
      have hWζ_eq : coldWeight a_ext k s (ζn s) = coldWeight a k s (ζn s) := by
        unfold coldWeight; rw [ha_eq s hs]
      have hWζ_ub : coldWeight a k s (ζn s) ≤ coldWeight a k s (ζ s) + ε₁ := by
        have hb := hζn_band s hs
        have hdW : dist (ζn s) (ζ s) < δW := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hb.2.1])]
          exact lt_of_lt_of_le (by linarith [hb.1]) (le_trans (min_le_left _ _) (min_le_right _ _))
        have h1 := hc_W hdW; rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      have hWζ_le1 : coldWeight a k s (ζn s) ≤ 1 := by
        unfold coldWeight
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (div_nonneg (mul_nonneg has_pos.le (sq_nonneg _)) (by positivity)))
      rw [hWx_eq, hWζ_eq, hInt_eq, ha_eq s hs, ha_eq s₀ (left_mem_Icc.mpr hs01.le)] at hsm
      simp only [Hn, Fn, hH_eq s hs, hF_eq s hs] at hsm
      have herr_tot : C * a s * ((F s + ε₁) + (H s + ε₁) * coldWeight a k s (ζn s)) ≤
          C * a s * (F s + H s * coldWeight a k s (ζ s)) + ε_tol := by
        have hstep1 : (H s + ε₁) * coldWeight a k s (ζn s) ≤
            H s * (coldWeight a k s (ζ s) + ε₁) + ε₁ * 1 := by
          have h1 := mul_le_mul_of_nonneg_left hWζ_ub hHs_pos.le
          have h2 := mul_le_mul_of_nonneg_left hWζ_le1 hε₁_pos.le
          linarith
        have hstep2 : C * a s * (ε₁ + H s * ε₁ + ε₁) ≤ ε_tol := by
          have h1 : C * a s * (ε₁ + H s * ε₁ + ε₁) = C * a s * (2 + H s) * ε₁ := by ring
          have h2 : C * a s * (2 + H s) * ε₁ ≤ C * a s * (2 + H s + 1) * ε₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hε₁_pos.le
          have h3 : C * a s * (2 + H s + 1) * ε₁ = ε_tol := by
            simp only [ε₁]; field_simp
          linarith only [h1, h2, h3]
        have hCa_nn : 0 ≤ C * a s := by positivity
        have hmul := mul_le_mul_of_nonneg_left (show (F s + ε₁) + (H s + ε₁) * coldWeight a k s (ζn s) ≤
            (F s + H s * coldWeight a k s (ζ s)) + (ε₁ + H s * ε₁ + ε₁) by linarith only [hstep1]) hCa_nn
        have hdist_mul : C * a s * ((F s + H s * coldWeight a k s (ζ s)) + (ε₁ + H s * ε₁ + ε₁)) =
            C * a s * (F s + H s * coldWeight a k s (ζ s)) + C * a s * (ε₁ + H s * ε₁ + ε₁) := by ring
        linarith only [hmul, hdist_mul, hstep2]
      linarith [hsm, herr_tot]
    -- Extend from `Ico 0 (ζ s)` to `Icc 0 (ζ s)` by continuity at `x = ζ s`
    intro x hx
    rcases hx.2.eq_or_lt with h1 | h1
    · have hw_cs : ContinuousOn (w s) (Icc 0 (ζ s)) :=
        ContinuousOn.comp (g := Function.uncurry w) (f := fun y : ℝ => (s, y))
          hzx_c (continuousOn_const.prodMk continuousOn_id) (fun y hy => hsub ⟨hs, hy⟩)
      have hcont : ContinuousOn (fun y => coldWeight a k s y * |w s y|) (Icc 0 (ζ s)) :=
        (coldWeight_continuous_x a k s).continuousOn.mul hw_cs.abs
      have htend : Tendsto (fun y => coldWeight a k s y * |w s y|) (𝓝[<] (ζ s))
          (𝓝 (coldWeight a k s (ζ s) * |w s (ζ s)|)) :=
        (hcont (ζ s) ⟨hζs_pos.le, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hζs_pos) Ioo_subset_Icc_self))
      rw [h1]
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hζs_pos)
        fun y hy => hinterior y ⟨hy.1.le, hy.2⟩)
    · exact hinterior x ⟨hx.1, h1⟩

/-- **Weierstrass approximation core for `r = 1`** (`s₀ < s₁`, `ContDiffOn ℝ 1` on `Icc s₀ s₁`). -/
theorem coldgradv5_L1_core {d k γ M a₀ s₀ s₁ : ℝ} {a ζ A ε H F : ℝ → ℝ}
    {z G : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hd : 0 < d) (hdk : d ≤ k) (hs01 : s₀ < s₁)
    (ha₀2 : 2 ≤ a₀)
    (hthresh : ∀ r ≥ a₀,
      2 * max (6 / k + 1) (6 + 14 / d) * r ^ 2 * (r ^ M * Real.exp (-(γ * r))) ≤
        min (1 / 4) (min (d / (2 * k)) (1 / 2)))
    (hU : IsOpen U) (hsub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U)
    (hz : ContDiffOn ℝ 3 (Function.uncurry z) U)
    (ha : ContDiffOn ℝ 1 a (Icc s₀ s₁)) (hζ : ContDiffOn ℝ 1 ζ (Icc s₀ s₁))
    (hH : ContDiffOn ℝ 1 H (Icc s₀ s₁)) (hF : ContDiffOn ℝ 1 F (Icc s₀ s₁))
    (hA : ContinuousOn A (Icc s₀ s₁)) (hε : ContinuousOn ε (Icc s₀ s₁))
    (hdom : ∀ t ∈ Icc s₀ s₁, a₀ ≤ a t ∧ 1 / 2 ≤ ζ t ∧ ζ t ≤ 2 ∧ 0 < H t ∧ 0 < F t)
    (hslow1 : ∀ t ∈ Icc s₀ s₁,
      |A t - a t| + |ε t| + |derivWithin a (Icc s₀ s₁) t| + |derivWithin ζ (Icc s₀ s₁) t| ≤
        (a t) ^ M * Real.exp (-(γ * a t)))
    (hslow2 : ∀ t ∈ Icc s₀ s₁,
      |derivWithin H (Icc s₀ s₁) t / H t| + |derivWithin F (Icc s₀ s₁) t / F t| ≤
        (a t) ^ M * Real.exp (-(γ * a t)))
    (hG : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x)
    (hw0 : ∀ t ∈ Icc s₀ s₁, deriv (z t) 0 = 0)
    (hwζ : ∀ t ∈ Icc s₀ s₁, |deriv (z t) (ζ t)| ≤ H t)
    (hGbd : ∀ t ∈ Icc s₀ s₁, (∫ x in (0 : ℝ)..ζ t, coldWeight a k t x * |G t x|) ≤ F t) :
    ∀ s ∈ Icc s₀ s₁,
      (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * |deriv (z s) x|) ≤
        smoothL1Const d k * a s * (F s + H s * coldWeight a k s (ζ s)) +
        smoothL1Const d k * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) *
          (∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y|) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  set C := smoothL1Const d k
  have hC1 : 1 ≤ C := smoothL1Const_ge_one d k
  have hζpos : ∀ t ∈ Icc s₀ s₁, 0 < ζ t := fun t ht => by linarith [(hdom t ht).2.1]
  have ha2_all : ∀ t ∈ Icc s₀ s₁, 2 ≤ a t := fun t ht => le_trans ha₀2 (hdom t ht).1
  obtain ⟨hzt_c, hzx_c, hzxx_c, _, _, _, _, _, _, _, _, _, _⟩ := smooth_pde_partials hU hz
  set w : ℝ → ℝ → ℝ := fun t x => deriv (z t) x
  obtain ⟨ha_cd, ha_eq, ha_d⟩ := linearExt_contDiff hs01 ha
  obtain ⟨hH_cd, hH_eq, hH_d⟩ := linearExt_contDiff hs01 hH
  obtain ⟨hF_cd, hF_eq, hF_d⟩ := linearExt_contDiff hs01 hF
  set a_ext := linearExt s₀ s₁ a (derivWithin a (Icc s₀ s₁))
  set H_ext := linearExt s₀ s₁ H (derivWithin H (Icc s₀ s₁))
  set F_ext := linearExt s₀ s₁ F (derivWithin F (Icc s₀ s₁))
  have hζ'c : ContinuousOn (derivWithin ζ (Icc s₀ s₁)) (Icc s₀ s₁) :=
    (hζ.derivWithin (uniqueDiffOn_Icc hs01) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  set Ω := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)}
  have hΩ_comp : IsCompact Ω := isCompact_moving_region hζ.continuousOn hζpos
  have hμ_cont : ContinuousOn (fun t => (a t) ^ M * Real.exp (-(γ * a t))) (Icc s₀ s₁) :=
    (ha.continuousOn.rpow_const fun t ht => Or.inl (by linarith [ha2_all t ht])).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ha.continuousOn).neg)
  obtain ⟨t_min, ht_min, hμ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs01.le) hμ_cont
  set μ_min : ℝ := (a t_min) ^ M * Real.exp (-(γ * a t_min))
  have hμ_pos : 0 < μ_min :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [ha2_all t_min ht_min]) M) (Real.exp_pos _)
  have hΩ_uc : UniformContinuousOn (Function.uncurry w) Ω :=
    hΩ_comp.uniformContinuousOn_of_continuous (hzx_c.mono hsub)
  have hzw_c : ContinuousOn (fun p : ℝ × ℝ => |p.2 * w p.1 p.2| + |z p.1 p.2|) Ω :=
    (continuousOn_snd.mul (hzx_c.mono hsub)).abs.add (hz.continuousOn.mono hsub).abs
  obtain ⟨M0, hM0⟩ := hΩ_comp.exists_bound_of_continuousOn hzw_c
  set Mzw : ℝ := max M0 1
  have hMzw_pos : 0 < Mzw := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hzw_le : ∀ p ∈ Ω, |p.2 * w p.1 p.2| + |z p.1 p.2| ≤ Mzw := fun p hp => by
    have hb := hM0 p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hb
    exact le_trans hb (le_max_left _ _)
  have hfstΩ : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) Ω := continuousOn_fst
  have hGeq_c : ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun r => z r p.2) p.1 - d * deriv (deriv (z p.1)) p.2 +
        A p.1 * p.2 * deriv (z p.1) p.2 - ε p.1 * z p.1 p.2) Ω :=
    (((hzt_c.mono hsub).sub (continuousOn_const.mul (hzxx_c.mono hsub))).add
      (((hA.comp hfstΩ (fun _ hp => hp.1)).mul continuousOn_snd).mul (hzx_c.mono hsub))).sub
      ((hε.comp hfstΩ (fun _ hp => hp.1)).mul (hz.continuousOn.mono hsub))
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_lt
  · rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hI0_nn : 0 ≤ ∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y| :=
      intervalIntegral.integral_nonneg (hζpos s₀ hs).le fun y _ =>
        mul_nonneg (coldWeight_pos a k s₀ y).le (abs_nonneg _)
    have h1 : 1 ≤ C * a s₀ := one_le_mul_of_one_le_of_one_le hC1 (by linarith [ha2_all s₀ hs])
    have h2 : (∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y|) ≤
        C * a s₀ * ∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y| :=
      le_mul_of_one_le_left hI0_nn h1
    have h3 : 0 ≤ C * a s₀ * (F s₀ + H s₀ * coldWeight a k s₀ (ζ s₀)) := by
      have := (hdom s₀ hs).2.2.2.1.le
      have := (hdom s₀ hs).2.2.2.2.le
      have := (coldWeight_pos a k s₀ (ζ s₀)).le
      have : 0 ≤ a s₀ := by linarith [ha2_all s₀ hs]
      positivity
    linarith
  · have hζs_pos : 0 < ζ s := hζpos s hs
    have hζ0_pos : 0 < ζ s₀ := hζpos s₀ (left_mem_Icc.mpr hs01.le)
    have hHs_pos : 0 < H s := (hdom s hs).2.2.2.1
    have has_pos : 0 < a s := by linarith [ha2_all s hs]
    have hws_c : ContinuousOn (fun x => coldWeight a k s x * |w s x|) (Icc 0 (ζ s)) :=
      (coldWeight_continuous_x a k s).continuousOn.mul
        (ContinuousOn.comp (g := Function.uncurry w) (f := fun x : ℝ => (s, x))
          hzx_c (continuousOn_const.prodMk continuousOn_id) (fun x hx => hsub ⟨hs, hx⟩)).abs
    have hw0_c : ContinuousOn (fun y => coldWeight a k s₀ y * |w s₀ y|) (Icc 0 (ζ s₀)) :=
      (coldWeight_continuous_x a k s₀).continuousOn.mul
        (ContinuousOn.comp (g := Function.uncurry w) (f := fun y : ℝ => (s₀, y))
          hzx_c (continuousOn_const.prodMk continuousOn_id)
          (fun y hy => hsub ⟨left_mem_Icc.mpr hs01.le, hy⟩)).abs
    obtain ⟨Mw0, hMw0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ζ s)).exists_bound_of_continuousOn hws_c
    set Mw : ℝ := max Mw0 1
    have hMw_pos : 0 < Mw := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hws_le : ∀ x ∈ Icc 0 (ζ s), coldWeight a k s x * |w s x| ≤ Mw := fun x hx => by
      have hb := hMw0 x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coldWeight_pos a k s x).le (abs_nonneg _))] at hb
      exact le_trans hb (le_max_left _ _)
    refine le_of_forall_pos_le_add fun ε_tol hε_tol => ?_
    set ε₁ : ℝ := ε_tol / (2 * C * a s * (2 + H s + 1))
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨δw, hδw, huc_w⟩ := Metric.uniformContinuousOn_iff.mp hΩ_uc ε₁ hε₁_pos
    obtain ⟨δW, hδW, hc_W⟩ := Metric.continuousAt_iff.mp
      ((coldWeight_continuous_x a k s).continuousAt (x := ζ s)) ε₁ hε₁_pos
    set δ₀ : ℝ := min (min δw δW) (min (1 / 4) (ε_tol / (2 * Mw)))
    have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδw hδW) (lt_min (by norm_num) (by positivity))
    set η : ℝ := min (min (μ_min / 4) (ε₁ / (4 * Mzw))) (δ₀ / (4 * (s₁ - s₀ + 2)))
    have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
      (div_pos hδ₀_pos (by linarith))
    have hη_μ : η ≤ μ_min / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_M : η ≤ ε₁ / (4 * Mzw) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_δ : η ≤ δ₀ / (4 * (s₁ - s₀ + 2)) := min_le_right _ _
    obtain ⟨pA, hpA⟩ := exists_polynomial_near_of_continuousOn s₀ s₁ A hA η hη_pos
    obtain ⟨pε, hpε⟩ := exists_polynomial_near_of_continuousOn s₀ s₁ ε hε η hη_pos
    obtain ⟨pζ', hpζ'⟩ := exists_polynomial_near_of_continuousOn s₀ s₁ (derivWithin ζ (Icc s₀ s₁)) hζ'c η hη_pos
    set An : ℝ → ℝ := fun t => Polynomial.eval t pA
    set εn : ℝ → ℝ := fun t => Polynomial.eval t pε
    set ζn : ℝ → ℝ := fun t => ζ s₀ + (∫ r in s₀..t, Polynomial.eval r pζ') - η * (s₁ - s₀ + 2)
    set Hn : ℝ → ℝ := fun t => H_ext t + ε₁
    set Fn : ℝ → ℝ := fun t => F_ext t + ε₁
    set Gn : ℝ → ℝ → ℝ := fun t y =>
      deriv (fun r => z r y) t - d * deriv (deriv (z t)) y + An t * y * deriv (z t) y - εn t * z t y
    have hAn_cd : ContDiff ℝ 1 An := (poly_contDiff pA).of_le (by norm_num)
    have hεn_cd : ContDiff ℝ 1 εn := (poly_contDiff pε).of_le (by norm_num)
    have hζn_props := poly_antideriv_contDiff pζ' s₀ (ζ s₀ - η * (s₁ - s₀ + 2))
    have hζn_eq_f : ζn = fun t => (ζ s₀ - η * (s₁ - s₀ + 2)) + ∫ r in s₀..t, Polynomial.eval r pζ' := by
      ext t; simp only [ζn]; ring
    have hζn_cd : ContDiff ℝ 2 ζn := hζn_eq_f ▸ hζn_props.1
    have hζn_d : ∀ t, deriv ζn t = Polynomial.eval t pζ' := fun t => by
      rw [hζn_eq_f]; exact hζn_props.2 t
    have hHn_cd : ContDiff ℝ 1 Hn := hH_cd.add contDiff_const
    have hFn_cd : ContDiff ℝ 1 Fn := hF_cd.add contDiff_const
    have hHn_d : ∀ t ∈ Icc s₀ s₁, deriv Hn t = derivWithin H (Icc s₀ s₁) t := fun t ht => by
      have h := ((hH_cd.differentiable one_ne_zero t).hasDerivAt.add_const ε₁).deriv
      rw [h, hH_d t ht]
    have hFn_d : ∀ t ∈ Icc s₀ s₁, deriv Fn t = derivWithin F (Icc s₀ s₁) t := fun t ht => by
      have h := ((hF_cd.differentiable one_ne_zero t).hasDerivAt.add_const ε₁).deriv
      rw [h, hF_d t ht]
    have hζn_band : ∀ t ∈ Icc s₀ s₁, ζ t - δ₀ < ζn t ∧ ζn t < ζ t ∧ 1 / 4 ≤ ζn t ∧ ζn t ≤ 2 := by
      intro t ht
      have hftc := ftc_contDiffOn_Icc hs01 hζ ht
      have hpc : Continuous fun r => Polynomial.eval r pζ' := (poly_contDiff pζ').continuous
      have hdiff_int : |(∫ r in s₀..t, Polynomial.eval r pζ') -
          ∫ r in s₀..t, derivWithin ζ (Icc s₀ s₁) r| ≤ η * (s₁ - s₀) := by
        rw [← intervalIntegral.integral_sub (hpc.intervalIntegrable (μ := volume) s₀ t)
          ((hζ'c.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1),
          ← Real.norm_eq_abs]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := t) (C := η)
          (f := fun r => Polynomial.eval r pζ' - derivWithin ζ (Icc s₀ s₁) r) fun r hr => by
            rw [uIoc_of_le ht.1] at hr
            rw [Real.norm_eq_abs]
            exact (hpζ' r ⟨hr.1.le, hr.2.trans ht.2⟩).le
        refine hb.trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hη_pos.le
      have h1 : ζn t - ζ t = ((∫ r in s₀..t, Polynomial.eval r pζ') -
          ∫ r in s₀..t, derivWithin ζ (Icc s₀ s₁) r) - η * (s₁ - s₀ + 2) := by
        simp only [ζn]; linarith [hftc]
      have hltζ : ζn t < ζ t := by linarith [(abs_le.mp hdiff_int).2]
      have h2η_lt : 2 * η * (s₁ - s₀ + 2) < δ₀ := by
        have := mul_le_mul_of_nonneg_right hη_δ (by linarith : 0 ≤ 4 * (s₁ - s₀ + 2))
        rw [div_mul_cancel₀ _ (by linarith : 4 * (s₁ - s₀ + 2) ≠ 0)] at this
        linarith
      have hgt_lo : ζ t - δ₀ < ζn t := by linarith [(abs_le.mp hdiff_int).1]
      have hδ₀_q : δ₀ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      exact ⟨hgt_lo, hltζ, by linarith [(hdom t ht).2.1], by linarith [(hdom t ht).2.2.1]⟩
    have hIsub : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hs.2
    have hsub_n : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζn p.1)} ⊆ U := fun p hp =>
      hsub ⟨hIsub hp.1, hp.2.1, le_trans hp.2.2 (hζn_band p.1 (hIsub hp.1)).2.1.le⟩
    have hconc : ∀ t ∈ Icc s₀ s,
        |deriv a_ext t| ≤ 1 / 4 ∧ |deriv ζn t| ≤ 1 / 4 ∧ |An t - a_ext t| ≤ 1 / 2 ∧ |εn t| ≤ 1 / 2 ∧
        (|An t - a_ext t| + |εn t| + |deriv a_ext t|) * (4 * a_ext t / k + 2 / k + 1) ≤ d * a_ext t / (2 * k) ∧
        |deriv a_ext t / a_ext t| ≤ (d / (2 * k)) * a_ext t ∧
        |deriv Fn t / Fn t| ≤ (d / (4 * k)) * a_ext t ∧
        1 / (2 * a_ext t) ≤ An t - barrierAlpha a_ext t ∧
        |deriv Hn t / Hn t| + |εn t| + (12 / d) * |deriv a_ext t| +
          (2 * a_ext t / d + 4) * |deriv ζn t| ≤ 1 / (2 * a_ext t) := by
      intro t ht
      have ht1 : t ∈ Icc s₀ s₁ := hIsub ht
      rw [ha_eq t ht1, ha_d t ht1, hζn_d t, hHn_d t ht1, hFn_d t ht1]
      have hμt : μ_min ≤ (a t) ^ M * Real.exp (-(γ * a t)) := hμ_min ht1
      have hslow1_n : |An t - a t| + |εn t| + |derivWithin a (Icc s₀ s₁) t| + |Polynomial.eval t pζ'| ≤
          2 * ((a t) ^ M * Real.exp (-(γ * a t))) := by
        have hA1 : |An t - a t| ≤ |An t - A t| + |A t - a t| := by
          have := abs_add_le (An t - A t) (A t - a t); simpa [sub_add_sub_cancel] using this
        have hε1 : |εn t| ≤ |εn t - ε t| + |ε t| := by
          have := abs_add_le (εn t - ε t) (ε t); simpa [sub_add_cancel] using this
        have hζ1 : |Polynomial.eval t pζ'| ≤ |Polynomial.eval t pζ' - derivWithin ζ (Icc s₀ s₁) t| +
            |derivWithin ζ (Icc s₀ s₁) t| := by
          have := abs_add_le (Polynomial.eval t pζ' - derivWithin ζ (Icc s₀ s₁) t) (derivWithin ζ (Icc s₀ s₁) t)
          simpa [sub_add_cancel] using this
        linarith [hpA t ht1, hpε t ht1, hpζ' t ht1, hslow1 t ht1]
      have hslow2_n : |derivWithin H (Icc s₀ s₁) t / Hn t| + |derivWithin F (Icc s₀ s₁) t / Fn t| ≤
          2 * ((a t) ^ M * Real.exp (-(γ * a t))) := by
        have hHt : 0 < H t := (hdom t ht1).2.2.2.1
        have hFt : 0 < F t := (hdom t ht1).2.2.2.2
        have hHne : Hn t = H t + ε₁ := by simp only [Hn, hH_eq t ht1]
        have hFne : Fn t = F t + ε₁ := by simp only [Fn, hF_eq t ht1]
        have hHrat : |derivWithin H (Icc s₀ s₁) t / Hn t| ≤ |derivWithin H (Icc s₀ s₁) t / H t| := by
          rw [abs_div, abs_div, hHne, abs_of_pos (show 0 < H t + ε₁ by linarith [hHt, hε₁_pos]), abs_of_pos hHt]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hHt (by linarith [hε₁_pos])
        have hFrat : |derivWithin F (Icc s₀ s₁) t / Fn t| ≤ |derivWithin F (Icc s₀ s₁) t / F t| := by
          rw [abs_div, abs_div, hFne, abs_of_pos (show 0 < F t + ε₁ by linarith [hFt, hε₁_pos]), abs_of_pos hFt]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hFt (by linarith [hε₁_pos])
        linarith [hslow2 t ht1]
      have htb := threshold_slow_bounds hd hdk (ha2_all t ht1) (hthresh (a t) (hdom t ht1).1) hslow1_n hslow2_n
      simpa only [barrierAlpha, ha_eq t ht1] using htb
    have hwζ_n : ∀ t ∈ Icc s₀ s, |deriv (z t) (ζn t)| ≤ Hn t := by
      intro t ht
      have ht1 : t ∈ Icc s₀ s₁ := hIsub ht
      have hb := hζn_band t ht1
      have hp1 : (t, ζn t) ∈ Ω := ⟨ht1, by linarith [hb.2.2.1], hb.2.1.le⟩
      have hp2 : (t, ζ t) ∈ Ω := ⟨ht1, (hζpos t ht1).le, le_rfl⟩
      have hdist : dist (t, ζn t) (t, ζ t) < δw := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          abs_of_nonpos (by linarith [hb.2.1])]
        exact lt_of_lt_of_le (by linarith [hb.1]) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hdw := huc_w (t, ζn t) hp1 (t, ζ t) hp2 hdist
      rw [Real.dist_eq] at hdw
      simp only [Function.uncurry] at hdw
      have htri : |w t (ζn t)| ≤ |w t (ζ t)| + |w t (ζn t) - w t (ζ t)| := by
        have := abs_add_le (w t (ζ t)) (w t (ζn t) - w t (ζ t)); simpa [add_sub_cancel] using this
      have hwζ_t : |w t (ζ t)| ≤ H t := hwζ t ht1
      have hHn_eq : Hn t = H t + ε₁ := by simp only [Hn, hH_eq t ht1]
      change |w t (ζn t)| ≤ Hn t
      rw [hHn_eq]
      linarith only [htri, hwζ_t, hdw]
    have hGbd_n : ∀ t ∈ Icc s₀ s, (∫ x in (0 : ℝ)..ζn t, coldWeight a_ext k t x * |Gn t x|) ≤ Fn t := by
      intro t ht
      have ht1 : t ∈ Icc s₀ s₁ := hIsub ht
      have hb := hζn_band t ht1
      have hζnt_pos : 0 < ζn t := by linarith [hb.2.2.1]
      have hGt_c : ContinuousOn (G t) (Icc 0 (ζ t)) := by
        have hline : ContinuousOn (fun x : ℝ => (t, x)) (Icc 0 (ζ t)) :=
          continuousOn_const.prodMk continuousOn_id
        have h1 := ContinuousOn.comp
          (g := fun p : ℝ × ℝ => deriv (fun r => z r p.2) p.1 - d * deriv (deriv (z p.1)) p.2 +
            A p.1 * p.2 * deriv (z p.1) p.2 - ε p.1 * z p.1 p.2)
          (f := fun x : ℝ => (t, x)) hGeq_c hline (fun x hx => ⟨ht1, hx⟩)
        exact h1.congr fun x hx => hG t ht1 x hx
      have hGnt_c : ContinuousOn (Gn t) (Icc 0 (ζn t)) := by
        have hline : ContinuousOn (fun x : ℝ => (t, x)) (Icc 0 (ζn t)) :=
          continuousOn_const.prodMk continuousOn_id
        have h1 := ContinuousOn.comp (g := Function.uncurry fun r y => deriv (fun u => z u y) r)
          (f := fun x : ℝ => (t, x)) hzt_c hline (fun x hx => hsub_n ⟨ht, hx⟩)
        have h2 := ContinuousOn.comp (g := Function.uncurry fun r y => deriv (deriv (z r)) y)
          (f := fun x : ℝ => (t, x)) hzxx_c hline (fun x hx => hsub_n ⟨ht, hx⟩)
        have h3 := ContinuousOn.comp (g := Function.uncurry w)
          (f := fun x : ℝ => (t, x)) hzx_c hline (fun x hx => hsub_n ⟨ht, hx⟩)
        have h4 := ContinuousOn.comp (g := Function.uncurry z)
          (f := fun x : ℝ => (t, x)) hz.continuousOn hline (fun x hx => hsub_n ⟨ht, hx⟩)
        exact ((h1.sub (continuousOn_const.mul h2)).add
          ((continuousOn_const.mul continuousOn_id).mul h3)).sub (continuousOn_const.mul h4)
      have hW_c : ContinuousOn (fun x => coldWeight a k t x * |G t x|) (Icc 0 (ζ t)) :=
        (coldWeight_continuous_x a k t).continuousOn.mul hGt_c.abs
      have hWn_c : ContinuousOn (fun x => coldWeight a_ext k t x * |Gn t x|) (Icc 0 (ζn t)) :=
        (coldWeight_continuous_x a_ext k t).continuousOn.mul hGnt_c.abs
      have hW_int : IntervalIntegrable (fun x => coldWeight a k t x * |G t x|) volume 0 (ζn t) :=
        (hW_c.mono (Icc_subset_Icc le_rfl hb.2.1.le)).intervalIntegrable_of_Icc (μ := volume) hζnt_pos.le
      have hadd_int : IntervalIntegrable (fun x => coldWeight a k t x * |G t x| + η * Mzw) volume 0 (ζn t) :=
        hW_int.add (intervalIntegrable_const (μ := volume) (c := η * Mzw))
      have hmono := intervalIntegral.integral_mono_on hζnt_pos.le
        (hWn_c.intervalIntegrable_of_Icc (μ := volume) hζnt_pos.le) hadd_int
        fun y hy => by
          have hyζ : y ∈ Icc 0 (ζ t) := ⟨hy.1, le_trans hy.2 hb.2.1.le⟩
          have hW_eq : coldWeight a_ext k t y = coldWeight a k t y := by
            unfold coldWeight; rw [ha_eq t ht1]
          have hWle1 : coldWeight a k t y ≤ 1 := by
            unfold coldWeight
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (div_nonneg (mul_nonneg (by linarith [ha2_all t ht1]) (sq_nonneg y)) (by positivity)))
          have hGdiff : Gn t y = G t y + (An t - A t) * (y * w t y) - (εn t - ε t) * z t y := by
            simp only [Gn, hG t ht1 y hyζ, w]; ring
          have hGabs : |Gn t y| ≤ |G t y| + η * Mzw := by
            rw [hGdiff]
            have h1 := abs_sub (G t y + (An t - A t) * (y * w t y)) ((εn t - ε t) * z t y)
            have h2 := abs_add_le (G t y) ((An t - A t) * (y * w t y))
            rw [abs_mul] at h1
            rw [abs_mul] at h2
            have h3 := mul_le_mul_of_nonneg_right (hpA t ht1).le (abs_nonneg (y * w t y))
            have h4 := mul_le_mul_of_nonneg_right (hpε t ht1).le (abs_nonneg (z t y))
            have h5 := hzw_le (t, y) ⟨ht1, hyζ⟩
            nlinarith [hη_pos]
          rw [hW_eq]
          calc coldWeight a k t y * |Gn t y|
              ≤ coldWeight a k t y * (|G t y| + η * Mzw) :=
                mul_le_mul_of_nonneg_left hGabs (coldWeight_pos a k t y).le
            _ = coldWeight a k t y * |G t y| + coldWeight a k t y * (η * Mzw) := by ring
            _ ≤ coldWeight a k t y * |G t y| + η * Mzw :=
                add_le_add (le_refl (coldWeight a k t y * |G t y|))
                  (mul_le_of_le_one_left (by positivity) hWle1)
      rw [intervalIntegral.integral_add hW_int
        (intervalIntegrable_const (μ := volume) (c := η * Mzw)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hsub_int : (∫ x in (0 : ℝ)..ζn t, coldWeight a k t x * |G t x|) ≤
          ∫ x in (0 : ℝ)..ζ t, coldWeight a k t x * |G t x| := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hW_c.mono (Icc_subset_Icc le_rfl hb.2.1.le)).intervalIntegrable_of_Icc (μ := volume) hζnt_pos.le)
          ((hW_c.mono (Icc_subset_Icc hζnt_pos.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) hb.2.1.le)]
        have hnn : 0 ≤ ∫ x in ζn t..ζ t, coldWeight a k t x * |G t x| :=
          intervalIntegral.integral_nonneg hb.2.1.le fun y _ =>
            mul_nonneg (coldWeight_pos a k t y).le (abs_nonneg _)
        linarith
      have h2ηM : ζn t * (η * Mzw) ≤ ε₁ := by
        have h1 : ζn t * (η * Mzw) ≤ 2 * (η * Mzw) := mul_le_mul_of_nonneg_right hb.2.2.2 (by positivity)
        have h2 : 2 * (η * Mzw) ≤ 2 * (ε₁ / (4 * Mzw) * Mzw) := by
          have := mul_le_mul_of_nonneg_right hη_M hMzw_pos.le
          linarith
        have e : 2 * (ε₁ / (4 * Mzw) * Mzw) = ε₁ / 2 := by field_simp; ring
        linarith
      have hFn_eq : Fn t = F t + ε₁ := by simp only [Fn, hF_eq t ht1]
      rw [hFn_eq]
      linarith [hmono, hsub_int, hGbd t ht1, h2ηM]
    -- Apply `coldgradv5_L1_smooth`
    have hsm := coldgradv5_L1_smooth (a := a_ext) (ζ := ζn) (A := An) (ε := εn) (H := Hn) (F := Fn)
      (z := z) (G := Gn) hd hdk hs_lt hU hsub_n hz ha_cd hζn_cd hAn_cd hεn_cd hHn_cd hFn_cd
      (fun t ht => by rw [ha_eq t (hIsub ht)]; exact ha2_all t (hIsub ht))
      (fun t ht => (hζn_band t (hIsub ht)).2.2.1)
      (fun t ht => (hζn_band t (hIsub ht)).2.2.2)
      (fun t ht => by simp only [Hn, hH_eq t (hIsub ht)]; linarith [(hdom t (hIsub ht)).2.2.2.1])
      (fun t ht => by simp only [Fn, hF_eq t (hIsub ht)]; linarith [(hdom t (hIsub ht)).2.2.2.2])
      (fun t ht => (hconc t ht).1) (fun t ht => (hconc t ht).2.1)
      (fun t ht => (hconc t ht).2.2.1) (fun t ht => (hconc t ht).2.2.2.1)
      (fun t ht => (hconc t ht).2.2.2.2.1)
      (fun t ht => (hconc t ht).2.2.2.2.2.2.1) (fun t ht => (hconc t ht).2.2.2.2.2.2.2.1)
      (fun t ht => (hconc t ht).2.2.2.2.2.2.2.2)
      (fun _ _ _ _ => rfl) (fun t ht => hw0 t (hIsub ht)) hwζ_n hGbd_n
    -- Compare `[0, ζn s]` vs `[0, ζ s]` and `[0, ζn s₀]` vs `[0, ζ s₀]`
    have hbs := hζn_band s hs
    have hb0 := hζn_band s₀ (left_mem_Icc.mpr hs01.le)
    have hInt_eq : (∫ σ in s₀..s, a_ext σ) = ∫ σ in s₀..s, a σ :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le hs_lt.le] at hr; exact ha_eq r (hIsub hr)
    have hLHS_eq : (∫ x in (0 : ℝ)..ζn s, coldWeight a_ext k s x * |deriv (z s) x|) =
        ∫ x in (0 : ℝ)..ζn s, coldWeight a k s x * |w s x| :=
      intervalIntegral.integral_congr fun x _ => by unfold coldWeight; rw [ha_eq s hs]
    have hInit_le : (∫ x in (0 : ℝ)..ζn s₀, coldWeight a_ext k s₀ x * |deriv (z s₀) x|) ≤
        ∫ x in (0 : ℝ)..ζ s₀, coldWeight a k s₀ x * |w s₀ x| := by
      have heq : (∫ x in (0 : ℝ)..ζn s₀, coldWeight a_ext k s₀ x * |deriv (z s₀) x|) =
          ∫ x in (0 : ℝ)..ζn s₀, coldWeight a k s₀ x * |w s₀ x| :=
        intervalIntegral.integral_congr fun x _ => by unfold coldWeight; rw [ha_eq s₀ (left_mem_Icc.mpr hs01.le)]
      rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
        ((hw0_c.mono (Icc_subset_Icc le_rfl hb0.2.1.le)).intervalIntegrable_of_Icc (μ := volume) (by linarith [hb0.2.2.1]))
        ((hw0_c.mono (Icc_subset_Icc (by linarith [hb0.2.2.1]) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hb0.2.1.le)]
      have hnn : 0 ≤ ∫ x in ζn s₀..ζ s₀, coldWeight a k s₀ x * |w s₀ x| :=
        intervalIntegral.integral_nonneg hb0.2.1.le fun y _ =>
          mul_nonneg (coldWeight_pos a k s₀ y).le (abs_nonneg _)
      linarith
    have htail : (∫ x in ζn s..ζ s, coldWeight a k s x * |w s x|) ≤ ε_tol / 2 := by
      have hm := intervalIntegral.integral_mono_on hbs.2.1.le
        ((hws_c.mono (Icc_subset_Icc (by linarith [hbs.2.2.1]) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hbs.2.1.le)
        (intervalIntegrable_const (μ := volume) (c := Mw))
        fun y hy => hws_le y ⟨by linarith [hbs.2.2.1, hy.1], hy.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : ζ s - ζn s ≤ δ₀ := by linarith [hbs.1]
      have hδMw : δ₀ * Mw ≤ ε_tol / 2 := by
        have h1 : δ₀ ≤ ε_tol / (2 * Mw) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 hMw_pos.le
        have e : ε_tol / (2 * Mw) * Mw = ε_tol / 2 := by field_simp
        linarith only [h2, e]
      exact hm.trans ((mul_le_mul_of_nonneg_right hlen hMw_pos.le).trans hδMw)
    have hsplit_s : (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * |w s x|) =
        (∫ x in (0 : ℝ)..ζn s, coldWeight a k s x * |w s x|) +
        ∫ x in ζn s..ζ s, coldWeight a k s x * |w s x| :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hws_c.mono (Icc_subset_Icc le_rfl hbs.2.1.le)).intervalIntegrable_of_Icc (μ := volume) (by linarith [hbs.2.2.1]))
        ((hws_c.mono (Icc_subset_Icc (by linarith [hbs.2.2.1]) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hbs.2.1.le)).symm
    have hWζ_eq : coldWeight a_ext k s (ζn s) = coldWeight a k s (ζn s) := by
      unfold coldWeight; rw [ha_eq s hs]
    have hWζ_ub : coldWeight a k s (ζn s) ≤ coldWeight a k s (ζ s) + ε₁ := by
      have hdW : dist (ζn s) (ζ s) < δW := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hbs.2.1])]
        exact lt_of_lt_of_le (by linarith [hbs.1]) (le_trans (min_le_left _ _) (min_le_right _ _))
      have h1 := hc_W hdW; rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have hWζ_le1 : coldWeight a k s (ζn s) ≤ 1 := by
      unfold coldWeight
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (mul_nonneg has_pos.le (sq_nonneg _)) (by positivity)))
    rw [hLHS_eq, hWζ_eq, hInt_eq, ha_eq s hs, ha_eq s₀ (left_mem_Icc.mpr hs01.le)] at hsm
    simp only [Hn, Fn, hH_eq s hs, hF_eq s hs] at hsm
    have herr_tot : C * a s * ((F s + ε₁) + (H s + ε₁) * coldWeight a k s (ζn s)) ≤
        C * a s * (F s + H s * coldWeight a k s (ζ s)) + ε_tol / 2 := by
      have hstep1 : (H s + ε₁) * coldWeight a k s (ζn s) ≤
          H s * (coldWeight a k s (ζ s) + ε₁) + ε₁ * 1 := by
        have h1 := mul_le_mul_of_nonneg_left hWζ_ub hHs_pos.le
        have h2 := mul_le_mul_of_nonneg_left hWζ_le1 hε₁_pos.le
        linarith
      have hstep2 : C * a s * (ε₁ + H s * ε₁ + ε₁) ≤ ε_tol / 2 := by
        have h1 : C * a s * (ε₁ + H s * ε₁ + ε₁) = C * a s * (2 + H s) * ε₁ := by ring
        have h2 : C * a s * (2 + H s) * ε₁ ≤ C * a s * (2 + H s + 1) * ε₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hε₁_pos.le
        have h3 : C * a s * (2 + H s + 1) * ε₁ = ε_tol / 2 := by
          simp only [ε₁]; field_simp
        linarith only [h1, h2, h3]
      have hCa_nn : 0 ≤ C * a s := by positivity
      have hmul := mul_le_mul_of_nonneg_left (show (F s + ε₁) + (H s + ε₁) * coldWeight a k s (ζn s) ≤
          (F s + H s * coldWeight a k s (ζ s)) + (ε₁ + H s * ε₁ + ε₁) by linarith only [hstep1]) hCa_nn
      have hdist_mul : C * a s * ((F s + H s * coldWeight a k s (ζ s)) + (ε₁ + H s * ε₁ + ε₁)) =
          C * a s * (F s + H s * coldWeight a k s (ζ s)) + C * a s * (ε₁ + H s * ε₁ + ε₁) := by ring
      linarith only [hmul, hdist_mul, hstep2]
    have hinit_coef_nn : 0 ≤ C * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) := by
      have : 0 ≤ a s₀ := by linarith [ha2_all s₀ (left_mem_Icc.mpr hs01.le)]
      positivity
    have hInit_mul := mul_le_mul_of_nonneg_left hInit_le hinit_coef_nn
    rw [hsplit_s]
    linarith only [hsm, htail, herr_tot, hInit_mul]

/-! ### 4. Headline theorems (`coldgradv5_sup`, `coldgradv5_L1`, and `coldgradv5_theorem_proved`) -/

/-- **Headline Theorem `coldgradv5:theorem` (`r = ∞`, weighted `L^∞` gradient transport)**
matching `TRACK_G_gradient_transport.md` (paper lines 21285–21470). -/
theorem coldgradv5_sup {d k γ M : ℝ} (hd : 0 < d) (hdk : d ≤ k) (hγ : 0 < γ) :
    ∃ a₀ C D c : ℝ, 1 ≤ a₀ ∧ 0 < c ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (s₀ s₁ : ℝ), s₀ ≤ s₁ →
        ∀ (a ζ A ε H F : ℝ → ℝ) (z : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (S₀ : ℝ),
          IsOpen U →
          {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U →
          ContDiffOn ℝ ⊤ (Function.uncurry z) U →
          ContDiff ℝ 1 a → ContDiff ℝ 1 ζ → ContDiff ℝ 1 H → ContDiff ℝ 1 F →
          Continuous A → Continuous ε →
          (∀ t ∈ Icc s₀ s₁, a₀ ≤ a t ∧ 1 / 2 ≤ ζ t ∧ ζ t ≤ 2 ∧ 0 < H t ∧ 0 < F t) →
          (∀ t ∈ Icc s₀ s₁, |A t - a t| + |ε t| + |deriv a t| + |deriv ζ t| ≤
            (a t) ^ M * Real.exp (-(γ * a t))) →
          (∀ t ∈ Icc s₀ s₁, |deriv H t / H t| + |deriv F t / F t| ≤
            (a t) ^ M * Real.exp (-(γ * a t))) →
          (∀ t ∈ Icc s₀ s₁, deriv (z t) 0 = 0 ∧ |deriv (z t) (ζ t)| ≤ H t) →
          (∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
            coldWeight a k t x *
              |deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
                A t * x * deriv (z t) x - ε t * z t x| ≤ F t) →
          (∀ y ∈ Icc 0 (ζ s₀), coldWeight a k s₀ y * |deriv (z s₀) y| ≤ S₀) →
          ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
            coldWeight a k s x * |deriv (z s) x| ≤
              C * a s ^ D * (F s + H s * coldWeight a k s (ζ s)) +
              C * a s₀ ^ D * Real.exp (-(c * ∫ σ in s₀..s, a σ)) * S₀ := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  obtain ⟨a₀, ha₀2, hthresh⟩ := exists_gradTransport_threshold (M := M) hd hdk hγ
  refine ⟨a₀, smoothSupConst d k, 1, d / (4 * k), by linarith, by positivity,
    le_trans zero_le_one (smoothSupConst_ge_one d k), zero_le_one, ?_⟩
  intro s₀ s₁ hs01 a ζ A ε H F z U S₀ hU hsub hz ha hζ hH hF hA hε hdom hslow1 hslow2 hbdry hGbd hS₀ s hs x hx
  simp only [Real.rpow_one]
  rcases hs01.eq_or_lt with h01 | hlt
  · have hss : s = s₀ := le_antisymm (h01 ▸ hs.2) hs.1
    rw [hss] at hx ⊢
    rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hs0_mem : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
    have hS₀nn : 0 ≤ S₀ := le_trans (mul_nonneg (coldWeight_pos a k s₀ x).le (abs_nonneg _)) (hS₀ x hx)
    have h1 : 1 ≤ smoothSupConst d k * a s₀ :=
      one_le_mul_of_one_le_of_one_le (smoothSupConst_ge_one d k) (by linarith [(hdom s₀ hs0_mem).1])
    have h2 : S₀ ≤ smoothSupConst d k * a s₀ * S₀ := le_mul_of_one_le_left hS₀nn h1
    have h3 : 0 ≤ smoothSupConst d k * a s₀ * (F s₀ + H s₀ * coldWeight a k s₀ (ζ s₀)) := by
      have := smoothSupConst_ge_one d k
      have := (hdom s₀ hs0_mem).2.2.2.1.le
      have := (hdom s₀ hs0_mem).2.2.2.2.le
      have := (coldWeight_pos a k s₀ (ζ s₀)).le
      have : 0 ≤ a s₀ := by linarith [(hdom s₀ hs0_mem).1]
      positivity
    linarith [hS₀ x hx]
  · have hdWithin : ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → ∀ t ∈ Icc s₀ s₁,
        derivWithin f (Icc s₀ s₁) t = deriv f t := fun hf t ht =>
      (hf.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt t ht)
    exact coldgradv5_sup_core hd hdk hlt ha₀2 hthresh hU hsub (hz.of_le le_top)
      ha.contDiffOn hζ.contDiffOn hH.contDiffOn hF.contDiffOn hA.continuousOn hε.continuousOn
      hdom
      (fun t ht => by rw [hdWithin ha t ht, hdWithin hζ t ht]; exact hslow1 t ht)
      (fun t ht => by rw [hdWithin hH t ht, hdWithin hF t ht]; exact hslow2 t ht)
      (fun _ _ _ _ => rfl)
      (fun t ht => (hbdry t ht).1) (fun t ht => (hbdry t ht).2)
      hGbd hS₀ s hs x hx

/-- **Headline Theorem `coldgradv5:theorem` (`r = 1`, weighted `L¹` gradient transport)**
matching `TRACK_G_gradient_transport.md` (paper lines 21285–21470). -/
theorem coldgradv5_L1 {d k γ M : ℝ} (hd : 0 < d) (hdk : d ≤ k) (hγ : 0 < γ) :
    ∃ a₀ C D c : ℝ, 1 ≤ a₀ ∧ 0 < c ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (s₀ s₁ : ℝ), s₀ ≤ s₁ →
        ∀ (a ζ A ε H F : ℝ → ℝ) (z : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)),
          IsOpen U →
          {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U →
          ContDiffOn ℝ ⊤ (Function.uncurry z) U →
          ContDiff ℝ 1 a → ContDiff ℝ 1 ζ → ContDiff ℝ 1 H → ContDiff ℝ 1 F →
          Continuous A → Continuous ε →
          (∀ t ∈ Icc s₀ s₁, a₀ ≤ a t ∧ 1 / 2 ≤ ζ t ∧ ζ t ≤ 2 ∧ 0 < H t ∧ 0 < F t) →
          (∀ t ∈ Icc s₀ s₁, |A t - a t| + |ε t| + |deriv a t| + |deriv ζ t| ≤
            (a t) ^ M * Real.exp (-(γ * a t))) →
          (∀ t ∈ Icc s₀ s₁, |deriv H t / H t| + |deriv F t / F t| ≤
            (a t) ^ M * Real.exp (-(γ * a t))) →
          (∀ t ∈ Icc s₀ s₁, deriv (z t) 0 = 0 ∧ |deriv (z t) (ζ t)| ≤ H t) →
          (∀ t ∈ Icc s₀ s₁,
            (∫ x in (0 : ℝ)..ζ t, coldWeight a k t x *
              |deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
                A t * x * deriv (z t) x - ε t * z t x|) ≤ F t) →
          ∀ s ∈ Icc s₀ s₁,
            (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * |deriv (z s) x|) ≤
              C * a s ^ D * (F s + H s * coldWeight a k s (ζ s)) +
              C * a s₀ ^ D * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                (∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y|) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  obtain ⟨a₀, ha₀2, hthresh⟩ := exists_gradTransport_threshold (M := M) hd hdk hγ
  refine ⟨a₀, smoothL1Const d k, 1, d / (4 * k), by linarith, by positivity,
    le_trans zero_le_one (smoothL1Const_ge_one d k), zero_le_one, ?_⟩
  intro s₀ s₁ hs01 a ζ A ε H F z U hU hsub hz ha hζ hH hF hA hε hdom hslow1 hslow2 hbdry hGbd s hs
  simp only [Real.rpow_one]
  rcases hs01.eq_or_lt with h01 | hlt
  · have hss : s = s₀ := le_antisymm (h01 ▸ hs.2) hs.1
    rw [hss]
    rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hs0_mem : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
    have hI0_nn : 0 ≤ ∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y| :=
      intervalIntegral.integral_nonneg (by linarith [(hdom s₀ hs0_mem).2.1]) fun y _ =>
        mul_nonneg (coldWeight_pos a k s₀ y).le (abs_nonneg _)
    have h1 : 1 ≤ smoothL1Const d k * a s₀ :=
      one_le_mul_of_one_le_of_one_le (smoothL1Const_ge_one d k) (by linarith [(hdom s₀ hs0_mem).1])
    have h2 := le_mul_of_one_le_left hI0_nn h1
    have h3 : 0 ≤ smoothL1Const d k * a s₀ * (F s₀ + H s₀ * coldWeight a k s₀ (ζ s₀)) := by
      have := smoothL1Const_ge_one d k
      have := (hdom s₀ hs0_mem).2.2.2.1.le
      have := (hdom s₀ hs0_mem).2.2.2.2.le
      have := (coldWeight_pos a k s₀ (ζ s₀)).le
      have : 0 ≤ a s₀ := by linarith [(hdom s₀ hs0_mem).1]
      positivity
    linarith
  · have hdWithin : ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → ∀ t ∈ Icc s₀ s₁,
        derivWithin f (Icc s₀ s₁) t = deriv f t := fun hf t ht =>
      (hf.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt t ht)
    exact coldgradv5_L1_core hd hdk hlt ha₀2 hthresh hU hsub (hz.of_le le_top)
      ha.contDiffOn hζ.contDiffOn hH.contDiffOn hF.contDiffOn hA.continuousOn hε.continuousOn
      hdom
      (fun t ht => by rw [hdWithin ha t ht, hdWithin hζ t ht]; exact hslow1 t ht)
      (fun t ht => by rw [hdWithin hH t ht, hdWithin hF t ht]; exact hslow2 t ht)
      (fun _ _ _ _ => rfl)
      (fun t ht => (hbdry t ht).1) (fun t ht => (hbdry t ht).2)
      hGbd s hs

/-- **Headline Theorem matching `ThermoBlowup.Dyn.coldgradv5_theorem_statement'` (`DynStmtR2.lean`)**:
proves both the independent `r = 1` (`coldL1Norm`) and `r = ∞` (`coldSupNorm`) conclusions of
Theorem `coldgradv5:theorem` with a single linear `PosPoly`. -/
theorem coldgradv5_theorem_proved : ThermoBlowup.Dyn.coldgradv5_theorem_statement' := by
  intro d k γ M hd hdk hγ _hM
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  obtain ⟨a₀, ha₀2, hthresh⟩ := exists_gradTransport_threshold (M := M) hd hdk hγ
  set C : ℝ := max (smoothSupConst d k) (smoothL1Const d k)
  have hC1 : 1 ≤ C := le_trans (smoothSupConst_ge_one d k) (le_max_left _ _)
  set N : ThermoBlowup.Dyn.PosPoly :=
    ThermoBlowup.Dyn.PosPoly.linear 1 C one_pos (le_trans zero_le_one hC1)
  refine ⟨a₀, d / (4 * k), N, by linarith, by positivity, ?_⟩
  intro s₀ s₁ a ζ A ε H z G U hs01 hU hsub hz ha hζ hH hA hε hdom hpde hbdry
  have hG_eq : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x := fun t ht x hx => by
    linarith [hpde t ht x hx]
  have hNeval : ∀ r : ℝ, N.eval r = 1 + C * r := fun r =>
    ThermoBlowup.Dyn.PosPoly.eval_linear 1 C one_pos (le_trans zero_le_one hC1) r
  have hL1_conv : ∀ {t : ℝ} {g : ℝ → ℝ}, t ∈ Icc s₀ s₁ →
      ThermoBlowup.Dyn.coldL1Norm (a t) k (ζ t) g =
        ∫ x in (0 : ℝ)..ζ t, coldWeight a k t x * |g x| := fun {t} {g} ht => by
    unfold ThermoBlowup.Dyn.coldL1Norm coldWeight
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [(hdom t ht).2.1])]
  constructor
  · -- Conjunct 1: independent `r = 1` (`coldL1Norm`) conclusion
    intro F1 hF1 hF1_hyp s hs
    rw [hL1_conv hs, hL1_conv (left_mem_Icc.mpr hs01.le)]
    have hcore := coldgradv5_L1_core hd hdk hs01 ha₀2 hthresh hU hsub (hz.of_le le_top)
      ha hζ hH hF1 hA hε
      (fun t ht => ⟨(hdom t ht).1, (hdom t ht).2.1, (hdom t ht).2.2.1, (hdom t ht).2.2.2.1, (hF1_hyp t ht).1⟩)
      (fun t ht => (hdom t ht).2.2.2.2)
      (fun t ht => (hF1_hyp t ht).2.1)
      hG_eq
      (fun t ht => (hbdry t ht).1) (fun t ht => (hbdry t ht).2)
      (fun t ht => by rw [← hL1_conv ht]; exact (hF1_hyp t ht).2.2) s hs
    refine hcore.trans ?_
    have hCL1_le : smoothL1Const d k * a s ≤ N.eval (a s) := by
      rw [hNeval]
      have h1 : smoothL1Const d k ≤ C := le_max_right _ _
      have has_nn : 0 ≤ a s := by linarith [(hdom s hs).1]
      nlinarith
    have hCL1_0 : smoothL1Const d k * a s₀ ≤ N.eval (a s₀) := by
      rw [hNeval]
      have h1 : smoothL1Const d k ≤ C := le_max_right _ _
      have ha0_nn : 0 ≤ a s₀ := by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).1]
      nlinarith
    have hterm1_nn : 0 ≤ F1 s + H s * coldWeight a k s (ζ s) :=
      add_nonneg (hF1_hyp s hs).1.le
        (mul_nonneg (hdom s hs).2.2.2.1.le (coldWeight_pos a k s (ζ s)).le)
    have hterm2_nn : 0 ≤ Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) *
        ∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y| :=
      mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).2.1])
          fun y _ => mul_nonneg (coldWeight_pos a k s₀ y).le (abs_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right hCL1_le hterm1_nn
    have h2 := mul_le_mul_of_nonneg_right hCL1_0 hterm2_nn
    unfold coldWeight at h1 h2 ⊢
    linarith [h1, h2]
  · -- Conjunct 2: independent `r = ∞` (`coldSupNorm`) conclusion
    intro Finf hFinf hFinf_hyp s hs
    obtain ⟨_, hzx_c, _, _, _, _, _, _, _, _, _, _, _⟩ := smooth_pde_partials hU (hz.of_le le_top)
    set S₀ := ThermoBlowup.Dyn.coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀))
    have hbdd0 : BddAbove ((fun x => Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |deriv (z s₀) x|) '' Icc 0 (ζ s₀)) := by
      have hc : ContinuousOn (fun x => Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |deriv (z s₀) x|) (Icc 0 (ζ s₀)) :=
        (coldWeight_continuous_x a k s₀).continuousOn.mul
          (ContinuousOn.comp (g := Function.uncurry fun t x => deriv (z t) x) (f := fun x : ℝ => (s₀, x))
            hzx_c (continuousOn_const.prodMk continuousOn_id)
            (fun x hx => hsub ⟨left_mem_Icc.mpr hs01.le, hx⟩)).abs
      exact (isCompact_Icc.image_of_continuousOn hc).bddAbove
    have hS₀_le : ∀ y ∈ Icc 0 (ζ s₀), coldWeight a k s₀ y * |deriv (z s₀) y| ≤ S₀ := fun y hy =>
      le_csSup hbdd0 ⟨y, hy, rfl⟩
    have hcore := coldgradv5_sup_core (S₀ := S₀) hd hdk hs01 ha₀2 hthresh hU hsub (hz.of_le le_top)
      ha hζ hH hFinf hA hε
      (fun t ht => ⟨(hdom t ht).1, (hdom t ht).2.1, (hdom t ht).2.2.1, (hdom t ht).2.2.2.1, (hFinf_hyp t ht).1⟩)
      (fun t ht => (hdom t ht).2.2.2.2)
      (fun t ht => (hFinf_hyp t ht).2.1)
      hG_eq
      (fun t ht => (hbdry t ht).1) (fun t ht => (hbdry t ht).2)
      (fun t ht x hx => (hFinf_hyp t ht).2.2 x hx) hS₀_le s hs
    have hne : ((fun x => Real.exp (-(a s * x ^ 2 / (2 * k))) * |deriv (z s) x|) '' Icc 0 (ζ s)).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, by linarith [(hdom s hs).2.1]⟩, rfl⟩⟩
    unfold ThermoBlowup.Dyn.coldSupNorm
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (hcore x hx).trans ?_
    have hCsup_le : smoothSupConst d k * a s ≤ N.eval (a s) := by
      rw [hNeval]
      have h1 : smoothSupConst d k ≤ C := le_max_left _ _
      have has_nn : 0 ≤ a s := by linarith [(hdom s hs).1]
      nlinarith
    have hCsup_0 : smoothSupConst d k * a s₀ ≤ N.eval (a s₀) := by
      rw [hNeval]
      have h1 : smoothSupConst d k ≤ C := le_max_left _ _
      have ha0_nn : 0 ≤ a s₀ := by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).1]
      nlinarith
    have hS₀_nn : 0 ≤ S₀ :=
      le_trans (mul_nonneg (coldWeight_pos a k s₀ 0).le (abs_nonneg _))
        (hS₀_le 0 ⟨le_rfl, by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).2.1]⟩)
    have hterm1_nn : 0 ≤ Finf s + H s * coldWeight a k s (ζ s) :=
      add_nonneg (hFinf_hyp s hs).1.le
        (mul_nonneg (hdom s hs).2.2.2.1.le (coldWeight_pos a k s (ζ s)).le)
    have hterm2_nn : 0 ≤ Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ :=
      mul_nonneg (Real.exp_pos _).le hS₀_nn
    have h1 := mul_le_mul_of_nonneg_right hCsup_le hterm1_nn
    have h2 := mul_le_mul_of_nonneg_right hCsup_0 hterm2_nn
    unfold coldWeight at h1 h2 ⊢
    linarith [h1, h2]

end ThermoBlowup.GradTransport
