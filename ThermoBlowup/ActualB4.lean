/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 4: the temperature slope and the
hot control.

* `RowGrowth`: the qualitative growth of a row (`(directv4:qualitative-growth)`): linear bounds of
  `u, v, u', v'` on `[0, ∞)` and the vanishing Gaussian fluxes; `rowGrowth_of_data` from
  `ampRow_tail`.
* `integrableOn_gw_of_poly`: `m g` is integrable on `(ξ, ∞)` when `g` is continuous with
  polynomial growth.
* `RowODE.flux_v_tail`: `m(ξ)v'(ξ) = -∫_ξ^∞ m(λv - Fς)`.
* `actual_slope_hot`: Lemma `directv4:lem:psiv-hot` on `[ξ₊, ∞)`:
  `|v'(t)| ≤ 3|λ|S/a + (A₊ + 18LS)·575νPe^{-(η(t)-20)/50} + (A₊ + 6LS)e^{-P/50}/(2a)`.
* `actual_v_hot_int`: `(directv4:eq:psiv-hot-int)`.
-/
import ThermoBlowup.ActualB3

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

/-! ### Integrability against the Gaussian weight -/

/-- `m g` is integrable on `(ξ, ∞)` if `g` is continuous on `[ξ, ∞)` with `|g| ≤ C(1 + t)^r`. -/
lemma integrableOn_gw_of_poly {a ξ C r : ℝ} (ha : 0 < a) (hξ : 0 ≤ ξ) (hr : 0 ≤ r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici ξ)) (hb : ∀ t, ξ ≤ t → |g t| ≤ C * (1 + t) ^ r) :
    IntegrableOn (fun t => gw a t * g t) (Ioi ξ) := by
  have hI : IntegrableOn (fun t : ℝ => (1 + t) ^ r * gw a t) (Ioi ξ) :=
    (integrableOn_poly_gw' hr ha).mono_set (Ioi_subset_Ioi hξ)
  refine (hI.const_mul C).mono' ?_ ?_
  · exact ((continuous_gw a).continuousOn.mul (hg.mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a t)]
    have := hb t (le_of_lt ht)
    have hg0 := (gw_pos a t).le
    calc gw a t * |g t| ≤ gw a t * (C * (1 + t) ^ r) := mul_le_mul_of_nonneg_left this hg0
      _ = C * ((1 + t) ^ r * gw a t) := by ring

/-- A continuous function on `[0, ∞)` with `|g(t)| ≤ Ct^{1/2}` for `t ≥ R` has linear growth. -/
lemma linear_growth_of_tail {g : ℝ → ℝ} {R C : ℝ} (hR : 1 ≤ R) (hg : ContinuousOn g (Ici 0))
    (htail : ∀ t ≥ R, |g t| ≤ C * t ^ (1 / 2 : ℝ)) :
    ∃ C' : ℝ, ∀ t, 0 ≤ t → |g t| ≤ C' * (1 + t) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hg.mono Icc_subset_Ici_self)
  refine ⟨|B| + |C|, fun t ht => ?_⟩
  have h1t : 0 ≤ 1 + t := by linarith
  by_cases htR : t ≤ R
  · have h := hB t ⟨ht, htR⟩
    rw [Real.norm_eq_abs] at h
    have : |B| + |C| ≤ (|B| + |C|) * (1 + t) := by
      have : 0 ≤ |B| + |C| := by positivity
      nlinarith
    linarith [le_abs_self B, abs_nonneg C]
  · push Not at htR
    have h := htail t htR.le
    have ht0 : 0 < t := by linarith
    have hs : t ^ (1 / 2 : ℝ) ≤ 1 + t := by
      rw [← Real.sqrt_eq_rpow]
      have := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t] : t ≤ (1 + t) ^ 2)
      rw [Real.sqrt_sq h1t] at this
      exact this
    have h2 : C * t ^ (1 / 2 : ℝ) ≤ |C| * (1 + t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg C))
    have h3 : 0 ≤ |B| * (1 + t) := by positivity
    nlinarith

/-- **The qualitative growth of a row** (`(directv4:qualitative-growth)`, Lemma
`directv4:tail-growth`): `u, v, u', v'` have linear growth on `[0, ∞)`, and the Gaussian fluxes
`mv'`, `m(u' + a(L - 1)xu)` tend to `0`. -/
structure RowGrowth (a ν : ℝ) (u u' v v' : ℝ → ℝ) : Prop where
  lin : ∃ C : ℝ, ∀ x, 0 ≤ x →
    |u x| ≤ C * (1 + x) ∧ |v x| ≤ C * (1 + x) ∧ |u' x| ≤ C * (1 + x) ∧ |v' x| ≤ C * (1 + x)
  limv : Tendsto (fun x => gw a x * v' x) atTop (𝓝 0)
  limu : Tendsto (fun x => gw a x * (u' x + a * (ν⁻¹ - 1) * x * u x)) atTop (𝓝 0)

variable {K K' : ℝ → ℝ → ℝ}

/-- **The actual row has the qualitative growth** (`ampRow_tail`). -/
theorem rowGrowth_of_data (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
      (φ : (ouDomain ha).prod (ouDomain ha))
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
      RowGrowth (mZero K K' β ν).2.2.2.1 ν
        (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
        (fun x => (ouRepD ha wu x).re)
        (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
        (fun x => (ouRepD ha wv x).re) := by
  obtain ⟨β₀, htail⟩ := ampRow_tail hF (N₀ := N₀) hν1 hν2
  refine ⟨β₀, fun β hβ ha P lamA φ ψ wu wv D => ?_⟩
  obtain ⟨R, hR1, C, hbd, hlv, hlu⟩ := htail β hβ ha P lamA φ ψ wu wv D
  have Rd := rowODE_of_data D
  have hR0 : 0 < R := by linarith
  have hpow : ∀ x ≥ R, x ^ (-(3 / 2) : ℝ) ≤ x ^ (1 / 2 : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpow' : ∀ x ≥ R, x ^ (-(1 / 2) : ℝ) ≤ x ^ (1 / 2 : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hC0 : 0 ≤ C := by
    have h := (hbd R le_rfl).1
    have hp : 0 < R ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hR0 _
    by_contra hneg
    push Not at hneg
    have : C * R ^ (-(3 / 2) : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg ((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) R).re)]
  obtain ⟨C1, h1⟩ := linear_growth_of_tail hR1 Rd.cu (fun x hx =>
    (hbd x hx).1.trans (mul_le_mul_of_nonneg_left (hpow x hx) hC0))
  obtain ⟨C2, h2⟩ := linear_growth_of_tail hR1 Rd.cv (fun x hx => (hbd x hx).2.1)
  obtain ⟨C3, h3⟩ := linear_growth_of_tail hR1 Rd.cu' (fun x hx => by
    have h := (hbd x hx).2.2
    have := abs_nonneg (ouRepD ha wv x).re
    exact (le_trans (by linarith) h).trans (mul_le_mul_of_nonneg_left (hpow' x hx) hC0))
  obtain ⟨C4, h4⟩ := linear_growth_of_tail hR1 Rd.cv' (fun x hx => by
    have h := (hbd x hx).2.2
    have := abs_nonneg (ouRepD ha wu x).re
    exact (le_trans (by linarith) h).trans (mul_le_mul_of_nonneg_left (hpow' x hx) hC0))
  refine ⟨⟨|C1| + |C2| + |C3| + |C4|, fun x hx => ?_⟩, hlv, hlu⟩
  have hx1 : 0 ≤ 1 + x := by linarith
  have k1 := h1 x hx
  have k2 := h2 x hx
  have k3 := h3 x hx
  have k4 := h4 x hx
  have b1 : C1 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg C3, abs_nonneg C4]
  have b2 : C2 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C3, abs_nonneg C4]
  have b3 : C3 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C3, abs_nonneg C1, abs_nonneg C2, abs_nonneg C4]
  have b4 : C4 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C4, abs_nonneg C1, abs_nonneg C2, abs_nonneg C3]
  have a1 := mul_le_mul_of_nonneg_right b1 hx1
  have a2 := mul_le_mul_of_nonneg_right b2 hx1
  have a3 := mul_le_mul_of_nonneg_right b3 hx1
  have a4 := mul_le_mul_of_nonneg_right b4 hx1
  exact ⟨k1.trans a1, k2.trans a2, k3.trans a3, k4.trans a4⟩

/-! ### The temperature flux from the right -/

section Slope

variable {a ν lam μ P c₀ Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **The second form of `(directv4:eq:F1)`** at `ξ > 0`:
`m(ξ)v'(ξ) = -∫_ξ^∞ m(λv - F·1·ς)`, `ς = -u + ν⁻¹v`. -/
theorem RowODE.flux_v_tail (R : RowODE a ν lam μ E F u u' v v') {ξ : ℝ} (hξ : 0 < ξ)
    (hlim : Tendsto (fun x => gw a x * v' x) atTop (𝓝 0))
    (hint : IntegrableOn (fun t => gw a t * (lam * v t - F t * 1 * (-u t + ν⁻¹ * v t)))
      (Ioi ξ)) :
    gw a ξ * v' ξ = -∫ t in Ioi ξ, gw a t * (lam * v t - F t * 1 * (-u t + ν⁻¹ * v t)) := by
  have hd : ∀ x ∈ Ici ξ, HasDerivAt (fun x => gw a x * v' x)
      (gw a x * (lam * v x - F x * 1 * (-u x + ν⁻¹ * v x))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hξ hx
    have h1 := (hasDerivAt_gaussExpW a x).mul (R.dv' x hx0)
    refine h1.congr_deriv ?_
    unfold gw
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [h]
  ring

/-- `∫_t^2 F ≤ 575νPe^{-(η(t) - 20)/50}` on the hot interval, from `E ≤ νP²/2` and (H3)(iii). -/
lemma hot_reaction_integral (H : DirectHyp a ν μ P c₀ Cq E F f f') {t : ℝ} (ht0 : 0 ≤ t)
    (ht2 : t ≤ 2) (htZ : 20 ≤ c₀ + P * (t - 1)) :
    ∫ x in t..2, F x * 1 ≤ 575 * ν * P * exp (-((c₀ + P * (t - 1) - 20) / 50)) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  set A := ν * P ^ 2 / 2 * 23 with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ x ∈ Icc t 2, F x * 1 ≤ A * exp (-(1 / 50) * ((c₀ - P - 20) + P * x)) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ht0 hx.1
    have hxZ : 20 ≤ c₀ + P * (x - 1) := by
      have : P * (t - 1) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hP0.le
      linarith
    rw [mul_one, H.hF x hx0]
    have hE := (H.hE x hx0).2
    have hE0 := (H.hE x hx0).1
    have hf := H.hH3iii x hxZ hx.2
    have hf0 := (H.henv x hx0).1
    have e : -(1 / 50) * ((c₀ - P - 20) + P * x) = -((c₀ + P * (x - 1) - 20) / 50) := by ring
    rw [e, hA]
    calc E x * f x ≤ ν * P ^ 2 / 2 * (23 * exp (-((c₀ + P * (x - 1) - 20) / 50))) :=
          mul_le_mul hE hf hf0.le (by positivity)
      _ = ν * P ^ 2 / 2 * 23 * exp (-((c₀ + P * (x - 1) - 20) / 50)) := by ring
  have hFc : ContinuousOn (fun x => F x * 1) (Icc t 2) :=
    ((H.hFc.mono fun x (hx : x ∈ Icc t 2) => mem_Ici.mpr (le_trans ht0 hx.1)).mul
      continuousOn_const)
  have hcont : Continuous fun x => A * exp (-(1 / 50) * ((c₀ - P - 20) + P * x)) := by fun_prop
  calc ∫ x in t..2, F x * 1 ≤ ∫ x in t..2, A * exp (-(1 / 50) * ((c₀ - P - 20) + P * x)) :=
        intervalIntegral.integral_mono_on ht2 (hFc.intervalIntegrable_of_Icc ht2)
          (hcont.intervalIntegrable _ _) hpt
    _ ≤ A / (1 / 50 * P) * exp (-(1 / 50) * ((c₀ - P - 20) + P * t)) :=
        integral_exp_affine_le hA0 (by norm_num) hP0 ht2
    _ = 575 * ν * P * exp (-((c₀ + P * (t - 1) - 20) / 50)) := by
        rw [hA, show -(1 / 50) * ((c₀ - P - 20) + P * t) = -((c₀ + P * (t - 1) - 20) / 50) by
          ring]
        field_simp
        ring

/-- **Lemma `directv4:lem:psiv-hot` for a solution of the adjoint system** on `[ξ₊, ∞)`
(`η(ξ₊) ≥ 20`): `|v'(t)| ≤ 3|λ|S/a + (A + 18LS)·575νPe^{-(η(t) - 20)/50} + (A + 6LS)e^{-P/50}/(2a)`
whenever `|v| ≤ S(1 + t)` and `|ς| ≤ A + 6LS(1 + t)` there. -/
theorem actual_slope_hot (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P c₀ Cq E F f f') (G : RowGrowth a ν u u' v v') {ξp S A : ℝ}
    (hξp1 : 1 / 2 ≤ ξp) (hξpZ : 20 ≤ c₀ + P * (ξp - 1)) (hS0 : 0 ≤ S) (hA0 : 0 ≤ A)
    (hS : ∀ t ≥ ξp, |v t| ≤ S * (1 + t))
    (hς : ∀ t ≥ ξp, |-u t + ν⁻¹ * v t| ≤ A + 6 * ν⁻¹ * S * (1 + t)) :
    ∀ t ≥ ξp, |v' t| ≤ 3 * |lam| * S / a +
      (A + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((c₀ + P * (t - 1) - 20) / 50))) +
      (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨C, hC⟩ := G.lin
  -- integrability of the flux integrand
  have hint : ∀ t, 0 ≤ t → IntegrableOn
      (fun x => gw a x * (lam * v x - F x * 1 * (-u x + ν⁻¹ * v x))) (Ioi t) := by
    intro t ht
    refine integrableOn_gw_of_poly (C := |lam| * |C| + ν * P ^ 2 / 2 * P * (|C| + ν⁻¹ * |C|))
      (r := 2) ha0 ht (by norm_num) ?_ ?_
    · refine ((continuousOn_const.mul R.cv).sub (((H.hFc.mul continuousOn_const).mul
        (R.cu.neg.add (continuousOn_const.mul R.cv))))).mono ?_
      exact fun x hx => mem_Ici.mpr (le_trans ht hx)
    · intro x hx
      have hx0 : 0 ≤ x := le_trans ht hx
      obtain ⟨c1, c2, -, -⟩ := hC x hx0
      have hx1 : 1 ≤ 1 + x := by linarith
      have hp : (1 + x) ^ (2 : ℝ) = (1 + x) ^ 2 := Real.rpow_two _
      rw [hp]
      have hF0 : 0 ≤ F x := by rw [H.hF x hx0]; exact mul_nonneg (H.hE x hx0).1 (H.henv x hx0).1.le
      have hFle : F x ≤ ν * P ^ 2 / 2 * P * (1 + x) := by
        rw [H.hF x hx0]
        have h1 := (H.hE x hx0).2
        have h2 := (H.henv x hx0).2
        have h3 : f 0 * (1 + x) ^ (1 / 4 : ℝ) ≤ P * (1 + x) := by
          have h4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
            have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
            rwa [Real.rpow_one] at this
          have hf00 : 0 ≤ f 0 := (H.henv 0 le_rfl).1.le
          exact mul_le_mul H.hf0 h4 (by positivity) hP0.le
        calc E x * f x ≤ ν * P ^ 2 / 2 * (P * (1 + x)) :=
              mul_le_mul h1 (h2.trans h3) (H.henv x hx0).1.le (by positivity)
          _ = ν * P ^ 2 / 2 * P * (1 + x) := by ring
      have hCa : |C| * (1 + x) ≥ |C * (1 + x)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + x)]
      have hu : |u x| ≤ |C| * (1 + x) := c1.trans (le_abs_self _ |>.trans hCa)
      have hv : |v x| ≤ |C| * (1 + x) := c2.trans (le_abs_self _ |>.trans hCa)
      have hς' : |-u x + ν⁻¹ * v x| ≤ (|C| + ν⁻¹ * |C|) * (1 + x) := by
        calc |-u x + ν⁻¹ * v x| ≤ |u x| + ν⁻¹ * |v x| := by
              have := abs_add_le (-u x) (ν⁻¹ * v x)
              rwa [abs_neg, abs_mul, abs_of_nonneg hL0] at this
          _ ≤ |C| * (1 + x) + ν⁻¹ * (|C| * (1 + x)) := by gcongr
          _ = (|C| + ν⁻¹ * |C|) * (1 + x) := by ring
      calc |lam * v x - F x * 1 * (-u x + ν⁻¹ * v x)| =
            |lam * v x - F x * (-u x + ν⁻¹ * v x)| := by rw [mul_one]
        _ ≤ |lam| * |v x| + F x * |-u x + ν⁻¹ * v x| := by
            have := abs_sub (lam * v x) (F x * (-u x + ν⁻¹ * v x))
            rwa [abs_mul, abs_mul, abs_of_nonneg hF0] at this
        _ ≤ |lam| * (|C| * (1 + x)) + ν * P ^ 2 / 2 * P * (1 + x) *
              ((|C| + ν⁻¹ * |C|) * (1 + x)) := by
            gcongr
        _ ≤ (|lam| * |C| + ν * P ^ 2 / 2 * P * (|C| + ν⁻¹ * |C|)) * (1 + x) ^ 2 := by
            have h1 : |lam| * (|C| * (1 + x)) ≤ |lam| * |C| * (1 + x) ^ 2 := by
              have : (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
              have h0 : 0 ≤ |lam| * |C| := by positivity
              calc |lam| * (|C| * (1 + x)) = |lam| * |C| * (1 + x) := by ring
                _ ≤ |lam| * |C| * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left this h0
            nlinarith
  intro t ht
  have ht0 : 0 < t := by linarith
  have hflux := R.flux_v_tail ht0 G.limv (hint t ht0.le)
  have hS' : ∀ x ≥ t, |v x| ≤ S * (1 + x) := fun x hx => hS x (le_trans ht hx)
  have hς'' : ∀ x ≥ t, |-u x + ν⁻¹ * v x| ≤ A + 6 * ν⁻¹ * S * (1 + x) := fun x hx =>
    hς x (le_trans ht hx)
  have hEf0 : ∀ x ≥ t, 0 ≤ F x * 1 := fun x hx => by
    have hx0 : 0 ≤ x := by linarith
    rw [mul_one, H.hF x hx0]; exact mul_nonneg (H.hE x hx0).1 (H.henv x hx0).1.le
  have hEf : ∀ x ≥ (2 : ℝ), F x * 1 * (1 + x) ≤ exp (-(P / 50)) := fun x hx => by
    have hx0 : 0 ≤ x := by linarith
    rw [mul_one, H.hF x hx0]
    have h := H.hH3iv x hx
    rwa [le_div_iff₀ (by linarith)] at h
  have hmid : 0 ≤ (A + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((c₀ + P * (t - 1) - 20) / 50))) := by
    positivity
  by_cases ht2 : 2 ≤ t
  · have h := psiv_hot_far (E := F) (f := fun _ => 1) (ς := fun x => -u x + ν⁻¹ * v x) ha0 ht2
      hL0 hS0 hA0 hflux (hint t ht0.le) hS' hEf0 (fun x hx => hEf x (le_trans ht2 hx)) hς''
    linarith
  · push Not at ht2
    have hc1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ici t) := continuousOn_const
    have hFc : ContinuousOn F (Ici t) := H.hFc.mono fun x hx => mem_Ici.mpr (le_trans ht0.le hx)
    have hςc : ContinuousOn (fun x => -u x + ν⁻¹ * v x) (Ici t) :=
      (R.cu.neg.add (continuousOn_const.mul R.cv)).mono fun x hx =>
        mem_Ici.mpr (le_trans ht0.le hx)
    have h := psiv_hot_near (E := F) (f := fun _ => 1) (ς := fun x => -u x + ν⁻¹ * v x) ha0
      (le_trans hξp1 ht) ht2.le hL0 hS0 hA0 hflux (hint t ht0.le) hFc hc1 hςc hS' hEf0 hEf hς''
    have htZ : 20 ≤ c₀ + P * (t - 1) := by
      have : P * (ξp - 1) ≤ P * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
      linarith
    have hI := hot_reaction_integral H ht0.le ht2.le htZ
    have hc : 0 ≤ A + 18 * ν⁻¹ * S := by positivity
    have := mul_le_mul_of_nonneg_left hI hc
    linarith

/-- **`(directv4:eq:psiv-hot-int)`**: integrating the slope bound,
`|v(ξ) - v(ξ₊)| ≤ K₁(ξ - ξ₊) + B·28750νe^{-(η(ξ₊) - 20)/50}` when
`|v'(t)| ≤ K₁ + B·575νPe^{-(η(t) - 20)/50}` on `[ξ₊, ∞)`. -/
theorem v_hot_int {v v' : ℝ → ℝ} {ξp K₁ B : ℝ} (hP : 0 < P) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hd : ∀ t ≥ ξp, HasDerivAt v (v' t) t)
    (hslope : ∀ t ≥ ξp, |v' t| ≤ K₁ + B * (575 * ν * P * exp (-((c₀ + P * (t - 1) - 20) / 50)))) :
    ∀ ξ ≥ ξp, |v ξ - v ξp| ≤ K₁ * (ξ - ξp) +
      B * (28750 * ν * exp (-((c₀ + P * (ξp - 1) - 20) / 50))) := by
  intro ξ hξ
  have hg : ∀ t, HasDerivAt (fun t => K₁ * t - B * (28750 * ν * exp (-((c₀ + P * (t - 1) - 20) / 50))))
      (K₁ + B * (575 * ν * P * exp (-((c₀ + P * (t - 1) - 20) / 50)))) t := by
    intro t
    have h0 := ((((hasDerivAt_id' t).sub_const 1).const_mul P).const_add c₀).sub_const 20
    have h1 := (h0.div_const 50).neg
    have h2 := ((h1.exp.const_mul (28750 * ν)).const_mul B)
    have h3 := ((hasDerivAt_id' t).const_mul K₁).sub h2
    refine h3.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have h := abs_sub_le_of_abs_deriv_le hξ (fun t ht => hd t ht.1) (fun t _ => hg t)
    (fun t ht => hslope t ht.1)
  have hpos : 0 ≤ B * (28750 * ν * exp (-((c₀ + P * (ξ - 1) - 20) / 50))) := by positivity
  linarith

end Slope

end ThermoBlowup
