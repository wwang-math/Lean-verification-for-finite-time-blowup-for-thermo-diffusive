import ThermoBlowup.ActualB4
import ThermoBlowup.DirectHypM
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
* `actual_slope_hotM`: Lemma `directv4:lem:psiv-hot` on `[ξ₊, ∞)`:
  `|v'(t)| ≤ 3|λ|S/a + (A₊ + 18LS)·575νPe^{-(η(t)-20)/50} + (A₊ + 6LS)e^{-P/50}/(2a)`.
* `actual_v_hot_int`: `(directv4:eq:psiv-hot-int)`.
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

/-! (General strip width `Mc`: the cut `Z = Mc log P`.)
 ### Integrability against the Gaussian weight -/

variable {K K' : ℝ → ℝ → ℝ}
/-! ### The temperature flux from the right -/
section Slope
variable {a ν lam μ P c₀ Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
/-- `∫_t^2 F ≤ 575νPe^{-(η(t) - 20)/50}` on the hot interval, from `E ≤ νP²/2` and (H3)(iii). -/
lemma hot_reaction_integralM (H : DirectHypM Mc a ν μ P c₀ Cq E F f f') {t : ℝ} (ht0 : 0 ≤ t)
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
theorem actual_slope_hotM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P c₀ Cq E F f f') (G : RowGrowth a ν u u' v v') {ξp S A : ℝ}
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
    have hI := hot_reaction_integralM (Mc := Mc) H ht0.le ht2.le htZ
    have hc : 0 ≤ A + 18 * ν⁻¹ * S := by positivity
    have := mul_le_mul_of_nonneg_left hI hc
    linarith

end Slope
end ThermoBlowup
