/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 6: Step 1 of Lemma
`directv4:lem:strip` (the temperature slope on the strip).

* `gw_integral_le_one`, `integral_gw_abs_le`: `∫_0^∞ m ≤ 1`, `∫_0^∞ m|w| ≤ (1 + ‖w‖²)/2`.
* `strip_F_integral`: `∫_{ξ₋}^{ξ₊} F ≤ 2νP` from (H2) and `∫_ℝ qϑ = 1` (the paper's
  `∫_I q_β|f_β| ≤ C`).
* `actual_slope_strip`: `(directv4:eq:psiv-strip)` before the division by `Pm(ξ)`:
  `m(ξ)|v'(ξ)| ≤ |λ|(1 + N²) + F_c(1 + L)(1 + N²) + m(ξ₋)Sg0∫_{ξ₋}^{ξ₊}F` on the strip, from
  `(directv4:eq:F1)`, with `F_c = C_qP²e^{-Z}·P` the cold bound of `F` ((H4), `f ≤ f(0) ≤ P`).
-/
import ThermoBlowup.ActualB5

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

/-- `∫_0^∞ e^{-ax²/2} ≤ 1` for `a ≥ 2`. -/
lemma gw_integral_le_one {a : ℝ} (ha : 2 ≤ a) : ∫ x in Ioi (0 : ℝ), gw a x ≤ 1 := by
  have e : ∫ x in Ioi (0 : ℝ), gw a x = √(π / (a / 2)) / 2 := by
    rw [← integral_gaussian_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    unfold gw; congr 1; ring
  rw [e]
  have h1 : π / (a / 2) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_four]
  have h2 : √(π / (a / 2)) ≤ 2 := by
    calc √(π / (a / 2)) ≤ √4 := Real.sqrt_le_sqrt h1
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- `∫_0^∞ m|w| ≤ (∫m + ∫mw²)/2 ≤ (1 + N²)/2` (no Cauchy–Schwarz needed). -/
lemma integral_gw_abs_le {a Np : ℝ} (ha : 2 ≤ a) {w : ℝ → ℝ} (hc : ContinuousOn w (Ici 0))
    (hint : IntegrableOn (fun x => gw a x * w x ^ 2) (Ioi 0))
    (hw2 : ∫ x in Ioi 0, gw a x * w x ^ 2 ≤ Np ^ 2) :
    IntegrableOn (fun x => gw a x * |w x|) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * |w x| ≤ (1 + Np ^ 2) / 2 := by
  have ha0 : 0 < a := by linarith
  have hg := integrableOn_gw_Ioi ha0 (le_refl (0 : ℝ))
  have hpt : ∀ x, gw a x * |w x| ≤ (gw a x + gw a x * w x ^ 2) / 2 := fun x => by
    have h1 : |w x| ≤ (1 + w x ^ 2) / 2 := by
      nlinarith [sq_nonneg (|w x| - 1), sq_abs (w x)]
    have := mul_le_mul_of_nonneg_left h1 (gw_pos a x).le
    linarith
  have hI : IntegrableOn (fun x => gw a x * |w x|) (Ioi 0) := by
    refine ((hg.add hint).div_const 2).mono' ?_ ?_
    · exact ((continuous_gw a).continuousOn.mul (hc.mono Ioi_subset_Ici_self).abs)
        |>.aestronglyMeasurable measurableSet_Ioi
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (abs_nonneg _))]
      exact hpt x
  refine ⟨hI, ?_⟩
  have hsum : IntegrableOn (fun x => (gw a x + gw a x * w x ^ 2) / 2) (Ioi 0) :=
    (hg.add hint).div_const 2
  calc ∫ x in Ioi 0, gw a x * |w x| ≤ ∫ x in Ioi 0, (gw a x + gw a x * w x ^ 2) / 2 :=
        setIntegral_mono_on hI hsum measurableSet_Ioi fun x _ => hpt x
    _ = ((∫ x in Ioi 0, gw a x) + ∫ x in Ioi 0, gw a x * w x ^ 2) / 2 := by
        rw [integral_div, integral_add hg hint]
    _ ≤ (1 + Np ^ 2) / 2 := by linarith [gw_integral_le_one ha]

section Strip

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **`∫_{ξ₋}^{ξ₊} F ≤ 2νP`** on the strip, from (H2) (`E/(νP²) ≤ q + δ`, `f ≤ ϑ + δ`,
`δ = C_qa⁶(1 + |η|)/P`), `∫_ℝ qϑ = 1` and the smallness of `δ`. -/
lemma strip_F_integral (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (hsmall : 2 * (100 * log P) * (Cq * a ^ 6 / P * (1 + 100 * log P) *
      (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))) ≤ 1) :
    ∫ x in (1 + (-(100 * log P) - innerC0) / P)..(1 + (100 * log P - innerC0) / P), F x ≤
      2 * ν * P := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  set Z := 100 * log P with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set δ := Cq * a ^ 6 / P * (1 + Z) with hδ
  have hCq : 0 ≤ Cq := by
    have h := H.hH2 0 (by rw [abs_zero]; exact hZ0)
    have h0 : 0 ≤ |E (1 + (0 - innerC0) / P) / (ν * P ^ 2) - innerQ 0| +
        |f (1 + (0 - innerC0) / P) - innerTheta 0| := by positivity
    have : 0 ≤ Cq * a ^ 6 / P * (1 + |(0 : ℝ)|) := h0.trans h
    rw [abs_zero, add_zero, mul_one] at this
    have ha6 : 0 < a ^ 6 / P := by have := H.ha; positivity
    by_contra hneg
    push Not at hneg
    have : Cq * a ^ 6 / P < 0 := by
      rw [mul_div_assoc]; exact mul_neg_of_neg_of_pos hneg ha6
    linarith
  have hδ0 : 0 ≤ δ := by have := H.ha; positivity
  set c := δ * (1 / 2 + (6 + |innerC0| + Z) + δ) with hc
  -- the pointwise comparison on the strip
  have hpt : ∀ η ∈ Icc (-Z) Z, F (1 + (η - innerC0) / P) ≤
      ν * P ^ 2 * (innerQ η * innerTheta η + c) := by
    intro η hη
    have hηa : |η| ≤ Z := abs_le.mpr ⟨hη.1, hη.2⟩
    have hξ0 := xi_nonneg_of_cut hPl (by linarith : |η| ≤ 100 * log P + 1)
    rw [H.hF _ hξ0]
    have h2 := H.hH2 η hηa
    have hδη : Cq * a ^ 6 / P * (1 + |η|) ≤ δ :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := H.ha; positivity)
    have hq1 : E (1 + (η - innerC0) / P) / (ν * P ^ 2) ≤ innerQ η + δ := by
      have := le_abs_self (E (1 + (η - innerC0) / P) / (ν * P ^ 2) - innerQ η)
      have := abs_nonneg (f (1 + (η - innerC0) / P) - innerTheta η)
      linarith
    have hf1 : f (1 + (η - innerC0) / P) ≤ innerTheta η + δ := by
      have := le_abs_self (f (1 + (η - innerC0) / P) - innerTheta η)
      have := abs_nonneg (E (1 + (η - innerC0) / P) / (ν * P ^ 2) - innerQ η)
      linarith
    have hE0 := (H.hE _ hξ0).1
    have hf0 := (H.henv _ hξ0).1
    have hq0 : 0 ≤ E (1 + (η - innerC0) / P) / (ν * P ^ 2) := by positivity
    have hθ0 := innerTheta_pos η
    have hQ0 : 0 ≤ innerQ η := by unfold innerQ; positivity
    have hQ1 := innerQ_le_half η
    have hθb : innerTheta η ≤ 6 + |innerC0| + Z := by
      rcases le_total η 0 with h | h
      · have := two_add_innerTheta_le h
        linarith
      · have := innerTheta_le_one h
        have := abs_nonneg innerC0
        linarith
    have e : E (1 + (η - innerC0) / P) * f (1 + (η - innerC0) / P) =
        ν * P ^ 2 * (E (1 + (η - innerC0) / P) / (ν * P ^ 2) * f (1 + (η - innerC0) / P)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc E (1 + (η - innerC0) / P) / (ν * P ^ 2) * f (1 + (η - innerC0) / P) ≤
          (innerQ η + δ) * (innerTheta η + δ) := mul_le_mul hq1 hf1 hf0.le (by positivity)
      _ = innerQ η * innerTheta η + δ * (innerQ η + innerTheta η + δ) := by ring
      _ ≤ innerQ η * innerTheta η + c := by
          have : δ * (innerQ η + innerTheta η + δ) ≤ δ * (1 / 2 + (6 + |innerC0| + Z) + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ0
          linarith
  -- integrate
  have hcv := strip_change_of_variables (c := innerC0) (Z := Z) hP0.ne' F
  have hFc : ContinuousOn (fun η => F (1 + (η - innerC0) / P)) (Icc (-Z) Z) := by
    refine H.hFc.comp (by fun_prop) fun η hη => ?_
    exact mem_Ici.mpr (xi_nonneg_of_cut hPl (by
      have := abs_le.mpr ⟨hη.1, hη.2⟩; linarith : |η| ≤ 100 * log P + 1))
  have hZZ : -Z ≤ Z := by linarith
  obtain ⟨hqI, hq1⟩ := integral_innerQ_theta
  have hqθ0 : ∀ η, 0 ≤ innerQ η * innerTheta η := fun η => by
    have := innerTheta_pos η
    unfold innerQ; positivity
  have hqZ : ∫ η in (-Z)..Z, innerQ η * innerTheta η ≤ 1 := by
    rw [intervalIntegral.integral_of_le hZZ, ← hq1]
    exact setIntegral_le_integral hqI (Filter.Eventually.of_forall hqθ0)
  have hint2 : IntervalIntegrable (fun η => ν * P ^ 2 * (innerQ η * innerTheta η + c)) volume
      (-Z) Z :=
    ((hqI.intervalIntegrable).add intervalIntegrable_const).const_mul _
  have h1 : ∫ η in (-Z)..Z, F (1 + (η - innerC0) / P) ≤
      ∫ η in (-Z)..Z, ν * P ^ 2 * (innerQ η * innerTheta η + c) :=
    intervalIntegral.integral_mono_on hZZ (hFc.intervalIntegrable_of_Icc hZZ) hint2 hpt
  have h2 : ∫ η in (-Z)..Z, ν * P ^ 2 * (innerQ η * innerTheta η + c) =
      ν * P ^ 2 * ((∫ η in (-Z)..Z, innerQ η * innerTheta η) + (Z - -Z) * c) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hqI.intervalIntegrable
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have h3 : (∫ η in (-Z)..Z, innerQ η * innerTheta η) + (Z - -Z) * c ≤ 2 := by
    have : (Z - -Z) * c ≤ 1 := by
      have e : (Z - -Z) * c = 2 * Z * c := by ring
      rw [e]; exact hsmall
    linarith
  have h4 : ν * P ^ 2 * ((∫ η in (-Z)..Z, innerQ η * innerTheta η) + (Z - -Z) * c) ≤
      ν * P ^ 2 * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have e5 : (-Z - innerC0) = (-(100 * log P) - innerC0) := by rw [hZ]
  rw [hcv] at h1
  rw [← e5]
  have h6 : P * (∫ x in (1 + (-Z - innerC0) / P)..(1 + (Z - innerC0) / P), F x) ≤ P * (2 * ν * P) := by
    linarith
  exact le_of_mul_le_mul_left h6 hP0

/-- **Step 1 of Lemma `directv4:lem:strip`** (before the division by `m(ξ)`): from `(F1)`,
`m(ξ)|v'(ξ)| ≤ |λ|(1 + N²) + F_c(1 + L)(1 + N²) + m(ξ₋)Sg0B_F` for `ξ ∈ [ξ₋, ξ₊]`, where
`Sg0 ≥ |ς|` on the strip, `B_F ≥ ∫_{ξ₋}^{ξ₊}F` and `F_c = C_qP²e^{-Z}·P`. -/
theorem actual_slope_strip (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {Sg0 BF : ℝ}
    (hSg : ∀ x ∈ Icc (1 + (-(100 * log P) - innerC0) / P) (1 + (100 * log P - innerC0) / P),
      |-u x + ν⁻¹ * v x| ≤ Sg0)
    (hBF : ∫ x in (1 + (-(100 * log P) - innerC0) / P)..(1 + (100 * log P - innerC0) / P),
      F x ≤ BF) {ξ : ℝ}
    (hξ : ξ ∈ Icc (1 + (-(100 * log P) - innerC0) / P) (1 + (100 * log P - innerC0) / P)) :
    gw a ξ * |v' ξ| ≤ |lam| * (1 + Np ^ 2) +
      Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) +
      gw a (1 + (-(100 * log P) - innerC0) / P) * Sg0 * BF := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have ha0 : 0 < a := by linarith
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  set ξm := 1 + (-(100 * log P) - innerC0) / P with hξm
  set ξp := 1 + (100 * log P - innerC0) / P with hξp
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hξm0 : 0 ≤ ξm := xi_nonneg_of_cut hPl (by
    rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
  have hξ0 : 0 ≤ ξ := le_trans hξm0 hξ.1
  -- the flux identity
  have hflux := R.flux_v H.hFc hξ0
  -- pointwise bound of the integrand
  set g : ℝ → ℝ := fun x => gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x) with hg
  have hgc : ContinuousOn g (Ici 0) :=
    (continuous_gw a).continuousOn.mul (((continuousOn_const.mul R.cv).add (H.hFc.mul R.cu)).sub
      ((continuousOn_const.mul H.hFc).mul R.cv))
  have hgb : ∀ x, 0 ≤ x → |g x| ≤ |lam| * (gw a x * |v x|) + gw a x * F x * |-u x + ν⁻¹ * v x| := by
    intro x hx
    have hF0 : 0 ≤ F x := by rw [H.hF x hx]; exact mul_nonneg (H.hE x hx).1 (H.henv x hx).1.le
    have e : g x = gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x)) := by rw [hg]; ring
    rw [e, abs_mul, abs_of_pos (gw_pos a x)]
    have h1 := abs_sub (lam * v x) (F x * (-u x + ν⁻¹ * v x))
    rw [abs_mul, abs_mul, abs_of_nonneg hF0] at h1
    have := mul_le_mul_of_nonneg_left h1 (gw_pos a x).le
    nlinarith [gw_pos a x]
  -- the moment bounds
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
  have hgw0 : ∀ x, 0 ≤ gw a x := fun x => (gw_pos a x).le
  -- `|m(ξ)v'(ξ)| ≤ ∫_0^ξ |g|`
  have hgi : IntervalIntegrable g volume 0 ξ := (hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ0
  have hmain : gw a ξ * |v' ξ| ≤ ∫ x in (0 : ℝ)..ξ, |g x| := by
    rw [← abs_of_pos (gw_pos a ξ), ← abs_mul, hflux]
    exact intervalIntegral.abs_integral_le_integral_abs hξ0
  -- split at `ξ₋`
  have hgai : IntervalIntegrable (fun x => |g x|) volume 0 ξ := hgi.abs
  have hsplit : ∫ x in (0 : ℝ)..ξ, |g x| = (∫ x in (0 : ℝ)..ξm, |g x|) + ∫ x in ξm..ξ, |g x| :=
    (intervalIntegral.integral_add_adjacent_intervals (hgai.mono_set (by
      rw [uIcc_of_le hξm0, uIcc_of_le hξ0]; exact Icc_subset_Icc_right hξ.1))
      (hgai.mono_set (by
      rw [uIcc_of_le hξ.1, uIcc_of_le hξ0]; exact Icc_subset_Icc_left hξm0))).symm
  -- the `λ` part on `[0, ξ]`
  have hlamv : ∫ x in (0 : ℝ)..ξ, |lam| * (gw a x * |v x|) ≤ |lam| * (1 + Np ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [intervalIntegral.integral_of_le hξ0]
    calc ∫ x in Ioc 0 ξ, gw a x * |v x| ≤ ∫ x in Ioi 0, gw a x * |v x| :=
          setIntegral_mono_set hIv (Filter.Eventually.of_forall fun x =>
            mul_nonneg (hgw0 x) (abs_nonneg _)) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      _ ≤ (1 + Np ^ 2) / 2 := hIv2
      _ ≤ 1 + Np ^ 2 := by nlinarith [sq_nonneg Np]
  -- the cold bound of `F`
  have hFnn : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx => by
    rw [H.hF x hx]; exact mul_nonneg (H.hE x hx).1 (H.henv x hx).1.le
  set Fc := Cq * P ^ 2 * exp (-(100 * log P)) * P with hFcdef
  have hFcold : ∀ x ∈ Icc 0 ξm, F x ≤ Fc := fun x hx => by
    rw [H.hF x hx.1]
    have h1 := H.hH4 x hx
    have h2 := H.hfcold x hx
    have hf0' := (H.henv x hx.1).1.le
    have hE0 := (H.hE x hx.1).1
    have hc0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := le_trans hE0 h1
    exact mul_le_mul h1 (h2.trans H.hf0) hf0' hc0
  have hFc0 : 0 ≤ Fc := le_trans (hFnn ξm hξm0) (hFcold ξm ⟨hξm0, le_rfl⟩)
  have hSg0 : 0 ≤ Sg0 := le_trans (abs_nonneg _) (hSg ξm ⟨le_rfl, by
    have : 0 ≤ (100 * log P - innerC0) / P - (-(100 * log P) - innerC0) / P := by
      rw [← sub_div]; apply div_nonneg _ hP0.le; linarith
    linarith⟩)
  -- continuity of the comparison functions
  have hcv : ContinuousOn (fun x => gw a x * |v x|) (Ici 0) :=
    (continuous_gw a).continuousOn.mul R.cv.abs
  have hcu : ContinuousOn (fun x => gw a x * |u x|) (Ici 0) :=
    (continuous_gw a).continuousOn.mul R.cu.abs
  have hcF : ContinuousOn F (Ici 0) := H.hFc
  have hii : ∀ {p q : ℝ} {h : ℝ → ℝ}, 0 ≤ p → p ≤ q → ContinuousOn h (Ici 0) →
      IntervalIntegrable h volume p q := fun hp hpq hh =>
    (hh.mono fun x (hx : x ∈ Icc _ _) => mem_Ici.mpr (le_trans hp hx.1)).intervalIntegrable_of_Icc hpq
  -- `[0, ξ₋]`
  have hcold : ∫ x in (0 : ℝ)..ξm, |g x| ≤ ∫ x in (0 : ℝ)..ξm,
      (|lam| * (gw a x * |v x|) + Fc * (gw a x * |u x| + ν⁻¹ * (gw a x * |v x|))) := by
    refine intervalIntegral.integral_mono_on hξm0 (hii le_rfl hξm0 hgc.abs)
      (hii le_rfl hξm0 ((continuousOn_const.mul hcv).add (continuousOn_const.mul
        (hcu.add (continuousOn_const.mul hcv))))) fun x hx => ?_
    have h1 := hgb x hx.1
    have hς : |-u x + ν⁻¹ * v x| ≤ |u x| + ν⁻¹ * |v x| := by
      have := abs_add_le (-u x) (ν⁻¹ * v x)
      rwa [abs_neg, abs_mul, abs_of_nonneg hL0] at this
    have k1 : gw a x * F x * |-u x + ν⁻¹ * v x| ≤ gw a x * Fc * (|u x| + ν⁻¹ * |v x|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hFcold x hx) (hgw0 x)) hς (abs_nonneg _)
        (mul_nonneg (hgw0 x) hFc0)
    have e : gw a x * Fc * (|u x| + ν⁻¹ * |v x|) =
        Fc * (gw a x * |u x| + ν⁻¹ * (gw a x * |v x|)) := by ring
    linarith
  have hcold2 : ∫ x in (0 : ℝ)..ξm,
      (|lam| * (gw a x * |v x|) + Fc * (gw a x * |u x| + ν⁻¹ * (gw a x * |v x|))) =
      (∫ x in (0 : ℝ)..ξm, |lam| * (gw a x * |v x|)) +
        Fc * ((∫ x in (0 : ℝ)..ξm, gw a x * |u x|) + ν⁻¹ * ∫ x in (0 : ℝ)..ξm, gw a x * |v x|) := by
    rw [intervalIntegral.integral_add ((hii le_rfl hξm0 hcv).const_mul _)
      (((hii le_rfl hξm0 hcu).add ((hii le_rfl hξm0 hcv).const_mul _)).const_mul _)]
    congr 1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hii le_rfl hξm0 hcu) ((hii le_rfl hξm0 hcv).const_mul _),
      intervalIntegral.integral_const_mul]
  have hIoi : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) → (∀ x, 0 ≤ h x) →
      ∫ x in (0 : ℝ)..ξm, h x ≤ ∫ x in Ioi 0, h x := fun hI hh => by
    rw [intervalIntegral.integral_of_le hξm0]
    exact setIntegral_mono_set hI (Filter.Eventually.of_forall hh)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  have hu0 := hIoi hIu fun x => mul_nonneg (hgw0 x) (abs_nonneg _)
  have hv0 := hIoi hIv fun x => mul_nonneg (hgw0 x) (abs_nonneg _)
  have hcoldF : Fc * ((∫ x in (0 : ℝ)..ξm, gw a x * |u x|) +
      ν⁻¹ * ∫ x in (0 : ℝ)..ξm, gw a x * |v x|) ≤ Fc * (1 + ν⁻¹) * (1 + Np ^ 2) := by
    have h1 : (∫ x in (0 : ℝ)..ξm, gw a x * |u x|) + ν⁻¹ * ∫ x in (0 : ℝ)..ξm, gw a x * |v x| ≤
        (1 + ν⁻¹) * (1 + Np ^ 2) := by
      have k := mul_le_mul_of_nonneg_left (hv0.trans hIv2) hL0
      nlinarith [sq_nonneg Np]
    have := mul_le_mul_of_nonneg_left h1 hFc0
    linarith
  -- `[ξ₋, ξ]`
  have hstrip : ∫ x in ξm..ξ, |g x| ≤ ∫ x in ξm..ξ,
      (|lam| * (gw a x * |v x|) + gw a ξm * Sg0 * F x) := by
    refine intervalIntegral.integral_mono_on hξ.1 (hii hξm0 hξ.1 hgc.abs)
      (hii hξm0 hξ.1 ((continuousOn_const.mul hcv).add (continuousOn_const.mul hcF)))
      fun x hx => ?_
    have hx0 : 0 ≤ x := le_trans hξm0 hx.1
    have h1 := hgb x hx0
    have hgx : gw a x ≤ gw a ξm := gw_le_of_le ha0.le hξm0 hx.1
    have hςx := hSg x ⟨hx.1, le_trans hx.2 hξ.2⟩
    have k1 : gw a x * F x * |-u x + ν⁻¹ * v x| ≤ gw a ξm * F x * Sg0 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hgx (hFnn x hx0)) hςx (abs_nonneg _)
        (mul_nonneg (hgw0 _) (hFnn x hx0))
    have e : gw a ξm * F x * Sg0 = gw a ξm * Sg0 * F x := by ring
    linarith
  have hstrip2 : ∫ x in ξm..ξ, (|lam| * (gw a x * |v x|) + gw a ξm * Sg0 * F x) =
      (∫ x in ξm..ξ, |lam| * (gw a x * |v x|)) + gw a ξm * Sg0 * ∫ x in ξm..ξ, F x := by
    rw [intervalIntegral.integral_add ((hii hξm0 hξ.1 hcv).const_mul _)
      ((hii hξm0 hξ.1 hcF).const_mul _)]
    congr 1
    rw [intervalIntegral.integral_const_mul]
  have hFξ : ∫ x in ξm..ξ, F x ≤ ∫ x in ξm..ξp, F x := by
    refine intervalIntegral.integral_mono_interval le_rfl hξ.1 hξ.2 ?_
      (hii hξm0 (le_trans hξ.1 hξ.2) hcF)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    exact hFnn x (le_trans hξm0 hx.1.le)
  have hstripF : gw a ξm * Sg0 * ∫ x in ξm..ξ, F x ≤ gw a ξm * Sg0 * BF :=
    mul_le_mul_of_nonneg_left (hFξ.trans hBF) (mul_nonneg (hgw0 _) hSg0)
  -- the `λ` parts recombine
  have hlam2 : (∫ x in (0 : ℝ)..ξm, |lam| * (gw a x * |v x|)) +
      ∫ x in ξm..ξ, |lam| * (gw a x * |v x|) = ∫ x in (0 : ℝ)..ξ, |lam| * (gw a x * |v x|) :=
    intervalIntegral.integral_add_adjacent_intervals ((hii le_rfl hξm0 hcv).const_mul _)
      ((hii hξm0 hξ.1 hcv).const_mul _)
  linarith

end Strip

end ThermoBlowup
