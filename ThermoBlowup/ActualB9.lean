/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 9: Lemma `directv4:lem:alpha`.

* `RowODE.G2`: the global identity `(G2)` `∫_0^∞ mFς = λ∫_0^∞ mv` (from `(F1)` and the vanishing
  flux at infinity).
* `strip_w_close`: with `w = F(ξ(η))/(νP²) = q_βf_β`, `0 ≤ w ≤ qϑ + c` and `|w - qϑ| ≤ c` on the
  strip ((H2)), `c = δ(½ + ϑ_max + δ)`.
* `actual_alpha_core`: the split of `(G2)` over `[0, ξ₋]`, the strip and `[ξ₊, ∞)`
  (`alpha_strip_part`), giving `|νPm(1)A/2 + λJ - S_c - S_h| ≤ νPm(1)(…)`.
-/
import ThermoBlowup.ActualB8

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section G2

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- **`(G2)` for a solution of the adjoint system**: if `m(λv - Fς)` is integrable on `(0, ∞)`
and `mv' → 0`, then `∫_0^∞ m(λv - Fς) = 0`. -/
theorem RowODE.G2 (R : RowODE a ν lam μ E F u u' v v') (hFc : ContinuousOn F (Ici 0))
    (hlim : Tendsto (fun x => gw a x * v' x) atTop (𝓝 0))
    (hint : IntegrableOn (fun x => gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x)) (Ioi 0)) :
    ∫ x in Ioi 0, gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x) = 0 := by
  have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hint tendsto_id
  have h2 : Tendsto (fun ξ => ∫ x in (0 : ℝ)..ξ,
      gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x)) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with ξ hξ
    exact R.flux_v hFc hξ
  exact tendsto_nhds_unique h1 h2

end G2

section Alpha

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **The strip weight** `w = F(ξ(η))/(νP²) = q_βf_β` ((H2)): on the strip `0 ≤ w ≤ qϑ + c`
and `|w - qϑ| ≤ c`, `c = δ(½ + (6 + |c₀| + Z) + δ)`, `δ = C_qa⁶(1 + Z)/P`. -/
lemma strip_w_close (H : DirectHyp a ν μ P innerC0 Cq E F f f') {η : ℝ}
    (hη : η ∈ Icc (-(100 * log P)) (100 * log P)) :
    0 ≤ F (stripX P η) / (ν * P ^ 2) ∧
    |F (stripX P η) / (ν * P ^ 2) - innerQ η * innerTheta η| ≤
      Cq * a ^ 6 / P * (1 + 100 * log P) *
        (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P)) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  set Z := 100 * log P with hZ
  have hηa : |η| ≤ Z := abs_le.mpr ⟨hη.1, hη.2⟩
  set ξ := stripX P η with hξ
  have hξ0 : 0 ≤ ξ := xi_nonneg_of_cut hPl (by linarith)
  have hH2 : |E ξ / (ν * P ^ 2) - innerQ η| + |f ξ - innerTheta η| ≤
      Cq * a ^ 6 / P * (1 + |η|) := H.hH2 η hηa
  set δ := Cq * a ^ 6 / P * (1 + Z) with hδ
  have hCq0 : 0 ≤ Cq * a ^ 6 / P * (1 + |η|) := le_trans (by positivity) hH2
  have hδη : Cq * a ^ 6 / P * (1 + |η|) ≤ δ := by
    have h0 : 0 ≤ Cq * a ^ 6 / P := by
      by_contra hneg; push Not at hneg
      have : Cq * a ^ 6 / P * (1 + |η|) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  have hδ0 : 0 ≤ δ := le_trans hCq0 hδη
  have hdq : |E ξ / (ν * P ^ 2) - innerQ η| ≤ δ := by
    have := abs_nonneg (f ξ - innerTheta η); linarith
  have hdf : |f ξ - innerTheta η| ≤ δ := by
    have := abs_nonneg (E ξ / (ν * P ^ 2) - innerQ η); linarith
  have hθb : innerTheta η ≤ 6 + |innerC0| + Z := by
    rcases le_total η 0 with h | h
    · have := two_add_innerTheta_le h; linarith
    · have := innerTheta_le_one h; have := abs_nonneg innerC0; linarith
  have hθ0 := innerTheta_pos η
  have hQ0 : 0 ≤ innerQ η := by unfold innerQ; positivity
  have hQ1 := innerQ_le_half η
  have hf0 := (H.henv ξ hξ0).1
  have hE0 := (H.hE ξ hξ0).1
  have e : F ξ / (ν * P ^ 2) = E ξ / (ν * P ^ 2) * f ξ := by
    rw [H.hF ξ hξ0]; ring
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e]
  have e2 : E ξ / (ν * P ^ 2) * f ξ - innerQ η * innerTheta η =
      (E ξ / (ν * P ^ 2) - innerQ η) * f ξ + innerQ η * (f ξ - innerTheta η) := by ring
  rw [e2]
  have hfb : f ξ ≤ 6 + |innerC0| + Z + δ := by have := (abs_le.mp hdf).2; linarith
  have t1 : |(E ξ / (ν * P ^ 2) - innerQ η) * f ξ| ≤ δ * (6 + |innerC0| + Z + δ) := by
    rw [abs_mul, abs_of_pos hf0]; exact mul_le_mul hdq hfb hf0.le hδ0
  have t2 : |innerQ η * (f ξ - innerTheta η)| ≤ 1 / 2 * δ := by
    rw [abs_mul, abs_of_nonneg hQ0]; exact mul_le_mul hQ1 hdf (abs_nonneg _) (by norm_num)
  calc _ ≤ |(E ξ / (ν * P ^ 2) - innerQ η) * f ξ| + |innerQ η * (f ξ - innerTheta η)| :=
        abs_add_le _ _
    _ ≤ δ * (6 + |innerC0| + Z + δ) + 1 / 2 * δ := add_le_add t1 t2
    _ = δ * (1 / 2 + (6 + |innerC0| + Z) + δ) := by ring

/-- The integrand of `(F1)`, `m(λv + Fu - LFv)`, is integrable on `(0, ∞)`, and so are `mv` and
`mFς` (polynomial growth of `u, v` and `F ≤ (νP²/2)P(1 + x)`). -/
lemma row_flux_integrable (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') :
    IntegrableOn (fun x => gw a x * v x) (Ioi 0) ∧
      IntegrableOn (fun x => gw a x * (F x * (-u x + ν⁻¹ * v x))) (Ioi 0) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨C, hC⟩ := G.lin
  have hFle : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ ν * P ^ 2 / 2 * P * (1 + x) := by
    intro x hx
    rw [H.hF x hx]
    refine ⟨mul_nonneg (H.hE x hx).1 (H.henv x hx).1.le, ?_⟩
    have h1 := (H.hE x hx).2
    have h2 := (H.henv x hx).2
    have h4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hf00 : 0 ≤ f 0 := (H.henv 0 le_rfl).1.le
    have h3 : f 0 * (1 + x) ^ (1 / 4 : ℝ) ≤ P * (1 + x) :=
      mul_le_mul H.hf0 h4 (by positivity) hP0.le
    calc E x * f x ≤ ν * P ^ 2 / 2 * (P * (1 + x)) :=
          mul_le_mul h1 (h2.trans h3) (H.henv x hx).1.le (by positivity)
      _ = ν * P ^ 2 / 2 * P * (1 + x) := by ring
  have hCa : ∀ x, 0 ≤ x → |u x| ≤ |C| * (1 + x) ∧ |v x| ≤ |C| * (1 + x) := fun x hx => by
    obtain ⟨c1, c2, -, -⟩ := hC x hx
    have : C * (1 + x) ≤ |C| * (1 + x) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    exact ⟨c1.trans this, c2.trans this⟩
  constructor
  · refine integrableOn_gw_of_poly (C := |C|) (r := 1) ha0 le_rfl (by norm_num) R.cv ?_
    intro x hx
    rw [Real.rpow_one]; exact (hCa x hx).2
  · refine integrableOn_gw_of_poly (C := ν * P ^ 2 / 2 * P * (|C| + ν⁻¹ * |C|)) (r := 2) ha0
      le_rfl (by norm_num) (H.hFc.mul (R.cu.neg.add (continuousOn_const.mul R.cv))) ?_
    intro x hx
    rw [Real.rpow_two]
    obtain ⟨hF0, hF1⟩ := hFle x hx
    obtain ⟨hu, hv⟩ := hCa x hx
    have hς : |-u x + ν⁻¹ * v x| ≤ (|C| + ν⁻¹ * |C|) * (1 + x) := by
      calc |-u x + ν⁻¹ * v x| ≤ |u x| + ν⁻¹ * |v x| := by
            have := abs_add_le (-u x) (ν⁻¹ * v x)
            rwa [abs_neg, abs_mul, abs_of_nonneg hL0] at this
        _ ≤ |C| * (1 + x) + ν⁻¹ * (|C| * (1 + x)) := by gcongr
        _ = (|C| + ν⁻¹ * |C|) * (1 + x) := by ring
    rw [abs_mul, abs_of_nonneg hF0]
    calc F x * |-u x + ν⁻¹ * v x| ≤ (ν * P ^ 2 / 2 * P * (1 + x)) *
          ((|C| + ν⁻¹ * |C|) * (1 + x)) := mul_le_mul hF1 hς (abs_nonneg _) (by positivity)
      _ = ν * P ^ 2 / 2 * P * (|C| + ν⁻¹ * |C|) * (1 + x) ^ 2 := by ring

/-- **`(G2)` for the actual row**: `∫_0^∞ mFς = λ∫_0^∞ mv`. -/
theorem actual_G2 (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') :
    ∫ x in Ioi 0, gw a x * (F x * (-u x + ν⁻¹ * v x)) = lam * ∫ x in Ioi 0, gw a x * v x := by
  obtain ⟨hI1, hI2⟩ := row_flux_integrable R H G
  have hint : IntegrableOn (fun x => gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun ((hI1.const_mul lam).sub hI2) (fun x _ => ?_) measurableSet_Ioi
    show lam * (gw a x * v x) - gw a x * (F x * (-u x + ν⁻¹ * v x)) =
      gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x)
    ring
  have h := R.G2 H.hFc G.limv hint
  have e : ∫ x in Ioi 0, gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x) =
      lam * (∫ x in Ioi 0, gw a x * v x) - ∫ x in Ioi 0, gw a x * (F x * (-u x + ν⁻¹ * v x)) := by
    rw [← integral_const_mul, ← integral_sub (hI1.const_mul lam) hI2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x) =
      lam * (gw a x * v x) - gw a x * (F x * (-u x + ν⁻¹ * v x))
    ring
  linarith

/-- **The cold side of `(G2)`**: `|∫_0^{ξ₋} mFς| ≤ F_c(1 + L)(1 + N²)`. -/
lemma alpha_cold_part (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) :
    |∫ x in (0 : ℝ)..stripX P (-(100 * log P)), gw a x * (F x * (-u x + ν⁻¹ * v x))| ≤
      Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  set ξm := stripX P (-(100 * log P)) with hξm
  have hξm0 : 0 ≤ ξm := xi_nonneg_of_cut hPl (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
  have hξmI : ∀ x ∈ Icc 0 ξm, x ∈ Icc 0 (1 + (-(100 * log P) - innerC0) / P) := fun x hx => hx
  set Fc := Cq * P ^ 2 * exp (-(100 * log P)) * P with hFc
  have hFcold : ∀ x ∈ Icc 0 ξm, 0 ≤ F x ∧ F x ≤ Fc := fun x hx => by
    rw [H.hF x hx.1]
    have h1 := H.hH4 x (hξmI x hx)
    have h2 := H.hfcold x (hξmI x hx)
    have hf0' := (H.henv x hx.1).1.le
    have hE0 := (H.hE x hx.1).1
    have hc0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := le_trans hE0 h1
    exact ⟨mul_nonneg hE0 hf0', mul_le_mul h1 (h2.trans H.hf0) hf0' hc0⟩
  have hFc0 : 0 ≤ Fc := le_trans (hFcold 0 ⟨le_rfl, hξm0⟩).1 (hFcold 0 ⟨le_rfl, hξm0⟩).2
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
  have hcv : ContinuousOn (fun x => gw a x * |v x|) (Ici 0) :=
    (continuous_gw a).continuousOn.mul R.cv.abs
  have hcu : ContinuousOn (fun x => gw a x * |u x|) (Ici 0) :=
    (continuous_gw a).continuousOn.mul R.cu.abs
  have hgc : ContinuousOn (fun x => gw a x * (F x * (-u x + ν⁻¹ * v x))) (Ici 0) :=
    (continuous_gw a).continuousOn.mul (H.hFc.mul (R.cu.neg.add (continuousOn_const.mul R.cv)))
  have hii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ici 0) → IntervalIntegrable h volume 0 ξm :=
    fun hh => (hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξm0
  calc _ ≤ ∫ x in (0 : ℝ)..ξm, |gw a x * (F x * (-u x + ν⁻¹ * v x))| :=
        intervalIntegral.abs_integral_le_integral_abs hξm0
    _ ≤ ∫ x in (0 : ℝ)..ξm, Fc * (gw a x * |u x| + ν⁻¹ * (gw a x * |v x|)) := by
        refine intervalIntegral.integral_mono_on hξm0 (hii hgc).abs
          ((hii hcu).add ((hii hcv).const_mul _) |>.const_mul _) fun x hx => ?_
        obtain ⟨hF0, hF1⟩ := hFcold x hx
        rw [abs_mul, abs_mul, abs_of_pos (gw_pos a x), abs_of_nonneg hF0]
        have hς : |-u x + ν⁻¹ * v x| ≤ |u x| + ν⁻¹ * |v x| := by
          have := abs_add_le (-u x) (ν⁻¹ * v x)
          rwa [abs_neg, abs_mul, abs_of_nonneg hL0] at this
        have := mul_le_mul hF1 hς (abs_nonneg _) hFc0
        have hg := (gw_pos a x).le
        calc gw a x * (F x * |-u x + ν⁻¹ * v x|) ≤ gw a x * (Fc * (|u x| + ν⁻¹ * |v x|)) :=
              mul_le_mul_of_nonneg_left this hg
          _ = Fc * (gw a x * |u x| + ν⁻¹ * (gw a x * |v x|)) := by ring
    _ = Fc * ((∫ x in (0 : ℝ)..ξm, gw a x * |u x|) + ν⁻¹ * ∫ x in (0 : ℝ)..ξm, gw a x * |v x|) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hii hcu) ((hii hcv).const_mul _),
          intervalIntegral.integral_const_mul]
    _ ≤ Fc * (1 + ν⁻¹) * (1 + Np ^ 2) := by
        have hIoi : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) → (∀ x, 0 ≤ h x) →
            ∫ x in (0 : ℝ)..ξm, h x ≤ ∫ x in Ioi 0, h x := fun hI hh => by
          rw [intervalIntegral.integral_of_le hξm0]
          exact setIntegral_mono_set hI (Filter.Eventually.of_forall hh)
            (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
        have k1 := (hIoi hIu fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIu2
        have k2 := (hIoi hIv fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIv2
        have k3 := mul_le_mul_of_nonneg_left k2 hL0
        have h1 : (∫ x in (0 : ℝ)..ξm, gw a x * |u x|) + ν⁻¹ * ∫ x in (0 : ℝ)..ξm, gw a x * |v x| ≤
            (1 + ν⁻¹) * (1 + Np ^ 2) := by nlinarith [sq_nonneg Np]
        have := mul_le_mul_of_nonneg_left h1 hFc0
        linarith

/-- **The hot side of `(G2)`**: if `|ς| ≤ A₊ + K_h(1 + ξ)⁵` on `[ξ₊, ∞)`, then
`|∫_{ξ₊}^∞ mFς| ≤ m(1)(A₊ + 3⁵K_h)·575νPe^{-(η(ξ₊)-20)/50} + e^{-P/50}(A₊ + K_h)M₄`. -/
lemma alpha_hot_part (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Ap Kh : ℝ}
    (hAp : 0 ≤ Ap) (hKh : 0 ≤ Kh) (hZ20 : 20 ≤ 100 * log P) (hZP : 100 * log P + 2 ≤ P / 2)
    (hhot : ∀ x ≥ stripX P (100 * log P), |-u x + ν⁻¹ * v x| ≤ Ap + Kh * (1 + x) ^ 5) :
    |∫ x in Ioi (stripX P (100 * log P)), gw a x * (F x * (-u x + ν⁻¹ * v x))| ≤
      gw a 1 * (Ap + 3 ^ 5 * Kh) *
        (575 * ν * P * exp (-((innerC0 + P * (stripX P (100 * log P) - 1) - 20) / 50))) +
      exp (-(P / 50)) * (Ap + Kh) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  set ξp := stripX P (100 * log P) with hξp
  have hηξ : innerC0 + P * (ξp - 1) = 100 * log P := stripX_eta P _ hP0.ne'
  have hξp1 : 1 ≤ ξp := by
    have : 0 ≤ P * (ξp - 1) := by linarith
    have := (mul_nonneg_iff_of_pos_left hP0).mp this
    linarith
  have hξp2 : ξp ≤ 2 := by
    have : P * (ξp - 1) ≤ P * 1 := by linarith
    have := le_of_mul_le_mul_left this hP0
    linarith
  obtain ⟨-, hI2⟩ := row_flux_integrable R H G
  have hIp : IntegrableOn (fun x => gw a x * (F x * (-u x + ν⁻¹ * v x))) (Ioi ξp) :=
    hI2.mono_set (Ioi_subset_Ioi (by linarith))
  have hI2' : IntegrableOn (fun x => gw a x * (F x * (-u x + ν⁻¹ * v x))) (Ioi 2) :=
    hI2.mono_set (Ioi_subset_Ioi (by norm_num))
  rw [← intervalIntegral.integral_interval_add_Ioi hIp hI2']
  have hFnn : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx => by
    rw [H.hF x hx]; exact mul_nonneg (H.hE x hx).1 (H.henv x hx).1.le
  -- `[ξ₊, 2]`
  have hnear : |∫ x in ξp..2, gw a x * (F x * (-u x + ν⁻¹ * v x))| ≤
      gw a 1 * (Ap + 3 ^ 5 * Kh) * ∫ x in ξp..2, F x := by
    have h := alpha_hot_near (m := gw a) (Ef := F) (ς := fun x => -u x + ν⁻¹ * v x) (A := Ap)
      (K := Kh) (m₀ := gw a 1) hξp2 (continuous_gw a).continuousOn
      (H.hFc.mono fun x hx => mem_Ici.mpr (by linarith [hx.1]))
      ((R.cu.neg.add (continuousOn_const.mul R.cv)).mono fun x hx => mem_Ici.mpr (by linarith [hx.1]))
      (fun x _ => (gw_pos a x).le)
      (fun x hx => gw_le_of_le (by linarith) zero_le_one (by linarith [hx.1]))
      (fun x hx => hFnn x (by linarith [hx.1]))
      (fun x hx => by
        have h1 := hhot x hx.1
        have h2 : (1 + x) ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 5
        have := mul_le_mul_of_nonneg_left h2 hKh
        linarith)
    have e : ∀ x, gw a x * (F x * (-u x + ν⁻¹ * v x)) = gw a x * F x * (-u x + ν⁻¹ * v x) :=
      fun x => by ring
    simp only [e]
    exact h
  have hFint : ∫ x in ξp..2, F x ≤
      575 * ν * P * exp (-((innerC0 + P * (ξp - 1) - 20) / 50)) := by
    have h := hot_reaction_integral H (by linarith) hξp2 (by rw [hηξ]; exact hZ20)
    simp only [mul_one] at h
    exact h
  -- `(2, ∞)`
  have hfar : |∫ x in Ioi 2, gw a x * (F x * (-u x + ν⁻¹ * v x))| ≤
      exp (-(P / 50)) * (Ap + Kh) * ∫ x in Ioi (2 : ℝ), gw a x * (1 + x) ^ 4 := by
    have hmom : IntegrableOn (fun x => gw a x * (1 + x) ^ 4) (Ioi 2) := by
      refine (integrableOn_gw_of_poly (C := 1) (r := 4) (by linarith) (by norm_num) (by norm_num)
        (continuousOn_const.add continuousOn_id |>.pow 4) fun t ht => ?_)
      rw [abs_of_nonneg (by positivity), one_mul,
        show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h := alpha_hot_far (m := gw a) (Ef := F) (ς := fun x => -u x + ν⁻¹ * v x) hAp hKh
      (fun x _ => (gw_pos a x).le) (fun x hx => hFnn x (by linarith [mem_Ioi.mp hx]))
      (fun x hx => by
        have hx2 : 2 ≤ x := le_of_lt (mem_Ioi.mp hx)
        have h1 := H.hH3iv x hx2
        rw [← H.hF x (by linarith)] at h1
        rwa [le_div_iff₀ (by linarith)] at h1)
      (fun x hx => hhot x (by linarith [mem_Ioi.mp hx]))
      (hI2'.congr_fun (fun x _ => by ring) measurableSet_Ioi) hmom
    have e : ∀ x, gw a x * (F x * (-u x + ν⁻¹ * v x)) = gw a x * F x * (-u x + ν⁻¹ * v x) :=
      fun x => by ring
    simp only [e]
    exact h
  have hM : ∫ x in Ioi (2 : ℝ), gw a x * (1 + x) ^ 4 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
    have hI4 := integrableOn_poly4_gw
    calc ∫ x in Ioi (2 : ℝ), gw a x * (1 + x) ^ 4 ≤ ∫ x in Ioi (2 : ℝ), (1 + x) ^ 4 * gw 1 x := by
          refine setIntegral_mono_on ?_ (hI4.mono_set (Ioi_subset_Ioi (by norm_num)))
            measurableSet_Ioi fun x hx => ?_
          · refine (hI4.mono_set (Ioi_subset_Ioi (by norm_num))).mono' ?_ ?_
            · exact ((continuous_gw a).mul (by fun_prop)).aestronglyMeasurable
            · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (by have := gw_pos a x; positivity)]
              have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
              have : gw a x ≤ gw 1 x := by
                unfold gw; apply exp_le_exp.mpr
                have : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha1
                linarith
              nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) 4]
          · have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
            have : gw a x ≤ gw 1 x := by
              unfold gw; apply exp_le_exp.mpr
              have : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha1
              linarith
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) 4]
      _ ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x :=
          setIntegral_mono_set hI4 (Filter.Eventually.of_forall fun x => by
            have := gw_pos 1 x
            positivity) (Filter.Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
  have hcoef0 : 0 ≤ gw a 1 * (Ap + 3 ^ 5 * Kh) := by have := gw_pos a 1; positivity
  have hfar2 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ exp (-(P / 50)) * (Ap + Kh))
  calc _ ≤ |∫ x in ξp..2, gw a x * (F x * (-u x + ν⁻¹ * v x))| +
        |∫ x in Ioi 2, gw a x * (F x * (-u x + ν⁻¹ * v x))| := abs_add_le _ _
    _ ≤ gw a 1 * (Ap + 3 ^ 5 * Kh) * (575 * ν * P * exp (-((innerC0 + P * (ξp - 1) - 20) / 50))) +
        exp (-(P / 50)) * (Ap + Kh) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
        gcongr
        · exact hnear.trans (mul_le_mul_of_nonneg_left hFint hcoef0)
        · exact hfar.trans hfar2

/-- The arithmetic of the alpha lemma: from `S_c + N J + S_h = L` and
`|J + m₁A/2| ≤ m₁(Q₁ + (|A|δ + Q₂))` with `δ ≤ 1/8`, `|A| ≤ 4(Q₁ + Q₂) + 4(L̄ + S̄_c + S̄_h)/(Nm₁)`. -/
lemma alpha_final_arith {m1 N A JI Q1 Q2 δE Sc Sh L Scb Shb Lb : ℝ} (hm : 0 < m1) (hN : 0 < N)
    (hQ : 0 ≤ Q1 + Q2) (hsum : Sc + N * JI + Sh = L)
    (hst : |JI + m1 * A / 2| ≤ m1 * (Q1 + (|A| * δE + Q2))) (hδE : δE ≤ 1 / 8)
    (hSc : |Sc| ≤ Scb) (hSh : |Sh| ≤ Shb) (hL : |L| ≤ Lb) :
    |A| ≤ 4 * (Q1 + Q2) + 4 * (Lb + Scb + Shb) / (N * m1) := by
  have hJ : N * |JI| ≤ Lb + Scb + Shb := by
    have e : N * JI = L - Sc - Sh := by linarith
    have h1 : |N * JI| ≤ |L| + |Sc| + |Sh| := by
      rw [e]
      calc |L - Sc - Sh| ≤ |L - Sc| + |Sh| := abs_sub _ _
        _ ≤ |L| + |Sc| + |Sh| := by linarith [abs_sub L Sc]
    rw [abs_mul, abs_of_pos hN] at h1
    linarith
  have h2 : m1 * |A| / 2 ≤ |JI| + m1 * (Q1 + (|A| * δE + Q2)) := by
    have h := abs_sub (JI + m1 * A / 2) JI
    rw [show JI + m1 * A / 2 - JI = m1 * A / 2 by ring, abs_div, abs_mul, abs_of_pos hm,
      abs_two] at h
    linarith
  have hA0 := abs_nonneg A
  have h3 : m1 * (|A| * δE) ≤ m1 * (|A| / 8) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hm.le
  have h4 : m1 * (|A| * (3 / 8)) ≤ |JI| + m1 * (Q1 + Q2) := by nlinarith
  have hJ' : |JI| ≤ (Lb + Scb + Shb) / N := by rw [le_div_iff₀ hN]; linarith
  have h5 : |A| * (3 / 8) ≤ |JI| / m1 + (Q1 + Q2) := by
    rw [div_add' _ _ _ hm.ne', le_div_iff₀ hm]
    linarith
  have h6 : |JI| / m1 ≤ (Lb + Scb + Shb) / (N * m1) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hJ' hm.le
  have h7 : 0 ≤ |JI| / m1 := div_nonneg (abs_nonneg _) hm.le
  have h8 : 4 * (Lb + Scb + Shb) / (N * m1) = 4 * ((Lb + Scb + Shb) / (N * m1)) := by ring
  linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:alpha` for the actual row**: with `A = Γ₁(20)` (the paper's `Lα`) and
`|s - Aϑ'| ≤ K₁(1 + η²)T` on the strip, `|s| ≤ Σ` there and `|ς| ≤ A₊ + K_h(1 + ξ)⁵` on
`[ξ₊, ∞)`, the split of `(G2)` gives
`|A| ≤ 4(6a(Z + |c₀|)Σ/P + 2(1 + Z²)K₁T) + 4(|λ|(1 + N²) + S_c + S_h)/(νPm(1))`. -/
theorem actual_alpha (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {A K₁ T Sg Ap Kh : ℝ} (hK₁ : 0 ≤ K₁) (hT : 0 ≤ T) (hAp : 0 ≤ Ap) (hKh : 0 ≤ Kh)
    (hZ20 : 20 ≤ 100 * log P)
    (hsv : ∀ η ∈ Icc (-(100 * log P)) (100 * log P),
      |stripS ν u v P η - A * fundY1 η| ≤ K₁ * (1 + η ^ 2) * T)
    (hSg : ∀ η ∈ Icc (-(100 * log P)) (100 * log P), |stripS ν u v P η| ≤ Sg)
    (hhot : ∀ x ≥ stripX P (100 * log P), |-u x + ν⁻¹ * v x| ≤ Ap + Kh * (1 + x) ^ 5)
    (hc : 2 * (100 * log P) * (Cq * a ^ 6 / P * (1 + 100 * log P) *
      (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(100 * log P / √2)) ≤ 1 / 16)
    (hPZ2 : a * ((100 * log P + |innerC0|) / P) ≤ 2 / 3) :
    |A| ≤ 4 * (3 * a * ((100 * log P + |innerC0|) / P) * (2 * Sg) +
        2 * (1 + (100 * log P) ^ 2) * K₁ * T) +
      4 * (|lam| * (1 + Np ^ 2) + Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) +
        (gw a 1 * (Ap + 3 ^ 5 * Kh) *
          (575 * ν * P * exp (-((innerC0 + P * (stripX P (100 * log P) - 1) - 20) / 50))) +
        exp (-(P / 50)) * (Ap + Kh) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x)) /
        (ν * P * gw a 1) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have ha0 : 0 < a := by linarith
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hZP := log_cut_small hPl
  have hcb := innerC0_bounds
  set Z := 100 * log P with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hZZ : -Z ≤ Z := by linarith
  set ξm := stripX P (-Z) with hξm
  set ξp := stripX P Z with hξp
  have hξm0 : 0 ≤ ξm := xi_nonneg_of_cut hPl (by rw [abs_neg, abs_of_nonneg hZ0]; linarith)
  have hξmp : ξm ≤ ξp := by
    rw [hξm, hξp]; unfold stripX
    have : (-Z - innerC0) / P ≤ (Z - innerC0) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  -- the global identity and the split
  have hG2 := actual_G2 R H G
  obtain ⟨hI1, hI2⟩ := row_flux_integrable R H G
  set g : ℝ → ℝ := fun x => gw a x * (F x * (-u x + ν⁻¹ * v x)) with hg
  have hsplit1 := intervalIntegral.integral_interval_add_Ioi hI2
    (hI2.mono_set (Ioi_subset_Ioi hξm0) : IntegrableOn g (Ioi ξm))
  have hsplit2 := intervalIntegral.integral_interval_add_Ioi
    (hI2.mono_set (Ioi_subset_Ioi hξm0) : IntegrableOn g (Ioi ξm))
    (hI2.mono_set (Ioi_subset_Ioi (hξm0.trans hξmp)) : IntegrableOn g (Ioi ξp))
  -- the cold and hot parts
  have hcold := alpha_cold_part R H hu hu2 hv hv2
  have hhotp := alpha_hot_part R H G hAp hKh hZ20 hZP hhot
  -- the strip part: change of variables
  set w : ℝ → ℝ := fun η => F (stripX P η) / (ν * P ^ 2) with hw
  have hwc := fun η (hη : η ∈ Icc (-Z) Z) => strip_w_close H hη
  set c := Cq * a ^ 6 / P * (1 + Z) * (1 / 2 + (6 + |innerC0| + Z) + Cq * a ^ 6 / P * (1 + Z))
    with hcdef
  have hcv := strip_change_of_variables (c := innerC0) (Z := Z) hP0.ne' g
  have hxI : ∀ η ∈ Icc (-Z) Z, 0 ≤ stripX P η := fun η hη =>
    xi_nonneg_of_cut hPl (by have := abs_le.mpr ⟨hη.1, hη.2⟩; linarith)
  have hgx : ∀ η ∈ Icc (-Z) Z, g (1 + (η - innerC0) / P) =
      ν * P ^ 2 * (gw a (1 + (η - innerC0) / P) * (w η * stripS ν u v P η)) := by
    intro η hη
    simp only [hg, hw, stripS, stripX]
    field_simp
  have hwI : IntervalIntegrable w volume (-Z) Z := by
    refine ContinuousOn.intervalIntegrable_of_Icc hZZ ?_
    exact (H.hFc.comp (by unfold stripX; fun_prop) fun η hη => mem_Ici.mpr (hxI η hη)).div_const _
  have hsc : ContinuousOn (stripS ν u v P) (uIcc (-Z) Z) := by
    rw [uIcc_of_le hZZ]
    unfold stripS
    have h1 : ContinuousOn (fun η => stripX P η) (Icc (-Z) Z) := by unfold stripX; fun_prop
    exact (R.cu.comp h1 fun η hη => mem_Ici.mpr (hxI η hη)).neg.add
      (continuousOn_const.mul (R.cv.comp h1 fun η hη => mem_Ici.mpr (hxI η hη)))
  have hqI := integral_innerQ_theta.1
  have hqθ0 : ∀ η, 0 ≤ innerQ η * innerTheta η := fun η => by
    have := innerTheta_pos η; unfold innerQ; positivity
  have hqZ : ∫ η in (-Z)..Z, innerQ η * innerTheta η ≤ 1 := by
    rw [intervalIntegral.integral_of_le hZZ, ← integral_innerQ_theta.2]
    exact setIntegral_le_integral hqI (Filter.Eventually.of_forall hqθ0)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hwc 0 ⟨by linarith, hZ0⟩).2
  have hfy1' : ∀ η, fundY1' η = innerQ η * innerTheta η := fun η => by
    unfold fundY1' innerQ; ring
  -- `δ`
  have hy1I : IntervalIntegrable (fun η => fundY1' η * fundY1 η) volume (-Z) Z :=
    (continuous_fundY1'.mul continuous_fundY1).intervalIntegrable _ _
  have hwy1 : IntervalIntegrable (fun η => w η * fundY1 η) volume (-Z) Z :=
    hwI.mul_continuousOn continuous_fundY1.continuousOn
  have hδ : |(∫ η in (-Z)..Z, w η * fundY1 η) - ∫ η in (-Z)..Z, fundY1' η * fundY1 η| ≤
      2 * Z * c := by
    rw [← intervalIntegral.integral_sub hwy1 hy1I]
    calc _ ≤ ∫ η in (-Z)..Z, |w η * fundY1 η - fundY1' η * fundY1 η| :=
          intervalIntegral.abs_integral_le_integral_abs hZZ
      _ ≤ ∫ η in (-Z)..Z, c := by
          refine intervalIntegral.integral_mono_on hZZ (hwy1.sub hy1I).abs
            intervalIntegrable_const fun η hη => ?_
          rw [← sub_mul, abs_mul, hfy1']
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_fundY1_le_one η) |>.trans (hwc η hη).2
      _ = 2 * Z * c := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2Zc : 2 * Z * c ≤ 1 / 16 := hc
  -- `C_w` and `Σ'`
  have hwle : ∀ η ∈ Icc (-Z) Z, |w η| ≤ innerQ η * innerTheta η + c := fun η hη => by
    rw [abs_of_nonneg (hwc η hη).1]
    have := (abs_le.mp (hwc η hη).2).2
    linarith
  have hqc : IntervalIntegrable (fun η => innerQ η * innerTheta η + c) volume (-Z) Z :=
    hqI.intervalIntegrable.add intervalIntegrable_const
  have hqcint : ∫ η in (-Z)..Z, (innerQ η * innerTheta η + c) ≤ 2 := by
    rw [intervalIntegral.integral_add hqI.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have : (Z - -Z) * c = 2 * Z * c := by ring
    linarith
  have hCw : ∫ η in (-Z)..Z, |w η| * (1 + η ^ 2) ≤ 2 * (1 + Z ^ 2) := by
    calc _ ≤ ∫ η in (-Z)..Z, (innerQ η * innerTheta η + c) * (1 + Z ^ 2) := by
          refine intervalIntegral.integral_mono_on hZZ (hwI.abs.mul_continuousOn (by fun_prop))
            (hqc.mul_const _) fun η hη => ?_
          have h1 : 1 + η ^ 2 ≤ 1 + Z ^ 2 := by nlinarith [hη.1, hη.2]
          exact mul_le_mul (hwle η hη) h1 (by positivity) (by linarith [hqθ0 η])
      _ = (∫ η in (-Z)..Z, (innerQ η * innerTheta η + c)) * (1 + Z ^ 2) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ 2 * (1 + Z ^ 2) := mul_le_mul_of_nonneg_right hqcint (by positivity)
  have hSg0 : 0 ≤ Sg := le_trans (abs_nonneg _) (hSg 0 ⟨by linarith, hZ0⟩)
  have hSg' : ∫ η in (-Z)..Z, |w η| * |stripS ν u v P η| ≤ 2 * Sg := by
    calc _ ≤ ∫ η in (-Z)..Z, (innerQ η * innerTheta η + c) * Sg := by
          refine intervalIntegral.integral_mono_on hZZ (hwI.abs.mul_continuousOn hsc.abs)
            (hqc.mul_const _) fun η hη => ?_
          exact mul_le_mul (hwle η hη) (hSg η hη) (abs_nonneg _) (by linarith [hqθ0 η])
      _ = (∫ η in (-Z)..Z, (innerQ η * innerTheta η + c)) * Sg :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ 2 * Sg := mul_le_mul_of_nonneg_right hqcint hSg0
  have hs1 : (Z + |innerC0|) / P ≤ 1 := by
    have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
    rw [div_le_one hP0]; linarith
  have hstrip := alpha_strip_part (w := w) (ς := stripS ν u v P) (A := A) (K := K₁) (T := T)
    (δ := 2 * Z * c) (Cw := 2 * (1 + Z ^ 2)) (a := a) (P := P) (c := innerC0) (Sg := 2 * Sg)
    hZ0 hK₁ hT ha0.le hP0 hs1 hPZ2 hwI hsc hδ hCw (fun η hη => hsv η hη) hSg'
  -- the strip integral
  set JI := ∫ η in (-Z)..Z, gw a (1 + (η - innerC0) / P) * (w η * stripS ν u v P η) with hJI
  have hcv' : ∫ η in (-Z)..Z, g (1 + (η - innerC0) / P) = ν * P ^ 2 * JI := by
    rw [hJI, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun η hη => hgx η (by rwa [uIcc_of_le hZZ] at hη)
  have hmid : ∫ x in ξm..ξp, g x = ν * P * JI := by
    have h := hcv.symm.trans hcv'
    have e : ∫ x in ξm..ξp, g x =
        ∫ ξ in (1 + (-Z - innerC0) / P)..(1 + (Z - innerC0) / P), g ξ := rfl
    rw [e]
    exact mul_left_cancel₀ hP0.ne' (h.trans (by ring))
  have hsum : (∫ x in (0 : ℝ)..ξm, g x) + ν * P * JI + (∫ x in Ioi ξp, g x) =
      lam * ∫ x in Ioi 0, gw a x * v x := by
    rw [← hmid, ← hG2, ← hsplit1, ← hsplit2]; ring
  -- `|λ∫mv| ≤ |λ|(1 + N²)`
  have hL : |lam * ∫ x in Ioi 0, gw a x * v x| ≤ |lam| * (1 + Np ^ 2) := by
    obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
    have h1 : |∫ x in Ioi 0, gw a x * v x| ≤ ∫ x in Ioi 0, gw a x * |v x| := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [abs_mul, abs_of_pos (gw_pos a x)]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [sq_nonneg Np]
  have hδE : 2 * Z * c + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤
      1 / 8 := by linarith
  have hQ : 0 ≤ 3 * a * ((Z + |innerC0|) / P) * (2 * Sg) + 2 * (1 + Z ^ 2) * K₁ * T := by
    have : 0 ≤ (Z + |innerC0|) / P := div_nonneg (by positivity) hP0.le
    positivity
  have hfin := alpha_final_arith (gw_pos a 1) (by positivity : 0 < ν * P) hQ hsum hstrip hδE
    hcold hhotp hL
  exact hfin

end Alpha

end ThermoBlowup
