/-
Copyright (c) 2026. All rights reserved.

# Track EV, File 8: Corollary `hotfuelgradv5:prepared` (#11, paper line 24089)

Proves `hotfuelgradv5_prepared_statement''` **unconditionally** (zero cross-track hypotheses,
zero `Need.*`), delivering both:
- Setting 1: cutoff hot fuel `V_u = χ(λ x) u` via `DynV6.hot_fuel_cutoff_chart` and
  `DynV6.gaussian_poly_tail_Ici_one`.
- Setting 2: uncut raw fuel `u` under the global far temperature cap `T ≤ σ_ρ Θ` on `X ≥ 4 R`,
  combining `DynV6.hot_fuel_cutoff_chart` on `[cutPoint Kcut P, 2 Ξ]` with a coarse polynomial
  gradient bound on `x > 2 Ξ` via `HotFuelGradient.region_local_gradient_nu` and the exponential
  margin `2 Ξ ≥ P^(H + p + 4)`.
-/
import ThermoBlowup.DynV6
import ThermoBlowup.DynV7

open Real Set MeasureTheory Filter Topology Metric
open ThermoBlowup
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.V

/-! ### Section 1: Repaired statement `hotfuelgradv5_prepared_statement''` -/

/-- **Strengthened repaired Corollary `hotfuelgradv5:prepared` (paper line 24089).**
Matches `DynStmtR2.hotfuelgradv5_prepared_statement'` verbatim in all conclusions (both Setting 1
and Setting 2), while repairing the two missing paper hypotheses:
1. Ordered logarithmic buffer `0 < Kcut₀ < Kcut` (paper L24091 & L24095: *"the hot cuts can be
   fixed"*), placing the value domain on `[cutPoint Kcut₀ P, 4 Ξ]` so backward parabolic cylinders
   of `hot_fuel_gradient` fit around `cutPoint Kcut P`.
2. Restoring the barrier-weighted initial hot fuel gradient bound `hotfuelgradv5:initialgradient`
   on `(cutPoint Kcut₀ P₀, 4 Ξ₀)` alongside the coarse initial bound on `[cutPoint Kcut₀ P₀, ∞)`
   (paper L24111: *"Assume in addition the actual coarse initial bound"*), plus global physical
   nonnegativity `0 ≤ T ∧ 0 ≤ F`. -/
def hotfuelgradv5_prepared_statement'' (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  0 < R → IsPhysCutoff R χ →
  ∀ (H Jsp : ℝ) (M₀ Ng Nδ Ninit : PosPoly) (Cstar CF σρ : ℝ),
    0 < H → 4 ≤ Jsp → 0 < Cstar → 0 < CF → 0 < σρ → σρ < 1 →
    ∃ (Jf Kcut₀ Kcut : ℝ) (N : PosPoly) (βstar : ℝ),
      H ≤ Jf ∧ 0 < Kcut₀ ∧ Kcut₀ < Kcut ∧ 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        -- Hot fuel barrier + temperature potential hypotheses on `[b₀, 4 Ξ]` and global nonnegativity/cap
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let bh₀ := cutPoint Kcut₀ P
          (∀ x ∈ Icc bh₀ (4 * ys.Xi ρ R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x))
            0 ≤ ys.fullFuel ν ρ F x ∧
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-Jf) * E0⁻¹ * √(bh₀ / x) ∧
            ys.rawZv ν ρ T x ≤ 2 * δ) ∧
          (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ 0 ≤ F (y.τ s) X ∧ ys.q * ν * F (y.τ s) X ≤ CF * y.β s)) →
        -- Barrier-weighted initial hot fuel gradient on `(b₀, 4 Ξ)` + coarse global hot initial bound
        (let ys₀ := y.state s₀
         let a₀ := ys₀.a ν
         let P₀ := ys₀.P ν
         let B₀ := ys₀.B ρ
         let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
         let δ₀ := Nδ.eval a₀ * Δ₀
         let bh₀ := cutPoint Kcut₀ P₀
         (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ R),
           let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
           |deriv (ys₀.fullFuel ν ρ F) x| ≤
             Ninit.eval a₀ * (P₀ + a₀ * x) * (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-Jf) * E0⁻¹ * √(bh₀ / x))) ∧
         (∀ x ≥ bh₀,
           |deriv (ys₀.fullFuel ν ρ F) x| ≤ Ninit.eval a₀ * y.β s₀ * (P₀ + a₀ * x))) →
        -- Setting 1: cutoff fuel `V_u = χ(λ x) u` on `[s₀, s₁]`
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let xK := cutPoint Kcut P
          let guCut := fun x => dilOp (ys.cutVu ν ρ χ F) x / (P * Δ)
          (∀ x ≥ xK, P ^ H * (1 + x) ^ (-Jsp) * |guCut x| ≤ N.eval a) ∧
          (∀ x ∈ Icc xK 3, |guCut x| ≤ N.eval a) ∧
          √(∫ x in Ioi xK, guCut x ^ 2 * gw a x) ≤ N.eval a / √P) ∧
        -- Setting 2: uncut raw fuel `u` under global far temperature cap on `[s₀, s₁]`
        ((∀ t ∈ Icc s₀ s₁, ∀ X ≥ 4 * R, T (y.τ t) X ≤ σρ * (y.state t).Theta ρ) →
          ∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let xK := cutPoint Kcut P
            let guRaw := fun x => dilOp (ys.rawZu ν ρ F) x / (P * Δ)
            (∀ x ≥ xK, P ^ H * (1 + x) ^ (-Jsp) * |guRaw x| ≤ N.eval a) ∧
            (∀ x ∈ Icc xK 3, |guRaw x| ≤ N.eval a) ∧
            √(∫ x in Ioi xK, guRaw x ^ 2 * gw a x) ≤ N.eval a / √P)

/-! ### Section 2: Elementary helper lemmas (`E0 * x ≤ C P²`, `2 Ξ ≥ P^E`, ref scales, `L²` tail) -/

/-- `PosPoly.eval` is monotone on `[0, ∞)`. -/
private lemma posPoly_eval_mono (p : PosPoly) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    p.eval x ≤ p.eval y := by
  unfold PosPoly.eval
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (p.nonneg k)

/-- For any `u ∈ [-1, 0]` and `ρ ≥ 2`, `(1 + u / ρ)^ρ - 1 ≤ u / 2`. -/
private lemma one_add_div_pow_sub_one_le_half {ρ : ℕ} {u : ℝ} (hρ : 2 ≤ ρ)
    (hu_lo : -1 ≤ u) (hu_hi : u ≤ 0) :
    (1 + u / (ρ : ℝ)) ^ ρ - 1 ≤ u / 2 := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hbase_nn : 0 ≤ 1 + u / (ρ : ℝ) := by
    have : -1 / (ρ : ℝ) ≤ u / (ρ : ℝ) := div_le_div_of_nonneg_right hu_lo hρ0.le
    have : -1 ≤ -1 / (ρ : ℝ) := by rw [le_div_iff₀ hρ0]; linarith
    linarith
  have h1 : (1 + u / (ρ : ℝ)) ^ ρ ≤ Real.exp u := by
    calc (1 + u / (ρ : ℝ)) ^ ρ
        ≤ Real.exp (u / (ρ : ℝ)) ^ ρ := pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (u / (ρ : ℝ))]) ρ
      _ = Real.exp ((ρ : ℝ) * (u / (ρ : ℝ))) := (Real.exp_nat_mul _ ρ).symm
      _ = Real.exp u := by congr 1; exact mul_div_cancel₀ u hρ0.ne'
  have h1mu : 0 < 1 - u := by linarith
  have h2 : Real.exp u ≤ 1 / (1 - u) := by
    have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [le_div_iff₀ h1mu]; linarith
  have h3 : 1 / (1 - u) - 1 ≤ u / 2 := by
    have hrew : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h1mu.ne']; ring
    rw [hrew, div_le_div_iff₀ h1mu (by norm_num)]
    nlinarith
  linarith

/-- Elementary potential bound `0 ≤ Ab ≤ 6 * exp (3 * C₀ + 4) * P ^ 2` on the hot region
whenever `0 ≤ T` (i.e. `0 ≤ 1 + (yh + v) / (ρ B)`), `yh + 2 log z ∈ [-C₀, C₀]`,
`profEvalE ≤ 6 P² / z²`, `z ≥ 1`, `v ≤ 2`, and `2 * (C₀ + 2) ≤ B`. -/
private lemma hot_potential_bound' {ρ : ℕ} {C₀ P B Wh yh v z : ℝ}
    (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hz1 : 1 ≤ z) (hB : 2 * (C₀ + 2) ≤ B)
    (hE_le : Real.exp (Wh + yh) ≤ 6 * P ^ 2 / z ^ 2)
    (hyh_abs : |yh + 2 * Real.log z| ≤ C₀)
    (hv_le : v ≤ 2) (hpos_arg : 0 ≤ 1 + (yh + v) / ((ρ : ℝ) * B)) :
    0 ≤ Real.exp (Wh + yh) * Real.exp (v + lawQB ρ B (yh + v)) ∧
    Real.exp (Wh + yh) * Real.exp (v + lawQB ρ B (yh + v)) ≤
      6 * Real.exp (3 * C₀ + 4) * P ^ 2 := by
  have hz0 : 0 < z := by linarith
  have hB0 : 0 < B := by linarith
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  refine ⟨by positivity, ?_⟩
  have hWh_le : Real.exp Wh ≤ 6 * Real.exp C₀ * P ^ 2 := by
    have h1 : Real.exp (-2 * Real.log z - C₀) ≤ Real.exp yh :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hyh_abs).1])
    have h2 : Real.exp (-2 * Real.log z - C₀) = Real.exp (-C₀) / z ^ 2 := by
      rw [Real.exp_sub, show -2 * Real.log z = -(((2 : ℕ) : ℝ) * Real.log z) by norm_num,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hz0 2), Real.exp_neg]
      field_simp [(pow_pos hz0 2).ne', (Real.exp_pos C₀).ne']
    rw [Real.exp_add] at hE_le
    have h3 : Real.exp Wh * (Real.exp (-C₀) / z ^ 2) ≤ 6 * P ^ 2 / z ^ 2 := by
      rw [← h2]; exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos Wh).le).trans hE_le
    have h4 : Real.exp Wh * Real.exp (-C₀) ≤ 6 * P ^ 2 := by
      have hz2 : 0 < z ^ 2 := pow_pos hz0 2
      have hmul := mul_le_mul_of_nonneg_right h3 hz2.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hz2.ne', div_mul_cancel₀ _ hz2.ne'] at hmul
      exact hmul
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos C₀).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h5
    linarith
  set w : ℝ := yh + v
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hw_le : w ≤ C₀ + 2 := by dsimp only [w]; linarith [(abs_le.mp hyh_abs).2]
  have hQ_le : B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ 2 * (C₀ + 2) := by
    by_cases hw : w ≤ 0
    · have hu_le1 : 1 + w / ((ρ : ℝ) * B) ≤ 1 := by
        have : w / ((ρ : ℝ) * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw (by positivity)
        linarith
      have hpow : (1 + w / ((ρ : ℝ) * B)) ^ ρ ≤ 1 := pow_le_one₀ hpos_arg hu_le1
      have hnonpos : B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB0.le (by linarith)
      linarith
    · push Not at hw
      have h1 : (1 + w / ((ρ : ℝ) * B)) ^ ρ ≤ Real.exp (w / B) := by
        have hbase : 1 + w / ((ρ : ℝ) * B) ≤ Real.exp (w / ((ρ : ℝ) * B)) := by
          linarith [Real.add_one_le_exp (w / ((ρ : ℝ) * B))]
        calc (1 + w / ((ρ : ℝ) * B)) ^ ρ
            ≤ Real.exp (w / ((ρ : ℝ) * B)) ^ ρ := pow_le_pow_left₀ hpos_arg hbase ρ
          _ = Real.exp ((ρ : ℝ) * (w / ((ρ : ℝ) * B))) := (Real.exp_nat_mul _ ρ).symm
          _ = Real.exp (w / B) := by congr 1; field_simp [hρ0.ne', hB0.ne']
      have hu_half : w / B ≤ 1 / 2 := by rw [div_le_iff₀ hB0]; linarith
      have hexp_lin : Real.exp (w / B) - 1 ≤ 2 * (w / B) := by
        have hneg : 1 - w / B ≤ Real.exp (-(w / B)) := by linarith [Real.add_one_le_exp (-(w / B))]
        have hpos1 : 0 < 1 - w / B := by linarith
        have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (w / B)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        have hle : Real.exp (w / B) ≤ 1 / (1 - w / B) := by rw [le_div_iff₀ hpos1]; linarith
        have hdiv : 1 / (1 - w / B) ≤ 1 + 2 * (w / B) := by
          rw [div_le_iff₀ hpos1]
          have hsq : 0 ≤ (w / B) * (1 - 2 * (w / B)) := mul_nonneg (div_nonneg hw.le hB0.le) (by linarith)
          linarith
        linarith
      have h2 : B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ B * (2 * (w / B)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0.le
      have h3 : B * (2 * (w / B)) = 2 * w := by field_simp [hB0.ne']
      linarith
  have hcombine : Real.exp (Wh + yh) * Real.exp (v + lawQB ρ B (yh + v)) =
      Real.exp Wh * Real.exp (B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; unfold lawQB; dsimp only [w]; ring
  rw [hcombine]
  calc Real.exp Wh * Real.exp (B * ((1 + w / ((ρ : ℝ) * B)) ^ ρ - 1))
      ≤ (6 * Real.exp C₀ * P ^ 2) * Real.exp (2 * (C₀ + 2)) :=
        mul_le_mul hWh_le (Real.exp_le_exp.mpr hQ_le) (Real.exp_pos _).le (by positivity)
    _ = 6 * (Real.exp C₀ * Real.exp (2 * (C₀ + 2))) * P ^ 2 := by ring
    _ = 6 * Real.exp (3 * C₀ + 4) * P ^ 2 := by
        rw [← Real.exp_add, show C₀ + 2 * (C₀ + 2) = 3 * C₀ + 4 by ring]

/-- Strengthened reference-potential bound: for `z ≥ 1`, `yh ∈ [-B, C₀]`, `|yh + 2 log z| ≤ C₀`,
`exp (Wh + yh) ≤ 6 P² / z²`, and `2 (C₀ + 2) ≤ B`, we have
`exp (Wh + yh) * exp (lawQB ρ B yh) * z ≤ 6 * exp (4 * C₀ + 4) * P ^ 2`. -/
private lemma hot_E0_mul_x_le {ρ : ℕ} {C₀ P B Wh yh z : ℝ}
    (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hz1 : 1 ≤ z) (hB2 : 2 * (C₀ + 2) ≤ B)
    (hE_le : Real.exp (Wh + yh) ≤ 6 * P ^ 2 / z ^ 2)
    (hyh_abs : |yh + 2 * Real.log z| ≤ C₀) (hyh_lo : -B ≤ yh) :
    Real.exp (Wh + yh) * Real.exp (lawQB ρ B yh) * z ≤ 6 * Real.exp (4 * C₀ + 4) * P ^ 2 := by
  have hz0 : 0 < z := by linarith
  have hB0 : 0 < B := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hyh_hi : yh ≤ C₀ := by linarith [(abs_le.mp hyh_abs).2]
  have hpos_arg : 0 ≤ 1 + yh / ((ρ : ℝ) * B) := by
    have h1 : -B / ((ρ : ℝ) * B) ≤ yh / ((ρ : ℝ) * B) := div_le_div_of_nonneg_right hyh_lo (by positivity)
    have h2 : -B / ((ρ : ℝ) * B) = -(1 / (ρ : ℝ)) := by field_simp [hρ0.ne', hB0.ne']
    have h3 : 1 / (ρ : ℝ) ≤ 1 := by rw [div_le_one hρ0]; linarith
    linarith
  have hWh_le : Real.exp Wh ≤ 6 * Real.exp C₀ * P ^ 2 := by
    have h1 : Real.exp (-2 * Real.log z - C₀) ≤ Real.exp yh :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hyh_abs).1])
    have h2 : Real.exp (-2 * Real.log z - C₀) = Real.exp (-C₀) / z ^ 2 := by
      rw [Real.exp_sub, show -2 * Real.log z = -(((2 : ℕ) : ℝ) * Real.log z) by norm_num,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hz0 2), Real.exp_neg,
        div_eq_mul_inv, div_eq_mul_inv, mul_comm]
    rw [Real.exp_add] at hE_le
    have h3 : Real.exp Wh * (Real.exp (-C₀) / z ^ 2) ≤ 6 * P ^ 2 / z ^ 2 := by
      rw [← h2]; exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos Wh).le).trans hE_le
    have hz2 : 0 < z ^ 2 := pow_pos hz0 2
    have h4 : Real.exp Wh * Real.exp (-C₀) ≤ 6 * P ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h3 hz2.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hz2.ne', div_mul_cancel₀ _ hz2.ne'] at hmul
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos C₀).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h5
    linarith
  have hcomb : Real.exp (Wh + yh) * Real.exp (lawQB ρ B yh) =
      Real.exp Wh * Real.exp (B * ((1 + yh / ((ρ : ℝ) * B)) ^ ρ - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold lawQB; ring
  rw [hcomb]
  by_cases hyh0 : yh ≤ 0
  · have hu_lo : -1 ≤ yh / B := by rw [le_div_iff₀ hB0]; linarith
    have hu_hi : yh / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hyh0 hB0.le
    have hq := one_add_div_pow_sub_one_le_half hρ hu_lo hu_hi
    have hrew : yh / B / (ρ : ℝ) = yh / ((ρ : ℝ) * B) := by rw [div_div, mul_comm]
    rw [hrew] at hq
    have hBq : B * ((1 + yh / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ yh / 2 := by
      have hm := mul_le_mul_of_nonneg_left hq hB0.le
      have hR : B * (yh / B / 2) = yh / 2 := by field_simp [hB0.ne']
      linarith
    have hexp_z : Real.exp (B * ((1 + yh / ((ρ : ℝ) * B)) ^ ρ - 1)) * z ≤ Real.exp (C₀ / 2) := by
      have hz_eq : z = Real.exp (Real.log z) := (Real.exp_log hz0).symm
      rw [hz_eq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hyh_abs).2])
    calc Real.exp Wh * Real.exp (B * ((1 + yh / ((ρ : ℝ) * B)) ^ ρ - 1)) * z
        = Real.exp Wh * (Real.exp (B * ((1 + yh / ((ρ : ℝ) * B)) ^ ρ - 1)) * z) := by ring
      _ ≤ (6 * Real.exp C₀ * P ^ 2) * Real.exp (C₀ / 2) :=
          mul_le_mul hWh_le hexp_z (by positivity) (by positivity)
      _ = 6 * Real.exp (3 / 2 * C₀) * P ^ 2 := by
          rw [show (6 * Real.exp C₀ * P ^ 2) * Real.exp (C₀ / 2) = 6 * (Real.exp C₀ * Real.exp (C₀ / 2)) * P ^ 2 by ring,
            ← Real.exp_add, show C₀ + C₀ / 2 = 3 / 2 * C₀ by ring]
      _ ≤ 6 * Real.exp (4 * C₀ + 4) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)) (sq_nonneg _)
  · push Not at hyh0
    have hz_le : z ≤ Real.exp (C₀ / 2) := by
      rw [← Real.exp_log hz0]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hyh_abs).2])
    have hE0_le := hot_potential_bound' hρ hC₀ hz1 hB2 hE_le hyh_abs (by norm_num : (0 : ℝ) ≤ 2)
      (by simpa [add_zero] using hpos_arg)
    rw [zero_add, add_zero] at hE0_le
    rw [← hcomb]
    calc Real.exp (Wh + yh) * Real.exp (lawQB ρ B yh) * z
        ≤ (6 * Real.exp (3 * C₀ + 4) * P ^ 2) * Real.exp (C₀ / 2) :=
          mul_le_mul hE0_le.2 hz_le hz0.le (by positivity)
      _ = 6 * Real.exp (7 / 2 * C₀ + 4) * P ^ 2 := by
          rw [show (6 * Real.exp (3 * C₀ + 4) * P ^ 2) * Real.exp (C₀ / 2) =
                6 * (Real.exp (3 * C₀ + 4) * Real.exp (C₀ / 2)) * P ^ 2 by ring,
            ← Real.exp_add, show 3 * C₀ + 4 + C₀ / 2 = 7 / 2 * C₀ + 4 by ring]
      _ ≤ 6 * Real.exp (4 * C₀ + 4) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)) (sq_nonneg _)

/-- Large-`β` exponential lower bound `P ^ E_pow ≤ 2 * ys.Xi ρ R` AND far-region absorption
bound `profEvalE * exp (v + lawQB ρ B (yh + v)) ≤ 1` when `0 ≤ T ≤ σρ * Θ`. -/
private lemma chart_far_margin_and_absorption {ρ : ℕ} {Kminus Kplus R σρ E_pow : ℝ}
    (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R)
    (hσ0 : 0 < σρ) (hσ1 : σρ < 1) (hE : 0 ≤ E_pow) :
    ∃ βfar : ℝ, 100 < βfar ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ (ys : ChartState),
        βfar ≤ ys.β → ys.K ∈ Icc (Kminus / 2) Kplus → |ys.h| ≤ 1 →
        4 ≤ ys.Xi ρ R ∧ ys.P ν ^ E_pow ≤ 2 * ys.Xi ρ R ∧
        ∀ (T : ℝ → ℝ → ℝ) (z : ℝ), 0 ≤ T ys.τ (ys.lam ρ * z) →
          T ys.τ (ys.lam ρ * z) ≤ σρ * ys.Theta ρ →
          profEvalE ν ys.β z * Real.exp (ys.rawZv ν ρ T z +
            lawQB ρ (ys.B ρ) (ys.yh ν z + ys.rawZv ν ρ T z)) ≤ 1 := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hσρ_lt : σρ ^ ρ < 1 := pow_lt_one₀ hσ0.le hσ1 (by omega)
  have hgap : 0 < 1 - σρ ^ ρ := sub_pos.mpr hσρ_lt
  set cK : ℝ := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
  have hcK : 0 < cK := by positivity
  obtain ⟨βS, _, hS⟩ := ref_scale_bounds
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  set C0 : ℝ := 4 + 2 * E_pow + 2 * |Real.log R| + 2 * |Real.log (2 * R)| + 20
  obtain ⟨βB, _, hB_sm⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.oneAddPow C0 (by positivity) 1)
    (by linarith : 0 < pExp ρ)
    (lt_min (div_pos hcK two_pos) (div_pos (mul_pos hgap hcK) two_pos) :
      0 < min (cK / 2) ((1 - σρ ^ ρ) * cK / 2))
  set βfar : ℝ := max (max (max βS βCF) βB) 200
  refine ⟨βfar, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun ν hν ys hβ hK hh => ?_⟩
  have hβS : βS ≤ ys.β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβCF : βCF ≤ ys.β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβB : βB ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ200 : 200 ≤ ys.β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < ys.β := by linarith
  have hK0 : 0 < ys.K := lt_of_lt_of_le (by positivity) hK.1
  have hSt := hS ν hν ys.β hβS
  have hF := hCF ys.β hβCF ν hν
  have ha0 : 0 < ys.a ν := by show 0 < refA ν ys.β; linarith [hSt.1]
  have hP0 : 0 < ys.P ν := lt_of_lt_of_le hβ0 hSt.2.2.2.2.2.1
  have hB1 := (chartB_bounds hρ hKm hK.1 hK.2 hβ0).1
  have hBlo : cK * ys.β ^ pExp ρ ≤ ys.B ρ := by
    unfold ChartState.B
    have hrew : (ys.β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * ys.β ^ pExp ρ := by
      rw [show ys.β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * ys.β by ring,
        Real.mul_rpow (by positivity) hβ0.le]
    rwa [hrew] at hB1
  have hsm := hB_sm ν hν ys.β hβB
  rw [PosPoly.eval_oneAddPow, pow_one] at hsm
  have hC0_le1 : C0 * (1 + refA ν ys.β) ≤ cK / 2 * ys.β ^ pExp ρ := by
    have h1 := hsm.trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 (pExp ρ)).le
    rw [mul_assoc, ← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    linarith
  have hC0_le2 : C0 * (1 + refA ν ys.β) ≤ (1 - σρ ^ ρ) * (cK / 2 * ys.β ^ pExp ρ) := by
    have h1 := hsm.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 (pExp ρ)).le
    rw [mul_assoc, ← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    have hrew : (1 - σρ ^ ρ) * cK / 2 * ys.β ^ pExp ρ = (1 - σρ ^ ρ) * (cK / 2 * ys.β ^ pExp ρ) := by ring
    linarith
  have hcalW_le : calW ys.β ≤ 4 * refA ν ys.β := by
    unfold calW
    have hlogβ : Real.log ys.β ≤ refA ν ys.β := hSt.2.1
    have hll : Real.log (Real.log ys.β) ≤ Real.log ys.β := by
      linarith [Real.log_le_sub_one_of_pos (Real.log_pos (by linarith : (1 : ℝ) < ys.β))]
    linarith
  have hposB : 0 ≤ cK / 2 * ys.β ^ pExp ρ := by positivity
  have hC0_bd : (4 + 2 * E_pow) * refA ν ys.β + (2 * |Real.log R| + 2 * |Real.log (2 * R)| + 20) ≤
      C0 * (1 + refA ν ys.β) := by
    dsimp only [C0]
    have ha_nn : 0 ≤ refA ν ys.β := by linarith [hSt.1]
    nlinarith only [ha_nn, hE, abs_nonneg (Real.log R), abs_nonneg (Real.log (2 * R))]
  have hΞ4 : 4 ≤ ys.Xi ρ R := by
    have hlog : Real.log 4 ≤ Real.log (ys.Xi ρ R) := by
      unfold ChartState.Xi ChartState.lam
      rw [Real.log_div hR.ne' (Real.exp_pos _).ne', Real.log_exp]
      unfold ChartState.B at hBlo
      have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have hE_nn : 0 ≤ 2 * E_pow * refA ν ys.β := mul_nonneg (by positivity) (by linarith [hSt.1])
      linarith [neg_abs_le (Real.log R), abs_nonneg (Real.log (2 * R)), (abs_le.mp hh).2]
    exact (Real.log_le_log_iff (by norm_num) (div_pos hR (Real.exp_pos _))).mp hlog
  have hPE_le : ys.P ν ^ E_pow ≤ 2 * ys.Xi ρ R := by
    have h2Ξ_pos : 0 < 2 * ys.Xi ρ R := by linarith
    have hlog : Real.log (ys.P ν ^ E_pow) ≤ Real.log (2 * ys.Xi ρ R) := by
      rw [Real.log_rpow hP0, show 2 * ys.Xi ρ R = (2 * R) / ys.lam ρ by unfold ChartState.Xi; ring]
      unfold ChartState.lam
      rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      unfold ChartState.B at hBlo
      have hlogP : Real.log (ys.P ν) ≤ refA ν ys.β := hF.hlogP
      have hElog : E_pow * Real.log (ys.P ν) ≤ E_pow * refA ν ys.β := mul_le_mul_of_nonneg_left hlogP hE
      linarith [neg_abs_le (Real.log (2 * R)), abs_nonneg (Real.log R), (abs_le.mp hh).2]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hP0 _) h2Ξ_pos).mp hlog
  refine ⟨hΞ4, hPE_le, fun T z hT0 hTσ => ?_⟩
  have hΘ0 : 0 < ys.Theta ρ := Theta_pos_of_pos hρ hβ0 hK0
  have hB0 : 0 < ys.B ρ := B_pos_of_pos hρ hβ0 hK0
  have hrew : profEvalE ν ys.β z * Real.exp (ys.rawZv ν ρ T z +
      lawQB ρ (ys.B ρ) (ys.yh ν z + ys.rawZv ν ρ T z)) =
      Real.exp (ys.Wh - ys.B ρ + ys.B ρ * (T ys.τ (ys.lam ρ * z) / ys.Theta ρ) ^ ρ) := by
    rw [← one_add_yh_add_v_div_eq hρ hβ0 hK0 z]
    unfold profEvalE ChartState.yh lawQB
    rw [← Real.exp_add]
    congr 1; ring
  rw [hrew, Real.exp_le_one_iff]
  have hTdiv : (T ys.τ (ys.lam ρ * z) / ys.Theta ρ) ^ ρ ≤ σρ ^ ρ :=
    pow_le_pow_left₀ (div_nonneg hT0 hΘ0.le) ((div_le_iff₀ hΘ0).mpr hTσ) ρ
  have hBmul : ys.B ρ * (T ys.τ (ys.lam ρ * z) / ys.Theta ρ) ^ ρ ≤ ys.B ρ * σρ ^ ρ :=
    mul_le_mul_of_nonneg_left hTdiv hB0.le
  have hWh_le : ys.Wh ≤ 4 * refA ν ys.β + 2 := by
    unfold ChartState.Wh; linarith [(abs_le.mp hh).2]
  have hB_gap : 4 * refA ν ys.β + 2 ≤ (1 - σρ ^ ρ) * ys.B ρ := by
    have h1 : (1 - σρ ^ ρ) * (cK * ys.β ^ pExp ρ) ≤ (1 - σρ ^ ρ) * ys.B ρ :=
      mul_le_mul_of_nonneg_left hBlo hgap.le
    have h2 : 0 ≤ (1 - σρ ^ ρ) * (cK / 2 * ys.β ^ pExp ρ) := by positivity
    have h3 : 0 ≤ 2 * E_pow * refA ν ys.β := mul_nonneg (by positivity) (by linarith [hSt.1])
    have h4 : 0 ≤ 2 * |Real.log R| + 2 * |Real.log (2 * R)| := by positivity
    linarith
  linarith

/-- Reference scales for `hotfuelgradv5:prepared`: ensures `1 ≤ cutPoint Kcut₀ P ≤ cutPoint Kcut P ≤ 2`,
`exp(-(a/2)) ≤ 4 a / P`, and `aR + 20 * Bprof * log P / P ≤ cutPoint Kcut P` whenever
`108 ≤ Kcut₀`, `Kcut₀ < Kcut`, `20 * Bprof + 10 ≤ Kcut`. -/
private lemma hot_prep_ref_scales {Kcut₀ Kcut Bprof : ℝ}
    (hK₀ : 108 ≤ Kcut₀) (hK₀₁ : Kcut₀ < Kcut) (_hBprof : 0 < Bprof) (hKB : 20 * Bprof + 10 ≤ Kcut) :
    ∃ βsc : ℝ, 100 < βsc ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ βsc,
        let a := refA ν β
        let P := refP ν β
        50000 ≤ a ∧ 1 ≤ β ∧ β ≤ P ∧ P ≤ 2 * β * a ∧ a ≤ P ∧ Real.log P ≤ a ∧
        Real.exp (-(a / 2)) ≤ 4 * a / P ∧
        1 ≤ cutPoint Kcut₀ P ∧ cutPoint Kcut₀ P ≤ cutPoint Kcut P ∧ cutPoint Kcut P ≤ 2 ∧
        aR β (mZero canonK canonK' β ν) + 20 * Bprof * Real.log P / P ≤ cutPoint Kcut P := by
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βS, _, hS⟩ := ref_scale_bounds
  obtain ⟨Qcut, hQcut_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = (Kcut + |innerC0| + 1) * (1 + a) :=
    ⟨PosPoly.oneAddPow (Kcut + |innerC0| + 1) (by linarith [abs_nonneg innerC0]) 1,
      fun a => by rw [PosPoly.eval_oneAddPow, pow_one]⟩
  obtain ⟨βcut, _, hcut_sm⟩ := posPoly_refA_mul_rpow_neg_le Qcut one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  set βsc : ℝ := max (max βCF βS) (max βcut (Real.exp 20))
  have hβsc100 : 100 < βsc := by
    have he20 : (100 : ℝ) < Real.exp 20 := by
      have h2 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
          _ = Real.exp (20 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (100 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
    exact lt_of_lt_of_le he20 (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨βsc, hβsc100, fun ν hν β hβ => ?_⟩
  have hL := le_max_left (max βCF βS) (max βcut (Real.exp 20))
  have hR' := le_max_right (max βCF βS) (max βcut (Real.exp 20))
  have hF := hCF β (le_trans (le_trans (le_max_left _ _) hL) hβ) ν hν
  have hSt := hS ν hν β (le_trans (le_trans (le_max_right _ _) hL) hβ)
  have hq := hcut_sm ν hν β (le_trans (le_trans (le_max_left _ _) hR') hβ)
  have hβe20 : Real.exp 20 ≤ β := le_trans (le_trans (le_max_right _ _) hR') hβ
  set a := refA ν β
  set P := refP ν β
  have hlogP_le_a : Real.log P ≤ a := hF.hlogP
  have ha50 : 50000 ≤ a := hSt.1
  have ha0 : 0 < a := by linarith
  have hβ1 : 1 ≤ β := by linarith [lt_of_lt_of_le hβsc100 hβ]
  have hβ0 : 0 < β := by linarith
  have hβP : β ≤ P := hSt.2.2.2.2.2.1
  have hP0 : 0 < P := lt_of_lt_of_le hβ0 hβP
  have hP1 : 1 ≤ P := hβ1.trans hβP
  have hlogP_ge20 : 20 ≤ Real.log P := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) (hβe20.trans hβP)
  have hPb : √a * Real.exp (a / 2) ≤ P ∧ P ≤ 4 * √a * Real.exp (a / 2) := Pstar_bounds (by linarith : 1 ≤ a)
  have hexp_a2 : Real.exp (-(a / 2)) ≤ 4 * a / P := by
    have hsq : √a ≤ a := by rw [Real.sqrt_le_left ha0.le]; exact le_self_pow₀ (by linarith) two_ne_zero
    have hmul := mul_le_mul_of_nonneg_left hPb.2 (Real.exp_pos (-(a / 2))).le
    have hinv : Real.exp (-(a / 2)) * (4 * √a * Real.exp (a / 2)) = 4 * √a := by
      calc Real.exp (-(a / 2)) * (4 * √a * Real.exp (a / 2))
          = 4 * √a * (Real.exp (-(a / 2)) * Real.exp (a / 2)) := by ring
        _ = 4 * √a := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [le_div_iff₀ hP0]; linarith
  have hcut0_ge1 : 1 ≤ cutPoint Kcut₀ P := by
    unfold cutPoint
    have hnum : 0 ≤ Kcut₀ * Real.log P - innerC0 := by
      have : 108 * 20 ≤ Kcut₀ * Real.log P := mul_le_mul hK₀ hlogP_ge20 (by norm_num) (by linarith)
      linarith [innerC0_bounds.2]
    linarith [div_nonneg hnum hP0.le]
  have hcut1_le2 : cutPoint Kcut P ≤ 2 := by
    unfold cutPoint
    rw [hQcut_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hq
    have hnum : Kcut * Real.log P - innerC0 ≤ (Kcut + |innerC0| + 1) * (1 + a) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [hlogP_le_a] : Real.log P ≤ 1 + a) (by linarith : 0 ≤ Kcut)
      have hc := le_mul_of_one_le_right (abs_nonneg innerC0) (by linarith : 1 ≤ 1 + a)
      linarith [neg_abs_le innerC0]
    have hd : (Kcut * Real.log P - innerC0) / P ≤ 1 / 2 := by
      calc (Kcut * Real.log P - innerC0) / P
          ≤ (Kcut + |innerC0| + 1) * (1 + a) / P := div_le_div_of_nonneg_right hnum hP0.le
        _ ≤ (Kcut + |innerC0| + 1) * (1 + a) / β :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith [abs_nonneg innerC0]) (by linarith)) hβ0 hβP
        _ ≤ 1 / 2 := hq
    linarith
  have haR_le : aR β (mZero canonK canonK' β ν) + 20 * Bprof * Real.log P / P ≤ cutPoint Kcut P := by
    have hlogβ_le : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hβP
    unfold aR hotR cutZ cutPoint
    have hPeq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
    rw [hPeq, add_assoc, ← add_div]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hP0.le)
    have hKmul : (20 * Bprof + 10) * Real.log P ≤ Kcut * Real.log P :=
      mul_le_mul_of_nonneg_right hKB (by linarith)
    linarith
  exact ⟨ha50, hβ1, hβP, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2.1, hF.hlogP, hexp_a2,
    hcut0_ge1, cutPoint_mono hP1 hK₀₁.le, hcut1_le2, haR_le⟩

/-- Common Gaussian `L²` tail helper on `Ioi xK` (`xK ≥ 1`) for any continuous function
`g` on `Ioi 0` satisfying `|g x| ≤ M * (1 + x)^4` on `Ici xK`. -/
private lemma hot_L2_tail_of_poly4 {a P xK M C8 : ℝ} {g : ℝ → ℝ}
    (ha : 1 ≤ a) (hP : 0 < P) (hxK : 1 ≤ xK) (hM : 0 ≤ M) (hC8 : 0 < C8)
    (hexp : Real.exp (-(a / 2)) ≤ 4 * a / P)
    (htail8 : IntegrableOn (fun x => (1 + x) ^ 8 * gw a x) (Ioi xK) ∧
      ∫ x in Ioi xK, (1 + x) ^ 8 * gw a x ≤ C8 * Real.exp (-(a / 2)))
    (hg_c : ContinuousOn g (Ioi 0))
    (hg_bd : ∀ x ≥ xK, |g x| ≤ M * (1 + x) ^ 4) :
    √(∫ x in Ioi xK, g x ^ 2 * gw a x) ≤ (2 * √C8 * M * a) / √P := by
  have hdom : ∀ x ∈ Ioi xK, g x ^ 2 * gw a x ≤ M ^ 2 * ((1 + x) ^ 8 * gw a x) := fun x hx => by
    have hx' : xK ≤ x := (mem_Ioi.mp hx).le
    have hsq : g x ^ 2 ≤ (M * (1 + x) ^ 4) ^ 2 := by
      rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x hx') 2
    calc g x ^ 2 * gw a x ≤ (M * (1 + x) ^ 4) ^ 2 * gw a x := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
      _ = M ^ 2 * ((1 + x) ^ 8 * gw a x) := by ring
  have hint : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi xK) := by
    have hmeas : AEStronglyMeasurable (fun x => g x ^ 2 * gw a x) (volume.restrict (Ioi xK)) :=
      (((hg_c.mono (Ioi_subset_Ioi (by linarith))).pow 2).mul (continuous_gw a).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    refine Integrable.mono' (htail8.1.const_mul (M ^ 2)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hdom x hx
  have hmono := setIntegral_mono_on hint (htail8.1.const_mul (M ^ 2)) measurableSet_Ioi hdom
  rw [integral_const_mul] at hmono
  have htail_le : ∫ x in Ioi xK, (1 + x) ^ 8 * gw a x ≤ 4 * C8 * a / P :=
    htail8.2.trans (by
      have := mul_le_mul_of_nonneg_left hexp hC8.le
      linarith [show C8 * (4 * a / P) = 4 * C8 * a / P by ring])
  have hbound : M ^ 2 * (4 * C8 * a / P) ≤ (2 * √C8 * M * a / √P) ^ 2 := by
    have hR : (2 * √C8 * M * a / √P) ^ 2 = 4 * C8 * M ^ 2 * a ^ 2 / P := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC8.le, Real.sq_sqrt hP.le]; ring
    have ha12 : a ≤ a ^ 2 := le_self_pow₀ ha two_ne_zero
    rw [hR, show M ^ 2 * (4 * C8 * a / P) = 4 * C8 * M ^ 2 * a / P by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha12 (by positivity)) hP.le
  calc √(∫ x in Ioi xK, g x ^ 2 * gw a x)
      ≤ √((2 * √C8 * M * a / √P) ^ 2) :=
        Real.sqrt_le_sqrt (hmono.trans ((mul_le_mul_of_nonneg_left htail_le (sq_nonneg M)).trans hbound))
    _ = (2 * √C8 * M * a) / √P := Real.sqrt_sq (by positivity)

/-! ### Section 3: Far coarse gradient bound on `x > 2 * Ξ` for Setting 2 (`region_local_gradient_nu`) -/

set_option maxHeartbeats 2800000 in
/-- Under the global far temperature cap `T ≤ σ_ρ Θ` on `X ≥ 4 R`, applies
`HotFuelGradient.region_local_gradient_nu` on the constant spatial box `[2, x + 1]` at radius
`r = 1 / (1000 * (P s + a s * x))` (on `Ico s₀ s₁`, passing to `s = s₁` by continuity) to bound
`|dilOp (rawZu s) x| ≤ Cfar * (1 + Ninit(a s)) * P(s)^2 * (1 + x)^2` for every `s ∈ Icc s₀ s₁`
and `x > 2 * Ξ(s)`. -/
private lemma far_uncut_coarse_gradient_Ico {ν : ℝ} {ρ : ℕ} {Kminus Kplus R CF σρ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R)
    (hCF : 0 < CF) (hσ0 : 0 < σρ) (hσ1 : σρ < 1)
    (M₀ Ng Nδ Ninit : PosPoly) :
    ∃ (Cfar βfar_g : ℝ), 0 < Cfar ∧ 100 < βfar_g ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βfar_g ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁,
          let yt := y.state t
          let a := yt.a ν
          let P := yt.P ν
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β t)
          (∀ z ∈ Icc (cutPoint 108 P) (4 * yt.Xi ρ R), yt.rawZv ν ρ T z ≤ 2 * δ) ∧
          (∀ X : ℝ, 0 ≤ T (y.τ t) X ∧ 0 ≤ F (y.τ t) X ∧ yt.q * ν * F (y.τ t) X ≤ CF * y.β t) ∧
          (∀ X ≥ 4 * R, T (y.τ t) X ≤ σρ * yt.Theta ρ)) →
        (∀ z ≥ cutPoint 108 ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) z| ≤
            Ninit.eval ((y.state s₀).a ν) * y.β s₀ * ((y.state s₀).P ν + (y.state s₀).a ν * z)) →
        ∀ s ∈ Ico s₀ s₁, ∀ x > 2 * (y.state s).Xi ρ R,
          |dilOp ((y.state s).rawZu ν ρ F) x| ≤
            Cfar * (1 + Ninit.eval ((y.state s).a ν)) * (y.state s).P ν ^ 2 * (1 + x) ^ 2 := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  obtain ⟨Cloc, hCloc1, hLocNu⟩ := region_local_gradient_nu
  obtain ⟨βreg, _, hReg⟩ := hot_chart_regularity hν hρ
  obtain ⟨βForc, C₀, hC₀, hForc⟩ := hot_forcing_family canonColdFamily (Astar := 2) (by norm_num)
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨βHP5, hHP5⟩ := hot_profile_family canonColdFamily (B := 5) (by norm_num)
  obtain ⟨βsc, _, hSc⟩ := hot_prep_ref_scales (Kcut₀ := 108) (Kcut := 110) (Bprof := 5) le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨βfar, _, hFar⟩ := chart_far_margin_and_absorption hρ hKm hKmp hR hσ0 hσ1 (E_pow := 0) le_rfl
  obtain ⟨βS, _, hS⟩ := ref_scale_bounds
  obtain ⟨βCF, hCF_f⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βh, _, hh_sm⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (by linarith : 0 < pExp ρ - 1) (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨βe, _, he_sm⟩ := posPoly_refA_mul_rpow_neg_le Ng (by linarith : 0 < pExp ρ) (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨βδ, _, hδ_sm⟩ := posPoly_refA_mul_rpow_neg_le (Nδ.mul M₀) (by linarith : 0 < pExp ρ - 1) one_pos
  obtain ⟨βsm, _, hsm_ode⟩ := prof_physODE_and_smooth
  obtain ⟨βB2, _, hB2⟩ : ∃ βB > 1, ∀ β ≥ βB, ∀ K ∈ Icc (Kminus / 2) Kplus, 2 * (C₀ + 2) ≤ chartB ρ β K := by
    have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
    set cK := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
    have hcK : 0 < cK := by positivity
    set βB := max ((2 * (C₀ + 2) / cK) ^ (1 / pExp ρ) + 2) 10
    refine ⟨βB, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun β hβ K hK => ?_⟩
    have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hβ)
    have h1 := (chartB_bounds hρ hKm hK.1 hK.2 hβ0).1
    have hrew : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * β ^ pExp ρ := by
      rw [show β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * β by ring, Real.mul_rpow (by positivity) hβ0.le]
    rw [hrew] at h1
    have hbase : (2 * (C₀ + 2) / cK) ^ (1 / pExp ρ) ≤ β := by linarith [(le_max_left _ _).trans hβ]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by linarith : 0 ≤ pExp ρ)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : pExp ρ ≠ 0), Real.rpow_one] at hpow
    have hm := mul_le_mul_of_nonneg_left hpow hcK.le
    rw [mul_div_cancel₀ _ hcK.ne'] at hm
    exact hm.trans h1
  set Cp : ℝ := 6 * Real.exp (3 * C₀ + 4)
  have hCp1 : 1 ≤ Cp := by
    dsimp only [Cp]
    have : 1 ≤ Real.exp (3 * C₀ + 4) := Real.one_le_exp (by linarith)
    linarith
  set Cfar : ℝ := 2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) + 5
  set βfar_g : ℝ := max (max (max (max βreg βForc) (max βHP βHP5)) (max (max βsc βfar) (max βS βh)))
    (max (max βe βδ) (max (max βCF βsm) (max βB2 200)))
  have hβfar100 : 100 < βfar_g :=
    lt_of_lt_of_le (by norm_num)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨Cfar, βfar_g, by dsimp only [Cfar]; positivity, hβfar100, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hcap hinit => ?_⟩
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βfar_g ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  -- Unpack sub-thresholds
  have hL := le_max_left (max (max (max βreg βForc) (max βHP βHP5)) (max (max βsc βfar) (max βS βh)))
    (max (max βe βδ) (max (max βCF βsm) (max βB2 200)))
  have hR' := le_max_right (max (max (max βreg βForc) (max βHP βHP5)) (max (max βsc βfar) (max βS βh)))
    (max (max βe βδ) (max (max βCF βsm) (max βB2 200)))
  have hβreg_all : ∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβForc_all : ∀ t ∈ Icc s₀ s₁, βForc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβHP_all : ∀ t ∈ Icc s₀ s₁, βHP ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβHP5_all : ∀ t ∈ Icc s₀ s₁, βHP5 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβsc_all : ∀ t ∈ Icc s₀ s₁, βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβfar_all : ∀ t ∈ Icc s₀ s₁, βfar ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβh_all : ∀ t ∈ Icc s₀ s₁, βh ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβe_all : ∀ t ∈ Icc s₀ s₁, βe ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR') (hβ_ge t ht)
  have hβδ_all : ∀ t ∈ Icc s₀ s₁, βδ ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR') (hβ_ge t ht)
  have hβCF_all : ∀ t ∈ Icc s₀ s₁, βCF ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hR' |>.trans (hβ_ge t ht)
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hR' |>.trans (hβ_ge t ht)
  have hβB2_all : ∀ t ∈ Icc s₀ s₁, βB2 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hR' |>.trans (hβ_ge t ht)
  -- Smallness of `|h|, |c|, e, δ` and coarse `|ε| ≤ P²` on `Icc s₀ s₁`
  have hsm_all : ∀ t ∈ Icc s₀ s₁,
      |y.h t| ≤ 1 / 100 ∧ |y.cVelWithin ν s₀ s₁ t| ≤ 1 / 100 ∧
      |(y.state t).eps ν ρ| ≤ (y.state t).P ν ^ 2 ∧
      Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := fun t ht => by
    have h1 := (hH1 t ht).2.2.2.2
    have h2 := hh_sm ν hν (y.β t) (hβh_all t ht)
    rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2
    have hbhc : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤ 1 / 100 := by
      have haeq : (y.state t).a ν = refA ν (y.β t) := rfl
      have hrew : Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) =
          Ng.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) * y.β t ^ (1 - pExp ρ) := by
        unfold deltaScale; rw [haeq]; ring
      linarith
    have hh1 : |y.h t| ≤ 1 / 100 := by linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
    have hc1 : |y.cVelWithin ν s₀ s₁ t| ≤ 1 / 100 := by linarith [abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    have he1 : (y.state t).speedE ν ρ ≤ 1 / 4 := (hH1 t ht).2.2.2.1.trans (he_sm ν hν (y.β t) (hβe_all t ht))
    have hA_le : (y.state t).A ≤ 3 := by
      unfold ChartState.A
      exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh1).2] : 2 * y.h t ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
    have hSt := hS ν hν (y.β t) (hβS_all t ht)
    have ha0 : 0 < (y.state t).a ν := by show 0 < refA ν (y.β t); linarith [hSt.1]
    have hP1 : 1 ≤ (y.state t).P ν := by show 1 ≤ refP ν (y.β t); linarith [hctx.β_gt_one t ht, hSt.2.2.2.2.2.1]
    have haP : (y.state t).a ν ≤ (y.state t).P ν := hSt.2.2.2.2.2.2.1
    have hμ_le_a : (y.state t).mu ν / (y.state t).a ν ≤ 1 / 4 := (hHP (y.β t) (hβHP_all t ht) ν hν).1
    have hμ_le : (y.state t).mu ν ≤ (y.state t).P ν / 4 := by
      have h1' : (y.state t).mu ν ≤ (y.state t).a ν / 4 := by
        have := (div_le_iff₀ ha0).mp hμ_le_a; linarith
      linarith
    have hμ0 : 0 ≤ (y.state t).mu ν := (hCF_f (y.β t) (hβCF_all t ht) ν hν).hmu.le
    have hε_abs : |(y.state t).eps ν ρ| ≤ (y.state t).P ν ^ 2 := by
      unfold ChartState.eps
      have hnn : 0 ≤ (y.state t).speedE ν ρ + (y.state t).A * (y.state t).mu ν :=
        add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hμ0)
      rw [abs_of_nonneg hnn]
      have hAμ : (y.state t).A * (y.state t).mu ν ≤ 3 * ((y.state t).P ν / 4) :=
        mul_le_mul hA_le hμ_le hμ0 (by norm_num)
      have hP12 : (y.state t).P ν ≤ (y.state t).P ν ^ 2 := le_self_pow₀ hP1 two_ne_zero
      linarith
    have hδ1 : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := by
      have h3 := hδ_sm ν hν (y.β t) (hβδ_all t ht)
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h3
      have haeq : (y.state t).a ν = refA ν (y.β t) := rfl
      have hrew : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) =
          Nδ.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) * y.β t ^ (1 - pExp ρ) := by
        unfold deltaScale; rw [haeq]; ring
      linarith
    exact ⟨hh1, hc1, hε_abs, hδ1⟩
  -- Global absorption bound `0 ≤ 𝒜(t, z) ≤ Cp * P(t)^2` for all `t ∈ Icc s₀ s₁` and `z ≥ 2`
  have hAb_bd : ∀ t ∈ Icc s₀ s₁, ∀ z ≥ 2,
      let yt := y.state t
      0 ≤ profEvalE ν (y.β t) z * Real.exp (yt.rawZv ν ρ T z + lawQB ρ (yt.B ρ) (yt.yh ν z + yt.rawZv ν ρ T z)) ∧
      profEvalE ν (y.β t) z * Real.exp (yt.rawZv ν ρ T z + lawQB ρ (yt.B ρ) (yt.yh ν z + yt.rawZv ν ρ T z)) ≤
        Cp * yt.P ν ^ 2 := fun t ht z hz2 => by
    have hSc_t := hSc ν hν (y.β t) (hβsc_all t ht)
    have hsm_t := hsm_all t ht
    have hβ0_t : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
    have hK0_t : 0 < y.K t := hctx.K_pos t ht
    refine ⟨mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ?_⟩
    by_cases hz4 : z ≤ 4 * (y.state t).Xi ρ R
    · have hz_cut108 : cutPoint 108 ((y.state t).P ν) ≤ z := by
        have h108 : cutPoint 108 ((y.state t).P ν) ≤ cutPoint 110 ((y.state t).P ν) := hSc_t.2.2.2.2.2.2.2.2.1
        have h110 : cutPoint 110 ((y.state t).P ν) ≤ 2 := hSc_t.2.2.2.2.2.2.2.2.2.1
        linarith
      have hcut_aR : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
          20 * 5 * Real.log ((y.state t).P ν) / (y.state t).P ν ≤ z := by
        have h1 : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
            20 * 5 * Real.log ((y.state t).P ν) / (y.state t).P ν ≤ cutPoint 110 ((y.state t).P ν) :=
          hSc_t.2.2.2.2.2.2.2.2.2.2
        have h110 : cutPoint 110 ((y.state t).P ν) ≤ 2 := hSc_t.2.2.2.2.2.2.2.2.2.1
        linarith
      have hE_le : Real.exp ((y.state t).Wh + (y.state t).yh ν z) ≤ 6 * (y.state t).P ν ^ 2 / z ^ 2 := by
        have h1 := ((hHP5 (y.β t) (hβHP5_all t ht) ν hν).2 z hcut_aR).2.2.2
        have hβeq : (y.state t).β = y.β t := rfl
        have hrew : Real.exp ((y.state t).Wh + (y.state t).yh ν z) =
            Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z) := by
          unfold ChartState.yh profW; rw [hβeq, abs_of_nonneg (by linarith : 0 ≤ z)]; congr 1; ring
        rw [hrew]; exact h1
      have hyh_abs : |(y.state t).yh ν z + 2 * Real.log z| ≤ C₀ := by
        have hForc_t := (hForc (y.β t) (hβForc_all t ht) ν hν (y.h t) 0 0 0
          (by linarith [hsm_t.1]) le_rfl le_rfl z (by
            have : (2 : ℝ) + 3 = 5 := by norm_num
            rw [this]; exact hcut_aR)).1.1
        have hyh_eq : (y.state t).yh ν z =
            asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) z - calW (y.β t) - 2 * y.h t := by
          unfold ChartState.yh ChartState.Wh profW; rw [abs_of_nonneg (by linarith : 0 ≤ z)]; simp [ChartTraj.state]; ring
        rw [hyh_eq]; exact hForc_t
      have hB2_t : 2 * (C₀ + 2) ≤ (y.state t).B ρ :=
        hB2 (y.β t) (hβB2_all t ht) (y.K t) ⟨(hH1 t ht).1, (hH1 t ht).2.1⟩
      have hv_le2 : (y.state t).rawZv ν ρ T z ≤ 2 := by
        have h1 := (hcap t ht).1 z ⟨hz_cut108, hz4⟩
        linarith [hsm_t.2.2.2]
      have hpos_arg : 0 ≤ 1 + ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z) / ((ρ : ℝ) * (y.state t).B ρ) := by
        rw [one_add_yh_add_v_div_eq hρ hβ0_t hK0_t z]
        exact div_nonneg ((hcap t ht).2.1 _).1 (Theta_pos_of_pos hρ hβ0_t hK0_t).le
      have hpot := hot_potential_bound' hρ hC₀ (by linarith : 1 ≤ z) hB2_t hE_le hyh_abs hv_le2 hpos_arg
      have hE_eq : profEvalE ν (y.β t) z = Real.exp ((y.state t).Wh + (y.state t).yh ν z) := by
        have hβeq : (y.state t).β = y.β t := rfl
        unfold profEvalE ChartState.yh; rw [hβeq]; congr 1; ring
      rw [hE_eq]; exact hpot.2
    · push Not at hz4
      have h4R_le : 4 * R ≤ (y.state t).lam ρ * z := by
        have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
        unfold ChartState.Xi at hz4
        have h1 : 4 * R / (y.state t).lam ρ < z := by rw [mul_div_assoc]; exact hz4
        linarith [(div_lt_iff₀ hlam0).mp h1]
      have hFar_t := (hFar ν hν (y.state t) (hβfar_all t ht) ⟨(hH1 t ht).1, (hH1 t ht).2.1⟩
        (by show |y.h t| ≤ 1; linarith [hsm_t.1])).2.2
        T z ((hcap t ht).2.1 _).1 ((hcap t ht).2.2 _ h4R_le)
      have hP1_t : 1 ≤ (y.state t).P ν ^ 2 := one_le_pow₀ (by show 1 ≤ refP ν (y.β t); linarith [hSc_t.2.1, hSc_t.2.2.1])
      exact hFar_t.trans (by nlinarith only [hCp1, hP1_t])
  -- Prove the bound for all `s ∈ Ico s₀ s₁` and `x > 2 * Ξ s`
  intro s hs x hx
  have hsc : s ∈ Icc s₀ s₁ := Ico_subset_Icc_self hs
  set t₁ : ℝ := (s + s₁) / 2
  have ht₁_in : t₁ ∈ Ioo s₀ s₁ := ⟨by dsimp only [t₁]; linarith [hs.1, hs.2], by dsimp only [t₁]; linarith [hs.2]⟩
  have hs_in : s ∈ Icc s₀ t₁ := ⟨hs.1, by dsimp only [t₁]; linarith [hs.2]⟩
  have hsub : Icc s₀ t₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc_right ht₁_in.2.le
  have hsubO : Ioc s₀ t₁ ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₁_in.2⟩
  -- Monotonicity on `Icc s₀ s`
  have hβ_mono : ∀ t ∈ Icc s₀ s, y.β t ≤ y.β s := fun t ht => by
    have hcont : ContinuousOn y.β (Icc t s) := fun r hr =>
      (hctx.deriv_β r ⟨ht.1.trans hr.1, hr.2.trans hsc.2⟩).continuousWithinAt.mono (Icc_subset_Icc ht.1 hsc.2)
    have hdiff : ∀ r ∈ interior (Icc t s), HasDerivAt y.β ((y.state r).phiBeta ν ρ) r := fun r hr => by
      rw [interior_Icc] at hr
      have hr' : r ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt ht.1 hr.1, lt_of_lt_of_le hr.2 hsc.2⟩
      exact (hctx.deriv_β r (Ioo_subset_Icc_self hr')).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    exact (monotoneOn_of_deriv_nonneg (convex_Icc t s) hcont
      (fun r hr => (hdiff r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(hdiff r hr).deriv]; rw [interior_Icc] at hr
        have hrc : r ∈ Icc s₀ s₁ := ⟨ht.1.trans hr.1.le, hr.2.le.trans hsc.2⟩
        unfold ChartState.phiBeta
        exact mul_nonneg (lt_trans zero_lt_one (hctx.β_gt_one r hrc)).le (hH1 r hrc).2.2.1))
      ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have ha_mono : ∀ t ∈ Icc s₀ s, (y.state t).a ν ≤ (y.state s).a ν := fun t ht => by
    have hbt : βS ≤ y.β t := hβS_all t ⟨ht.1, ht.2.trans hsc.2⟩
    have hbs : y.β t ≤ y.β s := hβ_mono t ht
    have hcont : ContinuousOn (refA ν) (Icc (y.β t) (y.β s)) := fun β hβ =>
      (hS ν hν β (hbt.trans hβ.1)).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
    exact (monotoneOn_of_deriv_nonneg (convex_Icc (y.β t) (y.β s)) hcont
      (fun β hβ => by rw [interior_Icc] at hβ; exact (hS ν hν β (hbt.trans hβ.1.le)).2.2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun β hβ => by
        rw [interior_Icc] at hβ
        have hSt' := hS ν hν β (hbt.trans hβ.1.le)
        have hβ0' : 0 < β := by linarith [hctx.β_gt_one t ⟨ht.1, ht.2.trans hsc.2⟩, hβ.1]
        have h19 : 19 / 10 ≤ β * deriv (refA ν) β := hSt'.2.2.2.2.2.2.2.2.2.1
        nlinarith only [hβ0', h19]))
      ⟨le_rfl, hbs⟩ ⟨hbs, le_rfl⟩ hbs
  have hP_le4 : ∀ t ∈ Icc s₀ s, (y.state t).P ν ≤ 4 * (y.state s).P ν := fun t ht => by
    have htc : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hsc.2⟩
    have hSt_t := hS ν hν (y.β t) (hβS_all t htc)
    have hSt_s := hS ν hν (y.β s) (hβS_all s hsc)
    have ha0_t : 0 ≤ (y.state t).a ν := by show 0 ≤ refA ν (y.β t); linarith [hSt_t.1]
    have hβ0_s : 0 ≤ y.β s := (lt_trans zero_lt_one (hctx.β_gt_one s hsc)).le
    have h2 : y.β t * (y.state t).a ν ≤ y.β s * (y.state s).a ν :=
      mul_le_mul (hβ_mono t ht) (ha_mono t ht) ha0_t hβ0_s
    have h1 : (y.state t).P ν ≤ 2 * y.β t * (y.state t).a ν := hSt_t.2.2.2.2.1
    have h3 : 1 / 2 * y.β s * (y.state s).a ν ≤ (y.state s).P ν := hSt_s.2.2.2.1
    linarith
  -- Regularity on `Xmax := x + 2`
  have hSc_s := hSc ν hν (y.β s) (hβsc_all s hsc)
  have hsm_s := hsm_all s hsc
  have hΞs : 4 ≤ (y.state s).Xi ρ R :=
    (hFar ν hν (y.state s) (hβfar_all s hsc) ⟨(hH1 s hsc).1, (hH1 s hsc).2.1⟩
      (by show |y.h s| ≤ 1; linarith [hsm_s.1])).1
  have hx8 : 8 < x := by linarith
  have hx0 : 0 < x := by linarith
  set as := (y.state s).a ν
  set Ps := (y.state s).P ν
  have has50 : 50000 ≤ as := hSc_s.1
  have has0 : 0 < as := by linarith
  have hPs1 : 1 ≤ Ps := hSc_s.2.1.trans hSc_s.2.2.1
  have hPs0 : 0 < Ps := by linarith
  have hβs_le_Ps : y.β s ≤ Ps := hSc_s.2.2.1
  have has_le_Ps : as ≤ Ps := hSc_s.2.2.2.2.1
  have hβs0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hsc)
  set Xmax : ℝ := x + 2
  have hXmax0 : 0 < Xmax := by dsimp only [Xmax]; linarith
  obtain ⟨haeff_r, hε_r, _, hWh_r, hB_r, _, hv_r, hΦ_r, _, _, hdΦ_r, _, hw_r, hC2_r, hd1_r, hdt_r, _, hdtΦ_r, hpde_r⟩ :=
    hReg F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀ hT₀ hβreg_all hXmax0
  set Aext : ℝ → ℝ := fun t => y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))
  have hAext_c : Continuous Aext :=
    haeff_r.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t => ⟨le_max_left _ _, max_le hctx.s₀_lt_s₁.le (min_le_left _ _)⟩
  have hAext_eq : ∀ t ∈ Icc s₀ s₁, Aext t = y.aEffWithin ν s₀ s₁ t := fun t ht => by
    dsimp only [Aext]; rw [min_eq_right ht.2, max_eq_right ht.1]
  set Φf : ℝ → ℝ → ℝ := fun t z => (y.state t).fullFuel ν ρ F z
  set Hf : ℝ → ℝ → ℝ := fun t z =>
    ((y.state t).eps ν ρ - profEvalE ν (y.β t) z *
      Real.exp ((y.state t).rawZv ν ρ T z + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z))) *
      Φf t z
  have hdom_cc : {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ (2 : ℝ) ≤ p.2 ∧ p.2 ≤ x + 1} ⊆ Icc s₀ s₁ ×ˢ Icc 0 Xmax :=
    fun p hp => ⟨hsub hp.1, ⟨by linarith [hp.2.1], by dsimp only [Xmax]; linarith [hp.2.2]⟩⟩
  have hdom_oo : {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ (2 : ℝ) < p.2 ∧ p.2 < x + 1} ⊆ Ioo s₀ s₁ ×ˢ Ioo 0 Xmax :=
    fun p hp => ⟨⟨hp.1.1, lt_trans hp.1.2 ht₁_in.2⟩, ⟨by linarith [hp.2.1], by dsimp only [Xmax]; linarith [hp.2.2]⟩⟩
  have hdom_oc : {p : ℝ × ℝ | p.1 ∈ Icc s₀ t₁ ∧ (2 : ℝ) < p.2 ∧ p.2 < x + 1} ⊆ Icc s₀ s₁ ×ˢ Icc 0 Xmax :=
    fun p hp => ⟨hsub hp.1, ⟨by linarith [hp.2.1], by dsimp only [Xmax]; linarith [hp.2.2]⟩⟩
  have hHf_c : ContinuousOn (Function.uncurry Hf) {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ (2 : ℝ) < p.2 ∧ p.2 < x + 1} := by
    set D0 := {p : ℝ × ℝ | p.1 ∈ Ioo s₀ t₁ ∧ (2 : ℝ) < p.2 ∧ p.2 < x + 1}
    have hD0_cc : D0 ⊆ Icc s₀ s₁ ×ˢ Icc 0 Xmax := fun p hp =>
      ⟨hsub (Ioo_subset_Icc_self hp.1), ⟨by linarith [hp.2.1], by dsimp only [Xmax]; linarith [hp.2.2]⟩⟩
    have hε_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).eps ν ρ) D0 :=
      hε_r.comp continuousOn_fst fun p hp => (hD0_cc hp).1
    have hW_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).Wh) D0 :=
      hWh_r.comp continuousOn_fst fun p hp => (hD0_cc hp).1
    have hB_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).B ρ) D0 :=
      hB_r.comp continuousOn_fst fun p hp => (hD0_cc hp).1
    have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) D0 := hw_r.mono hD0_cc
    have hv_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZv ν ρ T p.2) D0 := hv_r.mono hD0_cc
    have hΦ_c : ContinuousOn (fun p : ℝ × ℝ => Φf p.1 p.2) D0 := hΦ_r.mono hD0_cc
    have hyhv_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2) D0 :=
      (hw_c.sub hW_c).add hv_c
    have hB_ne : ∀ p ∈ D0, (ρ : ℝ) * (y.state p.1).B ρ ≠ 0 := fun p hp =>
      (mul_pos hρ0 (B_pos_of_pos hρ (lt_trans zero_lt_one (hctx.β_gt_one p.1 (hD0_cc hp).1))
        (hctx.K_pos p.1 (hD0_cc hp).1))).ne'
    have hQ_c : ContinuousOn (fun p : ℝ × ℝ => lawQB ρ ((y.state p.1).B ρ)
        ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2)) D0 := by
      unfold lawQB
      exact (hB_c.mul ((((continuousOn_const.add (hyhv_c.div (continuousOn_const.mul hB_c) hB_ne)).pow ρ).sub
        continuousOn_const))).sub hyhv_c
    have hAb_c : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2 *
        Real.exp ((y.state p.1).rawZv ν ρ T p.2 +
          lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2))) D0 :=
      (Real.continuous_exp.comp_continuousOn hw_c).mul (Real.continuous_exp.comp_continuousOn (hv_c.add hQ_c))
    exact (hε_c.sub hAb_c).mul hΦ_c
  -- Radius `r = 1 / (1000 * (Ps + as * x))` and bounds `M, Hm, L₀`
  set r : ℝ := 1 / (1000 * (Ps + as * x))
  have hden0 : 0 < Ps + as * x := by positivity
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 / 1000 := by
    dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ Ps + as * x := by nlinarith only [hPs1, has0, hx0]
    linarith
  set M : ℝ := CF * y.β s
  set Hm : ℝ := 17 * Cp * CF * Ps ^ 2 * y.β s
  set L₀ : ℝ := 4 * Ninit.eval as * y.β s * (Ps + as * x)
  have hNinit_nn : 0 ≤ Ninit.eval as := Ninit.eval_nonneg has0.le
  have hHm0 : 0 ≤ Hm := by dsimp only [Hm]; positivity
  have hL0_nn : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  have hgradΦ := hLocNu (ν := ν) (s₀ := s₀) (s₁ := t₁) (s := s) (x := x) (r := r)
    (M := M) (Hm := Hm) (L₀ := L₀) (lo := fun _ => (2 : ℝ)) (hi := fun _ => x + 1)
    (A := Aext) (v := Φf) (H := Hf) hν0 hν.2
    (hΦ_r.mono hdom_cc)
    (fun t ht => (hC2_r t (hsubO ht)).2.mono (Ioo_subset_Ioo (by norm_num) (by dsimp only [Xmax]; linarith)))
    (hdΦ_r.mono hdom_oc)
    (fun t ht z hz => (hdt_r t ⟨ht.1, lt_trans ht.2 ht₁_in.2⟩ z ⟨by linarith [hz.1], by dsimp only [Xmax]; linarith [hz.2]⟩).2)
    (hdtΦ_r.mono hdom_oo)
    hHf_c
    (fun t ht z hz => by
      have hto : t ∈ Ioo s₀ s₁ := ⟨ht.1, lt_trans ht.2 ht₁_in.2⟩
      rw [hAext_eq t (Ioo_subset_Icc_self hto)]
      exact (hpde_r t hto z ⟨by linarith [hz.1], by dsimp only [Xmax]; linarith [hz.2]⟩).2)
    hAext_c hs_in hr0
    (fun _ _ _ => ⟨by linarith, by linarith⟩)
    -- Drift condition
    (fun t ht _ => by
      have htc : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hsc.2⟩
      have hAt_abs : |Aext t| ≤ 2 * as := by
        rw [hAext_eq t htc]
        unfold ChartTraj.aEffWithin ChartTraj.aEffOn
        have ha_t := ha_mono t ht
        have ha_t50 : 50000 ≤ refA ν (y.β t) := (hSc ν hν (y.β t) (hβsc_all t htc)).1
        have hc_t : |y.cVelWithin ν s₀ s₁ t| ≤ 1 / 100 := (hsm_all t htc).2.1
        have h1 : |refA ν (y.β t) + y.cVelOn ν (Icc s₀ s₁) t| ≤ |refA ν (y.β t)| + |y.cVelOn ν (Icc s₀ s₁) t| :=
          abs_add_le _ _
        have h2 : |refA ν (y.β t)| = (y.state t).a ν := abs_of_pos (by linarith)
        linarith
      have hsqν : 1 / 500 ≤ √ν / 40 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 40)]
        have h1 : √(1 / 2 : ℝ) ≤ √ν := Real.sqrt_le_sqrt hν.1
        have h2 : (40 / 500 : ℝ) ≤ √(1 / 2 : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      constructor
      · rw [abs_mul, abs_of_pos hx0]
        have h1 : r * (|Aext t| * x) ≤ (2 * as * x) / (1000 * (Ps + as * x)) := by
          dsimp only [r]; rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAt_abs hx0.le) (by positivity)
        have h2 : (2 * as * x) / (1000 * (Ps + as * x)) ≤ 1 / 500 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      · have h1 : r ^ 2 * |Aext t| ≤ (1 / 1000) * (2 * as / (1000 * (Ps + as * x))) := by
          rw [sq, mul_assoc]
          exact mul_le_mul hr_le (by
            dsimp only [r]; rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hAt_abs (by positivity)) (by positivity) (by norm_num)
        have h2 : 2 * as / (1000 * (Ps + as * x)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith only [hPs1, has0, hx8]
        linarith)
    -- Value bound `|Φ t z| ≤ CF * y.β s`
    (fun t ht _ z _ => by
      have htc : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hsc.2⟩
      have hβ0_t : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
      have hK0_t : 0 < y.K t := hctx.K_pos t htc
      have hΦnn : 0 ≤ Φf t z :=
        mul_nonneg (mul_nonneg (div_pos hβ0_t hK0_t).le hν0.le) ((hcap t htc).2.1 _).2.1
      rw [abs_of_nonneg hΦnn]
      have h1 : Φf t z ≤ CF * y.β t := ((hcap t htc).2.1 _).2.2
      exact h1.trans (mul_le_mul_of_nonneg_left (hβ_mono t ht) hCF.le))
    hHm0
    -- Source bound `|Hf t z| ≤ Hm`
    (fun t ht1 _ ht3 z hz => by
      have ht_in : t ∈ Icc s₀ s := ⟨ht1.le, ht3.le⟩
      have htc : t ∈ Icc s₀ s₁ := ⟨ht1.le, ht3.le.trans hsc.2⟩
      have hβ0_t : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t htc)
      have hK0_t : 0 < y.K t := hctx.K_pos t htc
      have hΦnn : 0 ≤ Φf t z :=
        mul_nonneg (mul_nonneg (div_pos hβ0_t hK0_t).le hν0.le) ((hcap t htc).2.1 _).2.1
      have hΦ_le : Φf t z ≤ CF * y.β s :=
        (((hcap t htc).2.1 _).2.2).trans (mul_le_mul_of_nonneg_left (hβ_mono t ht_in) hCF.le)
      have hz2 : 2 ≤ z := by linarith [hz.1]
      have hAb := hAb_bd t htc z hz2
      have hP4 := hP_le4 t ht_in
      have hP_sq : (y.state t).P ν ^ 2 ≤ 16 * Ps ^ 2 := by
        have hPt0 : 0 ≤ (y.state t).P ν := by
          show 0 ≤ refP ν (y.β t)
          linarith [(hSc ν hν (y.β t) (hβsc_all t htc)).2.1, (hSc ν hν (y.β t) (hβsc_all t htc)).2.2.1]
        have := pow_le_pow_left₀ hPt0 hP4 2
        linarith [show (4 * Ps) ^ 2 = 16 * Ps ^ 2 by ring]
      have hcoef : |(y.state t).eps ν ρ - profEvalE ν (y.β t) z *
          Real.exp ((y.state t).rawZv ν ρ T z + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z))| ≤
          17 * Cp * Ps ^ 2 := by
        have h1 := abs_sub ((y.state t).eps ν ρ)
          (profEvalE ν (y.β t) z * Real.exp ((y.state t).rawZv ν ρ T z +
            lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z + (y.state t).rawZv ν ρ T z)))
        have h2 : |(y.state t).eps ν ρ| ≤ (y.state t).P ν ^ 2 := (hsm_all t htc).2.2.1
        rw [abs_of_nonneg hAb.1] at h1
        have h3 : (1 + Cp) * (y.state t).P ν ^ 2 ≤ (1 + Cp) * (16 * Ps ^ 2) :=
          mul_le_mul_of_nonneg_left hP_sq (by linarith)
        have h4 : (1 + Cp) * 16 ≤ 17 * Cp := by
          have hCp16 : 16 ≤ Cp := by
            dsimp only [Cp]
            have h4e : (3 : ℝ) ≤ Real.exp (3 * C₀ + 4) := by linarith [Real.add_one_le_exp (3 * C₀ + 4)]
            linarith
          linarith
        have h5 : (1 + Cp) * (16 * Ps ^ 2) ≤ 17 * Cp * Ps ^ 2 := by
          have := mul_le_mul_of_nonneg_right h4 (sq_nonneg Ps); linarith
        have hAb2 := hAb.2
        linarith
      dsimp only [Hf, Hm]
      rw [abs_mul, abs_of_nonneg hΦnn]
      exact (mul_le_mul hcoef hΦ_le hΦnn (by positivity)).trans (le_of_eq (by ring)))
    hL0_nn
    -- Initial slope bound
    (fun _ z hz => by
      have hs0_in : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
      have hs0_c : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
      have hz_in : z ∈ Ioo 0 Xmax := ⟨by linarith [hz.1], by dsimp only [Xmax]; linarith [hz.2]⟩
      refine ⟨(hd1_r s₀ hs0_c z hz_in).2.2, ?_⟩
      have hSc0 := hSc ν hν (y.β s₀) (hβsc_all s₀ hs0_c)
      have hz_cut : cutPoint 108 ((y.state s₀).P ν) ≤ z := by
        have h108 : cutPoint 108 ((y.state s₀).P ν) ≤ cutPoint 110 ((y.state s₀).P ν) := hSc0.2.2.2.2.2.2.2.2.1
        have h110 : cutPoint 110 ((y.state s₀).P ν) ≤ 2 := hSc0.2.2.2.2.2.2.2.2.2.1
        linarith [hz.1]
      have h1 := hinit z hz_cut
      have ha0_le : (y.state s₀).a ν ≤ as := ha_mono s₀ hs0_in
      have ha0_nn : 0 ≤ (y.state s₀).a ν := by show 0 ≤ refA ν (y.β s₀); linarith [hSc0.1]
      have hN_le : Ninit.eval ((y.state s₀).a ν) ≤ Ninit.eval as := posPoly_eval_mono Ninit ha0_nn ha0_le
      have hβ0_le : y.β s₀ ≤ y.β s := hβ_mono s₀ hs0_in
      have hP0_le : (y.state s₀).P ν ≤ 4 * Ps := hP_le4 s₀ hs0_in
      have hz_le2x : z ≤ 2 * x := by linarith [hz.2]
      have hPa_le : (y.state s₀).P ν + (y.state s₀).a ν * z ≤ 4 * (Ps + as * x) := by
        have h1' : (y.state s₀).a ν * z ≤ as * (2 * x) := mul_le_mul ha0_le hz_le2x (by linarith [hz.1]) has0.le
        have hax0 : 0 ≤ as * x := mul_nonneg has0.le hx0.le
        linarith
      have hNβ_le : Ninit.eval ((y.state s₀).a ν) * y.β s₀ ≤ Ninit.eval as * y.β s :=
        mul_le_mul hN_le hβ0_le (lt_trans zero_lt_one (hctx.β_gt_one s₀ hs0_c)).le hNinit_nn
      have hP0_nn : 0 ≤ (y.state s₀).P ν + (y.state s₀).a ν * z := by
        have : 0 < (y.state s₀).P ν := by show 0 < refP ν (y.β s₀); linarith [hSc0.2.1, hSc0.2.2.1]
        nlinarith only [this, ha0_nn, hz.1, hr_le, hx8]
      exact h1.trans ((mul_le_mul hNβ_le hPa_le hP0_nn (by positivity)).trans (le_of_eq (by dsimp only [L₀]; ring))))
    (hd1_r s hsc x ⟨hx0, by dsimp only [Xmax]; linarith⟩).2.2
  -- Combine `|D Φ(s, x)|` and `|D f(s, x)|` to bound `|D u(s, x)|`
  have hM_r : M / r = 1000 * CF * y.β s * (Ps + as * x) := by
    dsimp only [M, r]; field_simp
  have hr_Hm : r * Hm ≤ 17 * Cp * CF * y.β s * (Ps + as * x) := by
    dsimp only [r, Hm]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have h1 : Ps ^ 2 ≤ (Ps + as * x) ^ 2 := pow_le_pow_left₀ hPs0.le (by nlinarith only [has0, hx0]) 2
    have hfac : 0 ≤ 17 * Cp * CF * y.β s := by positivity
    have hm := mul_le_mul_of_nonneg_left h1 hfac
    have h1000 : 1 ≤ (1000 : ℝ) := by norm_num
    nlinarith only [hm, hfac, sq_nonneg (Ps + as * x)]
  have hsqν_ge : 1 / 2 ≤ √ν := by
    have : √(1 / 4 : ℝ) ≤ √ν := Real.sqrt_le_sqrt (by linarith [hν.1])
    rwa [show √(1 / 4 : ℝ) = 1 / 2 by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have hdiv_sqν : Cloc * (M / r + r * Hm + L₀) / √ν ≤ 2 * Cloc * (M / r + r * Hm + L₀) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hν0)]
    have hnum_nn : 0 ≤ Cloc * (M / r + r * Hm + L₀) := by positivity
    nlinarith only [hsqν_ge, hnum_nn]
  have hDΦ_bd : |x * deriv (Φf s) x| ≤
      2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * Ps ^ 2 * (1 + x) ^ 2 := by
    rw [abs_mul, abs_of_pos hx0]
    have hsum : M / r + r * Hm + L₀ ≤
        (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * (y.β s * (Ps + as * x)) := by
      have h1 : (1000 * CF + 17 * Cp * CF) * y.β s * (Ps + as * x) ≤
          (1000 * CF + 17 * Cp * CF) * (1 + Ninit.eval as) * y.β s * (Ps + as * x) := by
        have : 0 ≤ (1000 * CF + 17 * Cp * CF) * y.β s * (Ps + as * x) := by positivity
        nlinarith only [hNinit_nn, this]
      have h2 : L₀ ≤ 4 * (1 + Ninit.eval as) * y.β s * (Ps + as * x) := by
        dsimp only [L₀]
        have : 0 ≤ y.β s * (Ps + as * x) := by positivity
        nlinarith only [this]
      linarith
    have hPa : y.β s * (Ps + as * x) ≤ Ps ^ 2 * (1 + x) := by
      have h1 : Ps + as * x ≤ Ps * (1 + x) := by nlinarith only [has_le_Ps, hx0]
      have hm := mul_le_mul hβs_le_Ps h1 (by positivity) hPs0.le
      linarith [show Ps * (Ps * (1 + x)) = Ps ^ 2 * (1 + x) by ring]
    have hx1x : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
    have hd_le : |deriv (Φf s) x| ≤
        2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * (Ps ^ 2 * (1 + x)) := by
      have h1 := hgradΦ.trans hdiv_sqν
      have h2 := mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hPa (by positivity))) (by positivity : 0 ≤ 2 * Cloc)
      linarith [show 2 * Cloc * ((1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * (Ps ^ 2 * (1 + x))) =
        2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * (Ps ^ 2 * (1 + x)) by ring]
    calc x * |deriv (Φf s) x|
        ≤ x * (2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * (Ps ^ 2 * (1 + x))) :=
          mul_le_mul_of_nonneg_left hd_le hx0.le
      _ = 2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * Ps ^ 2 * (x * (1 + x)) := by ring
      _ ≤ 2 * Cloc * (1000 * CF + 17 * Cp * CF + 4) * (1 + Ninit.eval as) * Ps ^ 2 * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_left hx1x (by positivity)
  -- Bound `|x * deriv (profF ν (y.β s)) x| ≤ 5 * (1 + x)^2` from `hot_profile_family (B := 1)`
  have hDf_bd : |x * deriv (profF ν (y.β s)) x| ≤ 5 * (1 + x) ^ 2 := by
    have hcut1 : aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
        20 * 1 * Real.log Ps / Ps ≤ x := by
      have h1 : aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
          20 * 5 * Real.log Ps / Ps ≤ cutPoint 110 Ps := hSc_s.2.2.2.2.2.2.2.2.2.2
      have h2 : cutPoint 110 Ps ≤ 2 := hSc_s.2.2.2.2.2.2.2.2.2.1
      have hlog_nn : 0 ≤ Real.log Ps / Ps := div_nonneg (Real.log_nonneg hPs1) hPs0.le
      linarith [show 20 * 1 * Real.log Ps / Ps = 20 * (Real.log Ps / Ps) by ring,
        show 20 * 5 * Real.log Ps / Ps = 100 * (Real.log Ps / Ps) by ring]
    obtain ⟨hμa, hHP_pt⟩ := hHP (y.β s) (hβHP_all s hsc) ν hν
    obtain ⟨hf_le, hxf'_le, _, _⟩ := hHP_pt x hcut1
    have hderiv_eq : deriv (profF ν (y.β s)) x = asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x := by
      rw [((hsm_ode ν hν (y.β s) (hβsm_all s hsc)).1 x).1.deriv]
      exact profF'_eq_pc1 hx0.le
    rw [hderiv_eq]
    have hpow_le : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' (y.β s) ν).2.2.2.1
        (mZero canonK canonK' (y.β s) ν).2.2.1 / (mZero canonK canonK' (y.β s) ν).2.2.2.1) ≤ (1 + x) ^ 2 := by
      calc (1 + x) ^ _ ≤ (1 + x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (1 + x) ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hPP : Ps * Ps ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hPs0.ne']
    calc |x * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x|
        ≤ 5 * Ps * asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x := hxf'_le
      _ ≤ 5 * Ps * (Ps ^ (-1 : ℝ) * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hf_le.trans (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hPs0 _).le)) (by positivity)
      _ = 5 * (Ps * Ps ^ (-1 : ℝ)) * (1 + x) ^ 2 := by ring
      _ = 5 * (1 + x) ^ 2 := by rw [hPP, mul_one]
  -- Subtract `D u = D Φ - D f`
  have hDu_sub : dilOp ((y.state s).rawZu ν ρ F) x = -(x * deriv (Φf s) x - x * deriv (profF ν (y.β s)) x) := by
    have hdΦ := (hd1_r s hsc x ⟨hx0, by dsimp only [Xmax]; linarith⟩).2.2
    have hdf := ((hsm_ode ν hν (y.β s) (hβsm_all s hsc)).1 x).1
    have hsub_d : HasDerivAt ((y.state s).rawZu ν ρ F) (deriv (Φf s) x - deriv (profF ν (y.β s)) x) x := by
      have h := hdΦ.sub (hdf.congr_deriv hdf.deriv.symm)
      exact h
    unfold dilOp; rw [hsub_d.deriv]; ring
  rw [hDu_sub, abs_neg]
  have htri := abs_sub (x * deriv (Φf s) x) (x * deriv (profF ν (y.β s)) x)
  have h5_le : 5 * (1 + x) ^ 2 ≤ 5 * (1 + Ninit.eval as) * Ps ^ 2 * (1 + x) ^ 2 := by
    have h1 : 1 ≤ (1 + Ninit.eval as) * Ps ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hPs1)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 5 * (1 + x) ^ 2 by positivity)
    linarith only [h2]
  dsimp only [Cfar]; linarith

/-- Continuity extension of `far_uncut_coarse_gradient_Ico` to the closed interval `Icc s₀ s₁`. -/
private lemma far_uncut_coarse_gradient {ν : ℝ} {ρ : ℕ} {Kminus Kplus R CF σρ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R)
    (hCF : 0 < CF) (hσ0 : 0 < σρ) (hσ1 : σρ < 1)
    (M₀ Ng Nδ Ninit : PosPoly) :
    ∃ (Cfar βfar_g : ℝ), 0 < Cfar ∧ 100 < βfar_g ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βfar_g ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁,
          let yt := y.state t
          let a := yt.a ν
          let P := yt.P ν
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β t)
          (∀ z ∈ Icc (cutPoint 108 P) (4 * yt.Xi ρ R), yt.rawZv ν ρ T z ≤ 2 * δ) ∧
          (∀ X : ℝ, 0 ≤ T (y.τ t) X ∧ 0 ≤ F (y.τ t) X ∧ yt.q * ν * F (y.τ t) X ≤ CF * y.β t) ∧
          (∀ X ≥ 4 * R, T (y.τ t) X ≤ σρ * yt.Theta ρ)) →
        (∀ z ≥ cutPoint 108 ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) z| ≤
            Ninit.eval ((y.state s₀).a ν) * y.β s₀ * ((y.state s₀).P ν + (y.state s₀).a ν * z)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x > 2 * (y.state s).Xi ρ R,
          |dilOp ((y.state s).rawZu ν ρ F) x| ≤
            Cfar * (1 + Ninit.eval ((y.state s).a ν)) * (y.state s).P ν ^ 2 * (1 + x) ^ 2 := by
  obtain ⟨Cfar, βIco, hCfar, hβIco, hIco⟩ :=
    far_uncut_coarse_gradient_Ico hν hρ hKm hKmp hR hCF hσ0 hσ1 M₀ Ng Nδ Ninit
  obtain ⟨βreg, _, hReg⟩ := hot_chart_regularity hν hρ
  obtain ⟨βS, _, hS⟩ := ref_scale_bounds
  set βfar_g : ℝ := max βIco (max βreg βS)
  refine ⟨Cfar, βfar_g, hCfar, lt_of_lt_of_le hβIco (le_max_left _ _),
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hcap hinit => ?_⟩
  have hopen_s := hIco F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans hβ₀) hH1 hcap hinit
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βfar_g ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  have hβreg_all : ∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβ_ge t ht)
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβ_ge t ht)
  intro s hs x hx
  rcases hs.2.eq_or_lt with hs_eq | hslt
  · subst s
    have hβ_c : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
    have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht =>
      (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
    have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht =>
      (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_c t ht)
    have hx0 : 0 < x := lt_trans (mul_pos two_pos (div_pos hR (Real.exp_pos _))) hx
    set Xmax : ℝ := x + 2
    obtain ⟨_, _, hlam_c, _, _, _, _, _, hdu_r, _, _, _, _, _, _, _, _, _, _⟩ :=
      hReg F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀ hT₀ hβreg_all (by dsimp only [Xmax]; linarith)
    have hΞ_c : ContinuousOn (fun t => (y.state t).Xi ρ R) (Icc s₀ s₁) :=
      continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
    let sn : ℕ → ℝ := fun n => s₁ - (s₁ - s₀) / ((n : ℝ) + 2)
    have hsn_in : ∀ n, sn n ∈ Ico s₀ s₁ := fun n => by
      have hlen : 0 < s₁ - s₀ := sub_pos.mpr hctx.s₀_lt_s₁
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by dsimp only [sn]; linarith [div_lt_self hlen (by linarith : (1 : ℝ) < (n : ℝ) + 2)],
        by dsimp only [sn]; linarith [div_pos hlen (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hsn_t : Tendsto sn atTop (𝓝[Icc s₀ s₁] s₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sn ?_
        (Eventually.of_forall fun n => Ico_subset_Icc_self (hsn_in n))
      have h0 : Tendsto (fun n : ℕ => (s₁ - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sn] using tendsto_const_nhds.sub h0
    have hev_x : ∀ᶠ n in atTop, 2 * (y.state (sn n)).Xi ρ R < x :=
      (tendsto_order.mp (tendsto_const_nhds.mul ((hΞ_c s₁ hs).tendsto.comp hsn_t))).2 x hx
    have hpair : Tendsto (fun n => (sn n, x)) atTop (𝓝[Icc s₀ s₁ ×ˢ Icc 0 Xmax] (s₁, x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_nhds_of_tendsto_nhdsWithin hsn_t).prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun n => ⟨Ico_subset_Icc_self (hsn_in n), ⟨hx0.le, by dsimp only [Xmax]; linarith⟩⟩)
    have hL : Tendsto (fun n => |dilOp ((y.state (sn n)).rawZu ν ρ F) x|) atTop
        (𝓝 |dilOp ((y.state s₁).rawZu ν ρ F) x|) := by
      have hdu_t := (hdu_r (s₁, x) ⟨hs, ⟨hx0.le, by dsimp only [Xmax]; linarith⟩⟩).tendsto.comp hpair
      have h1 := ((tendsto_const_nhds (x := x).mul hdu_t).neg).abs
      simpa only [Function.comp_apply, Function.uncurry, dSpace, dilOp] using h1
    have hRHS_c : ContinuousOn (fun t => Cfar * (1 + Ninit.eval ((y.state t).a ν)) * (y.state t).P ν ^ 2 * (1 + x) ^ 2)
        (Icc s₀ s₁) :=
      (((continuousOn_const.mul (continuousOn_const.add (Ninit.continuous_eval.comp_continuousOn ha_c))).mul
        (hP_c.pow 2)).mul continuousOn_const)
    have hRt := (hRHS_c s₁ hs).tendsto.comp hsn_t
    exact le_of_tendsto_of_tendsto hL hRt (hev_x.mono fun n hn => hopen_s (sn n) (hsn_in n) x hn)
  · exact hopen_s s ⟨hs.1, hslt⟩ x hx

/-! ### Section 4: Main unconditional theorem `hotfuelgradv5_prepared_of` (#11 `hotfuelgradv5:prepared`) -/

set_option maxHeartbeats 2800000 in
/-- **Corollary `hotfuelgradv5:prepared` (#11, paper line 24089)**: proved **unconditionally**
(zero cross-track hypotheses, zero `Need.*`) in both Setting 1 (cutoff `V_u = χ(λ x) u`) and
Setting 2 (uncut `u` under `T ≤ σ_ρ Θ` on `X ≥ 4 R`). -/
theorem hotfuelgradv5_prepared_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus R : ℝ) (χ : ℝ → ℝ) :
    hotfuelgradv5_prepared_statement'' ν ρ Kminus Kplus R χ := by
  intro hν1 hν2 hρ _hpL hKm hKmp hR hχ H Jsp M₀ Ng Nδ Ninit Cstar CF σρ hH hJsp hCstar hCF hσ0 hσ1
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith : (0 : ℝ) < (ρ : ℝ) - 1)]; linarith
  -- Choose `Jf, Kcut₀, Kcut`
  set Jf : ℝ := max H 6
  set Bprof : ℝ := Jf + 10
  set Kcut₀ : ℝ := 108
  set Kcut : ℝ := max 110 (20 * Bprof + 10)
  have hHJf : H ≤ Jf := le_max_left _ _
  have hJf6 : 6 ≤ Jf := le_max_right _ _
  have hJf0 : 0 ≤ Jf := by linarith
  have hBprof0 : 0 < Bprof := by dsimp only [Bprof]; linarith
  have hK₀_pos : 0 < Kcut₀ := by dsimp only [Kcut₀]; norm_num
  have hK110 : 110 ≤ Kcut := le_max_left _ _
  have hKB : 20 * Bprof + 10 ≤ Kcut := le_max_right _ _
  have hK₀₁ : Kcut₀ < Kcut := by dsimp only [Kcut₀]; linarith
  have hKcut_max : max Kcut 110 = Kcut := max_eq_left hK110
  -- Engines: `hot_fuel_cutoff_chart`, `far_uncut_coarse_gradient`, `hot_profile_family`, `hot_forcing_family`, etc.
  obtain ⟨N1, βhf, hβhf, hHF⟩ := hot_fuel_cutoff_chart hν hν2 hρ hKm hKmp hR hχ hK₀_pos hK₀₁ hCstar hJf0 M₀ Ng Nδ Ninit
  obtain ⟨Cfar, βfar_g, hCfar, hβfar_g, hFarG⟩ :=
    far_uncut_coarse_gradient hν hρ hKm hKmp hR hCF hσ0 hσ1 M₀ Ng Nδ Ninit
  obtain ⟨βHP, hHP⟩ := hot_profile_family canonColdFamily (B := Bprof) hBprof0
  obtain ⟨βHP5, hHP5⟩ := hot_profile_family canonColdFamily (B := 5) (by norm_num)
  obtain ⟨βForc, C₀, hC₀, hForc⟩ := hot_forcing_family canonColdFamily (Astar := 2) (by norm_num)
  obtain ⟨βsc, _, hSc⟩ := hot_prep_ref_scales (Kcut₀ := Kcut₀) (Kcut := Kcut) (Bprof := Bprof) le_rfl hK₀₁ hBprof0 hKB
  set E_pow : ℝ := H + pExp ρ + 4
  have hE_nn : 0 ≤ E_pow := by dsimp only [E_pow]; linarith
  obtain ⟨βfar, _, hFar⟩ := chart_far_margin_and_absorption hρ hKm hKmp hR hσ0 hσ1 hE_nn
  obtain ⟨βreg, _, hReg⟩ := hot_chart_regularity hν hρ
  obtain ⟨βΔ, _, hΔ_sm⟩ := posPoly_refA_mul_rpow_neg_le M₀ (by linarith : 0 < pExp ρ - 1) one_pos
  obtain ⟨βh, _, hh_sm⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (by linarith : 0 < pExp ρ - 1) (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨C8, hC8, htail8⟩ := gaussian_poly_tail_Ici_one 8
  -- Large-`β` helper for `B ≥ 2 (C₀ + 2)` and `calW β ≥ C₀ + 2 log(4 R) + 10` (for `-B ≤ yh` on `[b₀, 2 Ξ]`)
  obtain ⟨βB_aux, _, hB_aux⟩ : ∃ βA > 1, ∀ β ≥ βA, ∀ K ∈ Icc (Kminus / 2) Kplus,
      2 * (C₀ + 2) ≤ chartB ρ β K ∧ C₀ + 2 * Real.log (4 * R) + 10 ≤ calW β := by
    have hρ0 : (0 : ℝ) < ρ := by linarith
    have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
    set cK := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
    have hcK : 0 < cK := by positivity
    set βA := max (max ((2 * (C₀ + 2) / cK) ^ (1 / pExp ρ) + 2) (Real.exp (C₀ + 2 * |Real.log (4 * R)| + 20))) 100
    refine ⟨βA, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun β hβ K hK => ?_⟩
    have hβ100 : 100 ≤ β := (le_max_right _ _).trans hβ
    have hβ0 : 0 < β := by linarith
    have h1 := (chartB_bounds hρ hKm hK.1 hK.2 hβ0).1
    have hrew : (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * β ^ pExp ρ := by
      rw [show β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * β by ring, Real.mul_rpow (by positivity) hβ0.le]
    rw [hrew] at h1
    have hbase : (2 * (C₀ + 2) / cK) ^ (1 / pExp ρ) ≤ β := by linarith [(le_max_left _ _).trans ((le_max_left _ _).trans hβ)]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by linarith : 0 ≤ pExp ρ)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : pExp ρ ≠ 0), Real.rpow_one] at hpow
    have hm := mul_le_mul_of_nonneg_left hpow hcK.le
    rw [mul_div_cancel₀ _ hcK.ne'] at hm
    have he : Real.exp (C₀ + 2 * |Real.log (4 * R)| + 20) ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
    have hlogβ : C₀ + 2 * |Real.log (4 * R)| + 20 ≤ Real.log β := by
      rw [← Real.log_exp (C₀ + 2 * |Real.log (4 * R)| + 20)]; exact Real.log_le_log (Real.exp_pos _) he
    have hll : 0 ≤ Real.log (Real.log β) := Real.log_nonneg (by linarith [abs_nonneg (Real.log (4 * R))])
    have hcalW : 2 * Real.log β ≤ calW β := by unfold calW; linarith
    exact ⟨hm.trans h1, by linarith [le_abs_self (Real.log (4 * R)), abs_nonneg (Real.log (4 * R))]⟩
  -- Positive lower constants `cM0 := M₀.eval 1`, `cδ := Nδ.eval 1 * M₀.eval 1`, and threshold `βbar` for `profF ≤ Fbar`
  have hcM0 : 0 < M₀.eval 1 := M₀.eval_pos zero_le_one
  have hcNδ : 0 < Nδ.eval 1 := Nδ.eval_pos zero_le_one
  set cδ : ℝ := Nδ.eval 1 * M₀.eval 1
  have hcδ : 0 < cδ := mul_pos hcNδ hcM0
  set cbar : ℝ := Cstar * cδ ^ 2 / (6 * Real.exp (4 * C₀ + 4))
  have hcbar : 0 < cbar := by dsimp only [cbar]; positivity
  set βbar : ℝ := max ((2 / cbar) ^ (1 / 6 : ℝ) + 2) 10
  -- Construct unified envelope polynomial `N : PosPoly`
  set C_ext : ℝ := Cfar / M₀.eval 1
  have hCext_pos : 0 < C_ext := div_pos hCfar hcM0
  set Kenv : ℝ := max (256 + 2 * √C8 + 1) (C_ext * (2 * √C8 + 1) + 1)
  have hKenv_pos : 0 < Kenv := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set N : PosPoly := (PosPoly.oneAddPow Kenv hKenv_pos 1).mul (N1.add (Ninit.add (PosPoly.const 1 one_pos)))
  set βstar : ℝ := max (max (max (max βhf βfar_g) (max βHP βHP5)) (max (max βForc βsc) (max βfar βreg)))
    (max (max βΔ βh) (max βB_aux βbar))
  have hβstar : 1 < βstar :=
    lt_of_lt_of_le hβhf (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) le_rfl)
  refine ⟨Jf, Kcut₀, Kcut, N, βstar, hHJf, hK₀_pos, hK₀₁, hβstar,
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hval hinit => ?_⟩
  -- Unpack sub-thresholds
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun r hr => (hH1 r hr).2.2.1) ht)
  have hL := le_max_left (max (max (max βhf βfar_g) (max βHP βHP5)) (max (max βForc βsc) (max βfar βreg)))
    (max (max βΔ βh) (max βB_aux βbar))
  have hR' := le_max_right (max (max (max βhf βfar_g) (max βHP βHP5)) (max (max βForc βsc) (max βfar βreg)))
    (max (max βΔ βh) (max βB_aux βbar))
  have hβhf0 : βhf ≤ y.β s₀ := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL) hβ₀
  have hβfar_g0 : βfar_g ≤ y.β s₀ := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL) hβ₀
  have hβHP_all : ∀ t ∈ Icc s₀ s₁, βHP ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβHP5_all : ∀ t ∈ Icc s₀ s₁, βHP5 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL) (hβ_ge t ht)
  have hβForc_all : ∀ t ∈ Icc s₀ s₁, βForc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβsc_all : ∀ t ∈ Icc s₀ s₁, βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβfar_all : ∀ t ∈ Icc s₀ s₁, βfar ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβreg_all : ∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hL) (hβ_ge t ht)
  have hβΔ_all : ∀ t ∈ Icc s₀ s₁, βΔ ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR' |>.trans (hβ_ge t ht)
  have hβh_all : ∀ t ∈ Icc s₀ s₁, βh ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR' |>.trans (hβ_ge t ht)
  have hβB_all : ∀ t ∈ Icc s₀ s₁, βB_aux ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR' |>.trans (hβ_ge t ht)
  have hβbar_all : ∀ t ∈ Icc s₀ s₁, βbar ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR' |>.trans (hβ_ge t ht)
  -- Auxiliary `|h| ≤ 1/100` and `Δ ≤ 1` on `Icc s₀ s₁`
  have hh_all : ∀ t ∈ Icc s₀ s₁, |y.h t| ≤ 1 / 100 := fun t ht => by
    have h1 := (hH1 t ht).2.2.2.2
    have h2 := hh_sm ν hν (y.β t) (hβh_all t ht)
    rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2
    have haeq : (y.state t).a ν = refA ν (y.β t) := rfl
    have hrew : Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) =
        Ng.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) * y.β t ^ (1 - pExp ρ) := by
      unfold deltaScale; rw [haeq]; ring
    linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
  have hΔ1_all : ∀ t ∈ Icc s₀ s₁, deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := fun t ht => by
    have h := hΔ_sm ν hν (y.β t) (hβΔ_all t ht)
    rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h; exact h
  -- Prove `profF ≤ Fbar` on `Icc (cutPoint Kcut P) (2 * Ξ)` automatically!
  have hprof_le_Fbar : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kcut ((y.state t).P ν)) (2 * (y.state t).Xi ρ R),
      let yt := y.state t
      let a := yt.a ν
      let P := yt.P ν
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β t)
      let E0 := profEvalE ν (y.β t) x * Real.exp (lawQB ρ (yt.B ρ) (yt.yh ν x))
      profF ν (y.β t) x ≤ Cstar * a * δ ^ 2 * P ^ (-Jf) * E0⁻¹ * √(cutPoint Kcut₀ P / x) := by
    intro t ht x hx
    dsimp only
    obtain ⟨ha50, hβ1, hβP, _, _, _, _, hcut0_ge1, hcut01, _, haR_le⟩ := hSc ν hν (y.β t) (hβsc_all t ht)
    set yt := y.state t
    set a := yt.a ν
    set P := yt.P ν
    have ha1 : 1 ≤ a := by show 1 ≤ refA ν (y.β t); linarith
    have ha0 : 0 < a := by linarith
    have hP1 : 1 ≤ P := hβ1.trans hβP
    have hP0 : 0 < P := by linarith
    have hx1 : 1 ≤ x := hcut0_ge1.trans (hcut01.trans hx.1)
    have hx0 : 0 < x := by linarith
    have hx_aR : aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * Bprof * Real.log P / P ≤ x :=
      haR_le.trans hx.1
    have hx_aR5 : aR (y.β t) (mZero canonK canonK' (y.β t) ν) + 20 * 5 * Real.log P / P ≤ x := by
      have hlog_nn : 0 ≤ Real.log P / P := div_nonneg (Real.log_nonneg hP1) hP0.le
      have : 20 * 5 * (Real.log P / P) ≤ 20 * Bprof * (Real.log P / P) :=
        mul_le_mul_of_nonneg_right (by dsimp only [Bprof]; linarith) hlog_nn
      linarith [show 20 * 5 * Real.log P / P = 20 * 5 * (Real.log P / P) by ring,
        show 20 * Bprof * Real.log P / P = 20 * Bprof * (Real.log P / P) by ring]
    obtain ⟨hμa, hHP_pt⟩ := hHP (y.β t) (hβHP_all t ht) ν hν
    have hf_le : profF ν (y.β t) x ≤ P ^ (-Bprof) * (1 + x) ^ (1 / 4 : ℝ) := by
      have h1 := (hHP_pt x hx_aR).1
      have hrew : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
        unfold profF; rw [abs_of_nonneg hx0.le]
      rw [hrew]
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hμa)
        (Real.rpow_pos_of_pos hP0 _).le)
    have h1x_le : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 * √x := by
      have h4 : ((1 + x) ^ (1 / 4 : ℝ)) ^ 4 ≤ (2 * √x) ^ 4 := by
        rw [← Real.rpow_natCast ((1 + x) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
        have hsq : √x ^ 2 = x := Real.sq_sqrt hx0.le
        have hR : (2 * √x) ^ 4 = 16 * x ^ 2 := by
          calc (2 * √x) ^ 4 = 16 * (√x ^ 2) ^ 2 := by ring
            _ = 16 * x ^ 2 := by rw [hsq]
        rw [hR]; nlinarith only [hx1]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
    -- Bound `E0 * x ≤ 6 * exp (4 * C₀ + 4) * P ^ 2` via `hot_E0_mul_x_le`
    have hβeq : yt.β = y.β t := rfl
    have hE_le : Real.exp (yt.Wh + yt.yh ν x) ≤ 6 * P ^ 2 / x ^ 2 := by
      have h1 := ((hHP5 (y.β t) (hβHP5_all t ht) ν hν).2 x hx_aR5).2.2.2
      have hrew : Real.exp (yt.Wh + yt.yh ν x) =
          Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) := by
        unfold ChartState.yh profW; rw [hβeq, abs_of_nonneg hx0.le]; congr 1; ring
      rw [hrew]; exact h1
    have hyh_abs : |yt.yh ν x + 2 * Real.log x| ≤ C₀ := by
      have hForc_t := (hForc (y.β t) (hβForc_all t ht) ν hν (y.h t) 0 0 0
        (by linarith [hh_all t ht]) le_rfl le_rfl x (by
          have : (2 : ℝ) + 3 = 5 := by norm_num
          rw [this]; exact hx_aR5)).1.1
      have hyh_eq : yt.yh ν x =
          asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x - calW (y.β t) - 2 * y.h t := by
        unfold ChartState.yh ChartState.Wh profW; rw [abs_of_nonneg hx0.le]; simp [yt, ChartTraj.state]; ring
      rw [hyh_eq]; exact hForc_t
    have hBt := hB_aux (y.β t) (hβB_all t ht) (y.K t) ⟨(hH1 t ht).1, (hH1 t ht).2.1⟩
    have hyh_lo : -yt.B ρ ≤ yt.yh ν x := by
      have hΞ0 : 0 < yt.Xi ρ R := div_pos hR (Real.exp_pos _)
      have hlogx_le : 2 * Real.log x ≤ 2 * Real.log (4 * R) - (calW (y.β t) - yt.B ρ) - 2 * y.h t := by
        have h1 : Real.log x ≤ Real.log (4 * yt.Xi ρ R) :=
          Real.log_le_log hx0 (hx.2.trans (by linarith))
        have h2 : 4 * yt.Xi ρ R = (4 * R) / yt.lam ρ := by unfold ChartState.Xi; ring
        rw [h2] at h1
        unfold ChartState.lam at h1
        rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
        change Real.log x ≤ Real.log (4 * R) - ((calW (y.β t) - yt.B ρ) / 2 + y.h t) at h1
        linarith
      linarith [(abs_le.mp hyh_abs).1, hBt.2, (abs_le.mp (hh_all t ht)).1]
    have hE0x : profEvalE ν (y.β t) x * Real.exp (lawQB ρ (yt.B ρ) (yt.yh ν x)) * x ≤
        6 * Real.exp (4 * C₀ + 4) * P ^ 2 := by
      have hE_eq : profEvalE ν (y.β t) x = Real.exp (yt.Wh + yt.yh ν x) := by
        unfold profEvalE ChartState.yh; rw [hβeq]; congr 1; ring
      rw [hE_eq]
      exact hot_E0_mul_x_le hρ hC₀ hx1 hBt.1 hE_le hyh_abs hyh_lo
    set E0 := profEvalE ν (y.β t) x * Real.exp (lawQB ρ (yt.B ρ) (yt.yh ν x))
    have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hcut0_ge1' : 1 ≤ cutPoint Kcut₀ P := hcut0_ge1
    have hE0inv_sq : √x / (6 * Real.exp (4 * C₀ + 4) * P ^ 2) ≤ E0⁻¹ * √(cutPoint Kcut₀ P / x) := by
      have hsq1 : 1 / √x ≤ √(cutPoint Kcut₀ P / x) := by
        rw [Real.sqrt_div (by linarith) x]
        exact div_le_div_of_nonneg_right
          (by rw [Real.le_sqrt zero_le_one (by linarith)]; norm_num; exact hcut0_ge1')
          (Real.sqrt_nonneg _)
      have h1 : 1 / (6 * Real.exp (4 * C₀ + 4) * P ^ 2) ≤ E0⁻¹ / x := by
        rw [div_le_div_iff₀ (by positivity) hx0, one_mul, inv_mul_eq_div, le_div_iff₀ hE0_pos]
        linarith
      have h2 : √x / (6 * Real.exp (4 * C₀ + 4) * P ^ 2) ≤ E0⁻¹ * (1 / √x) := by
        have hm := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
        have hL : √x * (1 / (6 * Real.exp (4 * C₀ + 4) * P ^ 2)) = √x / (6 * Real.exp (4 * C₀ + 4) * P ^ 2) := by ring
        have hR : √x * (E0⁻¹ / x) = E0⁻¹ * (1 / √x) := by
          have hsx0 : 0 < √x := Real.sqrt_pos.mpr hx0
          rw [mul_div_assoc', mul_one_div, div_eq_div_iff hx0.ne' hsx0.ne']
          calc √x * E0⁻¹ * √x = E0⁻¹ * (√x * √x) := by ring
            _ = E0⁻¹ * x := by rw [Real.mul_self_sqrt hx0.le]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hsq1 (inv_pos.mpr hE0_pos).le)
    -- Lower bound `δ ≥ cδ * P^(1 - p)`
    have hδ_ge : cδ * P ^ (1 - pExp ρ) ≤ Nδ.eval a * deltaScale M₀ ρ a (y.β t) := by
      unfold deltaScale
      have hNδ1 : Nδ.eval 1 ≤ Nδ.eval a := posPoly_eval_mono Nδ zero_le_one ha1
      have hM01 : M₀.eval 1 ≤ M₀.eval a := posPoly_eval_mono M₀ zero_le_one ha1
      have hβP_pow : P ^ (1 - pExp ρ) ≤ y.β t ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one (hctx.β_gt_one t ht)) hβP (by linarith)
      have hm1 : cδ ≤ Nδ.eval a * M₀.eval a := mul_le_mul hNδ1 hM01 hcM0.le (Nδ.eval_nonneg ha0.le)
      calc cδ * P ^ (1 - pExp ρ) ≤ (Nδ.eval a * M₀.eval a) * y.β t ^ (1 - pExp ρ) :=
            mul_le_mul hm1 hβP_pow (Real.rpow_pos_of_pos hP0 _).le
              (mul_nonneg (Nδ.eval_nonneg ha0.le) (M₀.eval_nonneg ha0.le))
        _ = Nδ.eval a * (M₀.eval a * y.β t ^ (1 - pExp ρ)) := by ring
    have hδsq_ge : cδ ^ 2 * P ^ (2 - 2 * pExp ρ) ≤ (Nδ.eval a * deltaScale M₀ ρ a (y.β t)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hδ_ge 2
      rw [mul_pow, ← Real.rpow_natCast (P ^ (1 - pExp ρ)) 2, ← Real.rpow_mul hP0.le,
        show (1 - pExp ρ) * (2 : ℕ) = 2 - 2 * pExp ρ by ring] at hsq
      exact hsq
    -- Compare `2 * P^(-Bprof) ≤ cbar * P^(-Jf - 4)`
    have hP6_le : 2 * P ^ (-6 : ℝ) ≤ cbar := by
      have hβbar_t : βbar ≤ y.β t := hβbar_all t ht
      have hbase : (2 / cbar) ^ (1 / 6 : ℝ) ≤ P := by
        have h1 : (2 / cbar) ^ (1 / 6 : ℝ) ≤ y.β t := by linarith [(le_max_left _ _).trans hβbar_t]
        exact h1.trans hβP
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by norm_num : (0 : ℝ) ≤ 6)
      rw [← Real.rpow_mul (by positivity), show (1 / 6 : ℝ) * 6 = 1 by norm_num, Real.rpow_one] at hpow
      have hinv : P ^ (-6 : ℝ) = (P ^ (6 : ℝ))⁻¹ := Real.rpow_neg hP0.le 6
      rw [hinv]
      rw [div_le_iff₀ hcbar] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow (inv_pos.mpr (Real.rpow_pos_of_pos hP0 6)).le
      rw [mul_assoc, mul_comm cbar (P ^ (6 : ℝ))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hP0 6).ne', one_mul] at hmul
      linarith
    have hP_chain : 2 * P ^ (-Bprof) ≤ cbar * P ^ (2 - 2 * pExp ρ - Jf - 2) := by
      have h1 : P ^ (-Bprof) = P ^ (-6 : ℝ) * P ^ (-Jf - 4) := by
        rw [← Real.rpow_add hP0]; congr 1; dsimp only [Bprof]; ring
      have h2 : P ^ (-Jf - 4) ≤ P ^ (2 - 2 * pExp ρ - Jf - 2) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      calc 2 * P ^ (-Bprof) = (2 * P ^ (-6 : ℝ)) * P ^ (-Jf - 4) := by rw [h1]; ring
        _ ≤ cbar * P ^ (2 - 2 * pExp ρ - Jf - 2) :=
            mul_le_mul hP6_le h2 (Real.rpow_pos_of_pos hP0 _).le hcbar.le
    -- Combine all pieces!
    calc profF ν (y.β t) x ≤ P ^ (-Bprof) * (2 * √x) :=
          hf_le.trans (mul_le_mul_of_nonneg_left h1x_le (Real.rpow_pos_of_pos hP0 _).le)
      _ = (2 * P ^ (-Bprof)) * √x := by ring
      _ ≤ (cbar * P ^ (2 - 2 * pExp ρ - Jf - 2)) * √x := mul_le_mul_of_nonneg_right hP_chain (Real.sqrt_nonneg _)
      _ = Cstar * 1 * (cδ ^ 2 * P ^ (2 - 2 * pExp ρ)) * P ^ (-Jf) * (√x / (6 * Real.exp (4 * C₀ + 4) * P ^ 2)) := by
          dsimp only [cbar]
          have hPsplit : P ^ (2 - 2 * pExp ρ - Jf - 2) = P ^ (2 - 2 * pExp ρ) * P ^ (-Jf) / P ^ 2 := by
            rw [show P ^ 2 = P ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
              div_eq_mul_inv, ← Real.rpow_neg hP0.le, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
            congr 1
          rw [hPsplit]; ring
      _ ≤ Cstar * a * (Nδ.eval a * deltaScale M₀ ρ a (y.β t)) ^ 2 * P ^ (-Jf) *
            (E0⁻¹ * √(cutPoint Kcut₀ P / x)) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left ha1 hCstar.le) hδsq_ge (by positivity) (by positivity))
              (Real.rpow_pos_of_pos hP0 _).le)
            hE0inv_sq (by positivity) (by positivity)
      _ = Cstar * a * (Nδ.eval a * deltaScale M₀ ρ a (y.β t)) ^ 2 * P ^ (-Jf) * E0⁻¹ *
            √(cutPoint Kcut₀ P / x) := by ring
  -- Fire `hot_fuel_cutoff_chart`!
  have hHF_res := hHF F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβhf0 hH1
    (fun t ht => ⟨fun X => ⟨((hval t ht).2 X).1, ((hval t ht).2 X).2.1⟩,
      fun x hx => ⟨((hval t ht).1 x hx).2.1, ((hval t ht).1 x hx).2.2⟩,
      hprof_le_Fbar t ht⟩)
    hinit.1
  -- Continuity of `deriv χ`
  have hχ'_c : Continuous (deriv χ) := by
    have hcd2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
    have heq : deriv χ = fun X => fderiv ℝ χ X 1 := funext fun X =>
      ((hcd2.differentiable (by simp)).differentiableAt (x := X)).hasFDerivAt.hasDerivAt.deriv
    rw [heq]; exact (hcd2.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨_, _, hχ_d⟩ := physCutoff_deriv_bound hR hχ
  -- Helper: `N.eval a` dominates all required multiples of `N1.eval a` and `C_ext * (1 + Ninit.eval a)`
  have hN_bds : ∀ a : ℝ, 1 ≤ a →
      256 * N1.eval a ≤ N.eval a ∧
      2 * √C8 * N1.eval a * a ≤ N.eval a ∧
      C_ext * (1 + Ninit.eval a) ≤ N.eval a ∧
      2 * √C8 * (N1.eval a + C_ext * (1 + Ninit.eval a)) * a ≤ N.eval a := fun a ha1 => by
    have hN_eq : N.eval a = Kenv * (1 + a) * (N1.eval a + Ninit.eval a + 1) := by
      dsimp only [N]
      simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_oneAddPow, pow_one]
      ring
    have hN1_nn : 0 ≤ N1.eval a := N1.eval_nonneg (by linarith)
    have hNi_nn : 0 ≤ Ninit.eval a := Ninit.eval_nonneg (by linarith)
    have hK1 : 256 + 2 * √C8 + 1 ≤ Kenv := le_max_left _ _
    have hK2 : C_ext * (2 * √C8 + 1) + 1 ≤ Kenv := le_max_right _ _
    have ha_le : a ≤ 1 + a := by linarith
    have h1_le : 1 ≤ 1 + a := by linarith
    rw [hN_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (256 : ℝ) ≤ Kenv * (1 + a) := (by linarith [Real.sqrt_nonneg C8] : (256 : ℝ) ≤ Kenv).trans (le_mul_of_one_le_right hKenv_pos.le h1_le)
      have h2 := mul_le_mul h1 (show N1.eval a ≤ N1.eval a + Ninit.eval a + 1 by linarith) hN1_nn (by positivity)
      exact h2
    · have h1 : 2 * √C8 * a ≤ Kenv * (1 + a) := mul_le_mul (by linarith) ha_le (by linarith) hKenv_pos.le
      have h2 := mul_le_mul h1 (show N1.eval a ≤ N1.eval a + Ninit.eval a + 1 by linarith) hN1_nn (by positivity)
      linarith only [h2]
    · have h1 : C_ext ≤ Kenv * (1 + a) :=
        (by nlinarith only [hK2, hCext_pos, Real.sqrt_nonneg C8] : C_ext ≤ Kenv).trans (le_mul_of_one_le_right hKenv_pos.le h1_le)
      have h2 := mul_le_mul h1 (show 1 + Ninit.eval a ≤ N1.eval a + Ninit.eval a + 1 by linarith) (by linarith) (by positivity)
      exact h2
    · have h1 : 2 * √C8 * a ≤ Kenv * (1 + a) := mul_le_mul (by linarith) ha_le (by linarith) hKenv_pos.le
      have h2 : 2 * √C8 * C_ext * a ≤ Kenv * (1 + a) :=
        mul_le_mul (by nlinarith only [hK2, hCext_pos, Real.sqrt_nonneg C8]) ha_le (by linarith) hKenv_pos.le
      have hm1 := mul_le_mul_of_nonneg_right h1 hN1_nn
      have hm2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + Ninit.eval a by linarith)
      linarith only [hm1, hm2]
  constructor
  · -- Setting 1: cutoff `V_u = χ(λ x) u`
    intro s hs
    obtain ⟨ha50, hβ1, hβP, _, _, _, hexp_a2, hcut0_ge1, hcut01, _, _⟩ := hSc ν hν (y.β s) (hβsc_all s hs)
    set ys := y.state s
    set a := ys.a ν
    set P := ys.P ν
    set Δ := deltaScale M₀ ρ a (y.β s)
    set xK := cutPoint Kcut P
    set guCut := fun x => dilOp (ys.cutVu ν ρ χ F) x / (P * Δ)
    have ha1 : 1 ≤ a := by show 1 ≤ refA ν (y.β s); linarith
    have hP1 : 1 ≤ P := hβ1.trans hβP
    have hP0 : 0 < P := by linarith
    have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos (by linarith)) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one s hs)) _)
    have hΔ1 : Δ ≤ 1 := hΔ1_all s hs
    have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
    have hxK1 : 1 ≤ xK := hcut0_ge1.trans hcut01
    have hN1_nn : 0 ≤ N1.eval a := N1.eval_nonneg (by linarith)
    have hHF_s := (hHF_res s hs).2
    rw [hKcut_max] at hHF_s
    have hgu_tail : ∀ x ≥ xK, |guCut x| ≤ N1.eval a * P ^ (-H) * (1 + x) ^ (4 : ℝ) := fun x hx => by
      have h1x : 1 ≤ 1 + x := by linarith
      have hpow : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      have hPexp : P ^ (-Jf - 2) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have hPr : P ^ (-Jf - 1) / P = P ^ (-Jf - 2) := by rw [← Real.rpow_sub_one hP0.ne']; congr 1; ring
      dsimp only [guCut]; rw [abs_div, abs_of_pos hPΔ0]
      have hrew : N1.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ) =
          N1.eval a * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
        calc N1.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ)
            = N1.eval a * (Δ ^ 2 / Δ) * (P ^ (-Jf - 1) / P) * (1 + x) ^ (7 / 2 : ℝ) := by ring
          _ = N1.eval a * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by rw [sq, mul_div_cancel_right₀ _ hΔ0.ne', hPr]
      calc |dilOp (ys.cutVu ν ρ χ F) x| / (P * Δ)
          ≤ N1.eval a * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
            rw [← hrew]; exact div_le_div_of_nonneg_right (hHF_s x hx) hPΔ0.le
        _ ≤ N1.eval a * 1 * P ^ (-H) * (1 + x) ^ (4 : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ1 hN1_nn) hPexp
              (Real.rpow_pos_of_pos hP0 _).le (by positivity)) hpow (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = N1.eval a * P ^ (-H) * (1 + x) ^ (4 : ℝ) := by ring
    have hgu_poly4 : ∀ x ≥ xK, |guCut x| ≤ N1.eval a * (1 + x) ^ 4 := fun x hx => by
      have h1 := hgu_tail x hx
      have hPH1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
      rw [show (1 + x) ^ (4 : ℝ) = (1 + x) ^ 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hN1_nn hPH1) (pow_nonneg (by linarith) _))
    have hNb := hN_bds a ha1
    -- Continuity of `guCut` on `Ioi 0`
    have hgu_c : ContinuousOn guCut (Ioi 0) := by
      set Xmax : ℝ := 4 * ys.Xi ρ R + 8
      have hΞpos : 0 < ys.Xi ρ R := div_pos hR (Real.exp_pos _)
      obtain ⟨_, _, _, _, _, hu_r, _, _, hdu_r, _, _, _, _, _, hd1_r, _, _, _, _⟩ :=
        hReg F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀ hT₀ hβreg_all (by dsimp only [Xmax]; linarith)
      have hDVu_c : ContinuousOn (dilOp (ys.cutVu ν ρ χ F)) (Ioi 0) := by
        have hA : ContinuousOn (dilOp (ys.cutVu ν ρ χ F)) (Ioo 0 Xmax) := by
          have h1 : ContinuousOn (fun x => -(x * (deriv χ (ys.lam ρ * x) * ys.lam ρ * ys.rawZu ν ρ F x +
              χ (ys.lam ρ * x) * dSpace (fun t z => (y.state t).rawZu ν ρ F z) s x))) (Ioo 0 Xmax) :=
            (continuousOn_id.mul ((((hχ'_c.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
              continuousOn_const).mul (hu_r.comp (f := fun x : ℝ => (s, x))
                (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩)).add
              ((hχ.1.continuous.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
                (hdu_r.comp (f := fun x : ℝ => (s, x))
                  (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩)))).neg
          refine h1.congr fun x hx => ?_
          have hdχ : HasDerivAt (fun z => χ (ys.lam ρ * z)) (deriv χ (ys.lam ρ * x) * ys.lam ρ) x := by
            have h := (hχ_d (ys.lam ρ * x)).1.comp x ((hasDerivAt_id x).const_mul (ys.lam ρ))
            refine h.congr_deriv ?_; ring
          have hprod : HasDerivAt (fun z => χ (ys.lam ρ * z) * ys.rawZu ν ρ F z)
              ((deriv χ (ys.lam ρ * x) * ys.lam ρ) * ys.rawZu ν ρ F x +
                χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x) x := hdχ.mul (hd1_r s hs x hx).1
          unfold dilOp ChartState.cutVu; rw [hprod.deriv]; rfl
        have hB : ContinuousOn (dilOp (ys.cutVu ν ρ χ F)) (Ioi (2 * ys.Xi ρ R)) :=
          continuousOn_const.congr fun x hx => (dilOp_cut_zero_of_gt_two_Xi (T := T) hR hχ hx).1
        have hU : Ioo 0 Xmax ∪ Ioi (2 * ys.Xi ρ R) = Ioi 0 := by
          ext z; simp only [mem_union, mem_Ioo, mem_Ioi]; constructor
          · rintro (⟨h1, _⟩ | h2); exact h1; linarith
          · intro hz0; by_cases hz : z < Xmax; exact Or.inl ⟨hz0, hz⟩; exact Or.inr (by dsimp only [Xmax] at hz; linarith)
        rw [← hU]; exact hA.union_of_isOpen hB isOpen_Ioo isOpen_Ioi
      exact hDVu_c.div_const (P * Δ)
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
    · have h1x : 1 ≤ 1 + x := by linarith
      have hpow : (1 + x) ^ (-Jsp) * (1 + x) ^ (4 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
      have hPP : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
      calc P ^ H * (1 + x) ^ (-Jsp) * |guCut x|
          ≤ P ^ H * (1 + x) ^ (-Jsp) * (N1.eval a * P ^ (-H) * (1 + x) ^ (4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hgu_tail x hx) (by positivity)
        _ = N1.eval a * (P ^ H * P ^ (-H)) * ((1 + x) ^ (-Jsp) * (1 + x) ^ (4 : ℝ)) := by ring
        _ ≤ N1.eval a * 1 * 1 := by rw [hPP]; exact mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ N.eval a := by linarith [hNb.1]
    · have h4 : (1 + x) ^ 4 ≤ 256 := by
        have : (1 + x) ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 4
        linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
      exact (hgu_poly4 x hx.1).trans (by
        calc N1.eval a * (1 + x) ^ 4 ≤ N1.eval a * 256 := mul_le_mul_of_nonneg_left h4 hN1_nn
          _ ≤ N.eval a := by linarith [hNb.1])
    · exact (hot_L2_tail_of_poly4 ha1 hP0 hxK1 hN1_nn hC8 hexp_a2 (htail8 ha1 hxK1) hgu_c hgu_poly4).trans
        (div_le_div_of_nonneg_right hNb.2.1 (Real.sqrt_nonneg _))
  · -- Setting 2: uncut raw fuel `u` under `T ≤ σρ Θ` on `X ≥ 4 R`
    intro hTfar
    have hFarG_res := hFarG F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβfar_g0 hH1
      (fun t ht => ⟨fun z hz => ((hval t ht).1 z hz).2.2, (hval t ht).2, hTfar t ht⟩) hinit.2
    intro s hs
    obtain ⟨ha50, hβ1, hβP, _, _, _, hexp_a2, hcut0_ge1, hcut01, _, _⟩ := hSc ν hν (y.β s) (hβsc_all s hs)
    set ys := y.state s
    set a := ys.a ν
    set P := ys.P ν
    set Δ := deltaScale M₀ ρ a (y.β s)
    set xK := cutPoint Kcut P
    set guRaw := fun x => dilOp (ys.rawZu ν ρ F) x / (P * Δ)
    have ha1 : 1 ≤ a := by show 1 ≤ refA ν (y.β s); linarith
    have hP1 : 1 ≤ P := hβ1.trans hβP
    have hP0 : 0 < P := by linarith
    have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos (by linarith)) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one s hs)) _)
    have hΔ1 : Δ ≤ 1 := hΔ1_all s hs
    have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
    have hxK1 : 1 ≤ xK := hcut0_ge1.trans hcut01
    have hN1_nn : 0 ≤ N1.eval a := N1.eval_nonneg (by linarith)
    have hNi_nn : 0 ≤ Ninit.eval a := Ninit.eval_nonneg (by linarith)
    have hFar_s := hFar ν hν ys (hβfar_all s hs) ⟨(hH1 s hs).1, (hH1 s hs).2.1⟩
      (by show |y.h s| ≤ 1; linarith [hh_all s hs])
    have hΞ4 : 4 ≤ ys.Xi ρ R := hFar_s.1
    have hPE : P ^ E_pow ≤ 2 * ys.Xi ρ R := hFar_s.2.1
    have hHF_s := (hHF_res s hs).1
    rw [hKcut_max] at hHF_s
    have hNb := hN_bds a ha1
    -- Lower bound `M₀.eval 1 * P^(2 - p) ≤ P * Δ`
    have hPΔ_lo : M₀.eval 1 * P ^ (2 - pExp ρ) ≤ P * Δ := by
      have hM1 : M₀.eval 1 ≤ M₀.eval a := posPoly_eval_mono M₀ zero_le_one ha1
      have hβP_pow : P ^ (1 - pExp ρ) ≤ y.β s ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one (hctx.β_gt_one s hs)) hβP (by linarith)
      have hΔ_lo : M₀.eval 1 * P ^ (1 - pExp ρ) ≤ Δ := mul_le_mul hM1 hβP_pow (Real.rpow_pos_of_pos hP0 _).le (M₀.eval_nonneg (by linarith))
      calc M₀.eval 1 * P ^ (2 - pExp ρ) = P * (M₀.eval 1 * P ^ (1 - pExp ρ)) := by
            rw [show P ^ (2 - pExp ρ) = P * P ^ (1 - pExp ρ) by
              rw [show (2 - pExp ρ : ℝ) = 1 + (1 - pExp ρ) by ring, Real.rpow_add hP0, Real.rpow_one]]
            ring
        _ ≤ P * Δ := mul_le_mul_of_nonneg_left hΔ_lo hP0.le
    -- Near bound (`x ∈ Icc xK (2 * Ξ)`)
    have hgu_near : ∀ x ∈ Icc xK (2 * ys.Xi ρ R), |guRaw x| ≤ N1.eval a * P ^ (-H) * (1 + x) ^ (4 : ℝ) := fun x hx => by
      have h1x : 1 ≤ 1 + x := by linarith [hx.1]
      have hpow : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      have hPexp : P ^ (-Jf - 2) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have hPr : P ^ (-Jf - 1) / P = P ^ (-Jf - 2) := by rw [← Real.rpow_sub_one hP0.ne']; congr 1; ring
      dsimp only [guRaw]; rw [abs_div, abs_of_pos hPΔ0]
      have hrew : N1.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ) =
          N1.eval a * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
        calc N1.eval a * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ)
            = N1.eval a * (Δ ^ 2 / Δ) * (P ^ (-Jf - 1) / P) * (1 + x) ^ (7 / 2 : ℝ) := by ring
          _ = N1.eval a * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by rw [sq, mul_div_cancel_right₀ _ hΔ0.ne', hPr]
      calc |dilOp (ys.rawZu ν ρ F) x| / (P * Δ)
          ≤ N1.eval a * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
            rw [← hrew]; exact div_le_div_of_nonneg_right (hHF_s x hx) hPΔ0.le
        _ ≤ N1.eval a * 1 * P ^ (-H) * (1 + x) ^ (4 : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ1 hN1_nn) hPexp
              (Real.rpow_pos_of_pos hP0 _).le (by positivity)) hpow (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = N1.eval a * P ^ (-H) * (1 + x) ^ (4 : ℝ) := by ring
    -- Far bound (`x > 2 * Ξ`)
    have hgu_far : ∀ x > 2 * ys.Xi ρ R, |guRaw x| ≤ C_ext * (1 + Ninit.eval a) * P ^ pExp ρ * (1 + x) ^ 2 := fun x hx => by
      have h1 := hFarG_res s hs x hx
      dsimp only [guRaw]; rw [abs_div, abs_of_pos hPΔ0]
      have hPdiv : P ^ 2 / P ^ (2 - pExp ρ) = P ^ pExp ρ := by
        rw [show P ^ 2 = P ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_sub hP0]; congr 1; ring
      calc |dilOp (ys.rawZu ν ρ F) x| / (P * Δ)
          ≤ (Cfar * (1 + Ninit.eval a) * P ^ 2 * (1 + x) ^ 2) / (M₀.eval 1 * P ^ (2 - pExp ρ)) :=
            div_le_div₀ (by positivity) h1 (mul_pos hcM0 (Real.rpow_pos_of_pos hP0 _)) hPΔ_lo
        _ = (Cfar / M₀.eval 1) * (1 + Ninit.eval a) * (P ^ 2 / P ^ (2 - pExp ρ)) * (1 + x) ^ 2 := by ring
        _ = C_ext * (1 + Ninit.eval a) * P ^ pExp ρ * (1 + x) ^ 2 := by rw [hPdiv]
    -- Unified poly-4 envelope on ALL `x ≥ xK`
    have hgu_poly4 : ∀ x ≥ xK, |guRaw x| ≤ (N1.eval a + C_ext * (1 + Ninit.eval a)) * (1 + x) ^ 4 := fun x hx => by
      by_cases hx2 : x ≤ 2 * ys.Xi ρ R
      · have h1 := hgu_near x ⟨hx, hx2⟩
        have hPH1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
        rw [show (1 + x) ^ (4 : ℝ) = (1 + x) ^ 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h1
        have h2 : |guRaw x| ≤ N1.eval a * (1 + x) ^ 4 :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hN1_nn hPH1) (pow_nonneg (by linarith) _))
        exact h2.trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hCext_pos.le (show 0 ≤ 1 + Ninit.eval a by linarith)]) (pow_nonneg (by linarith) _))
      · push Not at hx2
        have h1 := hgu_far x hx2
        have hPp_le : P ^ pExp ρ ≤ (1 + x) ^ 2 := by
          have hE1 : P ^ pExp ρ ≤ P ^ E_pow := Real.rpow_le_rpow_of_exponent_le hP1 (by dsimp only [E_pow]; linarith)
          have h1x : 1 ≤ 1 + x := by linarith
          calc P ^ pExp ρ ≤ 2 * ys.Xi ρ R := hE1.trans hPE
            _ ≤ 1 + x := by linarith
            _ ≤ (1 + x) ^ 2 := le_self_pow₀ h1x two_ne_zero
        calc |guRaw x| ≤ C_ext * (1 + Ninit.eval a) * (1 + x) ^ 2 * (1 + x) ^ 2 :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPp_le (by positivity)) (sq_nonneg _))
          _ = C_ext * (1 + Ninit.eval a) * (1 + x) ^ 4 := by ring
          _ ≤ (N1.eval a + C_ext * (1 + Ninit.eval a)) * (1 + x) ^ 4 :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    -- Continuity of `guRaw` on `Ioi 0` (local around every `x₀ > 0` via `hot_chart_regularity` with `Xmax = x₀ + 2`)
    have hgu_c : ContinuousOn guRaw (Ioi 0) := by
      have hDu_c : ContinuousOn (dilOp (ys.rawZu ν ρ F)) (Ioi 0) := by
        intro x₀ hx₀
        have hx₀_pos : 0 < x₀ := mem_Ioi.mp hx₀
        obtain ⟨_, _, _, _, _, _, _, _, hdu_r, _, _, _, _, _, _, _, _, _, _⟩ :=
          hReg F₀ T₀ F T τmax y s₀ s₁ (x₀ + 2) hctx hF₀ hT₀ hβreg_all (by linarith)
        have hc_loc : ContinuousOn (dilOp (ys.rawZu ν ρ F)) (Ioo 0 (x₀ + 2)) :=
          (continuousOn_id.mul (hdu_r.comp (f := fun z : ℝ => (s, z))
            (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hs, Ioo_subset_Icc_self hz⟩)).neg
        exact (hc_loc.continuousAt (Ioo_mem_nhds hx₀_pos (by linarith))).continuousWithinAt
      exact hDu_c.div_const (P * Δ)
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
    · by_cases hx2 : x ≤ 2 * ys.Xi ρ R
      · have h1x : 1 ≤ 1 + x := by linarith
        have hpow : (1 + x) ^ (-Jsp) * (1 + x) ^ (4 : ℝ) ≤ 1 := by
          rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
        have hPP : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
        calc P ^ H * (1 + x) ^ (-Jsp) * |guRaw x|
            ≤ P ^ H * (1 + x) ^ (-Jsp) * (N1.eval a * P ^ (-H) * (1 + x) ^ (4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hgu_near x ⟨hx, hx2⟩) (by positivity)
          _ = N1.eval a * (P ^ H * P ^ (-H)) * ((1 + x) ^ (-Jsp) * (1 + x) ^ (4 : ℝ)) := by ring
          _ ≤ N1.eval a * 1 * 1 := by rw [hPP]; exact mul_le_mul_of_nonneg_left hpow (by linarith)
          _ ≤ N.eval a := by linarith [hNb.1]
      · push Not at hx2
        have h1x : 1 ≤ 1 + x := by linarith
        have h1x0 : 0 < 1 + x := by linarith
        have hPHp : P ^ H * P ^ pExp ρ ≤ (1 + x) ^ 2 := by
          rw [← Real.rpow_add hP0]
          have hE1 : P ^ (H + pExp ρ) ≤ P ^ E_pow := Real.rpow_le_rpow_of_exponent_le hP1 (by dsimp only [E_pow]; linarith)
          calc P ^ (H + pExp ρ) ≤ 2 * ys.Xi ρ R := hE1.trans hPE
            _ ≤ 1 + x := by linarith
            _ ≤ (1 + x) ^ 2 := le_self_pow₀ h1x two_ne_zero
        have hpow : (1 + x) ^ (-Jsp) * ((1 + x) ^ 2 * (1 + x) ^ 2) ≤ 1 := by
          have h4 : (1 + x) ^ 2 * (1 + x) ^ 2 = (1 + x) ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [h4, ← Real.rpow_add h1x0]
          exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
        calc P ^ H * (1 + x) ^ (-Jsp) * |guRaw x|
            ≤ P ^ H * (1 + x) ^ (-Jsp) * (C_ext * (1 + Ninit.eval a) * P ^ pExp ρ * (1 + x) ^ 2) :=
              mul_le_mul_of_nonneg_left (hgu_far x hx2) (by positivity)
          _ = C_ext * (1 + Ninit.eval a) * ((1 + x) ^ (-Jsp) * ((P ^ H * P ^ pExp ρ) * (1 + x) ^ 2)) := by ring
          _ ≤ C_ext * (1 + Ninit.eval a) * ((1 + x) ^ (-Jsp) * ((1 + x) ^ 2 * (1 + x) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hPHp (sq_nonneg _)) (Real.rpow_nonneg h1x0.le _)) (by positivity)
          _ ≤ C_ext * (1 + Ninit.eval a) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ N.eval a := by linarith [hNb.2.2.1]
    · have hx_le_2Ξ : x ≤ 2 * ys.Xi ρ R := by linarith [hx.2, hΞ4]
      have h1 := hgu_near x ⟨hx.1, hx_le_2Ξ⟩
      have hPH1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
      rw [show (1 + x) ^ (4 : ℝ) = (1 + x) ^ 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h1
      have h4 : (1 + x) ^ 4 ≤ 256 := by
        have : (1 + x) ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 4
        linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
      exact h1.trans (by
        calc N1.eval a * P ^ (-H) * (1 + x) ^ 4 ≤ N1.eval a * 1 * 256 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPH1 hN1_nn) h4 (pow_nonneg (by linarith [hx.1]) _) (by linarith)
          _ ≤ N.eval a := by linarith [hNb.1])
    · exact (hot_L2_tail_of_poly4 ha1 hP0 hxK1 (by positivity) hC8 hexp_a2 (htail8 ha1 hxK1) hgu_c hgu_poly4).trans
        (div_le_div_of_nonneg_right hNb.2.2.2 (Real.sqrt_nonneg _))

end ThermoBlowup.Dyn.V
