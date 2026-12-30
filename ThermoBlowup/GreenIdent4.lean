/-
# Task M (self-assigned), part 2: the limiting Green function `R₀` on the hot side

Facts about the ideal profile `ϑ`, the left solution `u₋` and `R₀(x, y) = u₋(min)ϑ(max)`
(`ThresholdOperator.lean`) used in the comparison of the native kernel with `R₀`:

* `theta_decay`: `ϑ(t) ≤ ϑ(r)e^{−(t−r)/3}` for `0 ≤ r ≤ t` (from `ϑ ≤ 3|ϑ'|` on `[0, ∞)`);
* `R0_decay`: `R₀(t, r) ≤ 3e^{−(t−Y)/3}` for `r ≤ Y ≤ t`, `Y ≥ 0`;
* `uMinus'_le_exp`, `theta0_le`: `0 ≤ θ₀ = u₋'(−Z)/u₋(−Z) ≤ e^{−Z/2}` for `Z ≥ 0`
  (the paper's `θ₀ = O(e^{−Z})`, proof of `transv4:theorem`, Step 3);
* `idealSol_decay`: for a source supported in `[A, Y]`, `|(R₀s)(t)| ≤ 3e^{−(t−Y)/3}∫_A^Y|s|`
  for `t ≥ Y ≥ 0`;
* `poly_exp_le`: `(A + Bu⁴)e^{−2u/3} ≤ (A + 331776B)e^{−u/2}` for `u ≥ 0`.
-/
import ThermoBlowup.GreenIdent3
import ThermoBlowup.RedIdeal

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen

/-! ### Exponential decay of `ϑ` on `[0, ∞)` -/

/-- `ϑ ≤ 3|ϑ'|` on `[0, ∞)`. -/
lemma theta_le_three_absD {x : ℝ} (hx : 0 ≤ x) : innerTheta x ≤ 3 * absD x := by
  have h := theta_le_absD hx
  have h3 := sqrt_two_mul_exp_half_le
  have := absD_pos x
  nlinarith

/-- **`ϑ(t) ≤ ϑ(r)e^{−(t−r)/3}` for `0 ≤ r ≤ t`.** -/
theorem theta_decay {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    innerTheta t ≤ innerTheta r * Real.exp (-((t - r) / 3)) := by
  set g : ℝ → ℝ := fun x => innerTheta x * Real.exp (x / 3) with hg
  have hd : ∀ x, HasDerivAt g ((-absD x + innerTheta x / 3) * Real.exp (x / 3)) x := by
    intro x
    have h1 := hasDerivAt_theta_absD x
    have h2 : HasDerivAt (fun x => Real.exp (x / 3)) (Real.exp (x / 3) * (1 / 3)) x :=
      ((hasDerivAt_id' x).div_const 3).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have := theta_le_three_absD (le_of_lt hx)
      have := Real.exp_pos (x / 3)
      nlinarith
  have h := hanti (mem_Ici.mpr hr) (mem_Ici.mpr (hr.trans hrt)) hrt
  simp only [hg] at h
  have e : Real.exp (-((t - r) / 3)) = Real.exp (r / 3) / Real.exp (t / 3) := by
    rw [← Real.exp_sub]; ring_nf
  rw [e, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- `ϑ(t) ≤ e^{−(t−Y)/3}` for `0 ≤ Y ≤ t`. -/
lemma theta_le_exp {Y t : ℝ} (hY : 0 ≤ Y) (hYt : Y ≤ t) :
    innerTheta t ≤ Real.exp (-((t - Y) / 3)) := by
  have h := theta_decay hY hYt
  have h1 := innerTheta_le_one hY
  have := Real.exp_pos (-((t - Y) / 3))
  nlinarith

/-- `|ϑ'| ≤ ϑ/√2 ≤ ϑ`. -/
lemma absD_le_theta (x : ℝ) : absD x ≤ innerTheta x := by
  have h := sqrt_innerF_le (innerTheta_pos x).le
  have hs : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hθ := innerTheta_pos x
  unfold absD
  calc √(innerF (innerTheta x)) ≤ innerTheta x / √2 := h
    _ ≤ innerTheta x := div_le_self hθ.le hs

/-! ### The decay of `R₀` beyond the sources -/

/-- **`R₀(t, r) ≤ 3e^{−(t−Y)/3}` for `r ≤ Y ≤ t`, `Y ≥ 0`.** -/
theorem R0_decay {r Y t : ℝ} (hY : 0 ≤ Y) (hrY : r ≤ Y) (hYt : Y ≤ t) :
    R0 t r ≤ 3 * Real.exp (-((t - Y) / 3)) := by
  rw [R0_of_ge (hrY.trans hYt)]
  have hE := Real.exp_pos (-((t - Y) / 3))
  rcases le_total 0 r with hr | hr
  · -- `u₋(r)ϑ(r) = R₀(r, r) ≤ 3` and `ϑ(t)/ϑ(r) ≤ e^{−(t−r)/3}`
    have h1 : uMinus r * innerTheta r ≤ 3 := by
      have h := R0_le_rho r r
      rw [R0_of_le le_rfl] at h
      have e : max (-r) 0 = 0 := max_eq_right (by linarith)
      rw [e] at h; linarith
    have h2 := theta_decay hr (hrY.trans hYt)
    have h3 : Real.exp (-((t - r) / 3)) ≤ Real.exp (-((t - Y) / 3)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hu := uMinus_pos r
    calc uMinus r * innerTheta t ≤ uMinus r * (innerTheta r * Real.exp (-((t - Y) / 3))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
            (innerTheta_pos r).le)) hu.le
      _ = uMinus r * innerTheta r * Real.exp (-((t - Y) / 3)) := by ring
      _ ≤ 3 * Real.exp (-((t - Y) / 3)) := mul_le_mul_of_nonneg_right h1 hE.le
  · -- `u₋(r) ≤ 1/|ϑ'(r)| ≤ 2` and `ϑ(t) ≤ e^{−t/3}`
    have h1 : uMinus r ≤ 2 := by
      have h := uMinus_le r
      have h2 := half_le_absD hr
      have h3 : (absD r)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (absD_pos r) (by norm_num)]; linarith
      linarith
    have h2 : innerTheta t ≤ Real.exp (-((t - Y) / 3)) := theta_le_exp hY hYt
    have hθ := innerTheta_pos t
    calc uMinus r * innerTheta t ≤ 2 * Real.exp (-((t - Y) / 3)) :=
          mul_le_mul h1 h2 hθ.le (by norm_num)
      _ ≤ 3 * Real.exp (-((t - Y) / 3)) := by linarith

/-! ### The left Robin coefficient `θ₀ = u₋'(−Z)/u₋(−Z)` -/

lemma tendsto_uMinus'_atBot : Tendsto uMinus' atBot (𝓝 0) := by
  have h1 : Tendsto (fun x => absD x * thJ x) atBot (𝓝 0) := by
    refine squeeze_zero (fun x => (mul_pos (absD_pos x) (thJ_pos x)).le) (fun x => ?_)
      tendsto_thJ_atBot
    have := absD_le_one x; have := thJ_pos x
    nlinarith
  have h := h1.neg.add tendsto_inv_theta_atBot
  rw [neg_zero, zero_add] at h
  exact h.congr fun x => by unfold uMinus'; ring

/-- **`u₋'(x) ≤ 2e^{−1}e^{x/2}` for `x ≤ 0`** (from `u₋'' = qu₋`, `q ≤ e^{−1}e^{x/2}/2`,
`u₋ ≤ 2` and `u₋'(−∞) = 0`). -/
theorem uMinus'_le_exp {x : ℝ} (hx : x ≤ 0) :
    uMinus' x ≤ 2 * Real.exp (-1) * Real.exp (x / 2) := by
  set g : ℝ → ℝ := fun x => uMinus' x - 2 * Real.exp (-1) * Real.exp (x / 2) with hg
  have hd : ∀ x, HasDerivAt g (innerQ x * uMinus x -
      Real.exp (-1) * Real.exp (x / 2)) x := by
    intro x
    have h2 : HasDerivAt (fun x => Real.exp (x / 2)) (Real.exp (x / 2) * (1 / 2)) x :=
      ((hasDerivAt_id' x).div_const 2).exp
    refine ((hasDerivAt_uMinus' x).sub (h2.const_mul (2 * Real.exp (-1)))).congr_deriv ?_
    ring
  have hanti : AntitoneOn g (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) ?_ ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hd y).deriv]
      have hy0 : y ≤ 0 := le_of_lt hy
      -- `q(y) ≤ e^{−1}e^{y/2}/2`
      have hq : innerQ y ≤ Real.exp (-1) * Real.exp (y / 2) / 2 := by
        unfold innerQ
        have hθ := one_add_half_abs_le_theta hy0
        rw [abs_of_nonpos hy0] at hθ
        have : Real.exp (-innerTheta y) ≤ Real.exp (-1) * Real.exp (y / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        linarith
      have hu : uMinus y ≤ 2 := by
        have h := uMinus_le y
        have h2 := half_le_absD hy0
        have h3 : (absD y)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (absD_pos y) (by norm_num)]; linarith
        linarith
      have hq0 : 0 ≤ innerQ y := by unfold innerQ; positivity
      have hu0 := uMinus_pos y
      have hE : 0 < Real.exp (-1) * Real.exp (y / 2) := by positivity
      nlinarith
  -- `g(x) ≤ g(y) → 0` as `y → −∞`
  have hlim : Tendsto g atBot (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.exp (x / 2)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    have h := tendsto_uMinus'_atBot.sub (h2.const_mul (2 * Real.exp (-1)))
    rw [mul_zero, sub_zero] at h
    exact h
  have hle : g x ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_le_atBot x] with y hy
    exact hanti (mem_Iic.mpr (hy.trans hx)) (mem_Iic.mpr hx) hy
  simp only [hg] at hle
  linarith

/-- The left Robin coefficient of the limiting Green function, `θ₀ = u₋'(−Z)/u₋(−Z)`. -/
noncomputable def theta0 (Z : ℝ) : ℝ := uMinus' (-Z) / uMinus (-Z)

/-- **`0 ≤ θ₀ ≤ e^{−Z/2}`** for `Z ≥ 0`. -/
theorem theta0_le {Z : ℝ} (hZ : 0 ≤ Z) : 0 ≤ theta0 Z ∧ theta0 Z ≤ Real.exp (-(Z / 2)) := by
  have hu1 := (uMinus_bounds (-Z)).1
  have hd0 := uMinus'_nonneg (-Z)
  have hd := uMinus'_le_exp (x := -Z) (by linarith)
  have he : 2 * Real.exp (-1) ≤ 1 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]; linarith
  have hE : Real.exp (-Z / 2) = Real.exp (-(Z / 2)) := by ring_nf
  refine ⟨div_nonneg hd0 (by linarith), ?_⟩
  unfold theta0
  rw [div_le_iff₀ (by linarith)]
  have hE0 := Real.exp_pos (-(Z / 2))
  rw [hE] at hd
  nlinarith

/-! ### The ideal solution `R₀s` beyond the sources -/

section IdealDecay

variable {s : ℝ → ℂ} {A Y : ℝ}

/-- **`|(R₀s)(t)| ≤ 3e^{−(t−Y)/3}∫_A^Y|s|`** for a source supported in `[A, Y]`, `0 ≤ Y ≤ t`. -/
theorem idealSol_decay (hsupp : ∀ t, t ∉ Icc A Y → s t = 0) (hAY : A ≤ Y) (hs : Continuous s)
    (hY : 0 ≤ Y) {t : ℝ} (hYt : Y ≤ t) :
    ‖idealSol s A Y t‖ ≤ 3 * Real.exp (-((t - Y) / 3)) * ∫ r in A..Y, ‖s r‖ := by
  rw [idealSol_eq_integral hsupp hAY hs]
  have hc : Continuous fun r => (R0 t r : ℂ) * s r :=
    (Complex.continuous_ofReal.comp (continuous_R0_right t)).mul hs
  have hsuppI : ∫ r, (R0 t r : ℂ) * s r = ∫ r in A..Y, (R0 t r : ℂ) * s r := by
    have h0 : ∀ r ∉ Icc A Y, (R0 t r : ℂ) * s r = 0 := fun r hr => by rw [hsupp r hr, mul_zero]
    calc ∫ r, (R0 t r : ℂ) * s r = ∫ r in Icc A Y, (R0 t r : ℂ) * s r :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ r in Ioc A Y, (R0 t r : ℂ) * s r := integral_Icc_eq_integral_Ioc
      _ = ∫ r in A..Y, (R0 t r : ℂ) * s r := (intervalIntegral.integral_of_le hAY).symm
  rw [hsuppI]
  refine (intervalIntegral.norm_integral_le_integral_norm hAY).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hAY (hc.norm.intervalIntegrable _ _)
    ((continuous_const.mul hs.norm).intervalIntegrable _ _) fun r hr => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (R0_pos t r)]
  exact mul_le_mul_of_nonneg_right (R0_decay hY hr.2 hYt) (norm_nonneg _)

end IdealDecay

/-! ### Polynomial times exponential -/

/-- **`(A + Bu⁴)e^{−2u/3} ≤ (A + 331776B)e^{−u/2}`** for `u ≥ 0`. -/
lemma poly_exp_le {u A B : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B * u ^ 4) * Real.exp (-(2 * u / 3)) ≤ (A + 331776 * B) * Real.exp (-(1 / 2 * u)) := by
  -- `u²e^{−u/12} ≤ 576`
  have h1 : u ^ 2 * Real.exp (-(2 * (1 / 24) * u)) ≤ 1 / (1 / 24) ^ 2 :=
    sq_mul_exp_le (by norm_num) hu
  have h1' : u ^ 2 * Real.exp (-(u / 12)) ≤ 576 := by
    have e : -(2 * (1 / 24) * u) = -(u / 12) := by ring
    rw [e] at h1; norm_num at h1 ⊢; linarith
  have h0 : 0 ≤ u ^ 2 * Real.exp (-(u / 12)) := by positivity
  have h4 : u ^ 4 * Real.exp (-(u / 6)) ≤ 331776 := by
    have e : u ^ 4 * Real.exp (-(u / 6)) = (u ^ 2 * Real.exp (-(u / 12))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [e]; nlinarith
  have hE1 : Real.exp (-(2 * u / 3)) ≤ Real.exp (-(1 / 2 * u)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hE2 : u ^ 4 * Real.exp (-(2 * u / 3)) = u ^ 4 * Real.exp (-(u / 6)) *
      Real.exp (-(1 / 2 * u)) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hE0 := Real.exp_pos (-(1 / 2 * u))
  calc (A + B * u ^ 4) * Real.exp (-(2 * u / 3))
      = A * Real.exp (-(2 * u / 3)) + B * (u ^ 4 * Real.exp (-(2 * u / 3))) := by ring
    _ ≤ A * Real.exp (-(1 / 2 * u)) + B * (331776 * Real.exp (-(1 / 2 * u))) := by
        rw [hE2]
        gcongr
    _ = (A + 331776 * B) * Real.exp (-(1 / 2 * u)) := by ring

/-- A function dominated by `(A + B(t − Y)⁴)e^{−2(t−Y)/3}` on `(Y, ∞)` is integrable there. -/
lemma integrableOn_of_poly_exp {g : ℝ → ℝ} {Y A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi Y)))
    (hb : ∀ t, Y < t → ‖g t‖ ≤ (A + B * (t - Y) ^ 4) * Real.exp (-(2 * (t - Y) / 3))) :
    IntegrableOn g (Ioi Y) := by
  have hM := (exp_decay_integral (c := Y) (A := A + 331776 * B) (k := 1 / 2) (by norm_num)).1
  refine Integrable.mono' hM hg ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun t ht => ?_))
  exact (hb t ht).trans (poly_exp_le (sub_nonneg.mpr (le_of_lt ht)) hA hB)

end ThermoBlowup.GreenIdent
