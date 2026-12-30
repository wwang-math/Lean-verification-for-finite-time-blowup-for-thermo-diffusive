/-
# Lemma `hotfuelv5:profile` for the constructed family

Past a hot cut `b_h = R + 20(A_*+3)log P/P` (beyond the hot interface `R`), for every fixed
`A_* ≥ 1`, with `α = μ/a ∈ (0, 1/4]`:
`P²/(50x²) ≤ E ≤ 6P²/x²` (so `|w₀ - (2 log P - 2 log x)| ≤ log 50`), `|β∂_βw₀| ≤ 450`,
`0 ≤ r ≤ P^{-A_*}x^{-2+α}`, `|r'| ≤ 8Pr/x`, `|w₀' + 2/x| ≤ 2/(ax³) + P^{-A_*}x^{-3+α}/a`,
`w₀' < 0`, `|xw₀' + 2| ≤ 2/(ax²) + P^{-A_*}x^{-7/4}` and `|w₀''| ≤ 3x^{-2}`.

The thermal gradient has the zero-flux representation
`m(x)w₀'(x) = -2a∫_x^∞m + ∫_x^∞mr` (`m = e^{-ax²/2}`), from `m w₀' = ∫_0^x m(2a - r)` and
`∫_0^∞ m(2a - r) = 0`; the two Mills bounds
`m(x)(1/(ax) - 1/(a²x³)) ≤ ∫_x^∞m ≤ m(x)/(ax)` (`mills_lower`, `mills_upper_gw`);
`∫_x^∞ m t^{-q} ≤ m(x)a^{-1}x^{-q-1}` (`gw_tail_power`); and the curvature uses the
cancellation `ax∫_x^∞mr - m(x)r(x) = ax∫_x^∞m(r/(at))'` (`gauss_ibp`, integration by parts
with the Gaussian boundary term zero), so `w₀'' = 2a(1 - ax m⁻¹∫_x^∞m) + axm⁻¹∫_x^∞m(r/(at))'`.
-/
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.FluxTail

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

lemma gw_tendsto_zero {A : ℝ} (hA : 0 < A) : Tendsto (gw A) atTop (𝓝 0) := by
  have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop (by positivity : 0 < A / 2))))
  refine h.congr fun t => ?_
  simp only [Function.comp]; unfold gw; ring_nf

lemma gw_eq_exp (A t : ℝ) : gw A t = exp (-(A / 2) * t ^ 2) := by unfold gw; ring_nf

/-- **The upper Mills bound** in Gaussian-weight form: `∫_x^∞ m ≤ m(x)/(Ax)`. -/
lemma mills_upper_gw {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    ∫ t in Ioi x, gw A t ≤ gw A x / (A * x) := by
  have h := mills_ratio (c := A / 2) (by positivity) hx
  simp only [gw_eq_exp]
  have e : 2 * (A / 2) * x = A * x := by ring
  rw [e] at h
  exact h

/-- **The lower Mills bound**: `m(x)(1/(Ax) - 1/(A²x³)) ≤ ∫_x^∞ m`. -/
lemma mills_lower {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    gw A x * ((A * x)⁻¹ - (A ^ 2 * x ^ 3)⁻¹) ≤ ∫ t in Ioi x, gw A t := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => -(gw A t * ((A * t)⁻¹ - (A ^ 2 * t ^ 3)⁻¹)))
      (gw A t - 3 * (A ^ 2)⁻¹ * (gw A t * (t ^ 4)⁻¹)) t := by
    intro t ht0
    have h1 : HasDerivAt (fun t => (A * t)⁻¹) (-(A * 1) / (A * t) ^ 2) t :=
      ((hasDerivAt_id' t).const_mul A).inv (mul_pos hA ht0).ne'
    have h2 : HasDerivAt (fun t => (A ^ 2 * t ^ 3)⁻¹)
        (-(A ^ 2 * (↑3 * t ^ (3 - 1))) / (A ^ 2 * t ^ 3) ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (A ^ 2)).inv (by positivity)
    have h3 := ((hasDerivAt_gw A t).mul (h1.sub h2)).neg
    convert h3 using 1
    have hA' : A ≠ 0 := hA.ne'
    have ht' : t ≠ 0 := ht0.ne'
    norm_num
    field_simp
    ring
  have hgI : IntegrableOn (gw A) (Ioi x) := (integrableOn_gw hA).mono_set (Ioi_subset_Ioi hx.le)
  have hI4 : IntegrableOn (fun t => gw A t * (t ^ 4)⁻¹) (Ioi x) := by
    refine Integrable.mono' (hgI.const_mul (x ^ 4)⁻¹) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ^ 4 ≠ 0 := by have := lt_trans hx ht; positivity
      exact ((continuous_gw A).continuousAt.mul
        ((continuous_pow 4).continuousAt.inv₀ ht0)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hx ht
      have hg := gw_pos A t
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h4 : (t ^ 4)⁻¹ ≤ (x ^ 4)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le (le_of_lt ht) 4)
      calc gw A t * (t ^ 4)⁻¹ ≤ gw A t * (x ^ 4)⁻¹ := mul_le_mul_of_nonneg_left h4 hg.le
        _ = (x ^ 4)⁻¹ * gw A t := by ring
  have hint : IntegrableOn (fun t => gw A t - 3 * (A ^ 2)⁻¹ * (gw A t * (t ^ 4)⁻¹)) (Ioi x) :=
    hgI.sub (hI4.const_mul _)
  have hlim : Tendsto (fun t => -(gw A t * ((A * t)⁻¹ - (A ^ 2 * t ^ 3)⁻¹))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => (A * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hA)
    have h2 : Tendsto (fun t => (A ^ 2 * t ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop (by positivity))
    have h3 := ((gw_tendsto_zero hA).mul (h1.sub h2)).neg
    simpa using h3
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hd x hx).continuousAt.continuousWithinAt
    (fun t ht => hd t (lt_trans hx ht)) hint hlim
  have hmono : ∫ t in Ioi x, (gw A t - 3 * (A ^ 2)⁻¹ * (gw A t * (t ^ 4)⁻¹)) ≤
      ∫ t in Ioi x, gw A t :=
    setIntegral_mono_on hint hgI measurableSet_Ioi (fun t ht => by
      have := gw_pos A t
      have : 0 ≤ 3 * (A ^ 2)⁻¹ * (gw A t * (t ^ 4)⁻¹) := by
        have := lt_trans hx ht; positivity
      linarith)
  rw [hFTC] at hmono
  linarith

/-- **The Gaussian power tail** in weight form: `∫_x^∞ m t^{-q} ≤ m(x)A^{-1}x^{-q-1}`. -/
lemma gw_tail_power {A x q : ℝ} (hA : 0 < A) (hx : 0 < x) (hq : 0 ≤ q) :
    IntegrableOn (fun t => gw A t * t ^ (-q)) (Ioi x) ∧
    ∫ t in Ioi x, gw A t * t ^ (-q) ≤ gw A x * (A⁻¹ * x ^ (-q - 1)) := by
  have hgI : IntegrableOn (gw A) (Ioi x) := (integrableOn_gw hA).mono_set (Ioi_subset_Ioi hx.le)
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (hgI.const_mul (x ^ (-q))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := lt_trans hx ht
      exact ((continuous_gw A).continuousAt.mul
        (continuousAt_id.rpow_const (Or.inl ht0.ne'))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hx ht
      have hg := gw_pos A t
      have hr : 0 < t ^ (-q) := rpow_pos_of_pos ht0 _
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h4 : t ^ (-q) ≤ x ^ (-q) :=
        rpow_le_rpow_of_nonpos hx (le_of_lt ht) (by linarith)
      calc gw A t * t ^ (-q) ≤ gw A t * x ^ (-q) := mul_le_mul_of_nonneg_left h4 hg.le
        _ = x ^ (-q) * gw A t := by ring
  · have h := gaussian_tail_power (a := A) hA hx hq
    simp only [gw_eq_exp]
    have hpos : 0 < exp (-(A / 2) * x ^ 2) := exp_pos _
    have e : exp (-(A / 2) * x ^ 2) * exp (A / 2 * x ^ 2) = 1 := by
      rw [← exp_add]; ring_nf; exact exp_zero
    calc ∫ t in Ioi x, exp (-(A / 2) * t ^ 2) * t ^ (-q)
        = exp (-(A / 2) * x ^ 2) *
            (exp (A / 2 * x ^ 2) * ∫ t in Ioi x, exp (-(A / 2) * t ^ 2) * t ^ (-q)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ exp (-(A / 2) * x ^ 2) * (A⁻¹ * x ^ (-q - 1)) := mul_le_mul_of_nonneg_left h hpos.le

/-- **Gaussian integration by parts at infinity**:
`∫_x^∞ m g = m(x)g(x)/(Ax) + ∫_x^∞ m (g/(At))'`, the boundary term at infinity being zero. -/
lemma gauss_ibp {A x M : ℝ} {g g' : ℝ → ℝ} (hA : 0 < A) (hx : 0 < x)
    (hd : ∀ t, x ≤ t → HasDerivAt g (g' t) t) (hc : ContinuousOn g' (Ici x))
    (hgb : ∀ t, x ≤ t → |g t| ≤ M) (hg'b : ∀ t, x ≤ t → |g' t| ≤ M) :
    IntegrableOn (fun t => gw A t * g t) (Ioi x) ∧
    IntegrableOn (fun t => gw A t * (g' t / (A * t) - g t / (A * t ^ 2))) (Ioi x) ∧
    ∫ t in Ioi x, gw A t * g t = gw A x * g x / (A * x) +
      ∫ t in Ioi x, gw A t * (g' t / (A * t) - g t / (A * t ^ 2)) := by
  have hgI : IntegrableOn (gw A) (Ioi x) := (integrableOn_gw hA).mono_set (Ioi_subset_Ioi hx.le)
  have hgc : ContinuousOn g (Ici x) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hgb x le_rfl)
  have hI1 : IntegrableOn (fun t => gw A t * g t) (Ioi x) := by
    refine Integrable.mono' (hgI.const_mul M) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable
        ((continuous_gw A).continuousOn.mul (hgc.mono Ioi_subset_Ici_self)) measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A t)]
      have h1 := hgb t (le_of_lt ht)
      have h2 := gw_pos A t
      calc gw A t * |g t| ≤ gw A t * M := mul_le_mul_of_nonneg_left h1 h2.le
        _ = M * gw A t := by ring
  have hhc : ContinuousOn (fun t => g' t / (A * t) - g t / (A * t ^ 2)) (Ioi x) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx ht
    have hc1 : ContinuousWithinAt g' (Ioi x) t :=
      (hc t (mem_Ici.mpr (le_of_lt ht))).mono Ioi_subset_Ici_self
    have hc2 : ContinuousWithinAt g (Ioi x) t :=
      (hd t (le_of_lt ht)).continuousAt.continuousWithinAt
    exact (hc1.div (continuousWithinAt_const.mul continuousWithinAt_id) (mul_pos hA ht0).ne').sub
      (hc2.div (continuousWithinAt_const.mul (continuousWithinAt_id.pow 2))
        (mul_pos hA (pow_pos ht0 2)).ne')
  have hI2 : IntegrableOn (fun t => gw A t * (g' t / (A * t) - g t / (A * t ^ 2))) (Ioi x) := by
    refine Integrable.mono' (hgI.const_mul (M / (A * x) + M / (A * x ^ 2))) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable ((continuous_gw A).continuousOn.mul hhc)
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hx ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A t)]
      have h1 : |g' t / (A * t)| ≤ M / (A * x) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < A * t)]
        calc |g' t| / (A * t) ≤ M / (A * t) :=
              div_le_div_of_nonneg_right (hg'b t ht.le) (by positivity)
          _ ≤ M / (A * x) :=
              div_le_div_of_nonneg_left hM (by positivity)
                (mul_le_mul_of_nonneg_left (le_of_lt ht) hA.le)
      have h2 : |g t / (A * t ^ 2)| ≤ M / (A * x ^ 2) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < A * t ^ 2)]
        have hxt : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx.le ht.le 2
        calc |g t| / (A * t ^ 2) ≤ M / (A * t ^ 2) :=
              div_le_div_of_nonneg_right (hgb t ht.le) (by positivity)
          _ ≤ M / (A * x ^ 2) :=
              div_le_div_of_nonneg_left hM (by positivity) (mul_le_mul_of_nonneg_left hxt hA.le)
      have h3 := abs_sub (g' t / (A * t)) (g t / (A * t ^ 2))
      have h4 := gw_pos A t
      calc gw A t * |g' t / (A * t) - g t / (A * t ^ 2)| ≤
            gw A t * (M / (A * x) + M / (A * x ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) h4.le
        _ = (M / (A * x) + M / (A * x ^ 2)) * gw A t := by ring
  have hF : ∀ t, x ≤ t → HasDerivAt (fun t => -(gw A t * g t / (A * t)))
      (gw A t * g t - gw A t * (g' t / (A * t) - g t / (A * t ^ 2))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht
    have h1 := (((hasDerivAt_gw A t).mul (hd t ht)).div ((hasDerivAt_id' t).const_mul A)
      (mul_pos hA ht0).ne').neg
    convert h1 using 1
    have hA' : A ≠ 0 := hA.ne'
    have ht' : t ≠ 0 := ht0.ne'
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hlim : Tendsto (fun t => -(gw A t * g t / (A * t))) atTop (𝓝 0) := by
    have hb : Tendsto (fun t => gw A t * (M / (A * x))) atTop (𝓝 0) := by
      simpa using (gw_tendsto_zero hA).mul_const (M / (A * x))
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop x] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht
    rw [norm_neg, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (gw_pos A t),
      abs_of_pos (by positivity : 0 < A * t)]
    have h1 := hgb t ht
    have h2 := gw_pos A t
    rw [div_le_iff₀ (by positivity)]
    have h3 : M / (A * x) * (A * t) = M * (t / x) := by field_simp
    have h4 : 1 ≤ t / x := by rw [le_div_iff₀ hx]; linarith
    calc gw A t * |g t| ≤ gw A t * M := mul_le_mul_of_nonneg_left h1 h2.le
      _ ≤ gw A t * (M * (t / x)) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; nlinarith
      _ = gw A t * (M / (A * x)) * (A * t) := by rw [mul_assoc, h3]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hF x le_rfl).continuousAt.continuousWithinAt
    (fun t ht => hF t (le_of_lt ht)) (hI1.sub hI2) hlim
  rw [integral_sub hI1 hI2] at hFTC
  refine ⟨hI1, hI2, ?_⟩
  have e : gw A x * g x / (A * x) = -(-(gw A x * g x / (A * x))) := by ring
  linarith

/-- `|W - (2 log P - 2 log x)| ≤ log 50` from `P²/(50x²) ≤ e^W ≤ 6P²/x²`. -/
lemma log_window {P x W : ℝ} (hP : 0 < P) (hx : 0 < x) (h1 : P ^ 2 / (50 * x ^ 2) ≤ exp W)
    (h2 : exp W ≤ 6 * P ^ 2 / x ^ 2) : |W - (2 * log P - 2 * log x)| ≤ log 50 := by
  have hl1 : log (P ^ 2 / (50 * x ^ 2)) ≤ W := by
    calc log (P ^ 2 / (50 * x ^ 2)) ≤ log (exp W) := log_le_log (by positivity) h1
      _ = W := log_exp W
  have hl2 : W ≤ log (6 * P ^ 2 / x ^ 2) := by
    calc W = log (exp W) := (log_exp W).symm
      _ ≤ log (6 * P ^ 2 / x ^ 2) := log_le_log (exp_pos W) h2
  have e1 : log (P ^ 2 / (50 * x ^ 2)) = 2 * log P - log 50 - 2 * log x := by
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow,
      log_pow]
    push_cast; ring
  have e2 : log (6 * P ^ 2 / x ^ 2) = log 6 + 2 * log P - 2 * log x := by
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow,
      log_pow]
    push_cast; ring
  have h6 : log 6 ≤ log 50 := log_le_log (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- **The analytic core of Lemma `hotfuelv5:profile`**: from the hot bounds past `b`
(`f ≤ P^{-(A_*+3)}(1+t)^α`, `|tf'| ≤ 5Pf`, `|tw'| ≤ 3`, `e^w ≤ 6P²/t²`), the ODE and the
zero-flux representation of `w'`, the reaction, the thermal gradient and the curvature obey the
hot profile bounds. -/
theorem hot_fuel_core {a μ ν P b Astar : ℝ} {w w' f f' r : ℝ → ℝ}
    (ha : 50000 ≤ a) (hP : 10 ^ 8 ≤ P) (hA1 : 1 ≤ Astar) (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hα0 : 0 ≤ μ / a) (hα : μ / a ≤ 1 / 4) (hb : 1 ≤ b)
    (hode : ∀ t ≥ 0, PhysODE a μ ν f f' w w' t)
    (hr : ∀ t, r t = 1 / ν * exp (w t) * f t)
    (hfpos : ∀ t ≥ b, 0 < f t)
    (hpt : ∀ t ≥ b, f t ≤ P ^ (-(Astar + 3)) * (1 + t) ^ (μ / a) ∧ |t * f' t| ≤ 5 * P * f t ∧
      |t * w' t| ≤ 3 ∧ exp (w t) ≤ 6 * P ^ 2 / t ^ 2)
    (hrw : ∀ x ≥ 0, gw a x * w' x = ∫ t in (0 : ℝ)..x, gw a t * (2 * a - r t))
    (hφI : IntegrableOn (fun t => gw a t * (2 * a - r t)) (Ioi 0))
    (hφ0 : ∫ t in Ioi 0, gw a t * (2 * a - r t) = 0) :
    ∀ x ≥ b,
      0 ≤ r x ∧ r x ≤ P ^ (-Astar) * x ^ (-2 + μ / a) ∧
      (∃ r', HasDerivAt r r' x ∧ |r'| ≤ 8 * P * r x / x) ∧
      |w' x + 2 / x| ≤ 2 / (a * x ^ 3) + P ^ (-Astar) * x ^ (-3 + μ / a) / a ∧
      w' x < 0 ∧
      |x * w' x + 2| ≤ 2 / (a * x ^ 2) + P ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) ∧
      ∃ w'', HasDerivAt w' w'' x ∧ |w''| ≤ 3 / x ^ 2 := by
  set α := μ / a with hαdef
  obtain ⟨hν1, hν2⟩ := hν
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hν0 : 0 < ν := by linarith
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have hQ0 : 0 < P ^ (-Astar) := rpow_pos_of_pos hP0 _
  have hQ1 : P ^ (-Astar) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hPQ : P * P ^ (-Astar) ≤ 1 := by
    have h1 : P ^ (-Astar) ≤ P ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le hP1 (by linarith)
    rw [rpow_neg_one] at h1
    calc P * P ^ (-Astar) ≤ P * P⁻¹ := mul_le_mul_of_nonneg_left h1 hP0.le
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  have hsplitP : P ^ (-(Astar + 3)) = P ^ (-Astar) / P ^ 3 := by
    have h3 : P ^ (3 : ℝ) = P ^ 3 := by exact_mod_cast rpow_natCast P 3
    rw [show -(Astar + 3) = -Astar + -3 by ring, rpow_add hP0, rpow_neg hP0.le (3 : ℝ), h3,
      div_eq_mul_inv]
  have hrf : r = fun t => 1 / ν * exp (w t) * f t := funext hr
  obtain ⟨rD, hrD⟩ : ∃ rD : ℝ → ℝ, ∀ t, rD t = 1 / ν * exp (w t) * (w' t * f t + f' t) :=
    ⟨_, fun t => rfl⟩
  -- the reaction
  have hreac : ∀ t ≥ b, 0 < r t ∧ r t ≤ P ^ (-Astar) * t ^ (-2 + α) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hb ht
    have ht0 : 0 < t := by linarith
    obtain ⟨hf1, -, -, hE⟩ := hpt t ht
    have hf0 := hfpos t ht
    have hE0 : 0 < exp (w t) := exp_pos _
    rw [hr t]
    refine ⟨by positivity, ?_⟩
    have h1 : (1 + t) ^ α ≤ 2 * t ^ α := by
      have e1 : (1 + t) ^ α ≤ (2 * t) ^ α := rpow_le_rpow (by linarith) (by linarith) hα0
      rw [mul_rpow (by norm_num) ht0.le] at e1
      have e2 : (2 : ℝ) ^ α ≤ 2 := by
        calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := rpow_one 2
      have := rpow_nonneg ht0.le α
      nlinarith
    have htα : 0 < t ^ α := rpow_pos_of_pos ht0 α
    rw [hsplitP] at hf1
    have e3 : t ^ (-2 + α) = t ^ α / t ^ 2 := by
      rw [rpow_add ht0, rpow_neg ht0.le (2 : ℝ), rpow_two, inv_mul_eq_div]
    rw [e3]
    have hf2 : f t ≤ P ^ (-Astar) / P ^ 3 * (2 * t ^ α) :=
      hf1.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hP3 : P ^ 3 ≠ 0 := by positivity
    have ht2 : t ^ 2 ≠ 0 := by positivity
    calc 1 / ν * exp (w t) * f t ≤
          2 * (6 * P ^ 2 / t ^ 2) * (P ^ (-Astar) / P ^ 3 * (2 * t ^ α)) :=
          mul_le_mul (mul_le_mul hνi hE hE0.le (by norm_num)) hf2 hf0.le (by positivity)
      _ = 24 / P * (P ^ (-Astar) * (t ^ α / t ^ 2)) := by field_simp; try ring
      _ ≤ 1 * (P ^ (-Astar) * (t ^ α / t ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one hP0]; linarith
      _ = P ^ (-Astar) * (t ^ α / t ^ 2) := one_mul _
  -- its derivative
  have hrd : ∀ t ≥ b, HasDerivAt r (rD t) t ∧ |rD t| ≤ 8 * P * r t / t := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hb ht
    have ht0 : 0 < t := by linarith
    obtain ⟨hf, -, hw, -⟩ := hode t ht0.le
    refine ⟨?_, ?_⟩
    · rw [hrf, hrD t]
      have h := ((hw.exp).const_mul (1 / ν)).fun_mul hf
      refine h.congr_deriv ?_
      ring
    · obtain ⟨-, hf', hw', -⟩ := hpt t ht
      have hf0 := hfpos t ht
      have hE0 : 0 < exp (w t) := exp_pos _
      rw [abs_mul, abs_of_pos ht0] at hf' hw'
      have h1 : |w' t| ≤ 3 / t := by rw [le_div_iff₀ ht0]; linarith
      have h2 : |f' t| ≤ 5 * P * f t / t := by rw [le_div_iff₀ ht0]; linarith
      have h3 : |w' t * f t + f' t| ≤ 8 * P * f t / t := by
        calc |w' t * f t + f' t| ≤ |w' t| * f t + |f' t| := by
              have := abs_add_le (w' t * f t) (f' t)
              rwa [abs_mul, abs_of_pos hf0] at this
          _ ≤ 3 / t * f t + 5 * P * f t / t :=
              add_le_add (mul_le_mul_of_nonneg_right h1 hf0.le) h2
          _ = (3 * f t + 5 * P * f t) / t := by ring
          _ ≤ 8 * P * f t / t := div_le_div_of_nonneg_right (by nlinarith) ht0.le
      rw [hrD t, hr t, abs_mul, abs_of_pos (by positivity : 0 < 1 / ν * exp (w t))]
      calc 1 / ν * exp (w t) * |w' t * f t + f' t| ≤ 1 / ν * exp (w t) * (8 * P * f t / t) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 8 * P * (1 / ν * exp (w t) * f t) / t := by ring
  have hrle : ∀ t ≥ b, r t ≤ 1 := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hb ht
    have h1 := (hreac t ht).2
    have h2 : t ^ (-2 + α) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have h3 : P ^ (-Astar) * t ^ (-2 + α) ≤ 1 * 1 :=
      mul_le_mul hQ1 h2 (rpow_nonneg (by linarith) _) zero_le_one
    linarith
  have hrDc : ContinuousOn rD (Ici 0) := by
    intro t ht
    obtain ⟨hf, hf', hw, hw'⟩ := hode t (mem_Ici.mp ht)
    have hrDf : rD = fun t => 1 / ν * exp (w t) * (w' t * f t + f' t) := funext hrD
    rw [hrDf]
    exact ((continuousAt_const.mul (hw.exp).continuousAt).mul
      ((hw'.continuousAt.mul hf.continuousAt).add hf'.continuousAt)).continuousWithinAt
  intro x hx
  have hx1 : 1 ≤ x := le_trans hb hx
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have hane : a ≠ 0 := ha0.ne'
  have hG : 0 < gw a x := gw_pos a x
  have hgI : IntegrableOn (gw a) (Ioi x) := (integrableOn_gw ha0).mono_set (Ioi_subset_Ioi hx0.le)
  -- integration by parts for the reaction
  obtain ⟨hIr, hIh, hibp⟩ := gauss_ibp (A := a) (x := x) (M := 8 * P) (g := r) (g' := rD) ha0 hx0
    (fun t ht => (hrd t (le_trans hx ht)).1) (hrDc.mono (Ici_subset_Ici.mpr hx0.le))
    (fun t ht => by
      have h0 := (hreac t (le_trans hx ht)).1
      rw [abs_of_pos h0]; linarith [hrle t (le_trans hx ht)])
    (fun t ht => by
      have ht1 : 1 ≤ t := le_trans hx1 ht
      have h1 := (hrd t (le_trans hx ht)).2
      have h2 := hrle t (le_trans hx ht)
      have h3 := (hreac t (le_trans hx ht)).1
      calc |rD t| ≤ 8 * P * r t / t := h1
        _ ≤ 8 * P * r t := div_le_self (by positivity) ht1
        _ ≤ 8 * P * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 8 * P := mul_one _)
  set I₀ := ∫ t in Ioi x, gw a t with hI₀
  set Ir := ∫ t in Ioi x, gw a t * r t with hIr_def
  set Ih := ∫ t in Ioi x, gw a t * (rD t / (a * t) - r t / (a * t ^ 2)) with hIh_def
  -- the zero-flux representation
  have hsplit : ∫ t in Ioi 0, gw a t * (2 * a - r t) =
      (∫ t in (0 : ℝ)..x, gw a t * (2 * a - r t)) + ∫ t in Ioi x, gw a t * (2 * a - r t) := by
    rw [intervalIntegral.integral_of_le hx0.le, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hφI.mono_set Ioc_subset_Ioi_self)
      (hφI.mono_set (Ioi_subset_Ioi hx0.le)), Ioc_union_Ioi_eq_Ioi hx0.le]
  have hφx : ∫ t in Ioi x, gw a t * (2 * a - r t) = 2 * a * I₀ - Ir := by
    rw [hI₀, hIr_def, ← integral_const_mul, ← integral_sub (hgI.const_mul _) hIr]
    congr 1; ext t; ring
  have hwrep : gw a x * w' x = -(2 * a * I₀) + Ir := by
    rw [hrw x hx0.le]; linarith
  have hM1 := mills_lower ha0 hx0
  have hM2 := mills_upper_gw ha0 hx0
  rw [← hI₀] at hM1 hM2
  -- the reaction tail
  obtain ⟨hTI, hT⟩ := gw_tail_power (A := a) (x := x) (q := 2 - α) ha0 hx0 (by linarith)
  have hIr_le : Ir ≤ P ^ (-Astar) * (gw a x * (a⁻¹ * x ^ (-(2 - α) - 1))) := by
    calc Ir ≤ ∫ t in Ioi x, P ^ (-Astar) * (gw a t * t ^ (-(2 - α))) := by
          apply setIntegral_mono_on hIr (hTI.const_mul _) measurableSet_Ioi
          intro t ht
          have h1 := (hreac t (le_trans hx (le_of_lt ht))).2
          rw [show -(2 - α) = -2 + α by ring]
          have hg := gw_pos a t
          calc gw a t * r t ≤ gw a t * (P ^ (-Astar) * t ^ (-2 + α)) :=
                mul_le_mul_of_nonneg_left h1 hg.le
            _ = P ^ (-Astar) * (gw a t * t ^ (-2 + α)) := by ring
      _ = P ^ (-Astar) * ∫ t in Ioi x, gw a t * t ^ (-(2 - α)) := integral_const_mul _ _
      _ ≤ P ^ (-Astar) * (gw a x * (a⁻¹ * x ^ (-(2 - α) - 1))) :=
          mul_le_mul_of_nonneg_left hT hQ0.le
  have hIr0 : 0 ≤ Ir := setIntegral_nonneg measurableSet_Ioi (fun t ht => by
    have := (hreac t (le_trans hx (le_of_lt ht))).1
    have := gw_pos a t
    positivity)
  -- the first derivative
  have hGD : gw a x * (w' x + 2 / x) = (2 * gw a x / x - 2 * a * I₀) + Ir := by
    rw [mul_add, hwrep]; ring
  have hA1' : 0 ≤ 2 * gw a x / x - 2 * a * I₀ := by
    have h1 : 2 * a * I₀ ≤ 2 * a * (gw a x / (a * x)) :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    have e : 2 * a * (gw a x / (a * x)) = 2 * gw a x / x := by field_simp
    linarith
  have hA2' : 2 * gw a x / x - 2 * a * I₀ ≤ gw a x * (2 / (a * x ^ 3)) := by
    have h1 : 2 * a * (gw a x * ((a * x)⁻¹ - (a ^ 2 * x ^ 3)⁻¹)) ≤ 2 * a * I₀ :=
      mul_le_mul_of_nonneg_left hM1 (by positivity)
    have e : 2 * a * (gw a x * ((a * x)⁻¹ - (a ^ 2 * x ^ 3)⁻¹)) =
        2 * gw a x / x - gw a x * (2 / (a * x ^ 3)) := by field_simp; try ring
    linarith
  have hD0 : 0 ≤ w' x + 2 / x := by
    refine le_of_mul_le_mul_left ?_ hG
    rw [mul_zero, hGD]; linarith
  have hD1 : w' x + 2 / x ≤ 2 / (a * x ^ 3) + P ^ (-Astar) * x ^ (-3 + α) / a := by
    refine le_of_mul_le_mul_left ?_ hG
    rw [hGD]
    have e : gw a x * (2 / (a * x ^ 3) + P ^ (-Astar) * x ^ (-3 + α) / a) =
        gw a x * (2 / (a * x ^ 3)) + P ^ (-Astar) * (gw a x * (a⁻¹ * x ^ (-(2 - α) - 1))) := by
      rw [show -(2 - α) - 1 = -3 + α by ring]; ring
    rw [e]; linarith
  have hx3 : x ^ (-3 + α) ≤ x⁻¹ := by
    have h1 := rpow_le_rpow_of_exponent_le hx1 (show -3 + α ≤ -1 by linarith)
    rwa [rpow_neg_one] at h1
  have hneg : w' x < 0 := by
    have h1 : 2 / (a * x ^ 3) ≤ 2 / (a * x) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by norm_num)) ha0.le
    have h2 : P ^ (-Astar) * x ^ (-3 + α) / a ≤ x⁻¹ / a := by
      apply div_le_div_of_nonneg_right _ ha0.le
      calc P ^ (-Astar) * x ^ (-3 + α) ≤ 1 * x⁻¹ :=
            mul_le_mul hQ1 hx3 (rpow_nonneg hx0.le _) zero_le_one
        _ = x⁻¹ := one_mul _
    have e : 2 / (a * x) + x⁻¹ / a = 3 / a / x := by field_simp; try ring
    have h3 : 3 / a / x < 2 / x := by
      apply div_lt_div_of_pos_right _ hx0
      rw [div_lt_iff₀ ha0]; linarith
    linarith
  have hx74 : x * x ^ (-3 + α) ≤ x ^ (-(7 / 4 : ℝ)) := by
    have e : x * x ^ (-3 + α) = x ^ (-2 + α) := by
      rw [show (-2 + α) = (-3 + α) + 1 by ring, rpow_add_one hxne]; ring
    rw [e]; exact rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hFav : |x * w' x + 2| ≤ 2 / (a * x ^ 2) + P ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) := by
    have hxD : x * w' x + 2 = x * (w' x + 2 / x) := by field_simp
    rw [hxD, abs_of_nonneg (mul_nonneg hx0.le hD0)]
    have h1 : P ^ (-Astar) * (x * x ^ (-3 + α)) ≤ P ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hx74 hQ0.le
    have h2 : P ^ (-Astar) * (x * x ^ (-3 + α)) / a ≤ P ^ (-Astar) * (x * x ^ (-3 + α)) :=
      div_le_self (by have := rpow_nonneg hx0.le (-3 + α); positivity) (by linarith)
    calc x * (w' x + 2 / x) ≤ x * (2 / (a * x ^ 3) + P ^ (-Astar) * x ^ (-3 + α) / a) :=
          mul_le_mul_of_nonneg_left hD1 hx0.le
      _ = 2 / (a * x ^ 2) + P ^ (-Astar) * (x * x ^ (-3 + α)) / a := by field_simp; try ring
      _ ≤ 2 / (a * x ^ 2) + P ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) := by linarith
  -- the curvature
  obtain ⟨hT4I, hT4⟩ := gw_tail_power (A := a) (x := x) (q := 4 - α) ha0 hx0 (by linarith)
  have hIh_le : |Ih| ≤ 9 * P * P ^ (-Astar) / a * (gw a x * (a⁻¹ * x ^ (-(4 - α) - 1))) := by
    have hbd : ∀ t ∈ Ioi x, ‖gw a t * (rD t / (a * t) - r t / (a * t ^ 2))‖ ≤
        9 * P * P ^ (-Astar) / a * (gw a t * t ^ (-(4 - α))) := by
      intro t ht
      have ht' : x ≤ t := le_of_lt ht
      have htb : b ≤ t := le_trans hx ht'
      have ht1 : 1 ≤ t := le_trans hx1 ht'
      have ht0 : 0 < t := by linarith
      have htne : t ≠ 0 := ht0.ne'
      obtain ⟨hr0, hr1⟩ := hreac t htb
      have hrD' := (hrd t htb).2
      have hg := gw_pos a t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg]
      have e4 : t ^ (-(4 - α)) = t ^ (-2 + α) / t ^ 2 := by
        rw [show -(4 - α) = (-2 + α) - 2 by ring, rpow_sub ht0, rpow_two]
      rw [e4]
      have h1 : |rD t / (a * t) - r t / (a * t ^ 2)| ≤ 9 * P * r t / (a * t ^ 2) := by
        have e1 : |rD t / (a * t)| ≤ 8 * P * r t / (a * t ^ 2) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < a * t)]
          calc |rD t| / (a * t) ≤ (8 * P * r t / t) / (a * t) :=
                div_le_div_of_nonneg_right hrD' (by positivity)
            _ = 8 * P * r t / (a * t ^ 2) := by field_simp; try ring
        have e2 : |r t / (a * t ^ 2)| = r t / (a * t ^ 2) := abs_of_nonneg (by positivity)
        have e3 := abs_sub (rD t / (a * t)) (r t / (a * t ^ 2))
        have e5 : r t / (a * t ^ 2) ≤ P * r t / (a * t ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have e6 : 8 * P * r t / (a * t ^ 2) + P * r t / (a * t ^ 2) =
            9 * P * r t / (a * t ^ 2) := by ring
        linarith
      have h2 : 9 * P * r t / (a * t ^ 2) ≤
          9 * P * P ^ (-Astar) / a * (t ^ (-2 + α) / t ^ 2) := by
        have e1 : 9 * P * r t / (a * t ^ 2) = 9 * P / a * (r t / t ^ 2) := by field_simp
        have e2 : 9 * P * P ^ (-Astar) / a * (t ^ (-2 + α) / t ^ 2) =
            9 * P / a * (P ^ (-Astar) * t ^ (-2 + α) / t ^ 2) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr1 (by positivity))
          (by positivity)
      calc gw a t * |rD t / (a * t) - r t / (a * t ^ 2)| ≤ gw a t * (9 * P * r t / (a * t ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hg.le
        _ ≤ gw a t * (9 * P * P ^ (-Astar) / a * (t ^ (-2 + α) / t ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hg.le
        _ = 9 * P * P ^ (-Astar) / a * (gw a t * (t ^ (-2 + α) / t ^ 2)) := by ring
    calc |Ih| = ‖Ih‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi x, 9 * P * P ^ (-Astar) / a * (gw a t * t ^ (-(4 - α))) :=
          norm_integral_le_of_norm_le (hT4I.const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioi hbd)
      _ = 9 * P * P ^ (-Astar) / a * ∫ t in Ioi x, gw a t * t ^ (-(4 - α)) :=
          integral_const_mul _ _
      _ ≤ 9 * P * P ^ (-Astar) / a * (gw a x * (a⁻¹ * x ^ (-(4 - α) - 1))) :=
          mul_le_mul_of_nonneg_left hT4 (by positivity)
  have hIh' : |a * x * Ih| ≤ gw a x * (x ^ 2)⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a * x)]
    have h1 := mul_le_mul_of_nonneg_left hIh_le (by positivity : 0 ≤ a * x)
    have e1 : x ^ (-(4 - α) - 1) = x ^ (-(4 - α)) / x := rpow_sub_one hxne _
    have h2 : x ^ (-(4 - α)) ≤ (x ^ 2)⁻¹ := by
      have h3 := rpow_le_rpow_of_exponent_le hx1 (show -(4 - α) ≤ -2 by linarith)
      rwa [rpow_neg hx0.le (2 : ℝ), rpow_two] at h3
    have h3 : 9 * P * P ^ (-Astar) / a ≤ 1 := by
      rw [div_le_one ha0]; nlinarith [hPQ]
    calc a * x * |Ih| ≤ a * x * (9 * P * P ^ (-Astar) / a * (gw a x * (a⁻¹ * x ^ (-(4 - α) - 1)))) :=
          h1
      _ = 9 * P * P ^ (-Astar) / a * (gw a x * x ^ (-(4 - α))) := by rw [e1]; field_simp
      _ ≤ 1 * (gw a x * (x ^ 2)⁻¹) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hG.le)
            (by have := rpow_nonneg hx0.le (-(4 - α)); positivity) zero_le_one
      _ = gw a x * (x ^ 2)⁻¹ := one_mul _
  have hGV : gw a x * (a * x * w' x - r x + 2 * a) = 2 * a * (gw a x - a * x * I₀) + a * x * Ih := by
    have e1 : gw a x * (a * x * w' x - r x + 2 * a) =
        a * x * (gw a x * w' x) - gw a x * r x + 2 * a * gw a x := by ring
    rw [e1, hwrep, hibp]
    field_simp
    ring
  have hB1 : 0 ≤ gw a x - a * x * I₀ := by
    have h1 : a * x * I₀ ≤ a * x * (gw a x / (a * x)) := mul_le_mul_of_nonneg_left hM2 (by positivity)
    have e : a * x * (gw a x / (a * x)) = gw a x := by field_simp
    linarith
  have hB2 : gw a x - a * x * I₀ ≤ gw a x / (a * x ^ 2) := by
    have h1 : a * x * (gw a x * ((a * x)⁻¹ - (a ^ 2 * x ^ 3)⁻¹)) ≤ a * x * I₀ :=
      mul_le_mul_of_nonneg_left hM1 (by positivity)
    have e : a * x * (gw a x * ((a * x)⁻¹ - (a ^ 2 * x ^ 3)⁻¹)) = gw a x - gw a x / (a * x ^ 2) := by
      field_simp
    linarith
  have hT1 : 2 * a * (gw a x - a * x * I₀) ≤ gw a x * (2 / x ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hB2 (by positivity : (0 : ℝ) ≤ 2 * a)
    have e : 2 * a * (gw a x / (a * x ^ 2)) = gw a x * (2 / x ^ 2) := by field_simp
    linarith
  have hT0 : 0 ≤ 2 * a * (gw a x - a * x * I₀) := mul_nonneg (by positivity) hB1
  refine ⟨(hreac x hx).1.le, (hreac x hx).2, ⟨rD x, (hrd x hx).1, (hrd x hx).2⟩,
    ?_, hneg, hFav, ⟨a * x * w' x - r x + 2 * a, ?_, ?_⟩⟩
  · rw [abs_of_nonneg hD0]; exact hD1
  · have h := (hode x hx0.le).2.2.2
    rw [hr x]; exact h
  · have habs : |gw a x * (a * x * w' x - r x + 2 * a)| ≤ gw a x * (3 / x ^ 2) := by
      rw [hGV]
      calc |2 * a * (gw a x - a * x * I₀) + a * x * Ih| ≤
            |2 * a * (gw a x - a * x * I₀)| + |a * x * Ih| := abs_add_le _ _
        _ ≤ gw a x * (2 / x ^ 2) + gw a x * (x ^ 2)⁻¹ := by rw [abs_of_nonneg hT0]; linarith
        _ = gw a x * (3 / x ^ 2) := by ring
    rw [abs_mul, abs_of_pos hG] at habs
    exact le_of_mul_le_mul_left habs hG

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `hotfuelv5:profile` for the constructed family.** For every `A_* ≥ 1`, past the
hot cut `b_h = R + 20(A_*+3)log P/P`, with `α = μ/a ∈ (0, 1/4]`: `E ≍ P²x^{-2}`,
`w₀ = 2 log P - 2 log x + O(1)`, `|β∂_βw₀| ≤ 450`, `0 ≤ r ≤ P^{-A_*}x^{-2+α}`,
`|r'| ≤ 8Pr/x`, `|w₀' + 2/x| ≤ 2/(ax³) + P^{-A_*}x^{-3+α}/a`, `w₀' < 0`,
`|F_{a,v}| = |xw₀' + 2| ≤ 2/(ax²) + P^{-A_*}x^{-7/4}` and `|w₀''| ≤ 3x^{-2}`. -/
theorem hot_fuel_profile_family (hF : ColdFamily K K') {Astar : ℝ} (hA1 : 1 ≤ Astar) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      0 < famMu K K' ν β / famA K K' ν β ∧ famMu K K' ν β / famA K K' ν β ≤ 1 / 4 ∧
      ∀ x ≥ aR β (mZero K K' β ν) + 20 * (Astar + 3) * log (Pstar (famA K K' ν β)) /
          Pstar (famA K K' ν β),
        Pstar (famA K K' ν β) ^ 2 / (50 * x ^ 2) ≤ exp (asmW K K' β ν (mZero K K' β ν) x) ∧
        exp (asmW K K' β ν (mZero K K' β ν) x) ≤ 6 * Pstar (famA K K' ν β) ^ 2 / x ^ 2 ∧
        |asmW K K' β ν (mZero K K' β ν) x -
          (2 * log (Pstar (famA K K' ν β)) - 2 * log x)| ≤ log 50 ∧
        (∃ wd, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) x) wd β ∧ |β * wd| ≤ 450) ∧
        0 ≤ profR K K' ν β x ∧
        profR K K' ν β x ≤ Pstar (famA K K' ν β) ^ (-Astar) *
          x ^ (-2 + famMu K K' ν β / famA K K' ν β) ∧
        (∃ r', HasDerivAt (profR K K' ν β) r' x ∧
          |r'| ≤ 8 * Pstar (famA K K' ν β) * profR K K' ν β x / x) ∧
        |asmW' K K' β ν (mZero K K' β ν) x + 2 / x| ≤
          2 / (famA K K' ν β * x ^ 3) + Pstar (famA K K' ν β) ^ (-Astar) *
            x ^ (-3 + famMu K K' ν β / famA K K' ν β) / famA K K' ν β ∧
        asmW' K K' β ν (mZero K K' β ν) x < 0 ∧
        |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤
          2 / (famA K K' ν β * x ^ 2) + Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) ∧
        ∃ w'', HasDerivAt (asmW' K K' β ν (mZero K K' β ν)) w'' x ∧ |w''| ≤ 3 / x ^ 2 := by
  obtain ⟨βH, hH⟩ := hot_profile_family hF (B := Astar + 3) (by linarith)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  obtain ⟨βp, -, hPt⟩ := fam_point hF
  obtain ⟨βT, hT⟩ := total_flux_zero hF
  obtain ⟨β6, h6⟩ := profile_H6 hF
  refine ⟨max (max (max βH βZ) (max βR βp)) (max βT β6), fun β hβ ν hν => ?_⟩
  have h1 := le_of_max_le_left hβ
  have h2 := le_of_max_le_right hβ
  have hbH := le_of_max_le_left (le_of_max_le_left h1)
  have hbZ := le_of_max_le_right (le_of_max_le_left h1)
  have hbR := le_of_max_le_left (le_of_max_le_right h1)
  have hbp := le_of_max_le_right (le_of_max_le_right h1)
  have hbT := le_of_max_le_left h2
  have hb6 := le_of_max_le_right h2
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  obtain ⟨F, -⟩ := hR β hbR ν hν _ hy hy0
  obtain ⟨hαq, hpt⟩ := hH β hbH ν hν
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrw, -⟩ := hPt β hbp ν hν
  obtain ⟨hφI, hφ0, -, -⟩ := hT β hbT ν hν
  have hP8 : 10 ^ 8 ≤ Pstar (mZero K K' β ν).2.2.2.1 := F.hPb
  have ha : 50000 ≤ (mZero K K' β ν).2.2.2.1 := F.ha
  obtain ⟨hμ0, -⟩ := F.hμ
  have hR1 : 1 ≤ aR β (mZero K K' β ν) := F.hR1
  have hlogP : 0 ≤ log (Pstar (mZero K K' β ν).2.2.2.1) := log_nonneg (by linarith)
  have hcut : 0 ≤ 20 * (Astar + 3) * log (Pstar (mZero K K' β ν).2.2.2.1) /
      Pstar (mZero K K' β ν).2.2.2.1 := by
    have : 0 < Pstar (mZero K K' β ν).2.2.2.1 := by linarith
    have : 0 ≤ Astar + 3 := by linarith
    positivity
  have hb1 : 1 ≤ aR β (mZero K K' β ν) + 20 * (Astar + 3) *
      log (Pstar (mZero K K' β ν).2.2.2.1) / Pstar (mZero K K' β ν).2.2.2.1 := by linarith
  have hcore := hot_fuel_core (r := profR K K' ν β) ha hP8 hA1 hν
    (div_nonneg hμ0.le (by linarith)) hαq hb1 F.ode (fun t => rfl)
    (fun t ht => F.fpos t (by linarith)) hpt hrw hφI hφ0
  have ha0 : 0 < famA K K' ν β := by
    have h : (50000 : ℝ) ≤ famA K K' ν β := ha
    linarith
  have hPpos : 0 < Pstar (famA K K' ν β) := by
    have h : (10 : ℝ) ^ 8 ≤ Pstar (famA K K' ν β) := hP8
    linarith
  refine ⟨div_pos hμ0 ha0, hαq, fun x hx => ?_⟩
  have hx' : x ≥ aR β (mZero K K' β ν) + 20 * (Astar + 3) *
      log (Pstar (mZero K K' β ν).2.2.2.1) / Pstar (mZero K K' β ν).2.2.2.1 := hx
  have hx1 : 1 ≤ x := le_trans hb1 hx'
  have hxR : aR β (mZero K K' β ν) ≤ x := by linarith
  obtain ⟨hE1, hE2⟩ := F.hotE x hxR
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcore x hx'
  obtain ⟨wd, fd, rd, hwd, -, -, -, h1x, -, -⟩ := h6 β hb6 ν hν x (by linarith)
  exact ⟨hE1, hE2, log_window hPpos (by linarith) hE1 hE2, ⟨wd, hwd, (h1x hx1).1⟩,
    c1, c2, c3, c4, c5, c6, c7⟩

end ThermoBlowup
